import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Data.Complex.Basic

noncomputable section

namespace RationalPolesLine

/-- A rational function `f ∈ ℂ(t)` is regular off the points `x_i` when its reduced denominator
does not vanish at any point outside the range of `x`. -/
def RegularOff {I : Type} (x : I → ℂ) (f : RatFunc ℂ) : Prop :=
  ∀ a : ℂ, a ∉ Set.range x → f.denom.eval a ≠ 0

/-- The `ℂ`-points of `Maps(𝔸¹, 𝔸¹)^rat_{(𝔸¹)^I}`: a family `x_I` and a rational function
regular off `{x_i}`. -/
def Pts (I : Type) : Type :=
  {q : (I → ℂ) × RatFunc ℂ // RegularOff q.1 q.2}

/-- Pulling the family back along a surjection keeps the rational function regular off it. -/
theorem regularOff_comp {I J : Type} (φ : I → J) (hφ : Function.Surjective φ) {x : J → ℂ}
    {f : RatFunc ℂ} (h : RegularOff x f) : RegularOff (fun i => x (φ i)) f := fun a ha =>
  h a fun ⟨j, hj⟩ => ha (by obtain ⟨i, rfl⟩ := hφ j; exact ⟨i, hj⟩)

/-- Regularity off `x ∘ φ` for a surjection `φ` is regularity off `x`. -/
theorem regularOff_of_comp {I J : Type} (φ : I → J) {x : J → ℂ} {f : RatFunc ℂ}
    (h : RegularOff (fun i => x (φ i)) f) : RegularOff x f := fun a ha =>
  h a fun ⟨i, hi⟩ => ha ⟨φ i, hi⟩

/-- Enlarging the family keeps the rational function regular off it. -/
theorem regularOff_sumElim {J I : Type} (y : J → ℂ) {x : I → ℂ} {f : RatFunc ℂ}
    (h : RegularOff x f) : RegularOff (Sum.elim y x) f := fun a ha =>
  h a fun ⟨i, hi⟩ => ha ⟨.inr i, hi⟩

namespace Pts

/-- `Z(φ)` for a surjection `φ : I ↠ J`: `(x_J, f) ↦ (x_J ∘ φ, f)`. -/
def comap {I J : Type} (φ : I → J) (hφ : Function.Surjective φ) (q : Pts J) : Pts I :=
  ⟨(fun i => q.1.1 (φ i), q.1.2), regularOff_comp φ hφ q.2⟩

/-- `unit_{J,I}`: `(y_J, (x_I, f)) ↦ (y_J ⊔ x_I, f)`, the restriction of `f` to the complement
of the larger family. -/
def unit (J I : Type) (p : (J → ℂ) × Pts I) : Pts (J ⊕ I) :=
  ⟨(Sum.elim p.1 p.2.1.1, p.2.1.2), regularOff_sumElim p.1 p.2.2⟩

/-- Two points agree when their families and their rational functions agree. -/
theorem ext {I : Type} {q q' : Pts I} (h₁ : q.1.1 = q'.1.1) (h₂ : q.1.2 = q'.1.2) : q = q' :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- `unit` is natural in surjections of both index sets. -/
theorem unit_comap {I I' J J' : Type} (φ : I → I') (ψ : J → J') (hφ : Function.Surjective φ)
    (hψ : Function.Surjective ψ) (x : J' → ℂ) (z : Pts I') :
    unit J I (fun j => x (ψ j), comap φ hφ z) =
      comap (Sum.map ψ φ) (hψ.sumMap hφ) (unit J' I' (x, z)) :=
  ext (funext fun k => by cases k <;> rfl) rfl

/-- `unit` is associative. -/
theorem unit_assoc (K J I : Type) (x : K → ℂ) (y : J → ℂ) (z : Pts I) :
    unit (K ⊕ J) I (Sum.elim x y, z) =
      comap (Equiv.sumAssoc K J I) (Equiv.surjective _) (unit K (J ⊕ I) (x, unit J I (y, z))) :=
  ext (funext fun k => by rcases k with (k | k) | k <;> rfl) rfl

/-- The §2.2.3 condition: `unit_{I,I}(x_I, (x_I, f)) = Z(id ⊔ id)(x_I, f)`. -/
theorem unit_self {I : Type} (z : Pts I) :
    unit I I (z.1.1, z) = comap (Sum.elim id id) (fun i => ⟨.inl i, rfl⟩) z :=
  ext (funext fun k => by cases k <;> rfl) rfl

/-- Condition (2): a point over `x_I = x_J ∘ φ` comes from exactly one point over `x_J`. -/
theorem existsUnique_comap {I J : Type} (φ : I → J) (hφ : Function.Surjective φ) (x : J → ℂ)
    (z : Pts I) (h : (fun i => x (φ i)) = z.1.1) :
    ∃! w : Pts J, w.1.1 = x ∧ comap φ hφ w = z := by
  refine ⟨⟨(x, z.1.2), regularOff_of_comp φ (h ▸ z.2)⟩, ⟨rfl, ext h rfl⟩, ?_⟩
  rintro w ⟨hw, rfl⟩
  exact ext hw rfl

/-- `unit_{J,I}` is injective (the source: a closed embedding). -/
theorem unit_injective (J I : Type) : Function.Injective (unit J I) := by
  rintro ⟨y, z⟩ ⟨y', z'⟩ h
  have h₁ := congrArg (fun q : Pts (J ⊕ I) => q.1.1) h
  have h₂ := congrArg (fun q : Pts (J ⊕ I) => q.1.2) h
  refine Prod.ext (funext fun j => congrFun h₁ (.inl j)) (ext (funext fun i => ?_) h₂)
  exact congrFun h₁ (.inr i)

end Pts

/-- A polynomial is regular everywhere. -/
theorem regularOff_algebraMap {I : Type} (x : I → ℂ) (p : Polynomial ℂ) :
    RegularOff x (algebraMap _ (RatFunc ℂ) p) := fun a _ => by
  rw [RatFunc.denom_algebraMap, Polynomial.eval_one]
  exact one_ne_zero

/-- The reduced denominator of `1 / t` is `t` times its numerator. -/
theorem denom_inv_X : (RatFunc.X⁻¹ : RatFunc ℂ).denom = Polynomial.X * (RatFunc.X⁻¹).num := by
  apply RatFunc.algebraMap_injective ℂ
  have h := RatFunc.num_div_denom (RatFunc.X⁻¹ : RatFunc ℂ)
  have hd : algebraMap _ (RatFunc ℂ) (RatFunc.X⁻¹ : RatFunc ℂ).denom ≠ 0 :=
    fun h0 => RatFunc.denom_ne_zero _ (RatFunc.algebraMap_injective ℂ (h0.trans (map_zero _).symm))
  rw [map_mul, RatFunc.algebraMap_X]
  rw [div_eq_iff hd] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ RatFunc.X_ne_zero, one_mul]

/-- `1 / t` is regular off `0`. -/
theorem regularOff_inv_X : RegularOff (fun _ : Unit => (0 : ℂ)) RatFunc.X⁻¹ := by
  intro a ha h0
  have ha0 : a ≠ 0 := fun e => ha ⟨(), e.symm⟩
  have hn : (RatFunc.X⁻¹ : RatFunc ℂ).num.eval a = 0 := by
    rw [denom_inv_X, Polynomial.eval_mul, Polynomial.eval_X] at h0
    exact (mul_eq_zero.1 h0).resolve_left ha0
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom (RatFunc.X⁻¹ : RatFunc ℂ)
  have e := congrArg (Polynomial.eval a) huv
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hn, h0,
    Polynomial.eval_one, mul_zero, mul_zero, add_zero] at e
  exact zero_ne_one e

/-- `1 / t` is not regular off `1`: it has a pole at `0`. -/
theorem not_regularOff_inv_X : ¬ RegularOff (fun _ : Unit => (1 : ℂ)) RatFunc.X⁻¹ := by
  intro h
  refine h 0 (fun ⟨_, e⟩ => one_ne_zero e) ?_
  rw [denom_inv_X, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

/-- Regularity off a family passes to any family whose range is larger. -/
theorem regularOff_mono {I J : Type} {x : I → ℂ} {x' : J → ℂ} {f : RatFunc ℂ}
    (h : RegularOff x f) (hx : Set.range x ⊆ Set.range x') : RegularOff x' f := fun a ha =>
  h a fun hx' => ha (hx hx')

/-- `unit_{pt,pt}` is not surjective: `1 / t` over `(0, 1)` does not come from a point over
`x = 1`, because `1 / t` has a pole at `0`. -/
theorem unit_not_surjective : ¬ Function.Surjective (Pts.unit Unit Unit) := by
  intro h
  obtain ⟨⟨_, z⟩, hz⟩ := h ⟨(Sum.elim (fun _ => (0 : ℂ)) (fun _ => 1), RatFunc.X⁻¹),
    regularOff_mono regularOff_inv_X fun _ ⟨_, e⟩ => ⟨.inl (), e⟩⟩
  have h₁ : z.1.1 = fun _ => 1 := funext fun i => congrFun (congrArg (fun q => q.1.1) hz) (.inr i)
  have h₂ : z.1.2 = RatFunc.X⁻¹ := congrArg (fun q => q.1.2) hz
  exact not_regularOff_inv_X (h₁ ▸ h₂ ▸ z.2)

end RationalPolesLine
