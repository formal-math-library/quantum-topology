/-
The change of a continuous logarithm along paths, as a homomorphism on the fundamental group.
-/
import Canon.Lemmas.Topology.LogChange
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The winding homomorphism of a function without zeros

A continuous function `f : X → ℂ` without zeros turns every path of `X` into a curve in the
punctured plane, along which a continuous logarithm changes by `Complex.pathLogChange f γ`.  This
number is additive under concatenation of paths and does not change under homotopies that fix the
end points, so on loops it defines a homomorphism `Complex.windingHom` from the fundamental group
to the additive group of complex numbers.  For a closed curve the value is `2 π i` times the
number of turns of `f ∘ γ` around the origin.
-/

open unitInterval

namespace Complex

variable {X : Type*} [TopologicalSpace X]

/-- The change of a continuous logarithm of `f` along the path `γ`. -/
noncomputable def pathLogChange (f : X → ℂ) {x y : X} (γ : Path x y) : ℂ :=
  logChange fun t => f (γ t)

/-- Along a constant path the logarithm does not change. -/
theorem pathLogChange_refl {f : X → ℂ} (h0 : ∀ x, f x ≠ 0) (x : X) :
    pathLogChange f (Path.refl x) = 0 :=
  logChange_const (h0 x)

/-- The change of the logarithm is additive under concatenation of paths. -/
theorem pathLogChange_trans {f : X → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) {x y z : X}
    (γ : Path x y) (γ' : Path y z) :
    pathLogChange f (γ.trans γ') = pathLogChange f γ + pathLogChange f γ' := by
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_continuous_log_of_ne_zero
    (γ := fun t => f ((γ.trans γ') t)) (hf.comp (γ.trans γ').continuous) fun s => h0 _
  let a : I → I := fun t => ⟨(t : ℝ) / 2, by
    constructor
    · exact div_nonneg t.2.1 (by norm_num)
    · linarith [t.2.2]⟩
  let b : I → I := fun t => ⟨((t : ℝ) + 1) / 2, by
    constructor
    · exact div_nonneg (by linarith [t.2.1]) (by norm_num)
    · linarith [t.2.2]⟩
  have ha : Continuous a := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hb : Continuous b := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h1 : ∀ t : I, (γ.trans γ') (a t) = γ t := by
    intro t
    rw [Path.trans_apply, dif_pos (show ((a t : I) : ℝ) ≤ 1 / 2 by
      show (t : ℝ) / 2 ≤ 1 / 2
      linarith [t.2.2])]
    congr 1
    ext
    show 2 * ((t : ℝ) / 2) = t
    ring
  have h2 : ∀ t : I, (γ.trans γ') (b t) = γ' t := by
    intro t
    rw [Path.trans_apply]
    split_ifs with h
    · have ht : (t : ℝ) = 0 := by
        have h' : ((t : ℝ) + 1) / 2 ≤ 1 / 2 := h
        linarith [t.2.1]
      have ht' : t = 0 := Subtype.ext ht
      subst ht'
      have : (⟨2 * ((b 0 : I) : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨(b 0).2.1, h⟩⟩ : I) = 1 := by
        ext
        show 2 * ((((0 : I) : ℝ) + 1) / 2) = ((1 : I) : ℝ)
        simp
      rw [this]
      simp
    · congr 1
      ext
      show 2 * (((t : ℝ) + 1) / 2) - 1 = t
      ring
  have e1 : pathLogChange f γ = ℓ (a 1) - ℓ (a 0) :=
    logChange_eq (ℓ := fun t => ℓ (a t)) (hℓ.comp ha) fun s => by rw [hexp, h1]
  have e2 : pathLogChange f γ' = ℓ (b 1) - ℓ (b 0) :=
    logChange_eq (ℓ := fun t => ℓ (b t)) (hℓ.comp hb) fun s => by rw [hexp, h2]
  have e3 : pathLogChange f (γ.trans γ') = ℓ 1 - ℓ 0 := logChange_eq hℓ hexp
  have ha0 : a 0 = 0 := by ext; simp [a]
  have hab : a 1 = b 0 := by ext; simp [a, b]
  have hb1 : b 1 = 1 := by ext; simp [b]
  rw [e1, e2, e3, ha0, hab, hb1]
  ring

/-- Homotopic paths give the same change of the logarithm. -/
theorem pathLogChange_eq_of_homotopic {f : X → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0)
    {x y : X} {γ γ' : Path x y} (h : γ.Homotopic γ') :
    pathLogChange f γ = pathLogChange f γ' := by
  obtain ⟨H⟩ := h
  have hG : Continuous fun q : I × I => f (H q) := hf.comp H.continuous
  have key := logChange_boundary hG fun q => h0 _
  have hb : logChange (fun s : I => f (H (s, 0))) = 0 := by
    have : (fun s : I => f (H (s, 0))) = fun _ => f x := by
      funext s; rw [H.source]
    rw [this, logChange_const (h0 x)]
  have ht : logChange (fun s : I => f (H (s, 1))) = 0 := by
    have : (fun s : I => f (H (s, 1))) = fun _ => f y := by
      funext s; rw [H.target]
    rw [this, logChange_const (h0 y)]
  have hl : logChange (fun u : I => f (H (0, u))) = pathLogChange f γ := by
    unfold pathLogChange; congr 1; funext u; simp
  have hr : logChange (fun u : I => f (H (1, u))) = pathLogChange f γ' := by
    unfold pathLogChange; congr 1; funext u; simp
  rw [hb, ht, hl, hr] at key
  simpa using key.symm

/-- Along the reversed path the logarithm changes by the opposite amount. -/
theorem pathLogChange_symm {f : X → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) {x y : X}
    (γ : Path x y) : pathLogChange f γ.symm = -pathLogChange f γ := by
  have h1 := pathLogChange_trans hf h0 γ γ.symm
  have h2 := pathLogChange_eq_of_homotopic hf h0 ⟨Path.Homotopy.reflTransSymm γ⟩
  rw [pathLogChange_refl h0] at h2
  linear_combination -h1 - h2

/-- The change of the logarithm is additive under concatenation of paths on which the function
has no zero. -/
theorem pathLogChange_trans_of_ne {f : X → ℂ} (hf : Continuous f) {x y z : X} (γ : Path x y)
    (γ' : Path y z) (h : ∀ t, f (γ t) ≠ 0) (h' : ∀ t, f (γ' t) ≠ 0) :
    pathLogChange f (γ.trans γ') = pathLogChange f γ + pathLogChange f γ' := by
  have hx : f x ≠ 0 := by simpa using h 0
  have hy : f y ≠ 0 := by simpa using h 1
  have hz : f z ≠ 0 := by simpa using h' 1
  let Y : Set X := {x | f x ≠ 0}
  let δ : Path (⟨x, hx⟩ : Y) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨γ t, h t⟩
      continuous_toFun := Continuous.subtype_mk γ.continuous _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  let δ' : Path (⟨y, hy⟩ : Y) ⟨z, hz⟩ :=
    { toFun := fun t => ⟨γ' t, h' t⟩
      continuous_toFun := Continuous.subtype_mk γ'.continuous _
      source' := Subtype.ext γ'.source
      target' := Subtype.ext γ'.target }
  have key := pathLogChange_trans (f := fun q : Y => f q) (hf.comp continuous_subtype_val)
    (fun q => q.2) δ δ'
  have e : pathLogChange (fun q : Y => f q) (δ.trans δ') = pathLogChange f (γ.trans γ') := by
    unfold pathLogChange
    congr 1
    funext t
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  rw [e] at key
  exact key

/-- Along the reversed path the logarithm changes by the opposite amount. -/
theorem pathLogChange_symm_of_ne {f : X → ℂ} (hf : Continuous f) {x y : X} (γ : Path x y)
    (h : ∀ t, f (γ t) ≠ 0) : pathLogChange f γ.symm = -pathLogChange f γ := by
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_continuous_log_of_ne_zero
    (γ := fun t => f (γ t)) (hf.comp γ.continuous) h
  have e1 : pathLogChange f γ = ℓ 1 - ℓ 0 := logChange_eq hℓ hexp
  have e2 : pathLogChange f γ.symm = ℓ (unitInterval.symm 1) - ℓ (unitInterval.symm 0) :=
    logChange_eq (ℓ := fun t => ℓ (unitInterval.symm t)) (hℓ.comp unitInterval.continuous_symm)
      fun s => by rw [hexp]; rfl
  rw [e1, e2, unitInterval.symm_one, unitInterval.symm_zero]
  ring

/-- The winding homomorphism of a continuous function `f` without zeros: it sends the class of
a loop `γ` to the change of a continuous logarithm of `f` along `γ`.  It is written on the
opposite of the fundamental group, in which the product of two loops runs along the first factor
first; the values commute, so this is also a homomorphism on the fundamental group itself. -/
noncomputable def windingHom (f : X → ℂ) (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) (x : X) :
    (FundamentalGroup X x)ᵐᵒᵖ →* Multiplicative ℂ where
  toFun g := Multiplicative.ofAdd
    (Quotient.lift (fun γ : Path x x => pathLogChange f γ)
      (fun _ _ h => pathLogChange_eq_of_homotopic hf h0 h) (FundamentalGroup.toPath g.unop))
  map_one' := by
    show Multiplicative.ofAdd (pathLogChange f (Path.refl x)) = 1
    rw [pathLogChange_refl h0]; rfl
  map_mul' := by
    rintro ⟨g⟩ ⟨g'⟩
    induction g using Quotient.inductionOn with
    | _ γ =>
      induction g' using Quotient.inductionOn with
      | _ γ' =>
        show Multiplicative.ofAdd (pathLogChange f (γ.trans γ')) =
          Multiplicative.ofAdd (pathLogChange f γ) * Multiplicative.ofAdd (pathLogChange f γ')
        rw [pathLogChange_trans hf h0, ofAdd_add]

end Complex
