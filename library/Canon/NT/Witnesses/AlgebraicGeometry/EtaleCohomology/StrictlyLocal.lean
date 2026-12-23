import Canon.AlgebraicGeometry.EtaleCohomology.StrictlyLocal
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Henselian

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.EtaleCohomology.StrictlyLocal

open Polynomial IsLocalRing

variable (p : ℕ) [Fact p.Prime]

/-- The subring `ℤ_[p] ∩ K` of `ℚ_[p]` for an intermediate field `K` of `ℚ_[p] / ℚ`. -/
def padicIntInter (K : IntermediateField ℚ ℚ_[p]) : Subring ℚ_[p] :=
  PadicInt.subring p ⊓ K.toSubfield.toSubring

variable {p}

theorem mem_padicIntInter {K : IntermediateField ℚ ℚ_[p]} {x : ℚ_[p]} :
    x ∈ padicIntInter p K ↔ ‖x‖ ≤ 1 ∧ x ∈ K := Iff.rfl

/-- A unit of `ℤ_[p] ∩ K` is exactly an element of norm `1`. -/
theorem isUnit_padicIntInter_iff {K : IntermediateField ℚ ℚ_[p]} (x : padicIntInter p K) :
    IsUnit x ↔ ‖(x : ℚ_[p])‖ = 1 := by
  constructor
  · intro hu
    obtain ⟨y, hxy⟩ := hu.exists_right_inv
    have h1 : ‖(x : ℚ_[p])‖ * ‖(y : ℚ_[p])‖ = 1 := by
      rw [← norm_mul]
      have := congrArg Subtype.val hxy
      rw [Subring.coe_mul, Subring.coe_one] at this
      rw [this, norm_one]
    have ha : ‖(x : ℚ_[p])‖ ≤ 1 := x.2.1
    have hb : ‖(y : ℚ_[p])‖ ≤ 1 := y.2.1
    nlinarith [norm_nonneg (x : ℚ_[p]), norm_nonneg (y : ℚ_[p])]
  · intro h
    have hx0 : (x : ℚ_[p]) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact zero_ne_one h
    have hy : (x : ℚ_[p])⁻¹ ∈ padicIntInter p K :=
      ⟨by simp [PadicInt.mem_subring_iff, norm_inv, h], K.inv_mem x.2.2⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hy⟩, Subtype.ext ?_⟩
    simp [hx0]

theorem mem_nonunits_padicIntInter_iff {K : IntermediateField ℚ ℚ_[p]}
    (x : padicIntInter p K) : x ∈ nonunits (padicIntInter p K) ↔ ‖(x : ℚ_[p])‖ < 1 := by
  rw [mem_nonunits_iff, isUnit_padicIntInter_iff]
  exact ⟨fun h => lt_of_le_of_ne x.2.1 h, ne_of_lt⟩

/-- `ℤ_[p] ∩ K` is a local ring. -/
instance isLocalRing_padicIntInter (K : IntermediateField ℚ ℚ_[p]) :
    IsLocalRing (padicIntInter p K) :=
  IsLocalRing.of_nonunits_add fun a b ha hb => by
    rw [mem_nonunits_padicIntInter_iff] at ha hb ⊢
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ha hb)

theorem mem_maximalIdeal_padicIntInter_iff {K : IntermediateField ℚ ℚ_[p]}
    (x : padicIntInter p K) : x ∈ maximalIdeal (padicIntInter p K) ↔ ‖(x : ℚ_[p])‖ < 1 :=
  (mem_maximalIdeal x).trans (mem_nonunits_padicIntInter_iff x)

variable (p)

/-- `ℤ_(p) = ℤ_[p] ∩ ℚ`, the local ring of `ℤ` at `(p)`, inside `ℚ_[p]`. -/
abbrev padicLocalization : Subring ℚ_[p] := padicIntInter p ⊥

/-- `ℤ_[p] ∩ ℚ̄`, the `p`-adic integers algebraic over `ℚ`: the Henselization of `ℤ_(p)`. -/
abbrev padicAlgebraicInt : Subring ℚ_[p] := padicIntInter p (algebraicClosure ℚ ℚ_[p])

theorem padicLocalization_le_padicAlgebraicInt :
    padicLocalization p ≤ padicAlgebraicInt p :=
  fun _ hx => ⟨hx.1, (bot_le : (⊥ : IntermediateField ℚ ℚ_[p]) ≤ _) hx.2⟩

instance : Algebra (padicLocalization p) (padicAlgebraicInt p) :=
  (Subring.inclusion (padicLocalization_le_padicAlgebraicInt p)).toAlgebra

/-- The inclusion `ℤ_(p) → ℤ_[p] ∩ ℚ̄` is a local homomorphism. -/
theorem isLocalHom_algebraMap_padicLocalization :
    IsLocalHom (algebraMap (padicLocalization p) (padicAlgebraicInt p)) :=
  ⟨fun x hx => (isUnit_padicIntInter_iff x).2
    ((isUnit_padicIntInter_iff (algebraMap _ _ x)).1 hx)⟩

/-- `ℤ_[p]` is a Henselian local ring (Hensel's lemma, from `𝔪`-adic completeness). -/
theorem henselianLocalRing_padicInt : HenselianLocalRing ℤ_[p] :=
  { toIsLocalRing := inferInstance
    is_henselian := fun f hf a₀ h₁ h₂ => HenselianRing.is_henselian f hf a₀ h₁ (h₂.map _) }

/-- The inclusion `ℤ_[p] ∩ K → ℤ_[p]`. -/
def toPadicInt (K : IntermediateField ℚ ℚ_[p]) : padicIntInter p K →+* ℤ_[p] where
  toFun x := ⟨x, x.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `ℤ_[p] ∩ ℚ̄` is a Henselian local ring: a root in `ℤ_[p]` of a monic polynomial with
algebraic coefficients is algebraic. -/
theorem henselianLocalRing_padicAlgebraicInt : HenselianLocalRing (padicAlgebraicInt p) where
  is_henselian f hf a₀ h₁ h₂ := by
    let _ := henselianLocalRing_padicInt p
    set φ := toPadicInt p (algebraicClosure ℚ ℚ_[p])
    have e₁ : (f.map φ).eval (φ a₀) ∈ maximalIdeal ℤ_[p] := by
      rw [eval_map_apply, mem_maximalIdeal, PadicInt.mem_nonunits]
      exact (mem_maximalIdeal_padicIntInter_iff _).1 h₁
    have e₂ : IsUnit ((f.map φ).derivative.eval (φ a₀)) := by
      rw [derivative_map, eval_map_apply]
      exact h₂.map φ
    obtain ⟨a, ha, ha₀⟩ := HenselianLocalRing.is_henselian (f.map φ) (hf.map φ) (φ a₀) e₁ e₂
    let ψ : padicAlgebraicInt p →+* algebraicClosure ℚ ℚ_[p] :=
      { toFun := fun x => ⟨x, x.2.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hcomp : (algebraMap (algebraicClosure ℚ ℚ_[p]) ℚ_[p]).comp ψ =
        PadicInt.Coe.ringHom.comp φ := RingHom.ext fun _ => rfl
    have halg : IsAlgebraic (algebraicClosure ℚ ℚ_[p]) (a : ℚ_[p]) := by
      refine ⟨f.map ψ, (hf.map ψ).ne_zero, ?_⟩
      have h0 : PadicInt.Coe.ringHom ((f.map φ).eval a) = 0 := by
        rw [ha.eq_zero, map_zero]
      rw [eval, hom_eval₂, eval₂_map, RingHom.comp_id] at h0
      rw [aeval_def, eval₂_map, hcomp]
      exact h0
    have hmem : (a : ℚ_[p]) ∈ algebraicClosure ℚ ℚ_[p] :=
      mem_algebraicClosure_iff.2 (@IsAlgebraic.restrictScalars ℚ (algebraicClosure ℚ ℚ_[p])
        ℚ_[p] _ _ _ _ _ _ _ _ (algebraicClosure.isAlgebraic ℚ ℚ_[p]) a halg)
    let b : padicAlgebraicInt p := ⟨a, a.2, hmem⟩
    have hφb : φ b = a := rfl
    refine ⟨b, ?_, ?_⟩
    · have hinj : Function.Injective φ := fun x y h => by
        have := congrArg Subtype.val h
        exact Subtype.ext this
      refine hinj ?_
      rw [map_zero, ← eval_map_apply, hφb]
      exact ha.eq_zero
    · rw [mem_maximalIdeal_padicIntInter_iff]
      rw [mem_maximalIdeal, PadicInt.mem_nonunits] at ha₀
      exact ha₀

/-- `ℤ_(2)` is not Henselian: `X² + X + 2` has the simple root `0` modulo `2` but no rational
root, since `q² + q + 2 = (q + 1/2)² + 7/4 > 0`. So `ℤ_(2) → ℤ_[2] ∩ ℚ̄` is not an identity. -/
theorem not_henselianLocalRing_padicLocalization_two :
    ¬ HenselianLocalRing (padicLocalization 2) := by
  intro h
  let f : (padicLocalization 2)[X] := X ^ 2 + X + C 2
  have hf : f.Monic := by
    unfold f
    monicity!
  have h1 : f.eval 0 ∈ maximalIdeal (padicLocalization 2) := by
    rw [mem_maximalIdeal_padicIntInter_iff]
    have : ((f.eval 0 : padicLocalization 2) : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) := by
      simp only [f, eval_add, eval_pow, eval_X, eval_C]
      norm_num
      rfl
    rw [this]
    exact Padic.norm_p_lt_one
  have h2 : IsUnit (f.derivative.eval 0) := by
    simp [f]
  obtain ⟨a, ha, -⟩ := h.is_henselian f hf 0 h1 h2
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 a.2.2
  have h0 : ((f.eval a : padicLocalization 2) : ℚ_[2]) = 0 := by rw [ha.eq_zero]; rfl
  have h3 : ((q ^ 2 + q + 2 : ℚ) : ℚ_[2]) = 0 := by
    rw [← h0]
    simp only [f, eval_add, eval_pow, eval_X, eval_C, Subring.coe_add, Subring.coe_pow]
    rw [← hq]
    push_cast
    rfl
  have h4 : q ^ 2 + q + 2 = 0 := by exact_mod_cast h3
  nlinarith [sq_nonneg (q + 1 / 2)]

/-- Uniqueness of lifts on Hensel roots: two maps `h h' : B → C` into a local ring that agree on
`A` and are congruent at `b` agree at `b` when `b` is a simple root of a polynomial over `A`. -/
theorem lift_eq_of_simple_root {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing C] [Algebra A B] (h h' : B →+* C)
    (hh : h.comp (algebraMap A B) = h'.comp (algebraMap A B)) {b : B} {f : A[X]}
    (hf : (f.map (algebraMap A B)).eval b = 0)
    (hd : IsUnit ((f.map (algebraMap A B)).derivative.eval b)) (hb : ¬ IsUnit (h b - h' b)) :
    h b = h' b := by
  set g := h.comp (algebraMap A B)
  have e : ∀ k : B →+* C, k.comp (algebraMap A B) = g →
      (f.map g).eval (k b) = 0 ∧ (f.map g).derivative.eval (k b) = k
        ((f.map (algebraMap A B)).derivative.eval b) := by
    intro k hk
    refine ⟨?_, ?_⟩
    · rw [← hk, ← map_map, eval_map_apply, hf, map_zero]
    · rw [← hk, ← map_map, derivative_map, eval_map_apply]
  obtain ⟨e₁, e₁'⟩ := e h rfl
  obtain ⟨e₂, -⟩ := e h' hh.symm
  exact IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub e₁ e₂ hb (e₁' ▸ hd.map h)

/-- Two local maps `ℤ_[p] ∩ ℚ̄ → C` agreeing on `ℤ_(p)` are congruent modulo `𝔪_C`: the residue
field of `ℤ_[p] ∩ ℚ̄` is `𝔽_p`, which is already reached from `ℤ_(p)`. -/
theorem not_isUnit_sub_of_isLocalHom {C : Type*} [CommRing C] [IsLocalRing C]
    (h h' : padicAlgebraicInt p →+* C) [IsLocalHom h] [IsLocalHom h']
    (hh : h.comp (algebraMap (padicLocalization p) (padicAlgebraicInt p)) =
      h'.comp (algebraMap (padicLocalization p) (padicAlgebraicInt p)))
    (b : padicAlgebraicInt p) : ¬ IsUnit (h b - h' b) := by
  set n := PadicInt.zmodRepr (toPadicInt p _ b)
  have hn : ‖(b : ℚ_[p]) - n‖ < 1 := by
    have := PadicInt.sub_zmodRepr_mem (toPadicInt p _ b)
    rw [mem_maximalIdeal, PadicInt.mem_nonunits] at this
    exact this
  have hc : b - (n : padicAlgebraicInt p) ∈ maximalIdeal (padicAlgebraicInt p) := by
    rw [mem_maximalIdeal_padicIntInter_iff]
    simpa using hn
  have hnA : (n : padicAlgebraicInt p) =
      algebraMap (padicLocalization p) (padicAlgebraicInt p) n := (map_natCast _ n).symm
  have hk : ∀ k : padicAlgebraicInt p →+* C, IsLocalHom k →
      k (b - n) ∈ maximalIdeal C := fun k _ hu =>
    (mem_maximalIdeal _).1 hc (isUnit_of_map_unit k _ hu)
  have e : h b - h' b = h (b - n) - h' (b - n) := by
    have := congrArg (fun k : padicLocalization p →+* C => k n) hh
    simp only [RingHom.comp_apply] at this
    rw [map_sub, map_sub, hnA, this]
    ring
  rw [e]
  exact (mem_maximalIdeal _).1 ((maximalIdeal C).sub_mem (hk h inferInstance) (hk h' inferInstance))

end NT.Witnesses.AlgebraicGeometry.EtaleCohomology.StrictlyLocal

end
