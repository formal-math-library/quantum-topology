/-
Functionals with one field fixed.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Substitution
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductState
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Equivalence

/-!
# States with one field fixed

A regular functional of composite fields stays regular when the first field is fixed, and so does
its image under the derivation of the fields.

## Main results

* `StatementNotions.BVBFV.isLogSum_fixedField`: a regular functional with a fixed field.
* `StatementNotions.BVBFV.insertion_mem_stateSpace`: **a state with a fixed field is a state.**
-/

open Module Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- **A regular functional with the first field fixed is regular.** -/
theorem isLogSum_fixedField (c : Fin k → WordKind ι) (c₀ : WordKind ι) {d : ℕ}
    (α : KindForms n N aPart (c₀.inDegree d))
    {Ψ : FieldFunction n N aPart (Fin.cons c₀ c : Fin (k + 1) → WordKind ι)}
    (hΨ : IsLogSum oN _ Ψ) :
    IsLogSum oN c fun q β => Ψ (Fin.cons d q) (Fin.cases α β) := by
  have h := isLogSum_substitution (oN := oN) (aPart := aPart)
    (Equiv.emptySum (Fin 0) (Fin k)) (fun x => x.elim0) (fun x y h => h) c c₀ (γ₀ := α.1) α.2.1
    (Ψ := Ψ) hΨ (fun q β => α) fun q β y =>
      (wedgeForm_singleton (show EuclideanSpace ℝ (Fin n) [⋀^Fin d]→L[ℝ] ℝ from α.1 y)).symm
  convert h using 3 with q β
  refine (one_mul _).symm.trans (congrArg (· * _) ?_)
  simp [crossExponent, fieldExponent]

omit [T2Space N] [CompactSpace N] in
/-- The order of a functional with a fixed field. -/
theorem orderCoefficient_insertion (F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ)
    (c : Fin k → WordKind ι) (c₀ : WordKind ι) {d : ℕ} (α : KindForms n N aPart (c₀.inDegree d))
    (e : ℤ) : orderCoefficient (insertion ⟨Sum.inr (c₀.inDegree d), α⟩ F) [] c e = fun q β =>
      orderCoefficient F [] (Fin.cons c₀ c : Fin (k + 1) → WordKind ι) e (Fin.cons d q)
        (Fin.cases α β) := by
  funext q β
  simp only [orderCoefficient, variableList, List.map_nil, List.nil_append, insertion,
    List.ofFn_succ]
  rfl

/-- A functional regular on fields stays so when the first field is fixed. -/
theorem isRegularOnFields_insertion {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : IsRegularOnFields oN F) (x : (boundarySpace n N ι aPart).Point) :
    IsRegularOnFields oN (insertion x F) := by
  obtain ⟨⟨_, _, r⟩ | ⟨inA, I, d⟩, α⟩ := x
  · exact r.elim
  intro k c
  obtain ⟨e₀, he⟩ := hF (k + 1) (Fin.cons (inA, I) c)
  have h := orderCoefficient_insertion F c (inA, I) α
  refine ⟨e₀, fun e => ⟨fun hlt q β => ?_, ?_⟩⟩
  · exact (congrFun (congrFun (h e) q) β).trans ((he e).1 hlt _ _)
  · exact (h e) ▸ isLogSum_fixedField c (inA, I) α (he e).2

/-- Multiples by constants keep regularity on fields. -/
theorem isRegularOnFields_smul {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : IsRegularOnFields oN F) (z : ℂ) :
    IsRegularOnFields oN ((HahnSeries.C z : LaurentSeries ℂ) • F) := by
  intro k c
  obtain ⟨e₀, he⟩ := hF k c
  have h : ∀ e, orderCoefficient ((HahnSeries.C z : LaurentSeries ℂ) • F) [] c e = fun q β =>
      z * orderCoefficient F [] c e q β := fun e => funext fun q => funext fun β => by
    simp only [orderCoefficient, Pi.smul_apply, smul_eq_mul, HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul]
  refine ⟨e₀, fun e => ⟨fun hlt q β => ?_, ?_⟩⟩
  · simp only [h, (he e).1 hlt, mul_zero]
  · rw [h]
    exact (he e).2.const_mul z

/-- **A state with the first field fixed is a state.** -/
theorem insertion_mem_stateSpace (hA : IsClopen aPart)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN) (x : (boundarySpace n N ι aPart).Point) :
    insertion x F ∈ stateSpace ι aPart Empty Empty.elim oN := by
  obtain ⟨h₁, h₂, h₃⟩ := hF
  obtain ⟨h₄, h₅⟩ := isLogRegular_iff.1 ((isRegularState_iff hA).1 h₃)
  refine ⟨insertion_mem h₁ x, fun pre => h₂ (x :: pre), (isRegularState_iff hA).2 (isLogRegular_iff.2
    ⟨isRegularOnFields_insertion h₄ x, ?_⟩)⟩
  rw [fieldDerivation_eq_derivation_differentialMap hA] at h₅ ⊢
  obtain ⟨y, hy⟩ : ∃ y, (differentialMap hA).apply x = [y] := by
    obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
    · exact r.elim
    · exact ⟨_, rfl⟩
  set σ := koszulSign ℂ (-1) ((boundarySpace n N ι aPart).degree x.1)
  have hσ : (HahnSeries.C σ : LaurentSeries ℂ) =
      koszulSign (LaurentSeries ℂ) (-1) ((boundarySpace n N ι aPart).degree x.1) := map_intCast _ _
  have hx : derivation (differentialMap hA) (insertion x F) =
      (HahnSeries.C σ : LaurentSeries ℂ) • insertion x (derivation (differentialMap hA) F) +
        (HahnSeries.C (-σ) : LaurentSeries ℂ) • insertion y F := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_neg, hσ, insertion,
      derivation_cons (differentialMap hA) F x l, hy, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    linear_combination (-derivation (differentialMap hA) (insertion x F) l) *
      koszulSign_mul_self (R := LaurentSeries ℂ) (-1) ((boundarySpace n N ι aPart).degree x.1)
  rw [hx]
  exact (isRegularOnFields_smul (isRegularOnFields_insertion h₅ x) _).add
    (isRegularOnFields_smul (isRegularOnFields_insertion h₄ y) _)

end StatementNotions.BVBFV
