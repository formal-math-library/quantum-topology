/-
A formal functional on the images under a finite-rank projection is regular.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Integrals
import Canon.Lemmas.QuantisationTheory.BVBFV.OneFieldState
import Canon.Lemmas.FieldTheory.BVBFV.ConjugatePair
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph
import Canon.Lemmas.QuantisationTheory.BVBFV.TermProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.FieldHomotopy

/-!
# Functionals after a projection of finite rank

The image of a field under `π` is a combination of finitely many fixed forms with pairings of the
field as coefficients.  So a formal functional on the images of all entries is, on fields of given
words, a finite combination of products of pairings, and so a regular functional, whether the
functional itself is regular or not.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.isLogSum_map_projection`: on fields.
* `QuantisationTheory.BVBFV.RegularPrimitive.isLogSum_stateProjection_formal`: on states.
-/

open scoped Manifold ContDiff
open _root_.BVBFV (sideForms insertion compositeSpace formalFunctionals configurationIntegral)
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 n) N}
  (H : ∀ inA : Bool, SideHomotopy oN (bif inA then aPart else aPartᶜ))

omit [T2Space N] [CompactSpace N] in
/-- A finite combination of points in front. -/
theorem apply_sum_smul_field
    {f : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (hf : f ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) ℂ) {inA : Bool}
    {I : {I : List ι // I ≠ []}} {q : ℕ} {α : Type*} (s : Finset α) (t : α → ℝ)
    (v : α → sideForms n N (bif inA then aPart else aPartᶜ) q)
    (m : List (compositeSpace n N ι ρ aPart deg).Point) :
    f (⟨Sum.inr (inA, I, q),
        (∑ i ∈ s, t i • v i : sideForms n N (bif inA then aPart else aPartᶜ) q)⟩ :: m) =
      ∑ i ∈ s, (t i : ℂ) * f (⟨Sum.inr (inA, I, q), v i⟩ :: m) := by
  induction s using Finset.cons_induction with
  | empty => exact apply_zero_field hf m
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, apply_add_field hf, ih, apply_smul_field hf]
    rfl

/-- One field after `π`: pairings times the values at the fixed forms, in degrees up to `n`. -/
theorem apply_projection_eq_sum
    {f : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (hf : f ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) ℂ) (b : WordKind ι) (q : ℕ)
    (α : KindForms n N aPart (b.inDegree q))
    (m : List (compositeSpace n N ι ρ aPart deg).Point) :
    f (pointProjection H ⟨Sum.inr (b.inDegree q), α⟩ :: m) =
      ∑ p ∈ Finset.range (n + 1), ∑ i, (formPairing oN ((H b.1).right p i) α.1 : ℂ) *
        f (⟨Sum.inr (b.inDegree p), (H b.1).left p i⟩ :: m) := by
  refine (apply_sum_smul_field hf Finset.univ (fun i => formPairing oN ((H b.1).right q i) α.1)
    ((H b.1).left q) m).trans ?_
  by_cases hq : q ≤ n
  · rw [Finset.sum_eq_single_of_mem q (Finset.mem_range.2 (by omega)) fun p hp hpq => ?_]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [formPairing_of_degree_ne oN (show n - p + q ≠ n by
      have := Finset.mem_range.1 hp
      omega), Complex.ofReal_zero, zero_mul]
  · rw [Finset.sum_eq_zero fun i _ => by
      rw [formPairing_of_degree_ne oN (show n - q + q ≠ n by omega), Complex.ofReal_zero, zero_mul],
      Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun i _ => by
      rw [formPairing_of_degree_ne oN (show n - p + q ≠ n by
        have := Finset.mem_range.1 hp
        omega), Complex.ofReal_zero, zero_mul]]

omit H in
/-- The constant function of no fields is regular. -/
theorem isLogSum_no_field (z : ℂ) (c : Fin 0 → WordKind ι) :
    IsLogSum (aPart := aPart) oN c fun _ _ => z := by
  let t : CornerTerm n N 0 :=
    { formTerm (fun _ : Fin 0 → N => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (Fin 0 → EuclideanSpace ℝ (Fin n)) (Fin 0) (1 : ℝ)) with weight := z }
  have ht : IsLogForm t.kernel := isLogForm_const 1
  refine ⟨[t], fun u hu => ?_, fun q β => ?_⟩
  · obtain rfl := List.mem_singleton.1 hu
    exact ⟨ht.1, ht.2, fun q β => isConfigurationIntegrable_integrand ht _ β⟩
  rw [List.map_singleton, List.sum_singleton, CornerTerm.value,
    show t.parameterExponent c q = 0 from Finset.sum_empty, Int.negOnePow_zero, Units.val_one,
    Int.cast_one, mul_one]
  have h1 : t.integrand (fun a => (c a).inDegree (q a)) β = fun _ _ _ => 1 := by
    funext x y w
    simp only [CornerTerm.integrand, List.ofFn_zero, Complex.ofReal_eq_one]
    exact _root_.BVBFV.ConjugatePair.wedgeValue_const 1 (by simp [t]) _
  rw [h1]
  show z = z * configurationIntegral (emptyOrientation n) oN fun _ _ _ => 1
  rw [configurationIntegral_empty, mul_one]

/-- **A formal functional on the images under `π` of fields of given words is regular.** -/
theorem isLogSum_map_projection (hn : 1 ≤ n) :
    ∀ {k : ℕ} (c : Fin k → WordKind ι) {f : List (compositeSpace n N ι ρ aPart deg).Point → ℂ},
      f ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) ℂ →
      IsLogSum oN c fun q β =>
        f ((variableList [] (fun a => (c a).inDegree (q a)) β).map (pointProjection H)) := by
  intro k
  induction k with
  | zero =>
    intro c f _
    refine cast (congrArg _ (funext₂ fun q β => ?_)) (isLogSum_no_field (f []) c)
    simp [variableList]
  | succ k ih =>
    intro c f hf
    set σ : Fin 1 ⊕ Fin k ≃ Fin (k + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
      with hσdef
    have hl0 : ∀ x, σ (Sum.inl x) = 0 := fun x => Fin.ext (by
      simp [hσdef, Fin.fin_one_eq_zero x])
    have hr0 : ∀ y, σ (Sum.inr y) = y.succ := fun y => Fin.ext (by simp [hσdef])
    have hl : StrictMono fun x => σ (Sum.inl x) := fun x y h => absurd h (by omega)
    have hr : StrictMono fun y => σ (Sum.inr y) := fun x y h => by
      simp only [hr0]
      exact Fin.succ_lt_succ_iff.2 h
    have hterm : ∀ (p : ℕ) (i : Fin ((H (c 0).1).rank p)),
        IsLogSum oN c fun q β => (formPairing oN ((H (c 0).1).right p i) (β 0).1 : ℂ) *
          f (⟨Sum.inr ((c 0).inDegree p), (H (c 0).1).left p i⟩ ::
            (variableList [] (fun a => (c (Fin.succ a)).inDegree (q a.succ)) fun a => β a.succ).map
              (pointProjection H)) := fun p i => by
      have h₁ := isLogSum_of_isConfigurationSum ((isRegularState_singleFunctional (oN := oN)
        (aPart := aPart) (fun _ => 1) ((H (c 0).1).isSmoothForm_right p i) [] 1
          (fun x : Fin 1 => c (σ (Sum.inl x)))).2 0)
      have h₂ := ih (fun y => c (σ (Sum.inr y)))
        (f := insertion ⟨Sum.inr ((c 0).inDegree p), (H (c 0).1).left p i⟩ f)
        (_root_.BVBFV.insertion_mem hf _)
      refine cast (congrArg _ (funext₂ fun q β => ?_))
        (isLogSum_block_mul hn σ hl hr c h₁ h₂)
      have hcross : ∀ (u : Fin 1 → ℤ) (v : Fin k → ℤ), crossExponent σ u v = 0 := fun u v => by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => if_neg ?_
        rw [hl0, hr0]
        exact not_lt.2 (Fin.zero_le _)
      rw [hcross, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul]
      refine congrArg₂ (· * ·) ?_ ?_
      · show (HahnSeries.C _).coeff 0 = _
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_same, one_mul]
        rfl
      · show f (_ :: List.map _ _) = _
        refine congrArg (fun m => f (_ :: List.map (pointProjection H) m)) ?_
        simp only [variableList, List.map_nil, List.nil_append]
        exact congrArg List.ofFn (funext fun a => by rw [hr0])
    refine cast (congrArg _ (funext₂ fun q β => ?_))
      (isLogSum_finsetSum (oN := oN) (c := c) (Finset.range (n + 1)) fun p _ =>
        isLogSum_finsetSum Finset.univ fun i _ => hterm p i)
    simp only [variableList, List.map_nil, List.nil_append, List.ofFn_succ, List.map_cons]
    exact (apply_projection_eq_sum H hf (c 0) (q 0) (β 0) _).symm

/-- **A formal functional on the images under `π` has regular orders.** -/
theorem isLogSum_stateProjection_formal (hn : 1 ≤ n)
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ)) {k : ℕ}
    (c : Fin k → WordKind ι) (r : List ((Bool × ι × ρ) × ℝ)) (e : ℤ) :
    IsLogSum oN c (orderCoefficient (stateProjection H F) r c e) := by
  induction r generalizing F with
  | nil => exact isLogSum_map_projection H hn c (coeff_mem_formalFunctionals hF e)
  | cons x r ih => exact ih (F := insertion (residualVariable x) F) (_root_.BVBFV.insertion_mem hF _)

end QuantisationTheory.BVBFV.RegularPrimitive

end
