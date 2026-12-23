/-
The integral over configurations of a product of forms of single points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Renumbering
import Canon.Lemmas.QuantisationTheory.BVBFV.OneFieldState
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.FaceFactorisation

/-!
# Products of forms of single points

For two forms of complementary degrees at each point the integral over configurations of all
the first forms followed by all the second ones is, up to the sign of gathering the forms by
their points, the product of the integrals over the manifold.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_fieldFactors`
-/

open MeasureTheory Set Function
open scoped Manifold ContDiff
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- The factors at one point and at the others: both forms of the point gathered in front. -/
theorem wedgeValue_fieldFactors_add_one {k : ℕ} {p q : Fin (1 + k) → ℕ}
    (α : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (p a)]→L[ℝ] ℝ)
    (β : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q a)]→L[ℝ] ℝ) (y : Fin (1 + k) → N) {m : ℕ}
    (w : Fin m → PowerVector n (1 + k)) :
    wedgeValue (fieldFactors α y ++ fieldFactors β y) w =
      (-1) ^ (q (Fin.castAdd k 0) * ∑ a : Fin k, p (Fin.natAdd 1 a)) *
        wedgeValue
          ([(⟨p (Fin.castAdd k 0), (show EuclideanSpace ℝ (Fin n) [⋀^Fin (p (Fin.castAdd k 0))]→L[ℝ] ℝ from
              α _ (y (Fin.castAdd k 0))).compContinuousLinearMap
                (ContinuousLinearMap.proj (Fin.castAdd k 0))⟩ : HomForm (PowerVector n (1 + k))),
            ⟨q (Fin.castAdd k 0), (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q (Fin.castAdd k 0))]→L[ℝ] ℝ from
              β _ (y (Fin.castAdd k 0))).compContinuousLinearMap
                (ContinuousLinearMap.proj (Fin.castAdd k 0))⟩] ++
          ((List.ofFn fun a : Fin k => (⟨p (Fin.natAdd 1 a),
              (show EuclideanSpace ℝ (Fin n) [⋀^Fin (p (Fin.natAdd 1 a))]→L[ℝ] ℝ from
                α _ (y (Fin.natAdd 1 a))).compContinuousLinearMap
                  (ContinuousLinearMap.proj (Fin.natAdd 1 a))⟩ : HomForm (PowerVector n (1 + k)))) ++
            List.ofFn fun a : Fin k => (⟨q (Fin.natAdd 1 a),
              (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q (Fin.natAdd 1 a))]→L[ℝ] ℝ from
                β _ (y (Fin.natAdd 1 a))).compContinuousLinearMap
                  (ContinuousLinearMap.proj (Fin.natAdd 1 a))⟩ :
                    HomForm (PowerVector n (1 + k))))) w := by
  simp only [fieldFactors, List.ofFn_add, List.ofFn_succ, List.ofFn_zero, List.cons_append,
    List.nil_append]
  refine wedgeValue_cons_congr _ ?_ (fun M v => ?_) w
  · simp [degreeSum_append, degreeSum, Fin.castAdd]; omega
  · rw [wedgeValue_move_front, Nat.mul_comm (degreeSum _)]
    congr 2
    rw [degreeSum_ofFn]
    rfl

/-- **The integral of a product of forms of single points** of complementary degrees: the sign of
gathering the forms by their points times the product of the integrals. -/
theorem configurationIntegral_fieldFactors (hn : 1 ≤ n) (oN : Manifold.Orientation (𝓡 n) N) :
    ∀ {k : ℕ} (p q : Fin k → ℕ), (∀ a, q a + p a = n) →
      ∀ (α : ∀ a, sideForms n N univ (p a)) (β : ∀ a, sideForms n N univ (q a)),
      configurationIntegral (emptyOrientation n) oN
          (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
            ((wedgeValue (fieldFactors (fun a => (α a).1) y ++ fieldFactors (fun a => (β a).1) y)
              fun r => (v r).2 : ℝ) : ℂ)) =
        (-1 : ℂ) ^ ((∑ a, q a * p a) +
            ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), q a * p a') *
          ∏ a, (formPairing oN (β a).1 (α a).1 : ℂ)
  | 0 => by
    intro p q _ α β
    rw [Supplements.configurationIntegral_eq_finsum
        (Supplements.isConfigurationIntegrable_of_eq_zero (by simp) _),
      finsum_eq_single _ ((Fin.elim0 : Fin 0 → Empty), (Fin.elim0 : Fin 0 → N))
      (fun b hb => absurd (Subsingleton.elim _ _) hb)]
    have h1 : configurationTarget (n := n) (M := Empty) (N := N)
        (Fin.elim0 : Fin 0 → Empty) (Fin.elim0 : Fin 0 → N) = univ :=
      eq_univ_of_forall fun u => ⟨fun v => v.elim0, fun v => v.elim0,
        injective_of_subsingleton _, injective_of_subsingleton _⟩
    have h2 : (volume : Measure (ConfigurationVector n 0 0)) = Measure.dirac 0 := by
      rw [Measure.volume_eq_prod, volume_pi, volume_pi, Measure.pi_of_empty _ 0,
        Measure.pi_of_empty _ 0, Measure.dirac_prod_dirac]
      rfl
    rw [h1, setIntegral_univ, h2, integral_dirac]
    have hval : ∀ (y : Fin 0 → N) (v : Fin (0 * (n + 1) + 0 * n) → PowerVector n 0),
        wedgeValue (fieldFactors (fun a => (α a).1) y ++ fieldFactors (fun a => (β a).1) y) v = 1 :=
      fun y v => by
        rw [fieldFactors, fieldFactors, List.length_eq_zero_iff.1 List.length_ofFn,
          List.length_eq_zero_iff.1 List.length_ofFn]
        simp [wedgeValue, degreeSum, wedgeList]
        rfl
    simp only [configurationIntegrand, hval]
    simp [configurationSign]
  | k + 1 => by
    have ih := configurationIntegral_fieldFactors hn oN (k := k)
    suffices key : ∀ m, 1 + k = m → ∀ (p q : Fin m → ℕ), (∀ a, q a + p a = n) →
        ∀ (α : ∀ a, sideForms n N univ (p a)) (β : ∀ a, sideForms n N univ (q a)),
        configurationIntegral (emptyOrientation n) oN
            (fun _ y (v : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
              ((wedgeValue (fieldFactors (fun a => (α a).1) y ++
                fieldFactors (fun a => (β a).1) y) fun r => (v r).2 : ℝ) : ℂ)) =
          (-1 : ℂ) ^ ((∑ a, q a * p a) +
              ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), q a * p a') *
            ∏ a, (formPairing oN (β a).1 (α a).1 : ℂ) from key (k + 1) (Nat.add_comm 1 k)
    rintro m rfl p q hpq α β
    let i₀ : Fin (1 + k) := Fin.castAdd k 0
    let P : PowerVector n (1 + k) →L[ℝ] (Fin 1 → EuclideanSpace ℝ (Fin n)) ×
        (Fin k → EuclideanSpace ℝ (Fin n)) :=
      (ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (Fin.castAdd k v)).prod
        (ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (Fin.natAdd 1 v))
    let LA : (Fin 1 → N) → List (HomForm (PowerVector n 1)) := fun y =>
      fieldFactors (fun _ : Fin 1 => (α i₀).1) y ++ fieldFactors (fun _ : Fin 1 => (β i₀).1) y
    let LB : (Fin k → N) → List (HomForm (PowerVector n k)) := fun y =>
      fieldFactors (fun a => (α (Fin.natAdd 1 a)).1) y ++
        fieldFactors (fun a => (β (Fin.natAdd 1 a)).1) y
    have hA : ∀ y, degreeSum (LA y) = 0 * (n + 1) + 1 * n := fun y => by
      have := hpq i₀
      simp [LA, fieldFactors, degreeSum]
      omega
    have hB : ∀ y, degreeSum (LB y) = 0 * (n + 1) + k * n := fun y => by
      simp only [LB, fieldFactors, degreeSum_append, degreeSum_ofFn, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun a _ => (Nat.add_comm _ _).trans (hpq (Fin.natAdd 1 a))]
      simp
    have hblock : configurationIntegral (emptyOrientation n) oN
        (fun _ y (v : Fin (0 * (n + 1) + (1 + k) * n) → ConfigurationVector n 0 (1 + k)) =>
          ((wedgeValue (fieldFactors (fun a => (α a).1) y ++
            fieldFactors (fun a => (β a).1) y) fun r => (v r).2 : ℝ) : ℂ)) =
        ((-1 : ℂ) ^ (q i₀ * ∑ a : Fin k, p (Fin.natAdd 1 a))) *
          (configurationIntegral (emptyOrientation n) oN
              (fun _ y (v : Fin (0 * (n + 1) + 1 * n) → ConfigurationVector n 0 1) =>
                ((wedgeValue (LA y) fun r => (v r).2 : ℝ) : ℂ)) *
            configurationIntegral (emptyOrientation n) oN
              (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
                ((wedgeValue (LB y) fun r => (v r).2 : ℝ) : ℂ))) := by
      refine configurationIntegral_block hn oN finSumFinEquiv _
        (Supplements.isTopForm_wedgeValue_snd _) (Supplements.isTopForm_wedgeValue_snd _)
        (Supplements.isTopForm_wedgeValue_snd _) fun c x e y => ?_
      rw [wedgeValue_fieldFactors_add_one]
      have hmap : ([(⟨p i₀, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (p i₀)]→L[ℝ] ℝ from
              (α i₀).1 (y i₀)).compContinuousLinearMap
                (ContinuousLinearMap.proj i₀)⟩ : HomForm (PowerVector n (1 + k))),
            ⟨q i₀, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q i₀)]→L[ℝ] ℝ from
              (β i₀).1 (y i₀)).compContinuousLinearMap
                (ContinuousLinearMap.proj i₀)⟩] ++
          ((List.ofFn fun a : Fin k => (⟨p (Fin.natAdd 1 a),
              (show EuclideanSpace ℝ (Fin n) [⋀^Fin (p (Fin.natAdd 1 a))]→L[ℝ] ℝ from
                (α _).1 (y (Fin.natAdd 1 a))).compContinuousLinearMap
                  (ContinuousLinearMap.proj (Fin.natAdd 1 a))⟩ : HomForm (PowerVector n (1 + k)))) ++
            List.ofFn fun a : Fin k => (⟨q (Fin.natAdd 1 a),
              (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q (Fin.natAdd 1 a))]→L[ℝ] ℝ from
                (β _).1 (y (Fin.natAdd 1 a))).compContinuousLinearMap
                  (ContinuousLinearMap.proj (Fin.natAdd 1 a))⟩ :
                    HomForm (PowerVector n (1 + k))))) =
          (((LA fun v => y (Fin.castAdd k v)).map fun a => (⟨a.1, a.2.compContinuousLinearMap
              (ContinuousLinearMap.fst ℝ _ _)⟩ : HomForm
                ((Fin 1 → EuclideanSpace ℝ (Fin n)) × (Fin k → EuclideanSpace ℝ (Fin n))))) ++
            (LB fun v => y (Fin.natAdd 1 v)).map fun a => (⟨a.1, a.2.compContinuousLinearMap
              (ContinuousLinearMap.snd ℝ _ _)⟩ : HomForm
                ((Fin 1 → EuclideanSpace ℝ (Fin n)) × (Fin k → EuclideanSpace ℝ (Fin n))))).map
            (fun a => _root_.BVBFV.HomForm.comp a P) := by
        simp only [LA, LB, fieldFactors, List.map_append, List.map_ofFn, List.ofFn_succ,
          List.ofFn_zero, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        rfl
      erw [hmap, wedgeValue_map_comp]
      erw [wedgeValue_frame (a := 1) (b := k) _ c x e y]
      rw [wedgeValue_fst_snd _ _ (hA _) (hB _)]
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      push_cast
      ring
    have hone : configurationIntegral (emptyOrientation n) oN
        (fun _ y (v : Fin (0 * (n + 1) + 1 * n) → ConfigurationVector n 0 1) =>
          ((wedgeValue (LA y) fun r => (v r).2 : ℝ) : ℂ)) =
        (-1 : ℂ) ^ (q i₀ * p i₀) * (formPairing oN (β i₀).1 (α i₀).1 : ℂ) := by
      have h := configurationIntegral_onePointTerm (aPart := (univ : Set N)) (oN := oN) (β i₀).2.1
        ((true, (⟨[()], List.cons_ne_nil _ _⟩ : {I : List Unit // I ≠ []}), p i₀) : FieldKind Unit)
        (α i₀)
      rw [← h, ← Supplements.configurationIntegral_const_mul]
      refine congrArg _ (funext fun x => funext fun y => funext fun v => ?_)
      simp only [CornerTerm.integrand, LA, fieldFactors,
        List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
      erw [wedgeValue_swap]
      push_cast
      rw [Nat.mul_comm (p i₀)]
      ring_nf
      rfl
    rw [hblock, hone, ih _ _ (fun a => hpq _) (fun a => α (Fin.natAdd 1 a))
      (fun a => β (Fin.natAdd 1 a))]
    have hexp : ((∑ a, q a * p a) + ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), q a * p a') =
        (q i₀ * ∑ a : Fin k, p (Fin.natAdd 1 a)) + (q i₀ * p i₀ +
          ((∑ a : Fin k, q (Fin.natAdd 1 a) * p (Fin.natAdd 1 a)) +
            ∑ a : Fin k, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
              q (Fin.natAdd 1 a) * p (Fin.natAdd 1 a'))) := by
      have hlt : ∀ a : Fin k, (Fin.castAdd k (0 : Fin 1) < Fin.natAdd 1 a) ∧
          ¬ Fin.natAdd 1 a < Fin.castAdd k (0 : Fin 1) := fun a => by
        constructor <;> simp [Fin.lt_def]
      simp only [Finset.sum_filter, Fin.sum_univ_add, Fin.sum_univ_one, lt_irrefl, if_false,
        if_pos (hlt _).1, if_neg (hlt _).2, zero_add, Fin.natAdd_lt_natAdd_iff, Finset.mul_sum, i₀]
      ring
    rw [hexp, Fin.prod_univ_add, Fin.prod_univ_one, pow_add, pow_add]
    ring

end QuantisationTheory.BVBFV

end
