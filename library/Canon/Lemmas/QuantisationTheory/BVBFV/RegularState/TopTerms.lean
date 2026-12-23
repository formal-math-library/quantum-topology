/-
The terms of a functional with the most points are seen by separated fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Partition
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.SeparatedStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionParts

/-!
# The terms with the most points

On fields with disjoint supports for different classes of a partition only the terms of finer
partitions count.  So the forms of the finest partitions are determined by the functional.

## Main results

* `QuantisationTheory.BVBFV.classValue_eq_zero_of_separated`: terms of other partitions vanish.
* `QuantisationTheory.BVBFV.functionDerivation_congr_separated`: the derivation on separated fields.
* `QuantisationTheory.BVBFV.classValue_eq_zero_of_sum`: **the forms are determined by the
  functional.**
-/

open Function MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold fintypePartition

variable {n m d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N} {c : Fin k → WordKind ι}

/-- A function of fields on fields with one replaced, for two functions that agree on separated
fields. -/
theorem functionDerivation_congr_separated {p : Fin k → Fin m} {Φ Ψ : FieldFunction n N aPart c}
    (h : ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      AreSeparated p (fun a => (β a).1) → Φ q β = Ψ q β)
    {q : Fin k → ℕ} {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))}
    (hβ : AreSeparated p fun a => (β a).1) :
    functionDerivation Φ q β = functionDerivation Ψ q β := by
  obtain ⟨C, hC, hCd, h0⟩ := hβ
  refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) (h _ _ ⟨C, hC, hCd, fun b z hz => ?_⟩)
  beta_reduce
  by_cases hb : b = a
  · subst hb
    rw [update_self]
    exact Union.signedDerivative_eq_zero_nhds _ _ _ _
      (Filter.mem_of_superset ((hC (p b)).isOpen_compl.mem_nhds hz) fun z' hz' => h0 b z' hz')
  · rw [update_of_ne hb]
    exact h0 b z hz

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- **Two fields with disjoint supports at one point** give zero. -/
theorem placedValue_eq_zero_of_separated {m' : ℕ} {p : Fin k → Fin m} {p' : Fin k → Fin m'}
    {q : Fin k → ℕ} {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))}
    (hβ : AreSeparated p' fun a => (β a).1) {a b : Fin k} (hab : p a = p b) (hab' : p' a ≠ p' b)
    (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) : placedValue oN p γ c q β = 0 := by
  obtain ⟨C, -, hC, h0⟩ := hβ
  refine mul_eq_zero_of_right _ (Eq.trans (congrArg _ (show _ = 0 from funext fun x =>
    funext fun y => funext fun w => Complex.ofReal_eq_zero.2 ?_)) ?_)
  · obtain ⟨e, he⟩ : ∃ e, (β e).1 (y (p e)) = 0 := by
      by_cases h : y (p a) ∈ C (p' a)
      · exact ⟨b, h0 b _ fun h' => Set.disjoint_left.1 (hC _ _ hab') h (hab ▸ h')⟩
      · exact ⟨a, h0 a _ h⟩
    refine wedgeValue_eq_zero_of_mem (q := q e)
      (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨e, ?_⟩)) _
    rw [pointForm, he]
    rfl
  · simp [configurationIntegral, configurationIntegrand]

/-- Terms of partitions that are not finer vanish on separated fields. -/
theorem classValue_eq_zero_of_separated {s s' : Setoid (Fin k)} (hs : ¬ s ≤ s') {q : Fin k → ℕ}
    {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))}
    (hβ : AreSeparated (classPlace s') fun a => (β a).1) (K : ClassKernel n N s) :
    classValue oN K c q β = 0 := by
  obtain ⟨a, b, hab, hab'⟩ : ∃ a b, s a b ∧ ¬ s' a b := by
    by_contra h
    push Not at h
    exact hs fun {a b} => h a b
  exact Finset.sum_eq_zero fun d _ => placedValue_eq_zero_of_separated hβ (classPlace_eq_iff.2 hab)
    (fun h => hab' (classPlace_eq_iff.1 h)) _

/-- The integrand vanishes unless the degrees add up to the dimension of the configurations. -/
theorem isConfigurationIntegrable_of_degree_ne (p : Fin k → Fin m)
    (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) {q : Fin k → ℕ}
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) (h : d + ∑ a, q a ≠ m * n) :
    IsConfigurationIntegrable (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y
        (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
      ((wedgeValue (⟨d, γ y⟩ :: List.ofFn fun a => (⟨q a, pointForm (p a) (β a).1 y⟩ :
        HomForm (PowerVector n m))) fun r => (w r).2 : ℝ) : ℂ) := by
  have h0 : ∀ (κ : PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (y : Fin m → N)
      (w : Fin (0 * (n + 1) + m * n) → PowerVector n m),
      wedgeValue (⟨d, κ⟩ :: List.ofFn fun a => (⟨q a, pointForm (p a) (β a).1 y⟩ :
        HomForm (PowerVector n m))) w = 0 := fun κ y w => wedgeValue_of_degreeSum_ne (by
    rw [degreeSum, List.ofFn_eq_map, degreeSum_map_mk, ← List.ofFn_eq_map, List.sum_ofFn]
    simpa using h) _
  refine (configurationIntegral_congr fun x y _ _ _ w => ?_).1.2 (isConfigurationIntegrable_placed
    (oN := oN) p (isLogForm_zero (q := d)) (fun a => (c a).inDegree (q a)) β)
  exact congrArg Complex.ofReal ((h0 _ _ _).trans (h0 _ _ _).symm)

/-- **Smooth forms with equal integrals against separated fields are equal** where the fields
live. -/
theorem eq_of_forall_placedValue_eq (hA : IsClopen aPart)
    {γ δ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : (formTerm γ).IsSmooth)
    (hδ : IsLogForm δ) {p : Fin k → Fin m} (hp : Surjective p)
    (hI : ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      AreSeparated p (fun a => (β a).1) → d + ∑ a, q a = m * n →
      IsConfigurationIntegrable (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y
          (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
        ((wedgeValue (⟨d, γ y⟩ :: List.ofFn fun a => (⟨q a, pointForm (p a) (β a).1 y⟩ :
          HomForm (PowerVector n m))) fun r => (w r).2 : ℝ) : ℂ))
    (h : ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      AreSeparated p (fun a => (β a).1) → d + ∑ a, q a = m * n →
        placedValue oN p γ c q β = placedValue oN p δ c q β)
    {y : Fin m → N} (hy : Injective y)
    (hys : ∀ a, y (p a) ∈ bif (c a).1 then aPart else aPartᶜ) : γ y = δ y := by
  have hδ' : IsLogForm ((-1 : ℝ) • δ) := hδ.smul _
  have hs : (formTerm (γ + (-1 : ℝ) • δ)).IsSmooth := isSmooth_formTerm_iff.2 fun c =>
    (isSmooth_formTerm_iff.1 hγ c).add (isSmooth_formTerm_iff.1 hδ'.1 c)
  have h0 := eq_zero_of_forall_separated (c := c) oN hA hs hp (fun q β hβ => ?_) hy hys
  · refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : γ y w + -1 * δ y w = 0 := congrArg (fun a => a w) h0
    linarith
  · have hI' : IsConfigurationIntegrable (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y
          (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
        ((wedgeValue (⟨d, γ y⟩ :: List.ofFn fun a => (⟨q a, pointForm (p a) (β a).1 y⟩ :
          HomForm (PowerVector n m))) fun r => (w r).2 : ℝ) : ℂ)) := by
      by_cases hd : d + ∑ a, q a = m * n
      exacts [hI q β hβ hd, isConfigurationIntegrable_of_degree_ne p γ β hd]
    have heq : placedValue oN p γ c q β = placedValue oN p δ c q β := by
      by_cases hd : d + ∑ a, q a = m * n
      · exact h q β hβ hd
      · rw [placedValue_eq_zero_of_degree_ne _ _ _ _ _ hd,
          placedValue_eq_zero_of_degree_ne _ _ _ _ _ hd]
    set A : Bool → (Fin 0 → Empty) → (Fin m → N) →
        (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ := fun b _ y w =>
      ((wedgeValue (⟨d, bif b then γ y else ((-1 : ℝ) • δ) y⟩ :: List.ofFn fun a =>
        (⟨q a, pointForm (p a) (β a).1 y⟩ : HomForm (PowerVector n m))) fun r => (w r).2 : ℝ) : ℂ)
    obtain ⟨hsum, hval⟩ := configurationIntegral_finsetSum (oM := emptyOrientation n) (oN := oN)
      (Finset.univ : Finset Bool) A fun b _ => by
        cases b
        exacts [isConfigurationIntegrable_placed p hδ' (fun a => (c a).inDegree (q a)) β, hI']
    have hA' : ∀ (y : Fin m → N) (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m),
        ((wedgeValue (⟨d, (γ + (-1 : ℝ) • δ) y⟩ :: List.ofFn fun a =>
          (⟨q a, pointForm (p a) (β a).1 y⟩ : HomForm (PowerVector n m)))
            fun r => (w r).2 : ℝ) : ℂ) = ∑ b, A b Fin.elim0 y w := fun y w => by
      rw [Fintype.sum_bool, ← Complex.ofReal_add]
      exact congrArg _ (wedgeValue_add [] _ _ _ _)
    simp only [hA']
    have h2 := placedValue_smul (oN := oN) p (-1) δ c q β
    rw [← heq, placedValue, placedValue, mul_left_comm] at h2
    rw [Fintype.sum_bool] at hval
    refine ⟨hsum, hval.trans ?_⟩
    rw [show configurationIntegral _ _ (A false) = _ from mul_left_cancel₀
      (Int.cast_ne_zero.2 (Units.ne_zero _)) h2]
    show configurationIntegral _ _ (A true) + _ * configurationIntegral _ _ (A true) = 0
    simp

/-- The integral depends on the form where the fields live only. -/
theorem placedValue_congr_parts {p : Fin k → Fin m}
    {γ δ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}
    (h : ∀ y, Injective y → (∀ a, y (p a) ∈ bif (c a).1 then aPart else aPartᶜ) → γ y = δ y)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    placedValue oN p γ c q β = placedValue oN p δ c q β := by
  refine congrArg (_ * ·) (configurationIntegral_congr fun x y _ hy _ w => ?_).2
  by_cases hys : ∀ a, y (p a) ∈ bif (c a).1 then aPart else aPartᶜ
  · rw [h y hy hys]
  · obtain ⟨a, ha⟩ := not_forall.1 hys
    have h0 : ∀ κ : HomForm (PowerVector n m), wedgeValue (κ :: List.ofFn fun a =>
        (⟨q a, pointForm (p a) (β a).1 y⟩ : HomForm (PowerVector n m))) (fun r => (w r).2) = 0 :=
      fun κ => by
        refine wedgeValue_eq_zero_of_mem (q := q a)
          (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨a, ?_⟩)) _
        rw [pointForm, (β a).2.2 _ ha]
        rfl
    rw [h0, h0]

/-- A finer partition has more classes. -/
theorem classNumber_lt {s s' : Setoid (Fin k)} (h : s < s') : classNumber s' < classNumber s := by
  refine not_le.1 fun hc => h.not_ge ?_
  have hs : Surjective (Quotient.map' id h.le : Quotient s → Quotient s') := fun x =>
    Quotient.inductionOn' x fun a => ⟨Quotient.mk'' a, rfl⟩
  exact fun a b hab => Quotient.exact ((hs.bijective_of_nat_card_le hc).1 (Quotient.sound hab))

/-- **The forms are determined by the functional**: if it vanishes on fields separated by any
partition with more than `r` classes, so do all its terms with more than `r` points. -/
theorem classValue_eq_zero_of_sum (hA : IsClopen aPart)
    {L : ∀ s : Setoid (Fin k), ClassKernel n N s} (hL : ∀ s d, IsLogForm (L s d)) {r : ℕ}
    (h : ∀ s : Setoid (Fin k), r < classNumber s → ∀ (q : Fin k → ℕ)
      (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        AreSeparated (classPlace s) (fun a => (β a).1) → ∑ s', classValue oN (L s') c q β = 0)
    (s : Setoid (Fin k)) (hs : r < classNumber s) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) : classValue oN (L s) c q β = 0 := by
  induction s using WellFoundedLT.induction generalizing q with
  | ind s ih =>
    have key : ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        AreSeparated (classPlace s) (fun a => (β a).1) → classValue oN (L s) c q β = 0 :=
      fun q β hβ => by
        have h0 := h s hs q β hβ
        rwa [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun s' _ hne => ?_] at h0
        by_cases hle : s' ≤ s
        · exact ih s' (lt_of_le_of_ne hle hne)
            (hs.trans (classNumber_lt (lt_of_le_of_ne hle hne))) q β
        · exact classValue_eq_zero_of_separated hle hβ _
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [placedValue_congr_parts (δ := 0) (fun y hy hys => ?_), placedValue_zero]
    refine eq_of_forall_placedValue_eq (oN := oN) hA (hL s d).1 isLogForm_zero
      (surjective_classPlace s) (fun q β _ _ => isConfigurationIntegrable_placed _ (hL s d)
        (fun a => (c a).inDegree (q a)) β) (fun q β hβ hd => ?_) hy hys
    rw [placedValue_zero, ← classValue_eq _ _ _ hd, key q β hβ]

end QuantisationTheory.BVBFV

end
