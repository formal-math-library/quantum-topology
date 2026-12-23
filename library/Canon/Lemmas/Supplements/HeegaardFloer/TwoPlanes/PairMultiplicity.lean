/-
The multiplicity of the Whitney disks between the real axes and the punctured circles of two planes.
-/
import Canon.Lemmas.Supplements.HeegaardFloer.TwoPlanes.PairDisks
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.BigonMultiplicity
import Canon.Lemmas.HeegaardFloer.ClassMultiplicity

/-!
# The multiplicity of a pair of bigons in opposite directions

The first bigon of a pair covers the upper half disc of the first plane once, with the sign one.
-/

noncomputable section

open Set Metric Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff ComplexConjugate

namespace Supplements.TwoPlanes

/-- The bigon and its mirror image, in opposite directions. -/
def bigonPair : Fin 2 → C(closedBall (0 : ℂ) 1, ℂ) :=
  ![bigonDisk, ⟨fun z => -conj (bigonDisk z), by fun_prop⟩]

theorem isWhitneyDisk_bigonPair :
    IsWhitneyDisk (torus (copies line)) (torus (copies arc)) (place ![-1, 1]) (place ![1, -1])
      (pairDisk bigonPair) := by
  refine isWhitneyDisk_pairDisk.2 fun k => ?_
  obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_bigonDisk_punctured
  fin_cases k
  · exact ⟨h1, h2, h3, h4⟩
  · refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
    · simp [bigonPair, h1 z hz]
    · simp [bigonPair, h2 z hz]
    · have : (bigonDisk z).im = 0 := h3 z hz hre
      simp [bigonPair, this]
    · obtain ⟨h5, h6⟩ : ‖bigonDisk z‖ = 1 ∧ bigonDisk z ≠ -I := h4 z hz hre
      refine ⟨by simp [bigonPair, h5], fun h => h6 ?_⟩
      have h7 : conj (bigonDisk z) = I := neg_injective h
      rw [← Complex.conj_conj (bigonDisk z), h7, conj_I]

/-- The pair of the bigons passes the point `i / 2` of the first plane once, with the sign one. -/
theorem hasMultiplicity_bigonPair :
    HasMultiplicity SymmetricProductSpace.mk (Sum.inl (I / 2)) (pairDisk bigonPair) 1 := by
  obtain ⟨z₀, hz₀, hb⟩ := PlaneModel.exists_bigonMap_eq (p := I / 2) (by simp; norm_num) (by simp)
  have hmem : ∀ z, (∃ p, SymmetricProductSpace.mk p = diskExtension (pairDisk bigonPair) z ∧
      ∃ k, p k = Sum.inl (I / 2)) ↔ diskExtension bigonDisk z = I / 2 := fun z => by
    rw [diskExtension_pairDisk]
    constructor
    · rintro ⟨p, hp, hk⟩
      have h := mem_points_mk.2 hk
      rw [hp] at h
      obtain ⟨k, hk⟩ := mem_points_mk.1 h
      fin_cases k
      · exact Sum.inl_injective hk
      · exact (Sum.inr_ne_inl hk).elim
    · exact fun h => ⟨_, rfl, 0, congrArg Sum.inl h⟩
  have hd : HasFDerivAt (diskExtension bigonDisk)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv bigonMap z₀)).restrictScalars ℝ) z₀ := by
    have h1 : HasDerivAt bigonMap (deriv bigonMap z₀) z₀ :=
      (differentiableOn_bigonMap.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀))).hasDerivAt
    refine HasFDerivAt.restrictScalars ℝ (h1.hasFDerivAt.congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)] with z hz
    rw [diskExtension, dif_pos (ball_subset_closedBall hz), bigonDisk_apply]
  have hz₀b : diskExtension bigonDisk z₀ = I / 2 := by
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz₀.le), bigonDisk_apply, hb]
  refine ⟨{z₀}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [hmem, diskExtension, dif_pos hz, bigonDisk_apply, ← hb, injective_bigonMap.eq_iff,
      Finset.mem_singleton]
  · rw [Finset.mem_singleton] at hz
    subst hz
    refine ⟨hz₀, fun p hp => ?_, fun z => Sum.inl (diskExtension bigonDisk z), _,
      congrArg Sum.inl hz₀b, continuous_inl.continuousAt.comp hd.continuousAt,
      Filter.Eventually.of_forall fun z' => ⟨_, (diskExtension_pairDisk z').symm, 0, rfl⟩,
      (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' =>
        (congrArg (fun e : OpenPartialHomeomorph (ℂ ⊕ ℂ) ℂ =>
          e (Sum.inl (diskExtension bigonDisk z'))) (chartAt_inl (I / 2))).trans
            (charts_tuple (fun _ => diskExtension bigonDisk z') 0))),
      Or.inl rfl, ?_⟩
    · rw [diskExtension_pairDisk] at hp
      obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 hp
      have hinj : Function.Injective p := by
        have := (tuple_injective_apply (values bigonPair z)).comp σ.symm.injective
        rw [hσ] at this
        simpa [Function.comp_def] using this
      refine ⟨σ 0, (congrFun hσ 0).symm.trans (congrArg Sum.inl hz₀b), fun k hk => hinj ?_⟩
      rw [hk]
      exact (congrArg Sum.inl hz₀b).symm.trans (congrFun hσ 0)
    · rw [Int.cast_one, one_mul, ModelDisk.det_restrictScalars_toSpanSingleton]
      exact normSq_pos.2 (ModelDisk.deriv_bigonMap_ne_zero hz₀)

/-- Every class of Whitney disks has one as its one multiplicity at the point `i / 2` of the first
plane. -/
theorem hasClassMultiplicity_iff {m : ℤ}
    (φ : WhitneyClass (torus (copies line)) (torus (copies arc)) (place ![-1, 1])
      (place ![1, -1])) :
    HasClassMultiplicity SymmetricProductSpace.mk (copies line) (copies arc) (Sum.inl (I / 2)) φ m ↔
      m = 1 := by
  have h1 : HasClassMultiplicity SymmetricProductSpace.mk (copies line) (copies arc)
      (Sum.inl (I / 2)) φ 1 :=
    ⟨_, isWhitneyDisk_bigonPair, (subsingleton_whitneyClass _ _).elim _ _,
      hasMultiplicity_bigonPair⟩
  refine ⟨fun h => ClassMultiplicity.hasClassMultiplicity_unique isQuotientMap_mk mk_eq_mk_iff
    (fun k hk => ?_) (fun k hk => ?_) h h1, fun h => h ▸ h1⟩
  · fin_cases k
    · obtain ⟨a, ha, h⟩ := hk
      rw [Sum.inl_injective h] at ha
      simp at ha
    · obtain ⟨a, -, h⟩ := hk
      exact Sum.inr_ne_inl h
  · fin_cases k
    · obtain ⟨a, ha, h⟩ := hk
      rw [Sum.inl_injective h] at ha
      have := ha.1
      simp at this
    · obtain ⟨a, -, h⟩ := hk
      exact Sum.inr_ne_inl h

end Supplements.TwoPlanes
