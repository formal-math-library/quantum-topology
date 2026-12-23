/-
The volume of a parametrised piece of a Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.VolumeMeasure
import Canon.Lemmas.Riemannian.VolumePullback

/-!
# The volume measure of a parametrised piece

* `Riemannian.volumeMeasure_image_eq_lintegral_gramDensity`: the image of a Borel set under a
  smooth map, injective on it, has as volume the integral of the density of the pullback metric.
* `Riemannian.exists_measurable_section`: the image of an open set under a locally injective
  continuous map is the injective image of a Borel subset.
-/

open Bundle MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- **The volume of a parametrised piece.** If `φ` is smooth on the open set `W` and pulls `g`
back to `G` there, the image of a Borel set `S ⊆ W` on which `φ` is injective has volume
`∫_S √(det G)`. -/
theorem volumeMeasure_image_eq_lintegral_gramDensity
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {φ : EuclideanSpace ℝ (Fin n) → M} (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ W)
    {G : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hG : ∀ y ∈ W, ∀ a b, g.inner (φ y) (mfderiv (𝓡 n) (𝓡 n) φ y a)
      (mfderiv (𝓡 n) (𝓡 n) φ y b) = G y a b)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (hSW : S ⊆ W)
    (hinj : InjOn φ S) :
    Riemannian.volumeMeasure g (φ '' S) = ∫⁻ y in S, gramDensity (G y) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  let U : W → Set (EuclideanSpace ℝ (Fin n)) := fun y =>
    W ∩ φ ⁻¹' (chartAt (EuclideanSpace ℝ (Fin n)) (φ y)).source
  have hU : ∀ y, IsOpen (U y) := fun y =>
    hφ.continuousOn.isOpen_inter_preimage hW (chartAt _ (φ y)).open_source
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have hcov : ∀ y ∈ W, y ∈ ⋃ x ∈ t, U x := fun y hy => by
    rw [ht]
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hy, mem_chart_source _ _⟩
  obtain ⟨z, hz, -⟩ := mem_iUnion₂.1 (hcov y₀ (hSW hy₀))
  obtain ⟨s, rfl⟩ := htc.exists_eq_range ⟨z, hz⟩
  let P : ℕ → Set (EuclideanSpace ℝ (Fin n)) := disjointed fun k => S ∩ U (s k)
  have hP : ∀ k, MeasurableSet (P k) := fun k =>
    MeasurableSet.disjointed (fun k => hS.inter (hU (s k)).measurableSet) k
  have hPS : ∀ k, P k ⊆ S ∩ U (s k) := fun k => disjointed_subset _ k
  have hPU : ⋃ k, P k = S := by
    rw [iUnion_disjointed, ← inter_iUnion]
    refine inter_eq_left.2 fun y hy => ?_
    simpa using hcov y (hSW hy)
  have hd : Pairwise fun i j => Disjoint (φ '' P i) (φ '' P j) := fun i j hij =>
    (disjoint_disjointed (fun k => S ∩ U (s k)) hij).image hinj
      ((hPS i).trans inter_subset_left) ((hPS j).trans inter_subset_left)
  have hm : ∀ k, MeasurableSet (φ '' P k) := fun k =>
    (hP k).image_of_continuousOn_injOn
      (hφ.continuousOn.mono ((hPS k).trans (inter_subset_left.trans hSW)))
      (hinj.mono ((hPS k).trans inter_subset_left))
  have hk : ∀ k, Riemannian.volumeMeasure g (φ '' P k) = ∫⁻ y in P k, gramDensity (G y) :=
    fun k => by
      have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (φ (s k))
      have hsub : MapsTo φ (P k) (chartAt (EuclideanSpace ℝ (Fin n)) (φ (s k))).source :=
        fun y hy => (hPS k hy).2.2
      obtain ⟨-, h⟩ := lintegral_gramDensity_eq_of_subset (g := g) hW hφ hG he (hP k)
        ((hPS k).trans (inter_subset_left.trans hSW))
        (hinj.mono ((hPS k).trans inter_subset_left)) hsub
      rw [volumeMeasure_apply_of_subset_source he (hm k) hsub.image_subset, ← image_comp, ← h]
  rw [← hPU, image_iUnion, measure_iUnion hd hm,
    lintegral_iUnion hP (disjoint_disjointed _)]
  exact tsum_congr hk

omit [IsManifold (𝓡 n) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- **The image of an open set has a Borel section.** -/
theorem exists_measurable_section {W : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → M} (hφ : ContinuousOn φ W)
    (hinj : ∀ y ∈ W, ∃ N, IsOpen N ∧ y ∈ N ∧ InjOn φ N) {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsOpen B) (hBW : B ⊆ W) :
    ∃ S ⊆ B, MeasurableSet S ∧ InjOn φ S ∧ φ '' S = φ '' B := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨∅, empty_subset _, MeasurableSet.empty, injOn_empty _, rfl⟩
  choose! N hNo hyN hNi using hinj
  let U : B → Set (EuclideanSpace ℝ (Fin n)) := fun y => B ∩ N y
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable U
    fun y => hB.inter (hNo _ (hBW y.2))
  have hcov : ∀ y ∈ B, y ∈ ⋃ x ∈ t, U x := fun y hy => by
    rw [ht]
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hy, hyN y (hBW hy)⟩
  obtain ⟨z, hz, -⟩ := mem_iUnion₂.1 (hcov y₀ hy₀)
  obtain ⟨s, rfl⟩ := htc.exists_eq_range ⟨z, hz⟩
  let T : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => U (s k)
  have hTi : ∀ k, InjOn φ (T k) := fun k => (hNi _ (hBW (s k).2)).mono inter_subset_right
  have hTW : ∀ k, T k ⊆ W := fun k => inter_subset_left.trans hBW
  have hTo : ∀ k, MeasurableSet (T k) := fun k => (hB.inter (hNo _ (hBW (s k).2))).measurableSet
  have hT : ∀ k, MeasurableSet (φ '' T k) := fun k =>
    (hTo k).image_of_continuousOn_injOn (hφ.mono (hTW k)) (hTi k)
  have hJ : ∀ k, MeasurableSet (T k ∩ φ ⁻¹' ⋃ j < k, φ '' T j) := fun k => by
    have hm : Measurable ((T k).domRestrict φ) :=
      (continuousOn_iff_continuous_domRestrict.1 (hφ.mono (hTW k))).measurable
    have h1 : MeasurableSet ((T k).domRestrict φ ⁻¹' ⋃ j < k, φ '' T j) :=
      hm (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hT j)
    rw [show T k ∩ φ ⁻¹' ⋃ j < k, φ '' T j =
      Subtype.val '' ((T k).domRestrict φ ⁻¹' ⋃ j < k, φ '' T j) from
        (Subtype.image_preimage_coe (T k) (φ ⁻¹' ⋃ j < k, φ '' T j)).symm]
    exact (hTo k).subtype_image h1
  refine ⟨⋃ k, T k \ (T k ∩ φ ⁻¹' ⋃ j < k, φ '' T j),
    iUnion_subset fun k => sdiff_subset.trans inter_subset_left,
    MeasurableSet.iUnion fun k => (hTo k).diff (hJ k), ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨i, hai, hai'⟩ := mem_iUnion.1 ha
    obtain ⟨j, hbj, hbj'⟩ := mem_iUnion.1 hb
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hbj' ⟨hbj, mem_iUnion₂.2 ⟨i, h, a, hai, hab⟩⟩).elim
    · exact hTi _ hai hbj hab
    · exact (hai' ⟨hai, mem_iUnion₂.2 ⟨j, h, b, hbj, hab.symm⟩⟩).elim
  · refine Subset.antisymm
      (image_mono (iUnion_subset fun k => sdiff_subset.trans inter_subset_left)) ?_
    rintro _ ⟨b, hb, rfl⟩
    have h : ∃ k, φ b ∈ φ '' T k := by
      obtain ⟨x, ⟨k, rfl⟩, hk⟩ := mem_iUnion₂.1 (hcov b hb)
      exact ⟨k, b, hk, rfl⟩
    classical
    obtain ⟨a, ha, hab⟩ := Nat.find_spec h
    refine ⟨a, mem_iUnion.2 ⟨Nat.find h, ha, fun hlt => ?_⟩, hab⟩
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 hlt.2
    exact Nat.find_min h hj (hab ▸ hj')

end Riemannian
