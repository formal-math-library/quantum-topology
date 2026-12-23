/-
Compactly supported homeomorphisms of implanted vector spaces, shrunk to the identity.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Constructions

/-!
# Shrinking implanted homeomorphisms

A homeomorphism of a real normed space which is the identity outside a ball and fixes the origin
is joined to the identity by shrinking its support towards the origin (the trick of Alexander).
Implanted by finitely many open embeddings with disjoint ranges this gives, in any Hausdorff
space, an isotopy that fixes the images of the origin.

## Main results

* `Topology.exists_isotopy_implant_shrink`
-/

open Set Filter Function Metric Topology

noncomputable section

namespace Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `u` shrunk to the size `max 0 (1 - t)`. -/
private def shrinkTo (u : V → V) (t : ℝ) (z : V) : V :=
  if 1 ≤ t then z else (1 - t) • u ((1 - t)⁻¹ • z)

private theorem shrinkTo_shrinkTo {u v : V → V} (h : ∀ z, v (u z) = z) (t : ℝ) (z : V) :
    shrinkTo v t (shrinkTo u t z) = z := by
  by_cases ht : 1 ≤ t
  · simp [shrinkTo, ht]
  · have : (1 - t : ℝ) ≠ 0 := by linarith [not_le.1 ht]
    simp [shrinkTo, ht, smul_smul, this, h]

private theorem shrinkTo_eq_self {u : V → V} {R : ℝ} (hR : ∀ z, R ≤ ‖z‖ → u z = z) {t : ℝ}
    {z : V} (hz : max 0 (1 - t) * R ≤ ‖z‖) : shrinkTo u t z = z := by
  by_cases ht : 1 ≤ t
  · exact if_pos ht
  · have hs : 0 < 1 - t := by linarith [not_le.1 ht]
    rw [max_eq_right hs.le] at hz
    have h : R ≤ ‖(1 - t)⁻¹ • z‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, le_inv_mul_iff₀ hs]
      exact hz
    simp [shrinkTo, ht, hR _ h, smul_smul, hs.ne']

private theorem norm_shrinkTo_le {u : V → V} (hi : Injective u) {R : ℝ}
    (hR : ∀ z, R ≤ ‖z‖ → u z = z) (t : ℝ) (z : V) :
    ‖shrinkTo u t z‖ ≤ max ‖z‖ (|1 - t| * R) := by
  by_cases h : max 0 (1 - t) * R ≤ ‖z‖
  · rw [shrinkTo_eq_self hR h]
    exact le_max_left _ _
  · have ht : ¬ 1 ≤ t := fun ht => h (by simp [ht])
    have hs : 0 < 1 - t := by linarith [not_le.1 ht]
    rw [max_eq_right hs.le, not_le] at h
    refine le_max_of_le_right ?_
    rw [shrinkTo, if_neg ht, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (le_of_not_ge fun hw => ?_) (abs_nonneg _)
    have he := hi (hR _ hw)
    rw [he, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, le_inv_mul_iff₀ hs] at hw
    linarith

private theorem continuous_shrinkTo {u : V → V} (hu : Continuous u) (hi : Injective u) {R : ℝ}
    (hR : ∀ z, R ≤ ‖z‖ → u z = z) : Continuous fun p : ℝ × V => shrinkTo u p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, z⟩ => ?_
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have h : ContinuousAt (fun p : ℝ × V => (1 - p.1) • u ((1 - p.1)⁻¹ • p.2)) (t, z) := by
      refine ContinuousAt.smul (by fun_prop) (hu.continuousAt.comp ?_)
      exact ((continuousAt_const.sub continuousAt_fst).inv₀ (sub_ne_zero.2 ht.ne')).smul
        continuousAt_snd
    refine h.congr ?_
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds (show (t, z).1 ∈ Iio 1 from ht)]
      with p hp
    exact (if_neg (not_le.2 (mem_preimage.1 hp))).symm
  · by_cases hz : z = 0
    · subst hz
      have h0 : shrinkTo u 1 0 = (0 : V) := if_pos le_rfl
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun p => norm_shrinkTo_le hi hR p.1 p.2) ?_
      have h : Continuous fun p : ℝ × V => max ‖p.2‖ (|1 - p.1| * R) := by fun_prop
      simpa using h.tendsto ((1 : ℝ), (0 : V))
    · refine continuousAt_snd.congr ?_
      have h : Continuous fun p : ℝ × V => max 0 (1 - p.1) * R - ‖p.2‖ := by fun_prop
      filter_upwards [(isOpen_Iio.preimage h).mem_nhds
        (show max 0 (1 - (1 : ℝ)) * R - ‖z‖ ∈ Iio 0 by simpa using norm_pos_iff.2 hz)] with p hp
      exact (shrinkTo_eq_self hR (by linarith [mem_Iio.1 (mem_preimage.1 hp)])).symm
  · refine continuousAt_snd.congr ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds (show (t, z).1 ∈ Ioi 1 from ht)]
      with p hp
    exact (if_pos (le_of_lt (mem_preimage.1 hp))).symm

/-- **Shrinking implanted homeomorphisms.** Homeomorphisms of the space `V` which fix the origin
and are the identity outside balls, implanted by open embeddings with disjoint ranges, are the
first stage of an isotopy, continuous with its inverse, which fixes the images of the origin and
ends at the identity. -/
theorem exists_isotopy_implant_shrink [ProperSpace V] {ι Y : Type*} [Finite ι] [TopologicalSpace Y]
    [T2Space Y] {q : ι → V → Y} (hq : ∀ i, IsOpenEmbedding (q i))
    (hd : Pairwise fun i j => Disjoint (range (q i)) (range (q j))) {u : ι → V ≃ₜ V}
    (hu0 : ∀ i, u i 0 = 0) {R : ι → ℝ} (hR : ∀ i z, R i ≤ ‖z‖ → u i z = z) :
    ∃ G : ℝ → Y ≃ₜ Y, Continuous (fun p : ℝ × Y => G p.1 p.2) ∧
      Continuous (fun p : ℝ × Y => (G p.1).symm p.2) ∧ (∀ y, G 1 y = y) ∧
      (∀ i z, G 0 (q i z) = q i (u i z)) ∧ (∀ t y, (∀ i, y ∉ range (q i)) → G t y = y) ∧
      ∀ t i, G t (q i 0) = q i 0 := by
  classical
  let g : (ι → V ≃ₜ V) → ℝ → Y → Y := fun v t y =>
    if h : ∃ i, y ∈ range (q i) then q h.choose (shrinkTo (v h.choose) t (invFun (q h.choose) y))
    else y
  have hgq : ∀ v t i z, g v t (q i z) = q i (shrinkTo (v i) t z) := fun v t i z => by
    have h : ∃ j, q i z ∈ range (q j) := ⟨i, z, rfl⟩
    have he : h.choose = i := by_contra fun hne =>
      disjoint_left.1 (hd hne) h.choose_spec ⟨z, rfl⟩
    show (if h : _ then _ else _) = _
    rw [dif_pos h, he, leftInverse_invFun (hq i).injective z]
  have hgo : ∀ v t y, (∀ i, y ∉ range (q i)) → g v t y = y := fun v t y hy =>
    dif_neg fun ⟨i, hi⟩ => hy i hi
  have hcont : ∀ v : ι → V ≃ₜ V, (∀ i z, R i ≤ ‖z‖ → v i z = z) →
      Continuous fun p : ℝ × Y => g v p.1 p.2 := fun v hv => by
    refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
    by_cases hy : ∃ i, y ∈ range (q i)
    · obtain ⟨i, z, rfl⟩ := hy
      refine ((IsOpenEmbedding.id.prodMap (hq i)).continuousAt_iff (x := (t, z))).1 ?_
      refine ((hq i).continuous.comp
        (continuous_shrinkTo (v i).continuous (v i).injective (hv i))).continuousAt.congr ?_
      exact Eventually.of_forall fun p => (hgq v p.1 i p.2).symm
    · have hT : Continuous fun p : ℝ × Y => |1 - p.1| := by fun_prop
      -- near a point off the ranges only a compact piece of each range can move
      let K : ι → Set Y := fun i => q i '' closedBall 0 ((|1 - t| + 1) * |R i|)
      have hK : IsClosed (⋃ i, K i) := isClosed_iUnion_of_finite fun i =>
        ((isCompact_closedBall _ _).image (hq i).continuous).isClosed
      refine continuousAt_snd.congr ?_
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (t, y).2 ∈ (⋃ i, K i)ᶜ from fun h => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact hy ⟨i, image_subset_range _ _ hi⟩),
        (isOpen_Iio.preimage hT).mem_nhds
          (show |1 - (t, y).1| ∈ Iio (|1 - t| + 1) from mem_Iio.2 (lt_add_one _))] with p hp hpt
      by_cases hp' : ∃ i, p.2 ∈ range (q i)
      · obtain ⟨i, z, hz⟩ := hp'
        have hzK : (|1 - t| + 1) * |R i| < ‖z‖ := lt_of_not_ge fun hle =>
          hp (mem_iUnion.2 ⟨i, z, mem_closedBall_zero_iff.2 hle, hz⟩)
        rw [← hz, hgq, shrinkTo_eq_self (hv i) ?_]
        refine le_trans ?_ hzK.le
        calc max 0 (1 - p.1) * R i ≤ max 0 (1 - p.1) * |R i| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (le_max_left _ _)
          _ ≤ (|1 - t| + 1) * |R i| := mul_le_mul_of_nonneg_right
              (max_le (by positivity) ((le_abs_self _).trans (le_of_lt hpt))) (abs_nonneg _)
      · exact (hgo v p.1 p.2 fun i hi => hp' ⟨i, hi⟩).symm
  have hinv : ∀ v w : ι → V ≃ₜ V, (∀ i z, w i (v i z) = z) → ∀ t y, g w t (g v t y) = y :=
    fun v w hvw t y => by
    by_cases hy : ∃ i, y ∈ range (q i)
    · obtain ⟨i, z, rfl⟩ := hy
      rw [hgq, hgq, shrinkTo_shrinkTo (hvw i)]
    · rw [hgo v t y fun i hi => hy ⟨i, hi⟩, hgo w t y fun i hi => hy ⟨i, hi⟩]
  have hRi : ∀ i z, R i ≤ ‖z‖ → (u i).symm z = z := fun i z hz =>
    (u i).symm_apply_eq.2 (hR i z hz).symm
  let G : ℝ → Y ≃ₜ Y := fun t =>
    ⟨⟨g u t, g (fun i => (u i).symm) t, hinv _ _ (fun i => (u i).symm_apply_apply) t,
      hinv _ _ (fun i => (u i).apply_symm_apply) t⟩,
      (hcont u hR).comp (continuous_const.prodMk continuous_id),
      (hcont _ hRi).comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨G, hcont u hR, hcont _ hRi, fun y => ?_, fun i z => ?_, fun t y hy => hgo u t y hy,
    fun t i => ?_⟩
  · show g u 1 y = y
    by_cases hy : ∃ i, y ∈ range (q i)
    · obtain ⟨i, z, rfl⟩ := hy
      rw [hgq, shrinkTo, if_pos le_rfl]
    · exact hgo u 1 y fun i hi => hy ⟨i, hi⟩
  · show g u 0 (q i z) = _
    rw [hgq]
    simp [shrinkTo, not_le.2 (zero_lt_one : (0 : ℝ) < 1)]
  · show g u t (q i 0) = _
    rw [hgq, shrinkTo]
    split_ifs <;> simp [hu0]

end Topology
