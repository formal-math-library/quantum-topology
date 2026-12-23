/-
The cut-off function of a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cut-off functions of tubes

The cut-off function of a linear tube is smooth, one near the orbit and zero near the boundary. With
it a field on the manifold is changed in disjoint tubes to given fields near the orbits.

## Main definitions

* `SeibergWitten.VortexLine.glue`: the changed field.

## Main results

* `SeibergWitten.VortexLine.LinearTube.contDiff_cutoff`: the cut-off function is smooth.
* `SeibergWitten.VortexLine.contMDiff_glue`: the changed field is smooth.
-/

open Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

namespace LinearTube

variable (T : LinearTube e) {z : ℂ}

/-- The cut-off function is one near the orbit. -/
theorem cutoff_eq_one (hz : ‖z‖ ≤ T.radius / 3) : T.cutoff z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h := T.radius_pos
  have h1 : 3 * ‖z‖ / T.radius ≤ 1 := by
    rw [div_le_one h]
    linarith
  linarith

/-- The cut-off function vanishes near the boundary. -/
theorem cutoff_eq_zero (hz : 2 * T.radius / 3 ≤ ‖z‖) : T.cutoff z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h := T.radius_pos
  have h1 : 2 ≤ 3 * ‖z‖ / T.radius := by
    rw [le_div_iff₀ h]
    linarith
  linarith

/-- The values of the cut-off function. -/
theorem cutoff_mem_Icc (z : ℂ) : T.cutoff z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off function is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ T.cutoff := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = 0
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have h : 0 < T.radius / 3 := div_pos T.radius_pos three_pos
    filter_upwards [closedBall_mem_nhds z h] with w hw
    rw [hz, mem_closedBall, dist_zero_right] at hw
    exact T.cutoff_eq_one hw
  · exact Real.smoothTransition.contDiffAt.comp z
      (contDiffAt_const.sub ((contDiffAt_const.mul (contDiffAt_norm ℝ hz)).div_const _))

end LinearTube

variable {ι : Type*} [Fintype ι] {T : ι → LinearTube e} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {V : Y → W} {F : ι → ℝ × ℂ → W} {p : ℝ × ℂ} {i : ι}

variable (T V F) in
/-- The field `V`, changed in the tubes to the fields `F i` near the orbits. -/
def glue (y : Y) : W :=
  (1 - ∑ i, (T i).extend (fun p => (T i).cutoff p.2) y) • V y +
    ∑ i, (T i).extend (fun p => (T i).cutoff p.2 • F i p) y

omit [Fintype ι] in
/-- The fields on a tube after the cut-off. -/
theorem extend_cutoff_eq_zero {y : Y} (hF : ∀ t z, F i (t + (T i).period, z) = F i (t, z))
    (hy : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 2 * (T i).radius / 3 → T i p ≠ y) :
    (T i).extend (fun p => (T i).cutoff p.2 • F i p) y = 0 := by
  by_cases h : y ∈ (T i).image (T i).radius
  · obtain ⟨p, hp, rfl⟩ := h
    rw [(T i).extend_apply (fun t z => by rw [hF]) hp, (T i).cutoff_eq_zero, zero_smul]
    exact (not_le.1 fun h => hy p h rfl).le
  · exact (T i).extend_eq_zero h

omit [NormedSpace ℝ W] in
/-- A sum of fields on disjoint tubes. -/
theorem sum_extend_apply
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hF : ∀ t z, F i (t + (T i).period, z) = F i (t, z)) (hp : ‖p.2‖ < (T i).radius) :
    ∑ j, (T j).extend (F j) (T i p) = F i p := by
  rw [Finset.sum_eq_single i (fun j _ hj => (T j).extend_eq_zero fun h =>
    Set.disjoint_left.1 (hd hj) h ⟨p, hp, rfl⟩) fun h => (h (Finset.mem_univ i)).elim,
    (T i).extend_apply hF hp]

/-- The values of the changed field in the tubes. -/
theorem glue_apply
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hF : ∀ t z, F i (t + (T i).period, z) = F i (t, z)) (hp : ‖p.2‖ < (T i).radius) :
    glue T V F (T i p) =
      (1 - (T i).cutoff p.2) • V (T i p) + (T i).cutoff p.2 • F i p := by
  rw [glue, sum_extend_apply (F := fun i p => (T i).cutoff p.2) hd (fun _ _ => rfl) hp,
    sum_extend_apply (F := fun i p => (T i).cutoff p.2 • F i p) hd (fun t z => by rw [hF]) hp]

/-- The changed field off the tubes. -/
theorem glue_eventuallyEq [T2Space Y] {y : Y} (hF : ∀ i t z, F i (t + (T i).period, z) = F i (t, z))
    (hy : ∀ i, y ∉ (T i).image (T i).radius) : glue T V F =ᶠ[𝓝 y] V := by
  have h (i : ι) : ∀ᶠ y' in 𝓝 y, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 2 * (T i).radius / 3 → T i p ≠ y' := by
    obtain ⟨K, h1, h2, h3⟩ := (T i).exists_isCompact
      (show 2 * (T i).radius / 3 < (T i).radius by linarith [(T i).radius_pos])
    filter_upwards [h1.isClosed.isOpen_compl.mem_nhds fun h => hy i (h2 h)] with y' hy' p hp h4
    exact hy' (h4 ▸ h3 p hp)
  filter_upwards [Filter.eventually_all.2 h] with y' hy'
  have h5 (i : ι) := extend_cutoff_eq_zero (F := fun (_ : ι) _ => (1 : ℝ)) (fun _ _ => rfl) (hy' i)
  simp only [smul_eq_mul, mul_one] at h5
  simp only [glue, h5, extend_cutoff_eq_zero (hF _) (hy' _), Finset.sum_const_zero, sub_zero,
    one_smul, add_zero]

/-- **The changed field is smooth** if `V` is smooth off the orbits. -/
theorem contMDiff_glue [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hF : ∀ i t z, F i (t + (T i).period, z) = F i (t, z)) (hFs : ∀ i, ContDiff ℝ ∞ (F i))
    (hV : ∀ y ∉ ⋃ i, T i '' {p | p.2 = 0}, ContMDiffAt (𝓡 3) 𝓘(ℝ, W) ∞ V y) :
    ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ (glue T V F) := by
  have hc (i : ι) : ContDiff ℝ ∞ fun p : ℝ × ℂ => (T i).cutoff p.2 :=
    (T i).contDiff_cutoff.comp contDiff_snd
  have hr (i : ι) : 2 * (T i).radius / 3 < (T i).radius := by linarith [(T i).radius_pos]
  have h1 (i : ι) := (T i).contMDiff_extend he (hc i) (fun _ _ => rfl) (hr i)
    fun p hp => (T i).cutoff_eq_zero hp
  have h2 (i : ι) := (T i).contMDiff_extend he (f := fun p => (T i).cutoff p.2 • F i p)
    ((hc i).smul (hFs i)) (fun t z => by rw [hF]) (hr i) fun p hp => by
      rw [(T i).cutoff_eq_zero hp, zero_smul]
  refine ContMDiff.add (fun y => ?_) (contMDiff_finsetSum fun i _ => h2 i)
  have h3 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun y => 1 - ∑ i, (T i).extend (fun p => (T i).cutoff p.2) y) y :=
    contMDiffAt_const.sub (contMDiff_finsetSum fun i _ => h1 i).contMDiffAt
  by_cases hy : y ∈ ⋃ i, T i '' {p | p.2 = 0}
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
    have h0 : 0 < (T i).radius / 3 := div_pos (T i).radius_pos three_pos
    refine (contMDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    have h4 : (T i).image ((T i).radius / 3) ∈ 𝓝 (T i p) :=
      ((T i).isOpen_image he (by linarith)).mem_nhds
        ⟨p, (norm_eq_zero.2 hp).trans_lt h0, rfl⟩
    filter_upwards [h4] with y' hy'
    obtain ⟨p', hp', rfl⟩ := hy'
    rw [sum_extend_apply (F := fun i p => (T i).cutoff p.2) hd (fun _ _ => rfl)
      (lt_trans hp' (by linarith)), (T i).cutoff_eq_one hp'.le, sub_self, zero_smul]
  · exact h3.smul (hV y hy)

end SeibergWitten.VortexLine
