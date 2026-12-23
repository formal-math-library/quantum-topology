/-
Smoothing of continuous maps of a vector space to a Lie group near a compact set.
-/
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Smoothing maps of a vector space to a Lie group

A map of a finite-dimensional vector space to a Lie group which is continuous, and smooth on a
neighbourhood of a compact set, agrees near that set with a map smooth everywhere.  No condition
is put on the group: a continuous map is, on a ball, a finite product of maps with values in the
chart at the identity, and these are smoothed inside the convex range of the model.

## Main results

* `Manifold.exists_contMDiff_inv_mul_mem`: a continuous map with values in a chart at the
  identity is uniformly approximated by smooth maps.
* `Manifold.exists_contMDiff_eqOn_nhds`: the smoothing.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Group G]
  [LieGroup I ∞ G] [IsTopologicalGroup G]

omit [FiniteDimensional ℝ V] [LieGroup I ∞ G] in
/-- On a compact subset of a chart the group quotient of two points is near the identity as soon
as their coordinates are close. -/
private theorem exists_pos_inv_mul_mem {C : Set G} (hC : IsCompact C)
    (hCs : C ⊆ (extChartAt I (1 : G)).source) {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ ε > (0 : ℝ), ∀ c ∈ C, ∀ y ∈ range I, dist y (extChartAt I (1 : G) c) < ε →
      y ∈ (extChartAt I (1 : G)).target ∧ ((extChartAt I (1 : G)).symm y)⁻¹ * c ∈ W := by
  have key : ∀ᶠ δ : ℝ in 𝓝 0, ∀ c ∈ C, ∀ y ∈ range I, dist y (extChartAt I (1 : G) c) < δ →
      y ∈ (extChartAt I (1 : G)).target ∧ ((extChartAt I (1 : G)).symm y)⁻¹ * c ∈ W := by
    refine hC.eventually_forall_of_forall_eventually
      (P := fun (δ : ℝ) (c : G) => ∀ y ∈ range I, dist y (extChartAt I (1 : G) c) < δ →
        y ∈ (extChartAt I (1 : G)).target ∧ ((extChartAt I (1 : G)).symm y)⁻¹ * c ∈ W)
      fun c hc => ?_
    have hcs := hCs hc
    have ht := extChartAt_target_mem_nhdsWithin' hcs
    have hψ : ContinuousWithinAt (extChartAt I (1 : G)).symm (range I)
        (extChartAt I (1 : G) c) :=
      ((continuousOn_extChartAt_symm (1 : G)) _
        ((extChartAt I (1 : G)).map_source hcs)).mono_of_mem_nhdsWithin ht
    have hq : Tendsto (fun p : G × G => p.1⁻¹ * p.2) (𝓝 (c, c)) (𝓝 1) := by
      simpa [Pi.inv_def, Pi.mul_def] using
        (((continuous_fst.inv).mul continuous_snd).tendsto ((c, c) : G × G))
    rw [nhds_prod_eq] at hq
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (hq hW)
    have hsymm : (extChartAt I (1 : G)).symm (extChartAt I (1 : G) c) = c :=
      (extChartAt I (1 : G)).left_inv hcs
    have hy : ∀ᶠ y in 𝓝[range I] extChartAt I (1 : G) c,
        y ∈ (extChartAt I (1 : G)).target ∧ (extChartAt I (1 : G)).symm y ∈ A := by
      refine Filter.Eventually.and ht ?_
      have := hψ.tendsto
      rw [hsymm] at this
      exact this hA
    obtain ⟨η, hη, hball⟩ := mem_nhdsWithin_iff.1 hy
    have hc2 : ∀ᶠ c' in 𝓝 c,
        dist (extChartAt I (1 : G) c') (extChartAt I (1 : G) c) < η / 2 :=
      (continuousAt_extChartAt' hcs).preimage_mem_nhds (ball_mem_nhds _ (half_pos hη))
    filter_upwards [prod_mem_nhds (Iio_mem_nhds (half_pos hη)) (inter_mem hc2 hB)]
      with p hp y hyI hyd
    have hy' : y ∈ ball (extChartAt I (1 : G) c) η := by
      rw [mem_ball]
      have h1 : p.1 < η / 2 := hp.1
      have h2 : dist (extChartAt I (1 : G) p.2) (extChartAt I (1 : G) c) < η / 2 := hp.2.1
      linarith [dist_triangle y (extChartAt I (1 : G) p.2) (extChartAt I (1 : G) c)]
    obtain ⟨h1, h2⟩ := hball ⟨hy', hyI⟩
    exact ⟨h1, hAB (mk_mem_prod h2 hp.2.2)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨ε / 2, half_pos hε, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

/-- A continuous map with values in a compact subset of the chart at the identity is
uniformly approximated by smooth maps. -/
theorem exists_contMDiff_inv_mul_mem {c : V → G} (hc : Continuous c) {C : Set G}
    (hC : IsCompact C) (hcC : ∀ x, c x ∈ C) (hCs : C ⊆ (extChartAt I (1 : G)).source)
    {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ F : V → G, ContMDiff 𝓘(ℝ, V) I ∞ F ∧ ∀ x, (F x)⁻¹ * c x ∈ W := by
  obtain ⟨ε, hε, hCε⟩ := exists_pos_inv_mul_mem hC hCs hW
  have hu : Continuous fun x => extChartAt I (1 : G) (c x) :=
    (continuousOn_extChartAt (1 : G)).comp_continuous hc fun x => hCs (hcC x)
  have hrange : ∀ x, extChartAt I (1 : G) (c x) ∈ range I := fun x =>
    extChartAt_target_subset_range _ ((extChartAt I (1 : G)).map_source (hCs (hcC x)))
  obtain ⟨u, hu'⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤)
    (I := 𝓘(ℝ, V)) (t := fun x => range I ∩ ball (extChartAt I (1 : G) (c x)) ε)
    (fun x => I.convex_range.inter (convex_ball _ _)) fun x => ⟨extChartAt I (1 : G) (c x), by
      filter_upwards [hu.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)] with y hy
      exact ⟨hrange x, by rwa [mem_ball, dist_comm]⟩⟩
  have hmem : ∀ x, u x ∈ (extChartAt I (1 : G)).target ∧
      ((extChartAt I (1 : G)).symm (u x))⁻¹ * c x ∈ W := fun x =>
    hCε _ (hcC x) _ (hu' x).1 (hu' x).2
  exact ⟨fun x => (extChartAt I (1 : G)).symm (u x),
    (contMDiffOn_extChartAt_symm (1 : G)).comp_contMDiff u.contMDiff fun x => (hmem x).1,
    fun x => (hmem x).2⟩

/-- Conjugation by the elements of a compact set does not move points near the identity far. -/
private theorem eventually_conj_mem {C : Set G} (hC : IsCompact C) {W : Set G}
    (hW : W ∈ 𝓝 (1 : G)) : ∀ᶠ w in 𝓝 (1 : G), ∀ c ∈ C, c⁻¹ * w * c ∈ W := by
  refine hC.eventually_forall_of_forall_eventually fun c _ => ?_
  have h : Tendsto (fun p : G × G => p.2⁻¹ * p.1 * p.2) (𝓝 (1, c)) (𝓝 1) := by
    simpa [Pi.inv_def, Pi.mul_def] using
      ((continuous_snd.inv.mul continuous_fst).mul continuous_snd).tendsto ((1, c) : G × G)
  exact h.eventually_mem hW

/-- A continuous map of a vector space to a Lie group that is constant outside a ball along the
rays is uniformly approximated by smooth maps. -/
private theorem exists_contMDiff_inv_mul_mem_of_clamp {h : V → G} (hh : Continuous h)
    {r : V → V} (hr : Continuous r) {R : ℝ} (hrR : ∀ x, r x ∈ closedBall (0 : V) R)
    {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ f : V → G, ContMDiff 𝓘(ℝ, V) I ∞ f ∧ ∀ x, (f x)⁻¹ * h (r x) ∈ W := by
  have hB : IsCompact (closedBall (0 : V) R) := isCompact_closedBall _ _
  have hS : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) R) := isCompact_Icc.prod hB
  have hsmall : ∀ᶠ d : ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) R,
      (h (q.1 • q.2))⁻¹ * h ((q.1 + d) • q.2) ∈ (extChartAt I (1 : G)).source := by
    refine hS.eventually_forall_of_forall_eventually fun q _ => ?_
    have hcont : Continuous fun p : ℝ × ℝ × V =>
        (h (p.2.1 • p.2.2))⁻¹ * h ((p.2.1 + p.1) • p.2.2) := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds
      (by simpa using extChartAt_source_mem_nhds (I := I) (1 : G))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) R,
      (h (q.1 • q.2))⁻¹ * h ((q.1 + 1 / ((n : ℝ) + 1)) • q.2) ∈
        (extChartAt I (1 : G)).source :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually hsmall).exists
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  suffices key : ∀ k : ℕ, k ≤ n + 1 → ∀ W ∈ 𝓝 (1 : G),
      ∃ f : V → G, ContMDiff 𝓘(ℝ, V) I ∞ f ∧ ∀ x, (f x)⁻¹ * h (((k : ℝ) / m) • r x) ∈ W by
    obtain ⟨f, hf, hfW⟩ := key (n + 1) le_rfl W hW
    refine ⟨f, hf, fun x => ?_⟩
    have h1 : (((n + 1 : ℕ) : ℝ) / m) = 1 := by
      rw [hm]; push_cast; exact div_self (by positivity)
    have h2 := hfW x
    rwa [h1, one_smul] at h2
  intro k
  induction k with
  | zero =>
    exact fun _ W hW => ⟨fun _ => h 0, contMDiff_const, fun x => by
      simpa using mem_of_mem_nhds hW⟩
  | succ k ih =>
    intro hk W hW
    set c : V → G := fun v => (h (((k : ℝ) / m) • v))⁻¹ * h (((k : ℝ) / m + 1 / m) • v) with hc
    have hcc : Continuous c := by rw [hc]; fun_prop
    have hCs : c '' closedBall (0 : V) R ⊆ (extChartAt I (1 : G)).source := by
      rintro _ ⟨v, hv, rfl⟩
      refine hn ((k : ℝ) / m, v) ⟨⟨by positivity, ?_⟩, hv⟩
      rw [div_le_one hm0, hm]
      exact_mod_cast (Nat.le_of_succ_le hk)
    obtain ⟨W₁, hW₁, hW₁W⟩ := exists_nhds_one_split hW
    obtain ⟨f, hf, hfW⟩ := ih (Nat.le_of_succ_le hk) _
      (eventually_conj_mem (hB.image hcc) hW₁)
    obtain ⟨F, hF, hFW⟩ := exists_contMDiff_inv_mul_mem (hcc.comp hr) (hB.image hcc)
      (fun x => mem_image_of_mem c (hrR x)) hCs hW₁
    refine ⟨fun x => f x * F x, hf.mul hF, fun x => ?_⟩
    have hstep : ((k + 1 : ℕ) : ℝ) / m = (k : ℝ) / m + 1 / m := by push_cast; ring
    have h1 := hW₁W _ (hFW x) _ (hfW x (c (r x)) (mem_image_of_mem c (hrR x)))
    convert h1 using 1
    rw [hstep]
    simp only [hc, comp_apply]
    group

/-- A continuous map of a finite-dimensional vector space to a Lie group that is smooth on an
open set agrees near every compact subset of that set with a smooth map. -/
theorem exists_contMDiff_eqOn_nhds {g : V → G} (hg : Continuous g) {O K : Set V} (hO : IsOpen O)
    (hgO : ContMDiffOn 𝓘(ℝ, V) I ∞ g O) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (f : V → G) (O' : Set V), ContMDiff 𝓘(ℝ, V) I ∞ f ∧ IsOpen O' ∧ K ⊆ O' ∧ EqOn f g O' := by
  obtain ⟨R, hR1, hKR⟩ : ∃ R : ℝ, 0 < R ∧ K ⊆ ball (0 : V) R :=
    hK.isBounded.subset_ball_lt 0 0
  set r : V → V := fun x => (R / max R ‖x‖) • x with hr
  have hmax : ∀ x : V, 0 < max R ‖x‖ := fun x => hR1.trans_le (le_max_left _ _)
  have hrc : Continuous r :=
    (continuous_const.div (continuous_const.max continuous_norm) fun x => (hmax x).ne').smul
      continuous_id
  have hrR : ∀ x, r x ∈ closedBall (0 : V) R := fun x => by
    rw [mem_closedBall_zero_iff, hr, norm_smul, Real.norm_of_nonneg
      (div_nonneg hR1.le (hmax x).le), div_mul_eq_mul_div, div_le_iff₀ (hmax x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR1.le
  set S := O ∩ ball (0 : V) R with hS
  have hgr : EqOn (fun x => g (r x)) g S := fun x hx => by
    simp only [hr, max_eq_left (mem_ball_zero_iff.1 hx.2).le, div_self hR1.ne', one_smul]
  obtain ⟨η, hη, hball⟩ :=
    mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) (1 : G))
  set φ := extChartAt I (1 : G) with hφ
  obtain ⟨f, hf, hfW⟩ := exists_contMDiff_inv_mul_mem_of_clamp (I := I) hg hrc hrR
    (inter_mem (extChartAt_source_mem_nhds (I := I) (1 : G))
      ((continuousAt_extChartAt (1 : G)).preimage_mem_nhds
        (ball_mem_nhds (extChartAt I (1 : G) 1) hη)))
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    𝓘(ℝ, V) (hO.inter isOpen_ball).isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 (subset_inter hKO hKR) : Disjoint Sᶜ K)
  obtain ⟨O₁, hO₁, hKO₁, hρO₁⟩ := eventually_nhdsSet_iff_exists.1 hρ1
  set z : V → E := fun x => φ 1 + ρ x • (φ ((f x)⁻¹ * g (r x)) - φ 1) with hz
  have hz_mem : ∀ x, z x ∈ φ.target := fun x => by
    refine hball (Convex.add_smul_sub_mem ((convex_ball _ _).inter I.convex_range) ?_ ?_ (hρI x))
    · exact ⟨mem_ball_self hη, extChartAt_target_subset_range _ (mem_extChartAt_target (1 : G))⟩
    · exact ⟨(hfW x).2, extChartAt_target_subset_range _ (φ.map_source (hfW x).1)⟩
  refine ⟨fun x => f x * φ.symm (z x), O₁ ∩ S, fun x => ?_,
    hO₁.inter (hO.inter isOpen_ball), subset_inter hKO₁ (subset_inter hKO hKR), fun x hx => ?_⟩
  · by_cases hx : x ∈ S
    · have hS' : IsOpen S := hO.inter isOpen_ball
      have hgrS : ContMDiffOn 𝓘(ℝ, V) I ∞ (fun y => g (r y)) S :=
        (hgO.mono inter_subset_left).congr fun y hy => hgr hy
      have hzS : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ z S :=
        contMDiffOn_const.add (ρ.contMDiff.contMDiffOn.smul
          ((((contMDiffOn_extChartAt (x := (1 : G))).comp
            (hf.inv.contMDiffOn.mul hgrS) fun y _ => by
              rw [← extChartAt_source I]; exact (hfW y).1)).sub contMDiffOn_const))
      exact (hf.contMDiffOn.mul ((contMDiffOn_extChartAt_symm (1 : G)).comp hzS
        fun y _ => hz_mem y)).contMDiffAt (hS'.mem_nhds hx)
    · refine (hf x).congr_of_eventuallyEq ?_
      filter_upwards [mem_nhdsSet_iff_forall.1 hρ0 x hx] with y hy
      simp [hz, hy, hφ, extChartAt]
  · have h1 : z x = φ ((f x)⁻¹ * g x) := by
      simp only [hz, hρO₁ x hx.1, one_smul, add_sub_cancel, hgr hx.2]
    show f x * φ.symm (z x) = g x
    rw [h1, φ.left_inv (by rw [← hgr hx.2]; exact (hfW x).1), mul_inv_cancel_left]

end Manifold
