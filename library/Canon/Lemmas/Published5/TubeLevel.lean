/-
Level surfaces that meet a tube in meridian discs, and what is left of them in its exterior.
-/
import Canon.Lemmas.Published5.BoundaryCrossing
import Canon.Lemmas.Published5.PlanarSurface
import Canon.Lemmas.Published5.TubeExterior

/-!
# Level surfaces that cross a tube

A level surface of a function on a 3-manifold may cross a knot such that it meets a tube around the
knot in meridian discs.  The exterior of the tube contains the surface without these discs.

## Main definitions and results

* `Published5.IsTube.Crosses`: the zeros of a function meet the tube in meridian discs.
* `Published5.IsTube.isProperSubmanifold_exterior`: they are properly embedded in the exterior.
* `Published5.IsTube.isConnected_exterior`: if they are connected, they stay so in the exterior.
* `Published5.IsTube.isPlanar_exterior`: if they form a sphere, then the part in the exterior is a
  compact connected planar surface.
-/

open Metric Set Topology TopManifold
open scoped Real

noncomputable section

namespace Published5.IsTube

variable {M : Type*} [TopologicalSpace M] {e : Circle × ℂ → M} {R : ℝ}

/-- The zeros of the function `h` meet the tube `e` in meridian discs, and the function changes its
sign across each of them. -/
def Crosses (e : Circle × ℂ → M) (R : ℝ) (h : M → ℝ) : Prop :=
  ∀ p : Circle × ℂ, ‖p.2‖ < R → h (e p) = 0 → ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w : ℂ, ‖w‖ < R →
    SignType.sign (h (e (p.1 * Circle.exp s, w))) = SignType.sign (c * s)

omit [TopologicalSpace M] in
/-- A zero in the tube belongs to a meridian disc of zeros. -/
theorem Crosses.eq_zero {h : M → ℝ} (hc : Crosses e R h) {z : Circle} {w w' : ℂ} (hw : ‖w‖ < R)
    (hw' : ‖w'‖ < R) (h0 : h (e (z, w)) = 0) : h (e (z, w')) = 0 := by
  obtain ⟨c, -, hc⟩ := hc (z, w) hw h0
  have h1 := hc.self_of_nhds w' hw'
  rwa [Circle.exp_zero, mul_one, mul_zero, sign_zero, sign_eq_zero_iff] at h1

variable (he : IsTube e R)
include he

/-- Near a zero in the tube, all zeros belong to one meridian disc. -/
theorem eventually_fst_eq {h : M → ℝ} (hc : Crosses e R h) {p : Circle × ℂ} (hp : ‖p.2‖ < R)
    (h0 : h (e p) = 0) : ∀ᶠ y in 𝓝 (e p), h y = 0 → ∃ w : ℂ, ‖w‖ < R ∧ e (p.1, w) = y := by
  obtain ⟨c, hc0, hc⟩ := hc p hp h0
  have hopen : IsOpen {p : Circle × ℂ | ‖p.2‖ < R} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨f, hf, hef⟩ := he.isLocalHomeomorphOn p hp
  have hmap : Filter.map e (𝓝 p) = 𝓝 (e p) := by
    rw [hef]
    exact f.map_nhds_eq hf
  have hfst : ∀ᶠ z in 𝓝 p.1, ∀ w : ℂ, ‖w‖ < R → h (e (z, w)) = 0 → z = p.1 := by
    rw [← map_mul_circleExp p.1, Filter.eventually_map]
    filter_upwards [hc] with s hs w hw hz
    have h1 := hs w hw
    rw [hz, sign_zero, eq_comm, sign_eq_zero_iff, mul_eq_zero, or_iff_right hc0] at h1
    rw [h1, Circle.exp_zero, mul_one]
  rw [← hmap, Filter.eventually_map]
  filter_upwards [continuous_fst.continuousAt.eventually hfst, hopen.mem_nhds hp] with q hq hqR hq0
  exact ⟨q.2, hqR, by rw [← hq q.2 hqR hq0]⟩

/-- A level surface that meets a tube in meridian discs is properly embedded in its exterior. -/
theorem isProperSubmanifold_exterior [T2Space M] (hM : boundary 3 M = ∅) {h : M → ℝ}
    (hS : IsProperSubmanifold 3 2 {x | h x = 0}) (hc : Crosses e R h) :
    IsProperSubmanifold 3 2 {x : Exterior e | h x = 0} := by
  refine isProperSubmanifold_of_forall_chart (hS.2.1.preimage continuous_subtype_val)
    fun x hx => ?_
  by_cases hxt : (x : M) ∈ closedTube e
  · right
    obtain ⟨⟨z, w⟩, rfl⟩ := (he.mem_range_torus_iff x).2 hxt
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨ψ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨Φ, hΦ, hchart⟩ := he.exists_chart_torus s ψ
    obtain ⟨c, hc0, hc⟩ := hc (Circle.exp s, (Circle.exp ψ : ℂ)) (he.norm_coe_lt _) hx
    obtain ⟨U, hU, hUo, h0U⟩ := _root_.eventually_nhds_iff.1 hc
    have hnorm : ∀ {r b : ℝ}, r < Real.log R →
        ‖Complex.exp (r + (ψ + b : ℝ) * Complex.I)‖ < R := fun {r b} hr => by
      rw [Complex.norm_exp]
      simpa using (Real.lt_log_iff_exp_lt (one_pos.trans he.one_lt)).1 hr
    have hV : IsOpen {v : EuclideanHalfSpace 3 | v.1 1 ∈ U} := hUo.preimage (by fun_prop)
    have h0 : (Φ (he.torus (Circle.exp s, Circle.exp ψ))).1 1 ∈ U := by
      obtain ⟨r, a, b, ha, hb, hr, hy, hv⟩ := hchart _ hΦ
      have h1 := congrArg Prod.fst (he.injOn (he.norm_coe_lt (Circle.exp ψ)) (hnorm hr) hy)
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
      have h2 : a = -n * (2 * π) := by linarith
      have hn0 : n = 0 := by
        by_contra hn0
        have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        rw [h2, abs_mul, abs_neg, abs_of_pos Real.two_pi_pos] at ha
        nlinarith [Real.pi_gt_three]
      rw [hv]
      show a ∈ U
      rwa [h2, hn0, Int.cast_zero, neg_zero, zero_mul]
    refine ⟨(Φ.trans (OpenPartialHomeomorph.ofSet _ hV)).trans exchange.toOpenPartialHomeomorph,
      ⟨⟨hΦ, h0⟩, mem_univ _⟩, fun y hy => ?_⟩
    obtain ⟨r, a, b, ha, hb, hr, hy', hv⟩ := hchart y hy.1.1
    have haU : (Φ y).1 1 ∈ U := hy.1.2
    rw [hv] at haU
    have h1 := hU a haU _ (hnorm (b := b) hr)
    rw [← Circle.exp_add, ← hy'] at h1
    show h y = 0 ↔ (Φ y).1 1 = 0
    rw [hv, ← sign_eq_zero_iff, h1, sign_eq_zero_iff, mul_eq_zero, or_iff_right hc0]
    rfl
  · left
    exact he.hasFlatChartAt_exterior (fun y => Iff.rfl) hxt
      (hS.hasFlatChartAt_of_boundary_eq_empty hM hx)

/-- A connected level surface stays connected when the meridian discs are taken away in which it
meets a tube. -/
theorem isConnected_exterior [T2Space M] {h : M → ℝ} (hS : IsPreconnected {x | h x = 0})
    (hK : ∃ z, h (e (z, 0)) = 0) (hc : Crosses e R h) : IsConnected {x : Exterior e | h x = 0} := by
  classical
  have h1R : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w‖ < R := fun w hw => hw.trans_lt he.one_lt
  let A : Set M := {x | h x = 0} ∩ (openTube e)ᶜ
  have himage : Subtype.val '' {x : Exterior e | h x = 0} = A := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨hy, y.2⟩, fun hx => ⟨⟨x, hx.2⟩, hx.1, rfl⟩⟩
  refine ⟨?_, (IsInducing.subtypeVal.isPreconnected_image).1 (himage ▸ ?_)⟩
  · obtain ⟨z, hz⟩ := hK
    exact ⟨he.torus (z, 1), hc.eq_zero (h1R 0 (by simp)) (he.norm_coe_lt 1) hz⟩
  refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
  -- on a boundary circle the function `f` is constant
  have hcircle : ∀ z : Circle, ∀ w : ℂ, ‖w‖ = 1 → h (e (z, w)) = 0 →
      f (e (z, w)) = f (e (z, 1)) := by
    intro z w hw h0
    have hmem : ∀ u : Circle, e (z, u) ∈ A := fun u =>
      ⟨hc.eq_zero (h1R w hw.le) (he.norm_coe_lt u) h0, (he.torus (z, u)).2⟩
    have hcont : Continuous fun u : Circle => f (e (z, u)) :=
      hf.comp_continuous (continuous_subtype_val.comp (he.continuous_torus.comp
        (continuous_const.prodMk continuous_id))) hmem
    exact PreconnectedSpace.constant inferInstance hcont (x := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩)
      (y := 1)
  -- it extends to the meridian discs
  let F : M → Bool := fun x => if hx : x ∈ openTube e then f (e (hx.choose.1, 1)) else f x
  have hF : ∀ z : Circle, ∀ w : ℂ, ‖w‖ ≤ 1 → h (e (z, w)) = 0 → F (e (z, w)) = f (e (z, 1)) := by
    intro z w hw h0
    by_cases hx : e (z, w) ∈ openTube e
    · have h2 : hx.choose = (z, w) := he.injOn (h1R _ (le_of_lt hx.choose_spec.1)) (h1R w hw)
        hx.choose_spec.2
      simp only [F, dif_pos hx, h2]
    · have hw1 : ‖w‖ = 1 := le_antisymm hw (not_lt.1 fun h => hx ⟨_, h, rfl⟩)
      simp only [F, dif_neg hx]
      exact hcircle z w hw1 h0
  have hcont : ContinuousOn F {x | h x = 0} := by
    intro x hx
    have hx0 : h x = 0 := hx
    refine (continuousWithinAt_const (b := F x)).congr_of_eventuallyEq ?_ rfl
    have hout : x ∉ openTube e → ∀ᶠ y in 𝓝[{x | h x = 0}] x, y ∉ openTube e → F y = f x := by
      intro hxo
      have h2 := hf x ⟨hx0, hxo⟩
      rw [ContinuousWithinAt, nhds_discrete, Filter.tendsto_pure, eventually_nhdsWithin_iff] at h2
      rw [eventually_nhdsWithin_iff]
      filter_upwards [h2] with y hy hy0 hyo
      simp only [F, dif_neg hyo]
      exact hy ⟨hy0, hyo⟩
    by_cases hxt : x ∈ closedTube e
    · obtain ⟨⟨z, w⟩, hw, rfl⟩ := hxt
      have hdisc := (he.eventually_fst_eq hc (h1R w hw) hx0).filter_mono
        (nhdsWithin_le_nhds (s := {x | h x = 0}))
      have hin : ∀ᶠ y in 𝓝[{x | h x = 0}] (e (z, w)), y ∈ openTube e → F y = F (e (z, w)) := by
        filter_upwards [hdisc, self_mem_nhdsWithin] with y hy hy0 hyo
        obtain ⟨w', hw', rfl⟩ := hy hy0
        rw [hF z w hw hx0, hF z w' (le_of_lt ((he.mem_openTube_iff hw').1 hyo)) hy0]
      by_cases hw1 : ‖w‖ < 1
      · filter_upwards [hin, nhdsWithin_le_nhds (he.isOpen_openTube.mem_nhds ⟨_, hw1, rfl⟩)]
          with y hy hyo
        exact hy hyo
      · have hxo : e (z, w) ∉ openTube e := fun h2 => hw1 ((he.mem_openTube_iff (h1R w hw)).1 h2)
        filter_upwards [hin, hout hxo] with y hy hy'
        by_cases hyo : y ∈ openTube e
        · exact hy hyo
        · rw [hy' hyo, hF z w hw hx0, hcircle z w (le_antisymm hw (not_lt.1 hw1)) hx0]
    · have hxo : x ∉ openTube e := fun h2 => hxt (openTube_subset_closedTube h2)
      filter_upwards [hout hxo, nhdsWithin_le_nhds
        (he.isClosed_closedTube.isOpen_compl.mem_nhds hxt)] with y hy hyt
      rw [hy fun h2 => hyt (openTube_subset_closedTube h2)]
      simp only [F, dif_neg hxo]
  have hconst := hS.constant hcont hx.1 hy.1
  simpa only [F, dif_neg hx.2, dif_neg hy.2] using hconst

omit he in
/-- If a level surface is a sphere and crosses the knot, then the part in the exterior of the tube
can be embedded in the plane. -/
theorem exists_isEmbedding_exterior {h : M → ℝ}
    {f : {x | h x = 0} → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hf : IsEmbedding f)
    (hK : ∃ z, h (e (z, 0)) = 0) : ∃ g : {x : Exterior e | h x = 0} → ℂ, IsEmbedding g := by
  obtain ⟨z, hz⟩ := hK
  let j : {x : Exterior e | h x = 0} → {x | h x = 0} := fun x => ⟨x.1, x.2⟩
  have hval : IsEmbedding fun x : {x : Exterior e | h x = 0} => (x : M) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hj : IsEmbedding j := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val hval
  refine exists_isEmbedding_of_sphere (hf.comp hj) (v := f ⟨_, hz⟩) ?_
  rintro ⟨x, hx⟩
  refine x.1.2 ?_
  have h1 : (x.1 : M) = e (z, 0) := congrArg Subtype.val (hf.injective hx)
  rw [h1]
  exact ⟨(z, 0), by simp, rfl⟩

/-- If a level surface of a compact manifold is a sphere and crosses the knot in meridian discs,
then the part in the exterior of the tube is a compact connected planar surface. -/
theorem isPlanar_exterior [T2Space M] [CompactSpace M] {h : M → ℝ} (hcl : IsClosed {x | h x = 0})
    (φ : {x | h x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hK : ∃ z, h (e (z, 0)) = 0)
    (hc : Crosses e R h) :
    IsCompact {x : Exterior e | h x = 0} ∧ IsConnected {x : Exterior e | h x = 0} ∧
      ∃ f : {x : Exterior e | h x = 0} → ℂ, IsEmbedding f := by
  have := he.compactSpace_exterior
  refine ⟨(hcl.preimage continuous_subtype_val).isCompact, he.isConnected_exterior ?_ hK hc,
    exists_isEmbedding_exterior φ.isEmbedding hK⟩
  have h1 : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) _ _
  have h2 := isPreconnected_iff_preconnectedSpace.1 h1
  have h3 := isPreconnected_range (continuous_subtype_val.comp φ.symm.continuous)
  rwa [range_comp, φ.symm.surjective.range_eq, image_univ, Subtype.range_coe] at h3

end Published5.IsTube
