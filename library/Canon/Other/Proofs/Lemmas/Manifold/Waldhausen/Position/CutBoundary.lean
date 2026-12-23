import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Mathlib.Analysis.Convex.PathConnected

/-!
# A two-sided cut whose components reach the boundary

The collar of a two-sided cut keeps the boundary at each height, so every point off a cut whose
components reach the boundary is joined off the cut to the boundary. At an interior point of the
cut the collar gives a chart in which the cut is a plane.

## Main results

* `Canon.TwoSidedCut.collar_mem_boundary_iff`
* `Canon.TwoSidedCut.exists_joinedIn_collar`, `Canon.TwoSidedCut.exists_joinedIn_boundary`,
  `Canon.TwoSidedCut.exists_joinedIn_boundary_of_side`
* `Canon.TwoSidedCut.exists_flatChart`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] (D : TwoSidedCut M) {n : ℕ}

/-- The collar keeps the boundary at each height. -/
theorem collar_mem_boundary_iff (s : D.surface) (t : ℝ) :
    D.collar (s, t) ∈ manifoldBoundary n M ↔ (s : M) ∈ manifoldBoundary n M := by
  let e : D.surface × ℝ ≃ₜ D.surface × ℝ := (Homeomorph.refl _).prodCongr (Homeomorph.addRight t)
  have h := mem_manifoldBoundary_iff_of_isOpenEmbedding (n := n)
    (D.isOpenEmbedding.comp e.isOpenEmbedding) ((s, 0) : D.surface × ℝ)
  have h0 := mem_manifoldBoundary_iff_of_isOpenEmbedding (n := n) D.isOpenEmbedding
    ((s, 0) : D.surface × ℝ)
  rw [D.collar_zero] at h0
  rw [Function.comp_apply, show e (s, 0) = (s, t) from Prod.ext rfl (zero_add t)] at h
  exact h.trans h0.symm

/-- Off a cut every point is joined off the cut to a point of its collar. -/
theorem exists_joinedIn_collar [T2Space M] [PathConnectedSpace M] (hne : D.surface.Nonempty)
    {u : M} (hu : u ∉ D.surface) :
    ∃ (s : D.surface) (τ : ℝ), τ ≠ 0 ∧ JoinedIn D.surfaceᶜ u (D.collar (s, τ)) := by
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨γ⟩ := PathConnectedSpace.joined u s₀
  have hcl : IsClosed (γ ⁻¹' D.surface) := D.isCompact.isClosed.preimage γ.continuous
  obtain ⟨t₀, ht₀, hmin⟩ :=
    hcl.isCompact.exists_isMinOn ⟨1, by simpa using hs₀⟩ continuousOn_id
  have hlt : 0 < t₀ := lt_of_le_of_ne t₀.2.1 fun e => hu (by
    have := ht₀
    rwa [mem_preimage, ← e, Path.source] at this)
  -- just before the first visit the path is in the collar
  obtain ⟨t, htlt, htR⟩ : ∃ t < t₀, γ t ∈ range D.collar := by
    have hcl' : t₀ ∈ closure (Iio t₀) := by
      rw [closure_Iio' (show (Iio t₀).Nonempty from ⟨0, hlt⟩)]
      exact self_mem_Iic
    obtain ⟨t, ht1, ht2⟩ := mem_closure_iff_nhds.1 hcl' _ (γ.continuous.continuousAt
      (D.isOpenEmbedding.isOpen_range.mem_nhds (D.surface_subset_range ht₀)))
    exact ⟨t, ht2, ht1⟩
  have hfree : ∀ w ≤ t, γ w ∉ D.surface := fun w hw h => (hw.trans_lt htlt).not_ge (hmin h)
  obtain ⟨⟨s, τ⟩, hst⟩ := htR
  have hτ : τ ≠ 0 := fun h => hfree t le_rfl (hst ▸ D.collar_mem_surface_iff.2 h)
  exact ⟨s, τ, hτ, hst ▸ ⟨(γ.subpath 0 t).cast γ.source.symm rfl, fun w => by
      have hw : γ.subpath 0 t w ∈ range (γ.subpath 0 t) := mem_range_self w
      rw [Path.range_subpath, uIcc_of_le (show (0 : I) ≤ t from t.2.1)] at hw
      obtain ⟨v, hv, hvw⟩ := hw
      show γ.subpath 0 t w ∉ D.surface
      exact hvw ▸ hfree v hv.2⟩⟩

/-- Off a cut whose components reach the boundary every point is joined off the cut to the
boundary. -/
theorem exists_joinedIn_boundary [T2Space M] [PathConnectedSpace M] (hne : D.surface.Nonempty)
    (hb : ∀ s ∈ D.surface, ∃ b ∈ manifoldBoundary n M, JoinedIn D.surface s b) {u : M}
    (hu : u ∉ D.surface) :
    ∃ b ∈ manifoldBoundary n M, JoinedIn D.surfaceᶜ u b := by
  obtain ⟨s, τ, hτ, h1⟩ := D.exists_joinedIn_collar hne hu
  obtain ⟨b, hb', η, hη⟩ := hb s s.2
  have hbS : b ∈ D.surface := η.target ▸ hη 1
  refine ⟨D.collar (⟨b, hbS⟩, τ), (D.collar_mem_boundary_iff ⟨b, hbS⟩ τ).2 hb', ?_⟩
  refine h1.trans ?_
  let η' : Path s ⟨b, hbS⟩ :=
    ⟨⟨fun w => ⟨η w, hη w⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
      Subtype.ext η.target⟩
  exact ⟨(η'.map (f := fun x => D.collar (x, τ))
    (D.isOpenEmbedding.continuous.comp (by fun_prop))),
    fun w h => hτ (D.collar_mem_surface_iff.1 h)⟩

/-- When a closed set is near the cut on one side only, the points near the cut on the other side
are joined off both to the boundary. -/
theorem exists_joinedIn_boundary_of_side
    (hb : ∀ s ∈ D.surface, ∃ b ∈ manifoldBoundary n M, JoinedIn D.surface s b) {Z : Set M} {a : ℝ}
    (hside : ∀ s ∈ D.surface, ∀ᶠ u in 𝓝 s, u ∈ Z →
      ∀ h : u ∈ range D.collar, 0 ≤ a * (D.coord ⟨u, h⟩).2) {s : M} (hs : s ∈ D.surface) :
    ∀ᶠ u in 𝓝 s, ∀ h : u ∈ range D.collar, a * (D.coord ⟨u, h⟩).2 < 0 →
      ∃ b ∈ manifoldBoundary n M, JoinedIn (D.surface ∪ Z)ᶜ u b := by
  have hcoord : ∀ w (h : D.collar w ∈ range D.collar), D.coord ⟨_, h⟩ = w := fun w h =>
    D.isOpenEmbedding.injective (D.collar_coord ⟨_, h⟩)
  set G : Set (D.surface × ℝ) := interior {w | a * w.2 < 0 → D.collar w ∉ Z}
  have hG : ∀ p : D.surface, (p, (0 : ℝ)) ∈ G := fun p => mem_interior_iff_mem_nhds.2 <| by
    filter_upwards [(D.isOpenEmbedding.continuous.tendsto' (p, 0) p (D.collar_zero p)).eventually
      (hside p p.2)] with w hw hneg hZ
    have h := hw hZ (mem_range_self w)
    rw [hcoord] at h
    exact h.not_gt hneg
  have hfree : ∀ w ∈ G, a * w.2 < 0 → D.collar w ∈ (D.surface ∪ Z)ᶜ := fun w hw hneg h =>
    h.elim (fun h => by rw [D.collar_mem_surface_iff.1 h, mul_zero] at hneg; exact hneg.false)
      ((interior_subset hw : w ∈ {w | a * w.2 < 0 → D.collar w ∉ Z}) hneg)
  have hn := isOpen_interior.mem_nhds (hG ⟨s, hs⟩)
  rw [nhds_prod_eq] at hn
  obtain ⟨N, hN, B, hB, hNB⟩ := Filter.mem_prod_iff.1 hn
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  have himg : D.collar '' (N ×ˢ Metric.ball 0 r) ∈ 𝓝 s := by
    rw [show s = D.collar (⟨s, hs⟩, 0) from (D.collar_zero ⟨s, hs⟩).symm]
    exact D.isOpenEmbedding.image_mem_nhds.2 (prod_mem_nhds hN (Metric.ball_mem_nhds _ hr))
  filter_upwards [himg] with u ⟨⟨p, t⟩, hpt, hu⟩ hR hneg
  subst hu
  rw [hcoord] at hneg
  obtain ⟨b, hb', γ, hγ⟩ := hb p p.2
  have hbS : b ∈ D.surface := γ.target ▸ hγ 1
  let γ' : I → D.surface := fun u => ⟨γ u, hγ u⟩
  -- all along the path low points of the far side are free
  have hev : ∀ᶠ e : ℝ in 𝓝 0, ∀ u ∈ (univ : Set I), (γ' u, e * t) ∈ G := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    have hc : Continuous fun z : ℝ × I => (γ' z.2, z.1 * t) :=
      ((γ.continuous.subtype_mk hγ).comp continuous_snd).prodMk (by fun_prop)
    exact hc.continuousAt.eventually (isOpen_interior.eventually_mem (by simpa using hG (γ' u)))
  obtain ⟨e, ⟨he, hlt⟩, he0 : 0 < e⟩ := (((hev.filter_mono nhdsWithin_le_nhds).and
    ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨D.collar (⟨b, hbS⟩, e * t), (D.collar_mem_boundary_iff ⟨b, hbS⟩ _).2 hb', ?_⟩
  have hvert : JoinedIn (D.surface ∪ Z)ᶜ (D.collar (p, t)) (D.collar (p, e * t)) := by
    refine ⟨(Path.segment t (e * t)).map (f := fun x => D.collar (p, x))
      (D.isOpenEmbedding.continuous.comp (by fun_prop)), fun u => ?_⟩
    have key : ∀ u : I, ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ Path.segment t (e * t) u = k * t := fun u =>
      ⟨(1 - (u : ℝ)) + u * e, by nlinarith [u.2.1, u.2.2, he0, hlt],
        by nlinarith [u.2.1, u.2.2, hlt], by
          simp only [Path.segment_apply, AffineMap.lineMap_apply_ring]; ring⟩
    obtain ⟨k, hk, hk1, hku⟩ := key u
    show D.collar (p, Path.segment t (e * t) u) ∈ _
    rw [hku]
    refine hfree _ (hNB ⟨hpt.1, hrB ?_⟩) (by nlinarith)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hk]
    have hpt2 := hpt.2
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hpt2
    nlinarith [abs_nonneg t]
  refine hvert.trans ⟨?_, ?_⟩
  · exact ⟨⟨fun u => D.collar (γ' u, e * t), D.isOpenEmbedding.continuous.comp
      ((γ.continuous.subtype_mk hγ).prodMk continuous_const)⟩, by simp [γ'], by simp [γ']⟩
  · exact fun u => hfree _ (he u trivial) (by nlinarith)

/-- Near an interior point of the cut a chart of the space makes it a plane, the height being the
first coordinate. -/
theorem exists_flatChart (s : D.surface) (hs : s ∈ manifoldInterior 2 D.surface) {O : Set M}
    (hO : O ∈ 𝓝 (s : M)) :
    ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), (s : M) ∈ φ.source ∧ φ.source ⊆ O ∧
      ∀ x ∈ φ.source, (x ∈ D.surface ↔ φ x 0 = 0) ∧
        ∃ h : x ∈ range D.collar, φ x 0 = (D.coord ⟨x, h⟩).2 := by
  obtain ⟨e, he⟩ := hs
  let w := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  let v := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  let L : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    ((v.prodCongr (Homeomorph.refl ℝ)).trans
      ((Homeomorph.prodComm _ _).trans
        (Fin.consEquivL ℝ (M := fun _ : Fin 3 => ℝ)).toHomeomorph)).trans
      w.symm
  have hL : ∀ p, L p 0 = p.2 := fun p => rfl
  have : Nonempty (D.surface × ℝ) := ⟨(s, 0)⟩
  let c := D.isOpenEmbedding.toOpenPartialHomeomorph
  let φ := ((c.symm.trans (e.prod (OpenPartialHomeomorph.refl ℝ))).trans
    L.toOpenPartialHomeomorph).restrOpen _ (isOpen_interior (s := O))
  have hcs : c.symm (s : M) = (s, 0) := by
    rw [show (s : M) = c (s, 0) from (D.collar_zero s).symm]
    exact IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ D.isOpenEmbedding
  refine ⟨φ, ?_, fun x hx => interior_subset hx.2, fun x hx => ?_⟩
  · refine ⟨⟨⟨?_, ?_⟩, trivial⟩, mem_interior_iff_mem_nhds.2 hO⟩
    · show (s : M) ∈ c.target
      simp only [c, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact D.surface_subset_range s.2
    · show c.symm (s : M) ∈ e.source ×ˢ (univ : Set ℝ)
      rw [hcs]
      exact ⟨he, trivial⟩
  · have hxR : x ∈ range D.collar := by
      have h : x ∈ c.target := hx.1.1.1
      simpa [c] using h
    obtain ⟨⟨s', t⟩, rfl⟩ := hxR
    have hcx : c.symm (D.collar (s', t)) = (s', t) :=
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ D.isOpenEmbedding
    have hφ : φ (D.collar (s', t)) 0 = t := by
      show L (e (c.symm (D.collar (s', t))).1, (c.symm (D.collar (s', t))).2) 0 = t
      rw [hL, hcx]
    refine ⟨by rw [hφ, D.collar_mem_surface_iff], mem_range_self _, ?_⟩
    rw [hφ, D.isOpenEmbedding.injective (D.collar_coord ⟨_, mem_range_self (s', t)⟩)]

end Canon.TwoSidedCut

end
