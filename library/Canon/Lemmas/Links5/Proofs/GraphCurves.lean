/-
Closed curves in graphs on surfaces of flags.
-/
import Canon.Lemmas.Links5.Proofs.FlagGraph
import Canon.Lemmas.Surface.CircleDiagrams

/-!
# Closed curves in graphs on a surface

A simple closed curve in a graph on a surface is a union of edges of the graph.

## Main results

* `Links5.exists_isOpen_inter_subset_of_line`: a line in a line covers it near its points.
* `Links5.exists_eq_edgeSet_of_isJordanCurve`: a closed curve in a graph is made of edges.
-/

open Set Topology MarkedSurface Published5

namespace Links5

/-- Where two sets are lines and one contains the other they agree. -/
theorem exists_isOpen_inter_subset_of_line {S : Type*} [TopologicalSpace S] {J K : Set S} {x : S}
    (hJK : J ⊆ K) (hJ : PlanarAt J x {w | w.im = 0}) (hK : PlanarAt K x {w | w.im = 0}) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ K ∩ U ⊆ J := by
  obtain ⟨f, hxf, hf0, hfJ⟩ := hJ
  obtain ⟨e, hxe, he0, heK⟩ := hK
  rw [image_inter_source_eq_iff] at hfJ heK
  have h0 : (0 : ℂ) ∈ f.target := hf0 ▸ f.map_source hxf
  have hx0 : f.symm 0 = x := by rw [← hf0, f.left_inv hxf]
  have hW : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ f.target ∧ f.symm w ∈ e.source :=
    Filter.Eventually.and (f.open_target.mem_nhds h0)
      ((f.continuousAt_symm h0).eventually_mem (e.open_source.mem_nhds (by rwa [hx0])))
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hW
  have hε' : ∀ t ∈ Icc (-ε) ε, (t : ℂ) ∈ f.target ∧ f.symm (t : ℂ) ∈ e.source := fun t ht =>
    hball (by simpa [abs_le] using ht)
  let g : ℝ → ℝ := fun t => (e (f.symm (t : ℂ))).re
  have hgJ : ∀ t ∈ Icc (-ε) ε, f.symm (t : ℂ) ∈ J := fun t ht =>
    (hfJ _ (f.map_target (hε' t ht).1)).2 (by rw [f.right_inv (hε' t ht).1]; simp)
  have hge : ∀ t ∈ Icc (-ε) ε, e (f.symm (t : ℂ)) = g t := fun t ht => by
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im]
    exact (heK _ (hε' t ht).2).1 (hJK (hgJ t ht))
  have hgc : ContinuousOn g (Icc (-ε) ε) := by
    refine Complex.continuous_re.comp_continuousOn (e.continuousOn.comp
      (f.continuousOn_symm.comp Complex.continuous_ofReal.continuousOn fun t ht => (hε' t ht).1)
        fun t ht => (hε' t ht).2)
  have hgi : InjOn g (Icc (-ε) ε) := fun s hs t ht h => by
    have h1 : e (f.symm (s : ℂ)) = e (f.symm (t : ℂ)) := by rw [hge s hs, hge t ht, h]
    exact Complex.ofReal_injective (f.symm.injOn (hε' s hs).1 (hε' t ht).1
      (e.injOn (hε' s hs).2 (hε' t ht).2 h1))
  have hg0 : g 0 = 0 := by simp [g, hx0, he0]
  have hmem0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have hle : -ε ≤ ε := by linarith
  obtain ⟨m, hm, hsurj⟩ : ∃ m > 0, ∀ r : ℝ, |r| < m → ∃ t ∈ Icc (-ε) ε, g t = r := by
    rcases hgc.strictMonoOn_of_injOn_Icc' hle hgi with h | h
    · have h1 := h (left_mem_Icc.2 hle) hmem0 (by linarith)
      have h2 := h hmem0 (right_mem_Icc.2 hle) hε
      rw [hg0] at h1 h2
      refine ⟨min (-g (-ε)) (g ε), lt_min (by linarith) h2, fun r hr => ?_⟩
      obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
      exact intermediate_value_Icc hle hgc ⟨by linarith [min_le_left (-g (-ε)) (g ε)],
        by linarith [min_le_right (-g (-ε)) (g ε)]⟩
    · have h1 := h (left_mem_Icc.2 hle) hmem0 (by linarith)
      have h2 := h hmem0 (right_mem_Icc.2 hle) hε
      rw [hg0] at h1 h2
      refine ⟨min (-g ε) (g (-ε)), lt_min (by linarith) h1, fun r hr => ?_⟩
      obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
      exact intermediate_value_Icc' hle hgc ⟨by linarith [min_le_left (-g ε) (g (-ε))],
        by linarith [min_le_right (-g ε) (g (-ε))]⟩
  refine ⟨e.source ∩ e ⁻¹' Metric.ball 0 m, e.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hxe, by simpa [he0] using hm⟩, ?_⟩
  rintro y ⟨hyK, hys, hyb⟩
  obtain ⟨t, ht, htr⟩ := hsurj (e y).re
    ((Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hyb))
  have : f.symm (t : ℂ) = y := e.injOn (hε' t ht).2 hys (by
    rw [hge t ht, htr]
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact ((heK y hys).1 hyK).symm))
  exact this ▸ hgJ t ht

variable {Φ : Type*} [Finite Φ] {s : Fin 3 → Equiv.Perm Φ} (hs : ∀ i x, s i (s i x) = x)
  (hc : ∀ x, s 0 (s 2 x) = s 2 (s 0 x)) (hne : ∀ x, s 0 x ≠ x) (hne' : ∀ x, s 0 x ≠ s 2 x)
  (hS : ∀ x : FlagSpace s, ∃ e : OpenPartialHomeomorph (FlagSpace s) ℂ, x ∈ e.source)
include hs hc hne hne' hS

/-- A closed curve in a graph contains the edges of which it contains inner points. -/
theorem edgeArc_mem_of_isJordanCurve {G : Set Φ} (hG : ∀ x ∈ G, s 0 x ∈ G) {J : Set (FlagSpace s)}
    (hJ : Jordan.IsJordanCurve J) (hJG : J ⊆ edgeSet s G) {x : Φ} (hx : x ∈ G) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 2) (haJ : edgeArc s x a ∈ J) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    edgeArc s x t ∈ J := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hJ
  set A := edgeArc s x ⁻¹' range γ
  have hA : IsClosed A := (isCompact_range hγ).isClosed.preimage (continuous_edgeArc x)
  have hint : ∀ t ∈ Ioo (0 : ℝ) 2, t ∈ A → t ∈ interior A := by
    rintro t ht ⟨z, hz⟩
    have h1 := Surface.planarAt_range_circle hS hγ hγi z
    rw [hz] at h1
    obtain ⟨U, hU, htU, hUJ⟩ := exists_isOpen_inter_subset_of_line hJG h1
      ((hasValence_edgeArc hs hc hne hne' hG hx ht).planarAt_line hS)
    exact mem_interior.2 ⟨edgeArc s x ⁻¹' U,
      fun u hu => hUJ ⟨edgeArc_mem_edgeSet hx (hG x hx) u, hu⟩, hU.preimage (continuous_edgeArc x),
        htU⟩
  have hsub : Ioo (0 : ℝ) 2 ⊆ interior A := isPreconnected_Ioo.subset_left_of_subset_union
    isOpen_interior hA.isOpen_compl (disjoint_left.2 fun t h h' => h' (interior_subset h))
      (fun t ht => (em (t ∈ A)).imp (hint t ht) id) ⟨a, ha, hint a ha haJ⟩
  have := closure_minimal (hsub.trans interior_subset) hA
  rw [closure_Ioo (by norm_num)] at this
  exact this ht

/-- **A closed curve in a graph is made of edges.** -/
theorem exists_eq_edgeSet_of_isJordanCurve {G : Set Φ} (hG : ∀ x ∈ G, s 0 x ∈ G)
    (hG' : ∀ x ∈ G, s 2 x ∈ G) {J : Set (FlagSpace s)} (hJ : Jordan.IsJordanCurve J)
    (hJG : J ⊆ edgeSet s G) : ∃ H ⊆ G, (∀ x ∈ H, s 0 x ∈ H) ∧ (∀ x ∈ H, s 2 x ∈ H) ∧
      J = edgeSet s H := by
  refine ⟨{x ∈ G | ∀ t ∈ Icc (0 : ℝ) 2, edgeArc s x t ∈ J}, sep_subset _ _, fun x hx =>
    ⟨hG x hx.1, fun t ht => ?_⟩, fun x hx => ⟨hG' x hx.1, fun t ht => ?_⟩, Subset.antisymm ?_ ?_⟩
  · rw [edgeArc_step_zero hs]
    exact hx.2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [edgeArc_step_two hc]
    exact hx.2 t ht
  · intro p hp
    obtain ⟨x, hx, z, hz, rfl⟩ := hJG hp
    obtain ⟨hz1, e⟩ := exists_edgeArc_eq (s := s) (x := x) hz
    have key : ∀ {x}, x ∈ G → ∀ {z : stdSimplex ℝ (Fin 3)}, z.1 2 = 0 → z.1 1 ≠ 0 →
        FlagSpace.point s x z ∈ J → ∀ t ∈ Icc (0 : ℝ) 2, edgeArc s x t ∈ J :=
      fun {x} hx {z} hz hz' hJx t ht => by
        obtain ⟨h, e⟩ := exists_edgeArc_eq (s := s) (x := x) hz
        exact edgeArc_mem_of_isJordanCurve hs hc hne hne' hS hG hJ hJG hx
          ⟨h.1.lt_of_ne' hz', h.2.trans_lt one_lt_two⟩ (e ▸ hJx) ht
    by_cases hz' : z.1 1 = 0
    · obtain rfl : z = sidePoint 0 0 := by rw [← hz']; exact eq_sidePoint hz
      obtain ⟨γ, hγ, hγi, hγJ⟩ := id hJ
      obtain ⟨c, hc'⟩ := hγJ ▸ hp
      have : Nontrivial Circle := ⟨c, -c, (Circle.neg_ne_self c).symm⟩
      let N := edgeSet s (G \ {y | SharesCells s (sidePoint 0 0).1 x y})
      have hN : γ c ∉ N := by
        rw [hc']
        rintro ⟨y, ⟨-, hy⟩, w, -, e⟩
        obtain ⟨rfl, h⟩ := FlagSpace.point_eq_point_iff.1 e
        exact hy h.symm
      obtain ⟨d, hd, hdc⟩ := ((hγ.continuousAt.eventually_mem
        ((isCompact_edgeSet _).isClosed.isOpen_compl.mem_nhds hN)).filter_mono
          nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := {c}ᶜ))).exists
      have hdJ : γ d ∈ J := hγJ ▸ mem_range_self d
      obtain ⟨y, hy, w, hw, e⟩ := hJG hdJ
      have hxy : SharesCells s (sidePoint 0 0).1 x y := by
        by_contra h
        exact hd ⟨y, ⟨hy, h⟩, w, hw, e⟩
      have exy : FlagSpace.point s y (sidePoint 0 0) = .point s x (sidePoint 0 0) :=
        (FlagSpace.point_eq_point_iff.2 ⟨rfl, hxy⟩).symm
      have hw1 : w.1 1 ≠ 0 := fun h => hdc (hγi (by
        rw [hc', ← exy, ← e, eq_sidePoint hw, h]))
      exact ⟨y, ⟨hy, key hy hw hw1 (e ▸ hdJ)⟩, _, by simp [sidePoint], exy⟩
    · exact ⟨x, ⟨hx, key hx hz hz' hp⟩, z, hz, rfl⟩
  · rintro _ ⟨x, hx, z, hz, rfl⟩
    obtain ⟨hz1, e⟩ := exists_edgeArc_eq (s := s) (x := x) hz
    rw [e]
    exact hx.2 _ ⟨hz1.1, hz1.2.trans one_le_two⟩

end Links5
