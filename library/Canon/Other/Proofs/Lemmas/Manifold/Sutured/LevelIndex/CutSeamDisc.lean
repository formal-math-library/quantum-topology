import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutDisc

/-!
# Seams in a disc free of old sutures

A disc of the edge of a pattern free of filled and old sutures holds no seam circle: an innermost
one would bound a disc in the old edge or a disc of the sheets without suture on its rim.

## Main results

* `Canon.Sutured.IsCutLevel.exists_chart_axes`
* `Canon.Sutured.IsCutLevel.disc_subset_or_subset`
* `Canon.Sutured.IsCutLevel.not_seam_component_subset_ball`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.Sutured.IsCutLevel

variable {N : Type} [TopologicalSpace N] [T2Space N] {p : Pattern N} {q : Bool → Pattern N}
  {L : Set N} {b : Bool} {c : Set N} {f : ℂ → N}

omit [T2Space N] in
/-- The seams lie on both edges. -/
theorem seam_subset_edge (h : IsCutLevel p q L) (b : Bool) : seam p q ⊆ (q b).edge :=
  fun _ hx => h.sheet_subset_edge b hx.2

omit [T2Space N] in
/-- At a point of the seam on the level the edge of a pattern has a chart in which the seam is the
first axis and the level the second. -/
theorem exists_chart_axes (h : IsCutLevel p q L) (b : Bool) {u : (q b).edge}
    (hu : (u : N) ∈ seam p q ∩ L) :
    ∃ c : OpenPartialHomeomorph (q b).edge (EuclideanSpace ℝ (Fin 2)), u ∈ c.source ∧ c u = 0 ∧
      ∀ v ∈ c.source, ((v : N) ∈ seam p q ↔ c v 1 = 0) ∧ ((v : N) ∈ L ↔ c v 0 = 0) := by
  obtain ⟨g, O, hg, hO, hr, hg0, hw⟩ := h.seam_chart b u hu
  have hmem : ∀ w, g w ∈ (q b).edge := fun w => (hr.subset (mem_range_self w)).1
  set φ : ℂ → (q b).edge := codRestrict g _ hmem
  have hφ : IsOpenEmbedding φ := by
    refine ⟨hg.codRestrict _ hmem, ?_⟩
    convert hO.preimage continuous_subtype_val using 1
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact (hr.subset (mem_range_self w)).2
    · intro hv
      obtain ⟨w, hwv⟩ := hr.symm.subset ⟨v.2, hv⟩
      exact ⟨w, Subtype.ext hwv⟩
  set e := (hφ.toOpenPartialHomeomorph φ).symm.transHomeomorph
    Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hsrc : ∀ v, v ∈ e.source ↔ v ∈ range φ := fun v => by simp [e]
  have he : ∀ w, e (φ w) = Complex.orthonormalBasisOneI.repr w := fun w => by
    show Complex.orthonormalBasisOneI.repr ((hφ.toOpenPartialHomeomorph φ).symm (φ w)) = _
    congr 1
    exact hφ.toOpenPartialHomeomorph_left_inv φ
  have hu' : φ 0 = u := Subtype.ext hg0
  refine ⟨e, (hsrc u).2 ⟨0, hu'⟩, by rw [← hu', he, map_zero], fun v hv => ?_⟩
  obtain ⟨w, rfl⟩ := (hsrc v).1 hv
  rw [he w]
  obtain ⟨hL, hp, hs, -⟩ := hw w
  simp only [Complex.orthonormalBasisOneI_repr_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    φ, val_codRestrict_apply]
  refine ⟨⟨fun hsm => le_antisymm (hs.1 ?_) (hp.1 hsm.1), fun hi => ?_⟩, hL⟩
  · cases b
    exacts [hsm.2.2, hsm.2.1]
  · exact ⟨hp.2 hi.ge, mem_sheet (b := b) (h.edge_subset_side b (hmem w)) (hs.2 hi.le)⟩

omit [T2Space N] in
/-- A disc of the edge of a pattern whose inside misses the seams lies in the old edge or in the
sheets. -/
theorem disc_subset_or_subset (h : IsCutLevel p q L) {G : ℂ → N} (hG : IsDiscMap G)
    (hm : MapsTo G (closedBall 0 1) (q b).edge) (hd : Disjoint (G '' ball 0 1) (seam p q)) :
    G '' closedBall 0 1 ⊆ p.edge ∩ (q b).side ∨ G '' closedBall 0 1 ⊆ sheet q := by
  have h1 : IsClosed (p.edge ∩ (q b).side) := h.isClosed_edge.inter (h.isClosed_side b)
  have h2 : IsClosed (sheet q) := (h.isClosed_side false).inter (h.isClosed_side true)
  have hcl : ∀ S, IsClosed S → G '' ball 0 1 ⊆ S → G '' closedBall 0 1 ⊆ S := fun S hS hsub => by
    rintro _ ⟨z, hz, rfl⟩
    exact closure_minimal hsub hS (hG.mem_closure_image_ball (mem_closedBall_zero_iff.1 hz))
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1
    ((convex_ball (0 : ℂ) 1).isPreconnected.image
      G (hG.continuousOn.mono ball_subset_closedBall))) _ _ h1 h2
      (by
        rintro _ ⟨z, hz, rfl⟩
        have hh := hm (ball_subset_closedBall hz)
        rw [h.edge_eq] at hh
        exact hh)
      (eq_empty_iff_forall_notMem.2 fun x hx =>
        disjoint_left.1 hd hx.1 ⟨hx.2.1.1, hx.2.2⟩) with h' | h'
  exacts [Or.inl (hcl _ h1 h'), Or.inr (hcl _ h2 h')]

omit [T2Space N] in
/-- A disc of the old edge on one side free of that side's filled sutures, with seam on its rim, is
free of the old filled sutures. -/
theorem mapsTo_diff_filled (h : IsCutLevel p q L) {G : ℂ → N}
    (hm : MapsTo G (closedBall 0 1) ((p.edge ∩ (q b).side) \ (q b).filled)) :
    MapsTo G (closedBall 0 1) (p.edge \ p.filled) := fun z hz => by
  obtain ⟨⟨he, hs⟩, hF⟩ := hm hz
  refine ⟨he, fun hp => ?_⟩
  by_cases ho : G z ∈ (q !b).side
  · exact disjoint_left.1 h.disjoint_filled_seam hp (mem_sheet hs ho)
  · exact hF ((h.filled_iff b _ ⟨he, hs⟩ ho).2 hp)

/-- A disc free of filled and old sutures holds no whole seam component. -/
theorem not_seam_component_subset_ball (h : IsCutLevel p q L) (hf : IsDiscMap f)
    (hfm : MapsTo f (closedBall 0 1) ((q b).edge \ (q b).filled))
    (hav : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ p.edge → f z ∉ p.sutures) {y : N}
    (hy : y ∈ seam p q) : ¬ connectedComponentIn (seam p q) y ⊆ f '' ball 0 1 := by
  classical
  intro hsub
  have : Nonempty N := ⟨y⟩
  set comps := connectedComponentIn (seam p q) '' seam p q
  have hfin : comps.Finite := finite_image_connectedComponentIn h.isCompact_seam h.hasArcs_seam
  -- each seam circle inside a disc bounds a disc there
  have hdisc : ∀ D : ℂ → N, IsDiscMap D → ∀ y ∈ seam p q,
      connectedComponentIn (seam p q) y ⊆ D '' ball 0 1 →
      ∃ G, IsDiscMap G ∧ G '' closedBall 0 1 ⊆ D '' ball 0 1 ∧
        G '' Metric.sphere 0 1 = connectedComponentIn (seam p q) y := fun D hD y hy hyD => by
    obtain ⟨γ, hγi, hγr⟩ := exists_circle_range_eq h.isCompact_seam h.hasArcs_seam hy
    set Γ : ℂ → N := fun z =>
      if hz : ‖z‖ = 1 then γ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ else y
    have hΓ : ∀ u : Circle, Γ u = γ u := fun u => by
      simp only [Γ, dif_pos (Circle.norm_coe u)]
      rfl
    have hΓr : Γ '' Metric.sphere 0 1 = range γ := by
      ext x
      exact ⟨fun ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, (hΓ _).symm.trans e⟩,
        fun ⟨u, e⟩ => ⟨u, u.2, (hΓ u).trans e⟩⟩
    obtain ⟨G, hG, hGs, hGD⟩ := hD.exists_isDiscMap_of_mapsTo_ball (γ := Γ)
      (continuousOn_iff_continuous_domRestrict.2 (γ.continuous.congr fun u => (hΓ u).symm))
      (fun z hz w hw e => congrArg Subtype.val
        (hγi ((hΓ ⟨z, hz⟩).symm.trans (e.trans (hΓ ⟨w, hw⟩)))))
      (mapsTo_iff_image_subset.2 (hΓr ▸ hγr ▸ hyD))
    exact ⟨G, hG, hGD, hGs.trans (hΓr.trans hγr)⟩
  -- an innermost one
  let P : ℕ → Prop := fun n => ∃ G, IsDiscMap G ∧ G '' closedBall 0 1 ⊆ f '' ball 0 1 ∧
    G '' Metric.sphere 0 1 ∈ comps ∧ {K ∈ comps | K ⊆ G '' ball 0 1}.ncard = n
  have hex : ∃ n, P n := by
    obtain ⟨G, hG, hGf, hGs⟩ := hdisc f hf y hy hsub
    exact ⟨_, G, hG, hGf, hGs ▸ mem_image_of_mem _ hy, rfl⟩
  obtain ⟨G, hG, hGf, hGs, hn⟩ := Nat.find_spec hex
  have hGm : MapsTo G (closedBall 0 1) ((q b).edge \ (q b).filled) := fun z hz => by
    obtain ⟨w, hw, e⟩ := hGf (mem_image_of_mem G hz)
    exact e ▸ hfm (ball_subset_closedBall hw)
  have hGe := hGm.mono_right (sdiff_subset (s := (q b).edge) (t := (q b).filled))
  obtain ⟨y₁, hy₁, hy₁e⟩ := hGs
  have hfree : Disjoint (G '' ball 0 1) (seam p q) := disjoint_left.2 fun x hxG hxs => by
    set K := connectedComponentIn (seam p q) x
    have hKG : Disjoint K (G '' Metric.sphere 0 1) := disjoint_left.2 fun w hwK hwG => by
      rw [← hy₁e] at hwG
      have hxK : x ∈ G '' Metric.sphere 0 1 := by
        rw [← hy₁e, connectedComponentIn_eq hwG, ← connectedComponentIn_eq hwK]
        exact mem_connectedComponentIn hxs
      obtain ⟨u, hu, e⟩ := hxG
      obtain ⟨v, hv, e'⟩ := hxK
      rw [hG.injOn (ball_subset_closedBall hu) (sphere_subset_closedBall hv) (e.trans e'.symm),
        mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at hu
      exact lt_irrefl _ hu
    have hKb : K ⊆ G '' ball 0 1 := by
      refine (hG.subset_or_disjoint_of_disjoint_rim (h.hasPlaneCharts_edge b) hGe
        isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans (h.seam_subset_edge b)) hKG).resolve_right
        fun hd => disjoint_left.1 hd (mem_connectedComponentIn hxs)
          (image_mono ball_subset_closedBall hxG)
    obtain ⟨G', hG', hG'G, hG's⟩ := hdisc G hG x hxs hKb
    refine Nat.find_min hex (m := {K ∈ comps | K ⊆ G' '' ball 0 1}.ncard) ?_
      ⟨G', hG', (hG'G.trans (image_mono ball_subset_closedBall)).trans hGf,
        hG's ▸ mem_image_of_mem _ hxs, rfl⟩
    rw [← hn]
    refine ncard_lt_ncard ⟨fun K' hK' => ⟨hK'.1, hK'.2.trans
      ((image_mono ball_subset_closedBall).trans hG'G)⟩, fun hcon =>
        ?_⟩ (hfin.subset fun _ hK => hK.1)
    obtain ⟨u, hu, e⟩ := (hcon ⟨mem_image_of_mem _ hxs, hKb⟩).2 (mem_connectedComponentIn hxs)
    obtain ⟨v, hv, e'⟩ := hG's.symm.subset (mem_connectedComponentIn hxs)
    rw [hG'.injOn (ball_subset_closedBall hu) (sphere_subset_closedBall hv) (e.trans e'.symm),
      mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at hu
    exact lt_irrefl _ hu
  have hrim : MapsTo G (Metric.sphere 0 1) (seam p q) := mapsTo_iff_image_subset.2
    (hy₁e ▸ connectedComponentIn_subset _ _)
  rcases h.disc_subset_or_subset hG hGe hfree with he | hs
  · exact h.no_trivial_seam G hG (h.mapsTo_diff_filled fun z hz =>
      ⟨he (mem_image_of_mem G hz), (hGm hz).2⟩) hrim
  · obtain ⟨w, hw, hws⟩ := h.sheet_disc G hG (mapsTo_iff_image_subset.2 hs)
      fun z hz => (hrim hz).1
    obtain ⟨v, hv, e⟩ := hGf (mem_image_of_mem G (sphere_subset_closedBall hw))
    exact hav v (ball_subset_closedBall hv) (e ▸ (hrim hw).1) (e ▸ hws)

end Canon.Sutured.IsCutLevel

end
