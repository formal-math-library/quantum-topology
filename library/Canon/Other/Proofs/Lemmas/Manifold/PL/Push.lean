import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.FrontierDisc
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.RimFibres
import Canon.Other.Proofs.Lemmas.Manifold.PL.CutCells
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.RimPush
import Canon.Other.Proofs.Lemmas.Manifold.PL.ThreeManifoldComplex
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Pushing a disc of a polyhedral manifold off itself

A disc of triangles which contains every face on its vertices, lying in the boundary or meeting it
in its rim, has a parallel properly embedded disc: a component of the zero set of any map with
given vertex values which is small and positive on the disc and negative elsewhere. The rim of
the parallel disc stays essential.
-/

open Set Topology
open Canon.TriangleSurface

namespace Canon

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] {K : Geometry.SimplicialComplex ℝ E}

/-- The part of a point on the given vertices, normalised to total weight one. -/
noncomputable def sideProjection (K : Geometry.SimplicialComplex ℝ E) (A : Finset E) (z : E) : E :=
  (∑ a ∈ A, bary K a z)⁻¹ • ∑ a ∈ A, bary K a z • a

/-- The projection to a set of vertices is continuous where the weight on them does not vanish. -/
theorem continuousOn_sideProjection (hK : K.faces.Finite) (A : Finset E) {C : Set E}
    (hC : C ⊆ K.space) (hne : ∀ z ∈ C, ∑ a ∈ A, bary K a z ≠ 0) :
    ContinuousOn (sideProjection K A) C := by
  classical
  have hb : ∀ a, ContinuousOn (bary K a) C := fun a ↦
    ((isPiecewiseAffineOn_vertexMap hK fun y ↦ if y = a then (1 : ℝ) else 0).1.mono hC).congr
      fun z hz ↦ bary_eq_vertexMap a (hC hz)
  exact ((continuousOn_finsetSum A fun a _ ↦ hb a).inv₀ hne).smul
    (continuousOn_finsetSum A fun a _ ↦ (hb a).smul continuousOn_const)

section Order

variable [LinearOrder E]

omit [FiniteDimensional ℝ E] in
/-- A cut point lies in each face that contains both vertices. -/
theorem cutPoint_mem_convexHull {A u : Finset E} {h : E → ℝ} (hA : ∀ a ∈ A, 0 < h a)
    (hB : ∀ b ∈ u, b ∉ A → h b < 0) {p : E × E} (hp : p ∈ grid A u) :
    cutPoint h p ∈ convexHull ℝ (u : Set E) := by
  obtain ⟨g1, g2, g3⟩ := sub_pos_of_mem hA hB hp
  obtain ⟨⟨ha, -⟩, hb, -⟩ := mem_grid.1 hp
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
    (div_pos (neg_pos.2 g2) g3).le (div_pos g1 g3).le (by field_simp; ring)

omit [FiniteDimensional ℝ E] in
/-- A point of the cut through a face is near its projection to the side of small positive
values. -/
theorem sideProjection_spec {A u : Finset E} {h : E → ℝ} {M ε : ℝ} (hu : u ∈ K.faces)
    (hA : ∀ a ∈ A, 0 < h a) (hB : ∀ b ∈ u, b ∉ A → h b < 0)
    (hsmall : ∀ p ∈ grid A u, h p.1 ≤ ε * -h p.2) (hM : ∀ v ∈ u, ‖v‖ ≤ M)
    {X : Finset (E × E)} (hX : X ⊆ grid A u) {w : E × E → ℝ} (hw : ∀ p ∈ X, 0 ≤ w p)
    (hw₁ : ∑ p ∈ X, w p = 1) :
    0 < ∑ a ∈ A, bary K a (∑ p ∈ X, w p • cutPoint h p) ∧
      sideProjection K A (∑ p ∈ X, w p • cutPoint h p) ∈
        convexHull ℝ ((X.image Prod.fst : Finset E) : Set E) ∧
      dist (∑ p ∈ X, w p • cutPoint h p) (sideProjection K A (∑ p ∈ X, w p • cutPoint h p)) ≤
        2 * M * ε := by
  classical
  set z := ∑ p ∈ X, w p • cutPoint h p with hz
  have hb := bary_sum_cutPoint hA hB hu hX hw hw₁
  rw [← hz] at hb
  let α : E × E → ℝ := fun p ↦ -h p.2 / (h p.1 - h p.2)
  let β : E × E → ℝ := fun p ↦ h p.1 / (h p.1 - h p.2)
  have hpos : ∀ p ∈ X, 0 < α p ∧ 0 ≤ β p ∧ α p + β p = 1 ∧ β p ≤ ε := fun p hp ↦ by
    obtain ⟨g1, g2, g3⟩ := sub_pos_of_mem hA hB (hX hp)
    refine ⟨div_pos (neg_pos.2 g2) g3, (div_pos g1 g3).le, by simp only [α, β]; field_simp; ring, ?_⟩
    rw [div_le_iff₀ g3]
    have h1 := hsmall p (hX hp)
    have hε : 0 ≤ ε := le_of_not_gt fun hlt ↦ by nlinarith
    nlinarith
  have hbA : ∀ a ∈ A, bary K a z = ∑ p ∈ X.filter (·.1 = a), w p * α p := fun a ha ↦ by
    rw [hb, vertexWeight, show X.filter (·.2 = a) = ∅ from Finset.filter_eq_empty_iff.2
      fun p hp he ↦ (mem_grid.1 (hX hp)).2.2 (he ▸ ha), Finset.sum_empty, add_zero]
  set l := ∑ p ∈ X, w p * α p with hl
  have hsum : ∑ a ∈ A, bary K a z = l := by
    rw [Finset.sum_congr rfl hbA]
    exact Finset.sum_fiberwise_of_maps_to (fun p hp ↦ (mem_grid.1 (hX hp)).1.2) _
  have hvec : ∑ a ∈ A, bary K a z • a = ∑ p ∈ X, (w p * α p) • p.1 := by
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hbA a ha, Finset.sum_smul],
      ← Finset.sum_fiberwise_of_maps_to (t := A) (fun p hp ↦ (mem_grid.1 (hX hp)).1.2)]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p hp ↦ by
      rw [(Finset.mem_filter.1 hp).2]
  obtain ⟨p₀, hp₀, hwp₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw₁ ▸ one_ne_zero :
    ∑ p ∈ X, w p ≠ 0)
  have hlpos : 0 < l := Finset.sum_pos' (fun p hp ↦ mul_nonneg (hw p hp) (hpos p hp).1.le)
    ⟨p₀, hp₀, mul_pos (lt_of_le_of_ne (hw p₀ hp₀) (Ne.symm hwp₀)) (hpos p₀ hp₀).1⟩
  have hπ : sideProjection K A z = ∑ p ∈ X, (l⁻¹ * (w p * α p)) • p.1 := by
    rw [sideProjection, hsum, hvec, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul]
  have hrest : ∑ p ∈ X, w p * β p = 1 - l := by
    rw [eq_sub_iff_add_eq, hl, ← Finset.sum_add_distrib, ← hw₁]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [← mul_add, add_comm, (hpos p hp).2.2.1, mul_one]
  have hle : 1 - l ≤ ε := by
    rw [← hrest, ← one_mul ε, ← hw₁, Finset.sum_mul]
    exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hpos p hp).2.2.2 (hw p hp)
  have hnn : 0 ≤ 1 - l := hrest ▸ Finset.sum_nonneg fun p hp ↦ mul_nonneg (hw p hp) (hpos p hp).2.1
  refine ⟨hsum ▸ hlpos, ?_, ?_⟩
  · rw [hπ]
    refine (convex_convexHull ℝ _).sum_mem (fun p hp ↦
      mul_nonneg (inv_nonneg.2 hlpos.le) (mul_nonneg (hw p hp) (hpos p hp).1.le)) ?_
      fun p hp ↦ subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))
    rw [← Finset.mul_sum, ← hl, inv_mul_cancel₀ hlpos.ne']
  · have hdiff : z - sideProjection K A z =
        ∑ p ∈ X, (w p * β p) • p.2 - (l⁻¹ * (1 - l)) • ∑ p ∈ X, (w p * α p) • p.1 := by
      rw [hπ, hz]
      simp only [cutPoint, smul_add, Finset.sum_add_distrib, smul_smul, Finset.smul_sum]
      rw [show l⁻¹ * (1 - l) = l⁻¹ - 1 by field_simp]
      simp only [sub_mul, one_mul, sub_smul, Finset.sum_sub_distrib, α, β]
      abel
    have hMu : ∀ p ∈ X, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M := fun p hp ↦
      ⟨hM _ (mem_grid.1 (hX hp)).1.1, hM _ (mem_grid.1 (hX hp)).2.1⟩
    have h1 : ‖∑ p ∈ X, (w p * β p) • p.2‖ ≤ (1 - l) * M := by
      refine (norm_sum_le _ _).trans ?_
      rw [← hrest, Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw p hp) (hpos p hp).2.1)]
      exact mul_le_mul_of_nonneg_left (hMu p hp).2 (mul_nonneg (hw p hp) (hpos p hp).2.1)
    have h2 : ‖∑ p ∈ X, (w p * α p) • p.1‖ ≤ l * M := by
      refine (norm_sum_le _ _).trans ?_
      rw [hl, Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw p hp) (hpos p hp).1.le)]
      exact mul_le_mul_of_nonneg_left (hMu p hp).1 (mul_nonneg (hw p hp) (hpos p hp).1.le)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMu p₀ hp₀).1
    rw [dist_eq_norm, hdiff]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hlpos.le) hnn)]
    have h3 : l⁻¹ * (1 - l) * ‖∑ p ∈ X, (w p * α p) • p.1‖ ≤ (1 - l) * M := by
      refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.2 hlpos.le) hnn)).trans_eq ?_
      field_simp
    nlinarith

/-- The parallel disc, with an ordering of the vertices fixing the diagonals. -/
theorem exists_pushed_disc_of_order (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    {T : Finset (Finset E)} (hT : IsDisc T) (hTK : ∀ t ∈ T, t ∈ K.faces)
    (hfull : ∀ s ∈ K.faces, s ⊆ vertices T → ∃ t ∈ T, s ⊆ t)
    (hbd : (∀ s ∈ simplices T,
        convexHull ℝ (s : Set E) ⊆ plBoundary 3 K.space ↔ s ∈ simplices (boundary T)) ∨
      ∀ t ∈ T, convexHull ℝ (t : Set E) ⊆ plBoundary 3 K.space)
    {R : Set E} (hR : ∃ U, IsOpen U ∧ R = plBoundary 3 K.space ∩ U) (ρ : C(R, Y))
    (hρ : IsEssential R ρ (⋃ e ∈ boundary T, convexHull ℝ (e : Set E))) :
    ∃ ε > (0 : ℝ), ∀ h : E → ℝ, (∀ a ∈ vertices T, 0 < h a) →
      (∀ b, {b} ∈ K.faces → b ∉ vertices T → h b < 0) →
      (∀ a ∈ vertices T, ∀ b, {b} ∈ K.faces → b ∉ vertices T → h a < ε * |h b|) →
      ∃ j, IsPLDiscIn K.space R j ∧ IsEssential R ρ (j '' plSphere 1) ∧
        ∃ U, IsOpen U ∧ j '' plBall 2 = U ∩ {x | x ∈ K.space ∧ vertexMap K h x = 0} := by
  classical
  obtain ⟨U, hU, hRU⟩ := hR
  set B := boundary T with hB'
  set A := vertices T with hA'
  set Q := topFaces hK 3 with hQ'
  have hQ := isThreeManifoldComplex_topFaces hK hX
  have hQK : ∀ q ∈ Q, q ∈ K.faces := fun q hq ↦ ((mem_topFaces hK).1 hq).1
  have hsimp : ∀ {s : Finset E}, s ∈ simplices Q ↔ s ∈ K.faces := fun {s} ↦ by
    rw [hQ', simplices_topFaces hK hX, hK.mem_toFinset]
  -- boundary faces
  have hpoint : ∀ {s : Finset E} {x : E}, s ∈ K.faces → x ∈ openFace s →
      (x ∈ plBoundary 3 K.space ↔ IsBoundaryFace Q s) := fun {s x} hs hx ↦ by
    obtain ⟨U', f, hf, hxU⟩ := hX x (openFace_subset_space hs hx)
    exact mem_plBoundary_iff_isBoundaryFace hK hf hs hx hxU
  have hface : ∀ {s : Finset E}, s ∈ K.faces →
      (convexHull ℝ (s : Set E) ⊆ plBoundary 3 K.space ↔ IsBoundaryFace Q s) := by
    refine fun {s} hs ↦ ⟨fun h ↦ ?_, fun hb x hx ↦ ?_⟩
    · obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
      exact (hpoint hs hx).1 (h (openFace_subset_convexHull s hx))
    · obtain ⟨r, hrs, hr, hxr⟩ := exists_mem_openFace hx
      obtain ⟨u, hu, hsu, hd⟩ := hb
      exact (hpoint (K.down_closed hs hrs hr) hxr).2 ⟨u, hu, hrs.trans hsu, hd⟩
  have hTQ : ∀ t ∈ T, t ∈ simplices Q := fun t ht ↦ hsimp.2 (hTK t ht)
  have hfullQ : ∀ s ∈ simplices Q, s ⊆ vertices T → ∃ t ∈ T, s ⊆ t := fun s hs ↦
    hfull s (hsimp.1 hs)
  have hsimpT : ∀ {s : Finset E}, s ∈ simplices T → s ∈ K.faces := fun {s} hs ↦ by
    obtain ⟨hne, t, ht, hst⟩ := mem_simplices.1 hs
    exact K.down_closed (hTK t ht) hst hne
  have hbdQ : (∀ c ∈ simplices T, IsBoundaryFace Q c ↔ c ∈ simplices (boundary T)) ∨
      ∀ t ∈ T, degree Q t = 1 := by
    refine hbd.imp (fun h c hc ↦ (hface (hsimpT hc)).symm.trans (h c hc)) fun h t ht ↦ ?_
    obtain ⟨u, hu, htu, hd⟩ := (hface (hTK t ht)).1 (h t ht)
    rwa [Finset.eq_of_subset_of_card_le htu (by rw [hu, hT.card_eq t ht])]
  have hBK : ∀ e ∈ B, e ∈ K.faces ∧ e.card = 2 := fun e he ↦ by
    obtain ⟨hc, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
    exact ⟨K.down_closed (hTK t ht) het (Finset.card_pos.1 (by omega)), hc⟩
  -- the size of the weights
  obtain ⟨hSR, -⟩ := id hρ
  have hcompact : IsCompact (⋃ e ∈ B, convexHull ℝ (e : Set E)) :=
    B.isCompact_biUnion fun e _ ↦ e.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨δ, hδ, hthick⟩ := hcompact.exists_thickening_subset_open hU
    fun x hx ↦ (hRU.subset (hSR hx)).2
  set M := ∑ v ∈ hK.toFinset.biUnion id, ‖v‖ with hM'
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun v _ ↦ norm_nonneg v
  have hM : ∀ {u : Finset E}, u ∈ K.faces → ∀ v ∈ u, ‖v‖ ≤ M := fun {u} hu v hv ↦
    Finset.single_le_sum (f := fun v ↦ ‖v‖) (fun v _ ↦ norm_nonneg v)
      (Finset.mem_biUnion.2 ⟨u, hK.mem_toFinset.2 hu, hv⟩)
  refine ⟨δ / (2 * M + 1), by positivity, fun h hA hneg hsmall ↦ ?_⟩
  set ε := δ / (2 * M + 1) with hε
  have hεδ : 2 * M * ε < δ := by
    have hεpos : 0 < ε := by positivity
    have : (2 * M + 1) * ε = δ := by rw [hε]; field_simp
    nlinarith
  have hB : ∀ {u : Finset E}, u ∈ K.faces → ∀ b ∈ u, b ∉ A → h b < 0 := fun {u} hu b hb ↦
    hneg b (K.down_closed hu (Finset.singleton_subset_iff.2 hb) (Finset.singleton_nonempty b))
  have hBQ : ∀ q ∈ Q, ∀ b ∈ q, b ∉ A → h b < 0 := fun q hq ↦ hB (hQK q hq)
  obtain ⟨D, hsat, hD, hfstB, huniq⟩ := exists_isDisc_frontier hQ hT hTQ hfullQ hbdQ
  set S := frontier Q A with hS'
  have hDS : ∀ {Z}, Z ∈ D → ∃ q ∈ Q, Z ∈ cells A q := fun hZ ↦ mem_frontier.1 (hsat.1 hZ)
  obtain ⟨j, hj, hjrim⟩ := hD.exists_bijOn_plBall (g := cutPoint h)
    (fun Z hZ ↦ by
      obtain ⟨q, hq, hZq⟩ := hDS hZ
      exact affineIndependent_cutPoint hA (hBQ q hq) (hQK q hq) hZq)
    fun Z hZ Z' hZ' ↦ cutPoint_inter hA hBQ hQK (hsat.1 hZ) (hsat.1 hZ')
  set rim := ⋃ X ∈ boundary D, convexHull ℝ (cutPoint h '' ↑X) with hrim'
  have himg : j '' plBall 2 = ⋃ Z ∈ D, convexHull ℝ (cutPoint h '' ↑Z) := hj.bijOn.image_eq
  -- the edges of the rim
  have hedge : ∀ {X}, X ∈ boundary D → ∃ u, u ∈ K.faces ∧ degree Q u = 1 ∧ u.card = 3 ∧
      X = grid A u ∧ X.image Prod.fst = u ∩ A := fun {X} hX' ↦ by
    obtain ⟨u, hu, hm, hd, rfl⟩ :=
      (mem_boundary_frontier hQ.card_eq).1 (hsat.mem_boundary_iff.1 hX').1
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < (Q.filter (u ⊆ ·)).card by
      rw [← degree, hd]; simp)
    obtain ⟨hq, huq⟩ := Finset.mem_filter.1 hq
    exact ⟨u, K.down_closed (hQK q hq) huq (Finset.card_pos.1 (by omega)), hd, hu, rfl,
      Finset.product_image_fst hm.2⟩
  have hproj : ∀ {X}, X ∈ boundary D → ∀ z ∈ convexHull ℝ (cutPoint h '' ↑X),
      z ∈ plBoundary 3 K.space ∧ 0 < ∑ a ∈ A, bary K a z ∧
      sideProjection K A z ∈ convexHull ℝ ((X.image Prod.fst : Finset E) : Set E) ∧
      segment ℝ z (sideProjection K A z) ⊆ R := by
    intro X hX' z hz
    obtain ⟨u, huK, hd, hu, rfl, hfst⟩ := hedge hX'
    obtain ⟨-, Z, hZ, hXZ⟩ := mem_edges.1 (boundary_subset_edges hX')
    obtain ⟨q, hq, hZq⟩ := hDS hZ
    obtain ⟨w, hw, hw₁, rfl⟩ := exists_cutPoint_weights hA (hBQ q hq) (hQK q hq) hZq hXZ hz
    obtain ⟨hl, hmem, hdist⟩ := sideProjection_spec huK hA (hB huK) (ε := ε)
      (fun p hp ↦ by
        obtain ⟨⟨-, hpA⟩, hp2, hp2'⟩ := mem_grid.1 hp
        have := hsmall p.1 hpA p.2 (K.down_closed huK (Finset.singleton_subset_iff.2 hp2)
          (Finset.singleton_nonempty _)) hp2'
        rw [abs_of_neg (hB huK _ hp2 hp2')] at this
        exact this.le)
      (hM huK) subset_rfl hw hw₁
    have hub : convexHull ℝ (u : Set E) ⊆ plBoundary 3 K.space :=
      (hface huK).2 ⟨u, hu, subset_rfl, hd⟩
    have hzu : ∑ p ∈ grid A u, w p • cutPoint h p ∈ convexHull ℝ (u : Set E) :=
      (convex_convexHull ℝ _).sum_mem hw hw₁ fun p hp ↦ cutPoint_mem_convexHull hA (hB huK) hp
    have hπu : sideProjection K A (∑ p ∈ grid A u, w p • cutPoint h p) ∈
        convexHull ℝ (u : Set E) :=
      convexHull_mono (Finset.coe_subset.2 (hfst ▸ Finset.inter_subset_left)) hmem
    obtain ⟨e, he, hsub⟩ := hfstB _ hX'
    have hπS : sideProjection K A (∑ p ∈ grid A u, w p • cutPoint h p) ∈
        ⋃ e ∈ B, convexHull ℝ (e : Set E) :=
      mem_iUnion₂.2 ⟨e, he, convexHull_mono (Finset.coe_subset.2 hsub) hmem⟩
    refine ⟨hub hzu, hl, hmem, fun y hy ↦ hRU ▸ ⟨hub ((convex_convexHull ℝ _).segment_subset
      hzu hπu hy), hthick ?_⟩⟩
    refine Metric.mem_thickening_iff.2 ⟨_, hπS, lt_of_le_of_lt ?_ hεδ⟩
    refine le_trans ?_ hdist
    have := dist_add_dist_of_mem_segment hy
    linarith [dist_nonneg (x := ∑ p ∈ grid A u, w p • cutPoint h p) (y := y)]
  have hrimR : rim ⊆ R := fun z hz ↦ by
    obtain ⟨X, hX', hzX⟩ := mem_iUnion₂.1 hz
    exact (hproj hX' z hzX).2.2.2 (left_mem_segment ℝ _ _)
  have hspace : ∀ z ∈ j '' plBall 2, z ∈ K.space ∧ vertexMap K h z = 0 := fun z hz ↦ by
    rw [himg] at hz
    obtain ⟨Z, hZ, hzZ⟩ := mem_iUnion₂.1 hz
    obtain ⟨q, hq, hZq⟩ := hDS hZ
    exact vertexMap_eq_zero_of_mem hA (hBQ q hq) (hQK q hq) hZq hzZ
  refine ⟨j, ⟨hj.isPiecewiseAffineOn, hj.bijOn.injOn, fun x hx ↦
    (hspace _ (mem_image_of_mem j hx)).1, subset_antisymm ?_ ?_, hjrim ▸ hrimR⟩, ?_, ?_⟩
  · -- boundary points of the disc lie on its rim
    rintro z ⟨hz, hzb⟩
    rw [hjrim]
    rw [himg] at hz
    obtain ⟨Z, hZ, hzZ⟩ := mem_iUnion₂.1 hz
    obtain ⟨q, hq, hZq⟩ := hDS hZ
    obtain ⟨w, hw, hw₁, rfl⟩ := exists_cutPoint_weights hA (hBQ q hq) (hQK q hq) hZq subset_rfl hzZ
    set X := Z.filter (0 < w ·) with hX'
    have hXg : X ⊆ grid A q := (Finset.filter_subset _ _).trans (mem_cells hZq).1
    have hout : ∀ p ∈ Z, p ∉ X → w p = 0 := fun p hp hp' ↦
      le_antisymm (not_lt.1 fun hlt ↦ hp' (Finset.mem_filter.2 ⟨hp, hlt⟩)) (hw p hp)
    have hX1 : ∑ p ∈ X, w p = 1 := by rw [Finset.sum_subset (Finset.filter_subset _ _) hout, hw₁]
    have hopen := mem_openFace_coords hA (hBQ q hq) hXg (fun p hp ↦ (Finset.mem_filter.1 hp).2) hX1
    rw [Finset.sum_subset (Finset.filter_subset _ _) fun p hp hp' ↦ by
      rw [hout p hp hp', zero_smul]] at hopen
    have hXne : X.Nonempty := Finset.nonempty_of_sum_ne_zero (hX1 ▸ one_ne_zero)
    have hcq : coords X ⊆ q := fun v hv ↦ by
      rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      exacts [(mem_grid.1 (hXg hp)).1.1, (mem_grid.1 (hXg hp)).2.1]
    obtain ⟨p, hp⟩ := hXne
    have hcf : coords X ∈ K.faces := K.down_closed (hQK q hq) hcq
      ⟨p.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)⟩
    obtain ⟨u, hu, hsu, hd⟩ := (hpoint hcf hopen).1 hzb
    have hXu : X ⊆ grid A u := fun r hr ↦ mem_grid.2
      ⟨⟨hsu (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr)), (mem_grid.1 (hXg hr)).1.2⟩,
        hsu (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)), (mem_grid.1 (hXg hr)).2.2⟩
    have hm : IsMixed A u := Finset.nonempty_product.1 ⟨p, hXu hp⟩
    have hub : grid A u ∈ boundary S :=
      (mem_boundary_frontier hQ.card_eq).2 ⟨u, hu, hm, hd, rfl⟩
    obtain ⟨hc, Z', hZ', hsub⟩ := mem_edges.1 (boundary_subset_edges hub)
    have hZ'D : Z' ∈ D := hsat.2 Z' hZ' p (hsub (hXu hp))
      (mem_vertices.2 ⟨Z, hZ, (Finset.mem_filter.1 hp).1⟩)
    refine mem_iUnion₂.2 ⟨grid A u,
      hsat.mem_boundary_iff.2 ⟨hub, mem_edges.2 ⟨hc, Z', hZ'D, hsub⟩⟩, ?_⟩
    rw [← Finset.sum_subset (Finset.filter_subset (0 < w ·) Z) fun p hp hp' ↦ by
      rw [hout p hp hp', zero_smul]]
    exact (convex_convexHull ℝ _).sum_mem (fun r hr ↦ (Finset.mem_filter.1 hr).2.le) hX1
      fun r hr ↦ subset_convexHull ℝ _ ⟨r, hXu hr, rfl⟩
  · intro z hz
    refine ⟨image_mono (fun x hx ↦ hx.1) hz, ?_⟩
    rw [hjrim] at hz
    obtain ⟨X, hX', hzX⟩ := mem_iUnion₂.1 hz
    exact (hproj hX' z hzX).1
  · -- the rim stays essential
    rw [hjrim]
    set π := sideProjection K A with hπ
    let P : E → E := fun a ↦ if ha : ∃ p ∈ vertices (boundary D), p.1 = a then
      cutPoint h ha.choose else a
    let W : Finset E → Set E := fun e ↦ rim ∩ π ⁻¹' convexHull ℝ (e : Set E)
    have hBat : ∀ a, (B.filter (a ∈ ·)).card ≤ 2 := fun a ↦ by
      rw [hT.card_boundary_at a]
      split_ifs <;> norm_num
    have hBne : B.Nonempty := hT.boundary_nonempty
    have hsegW : ∀ {X}, X ∈ boundary D → ∀ e : Finset E, X.image Prod.fst ⊆ e → ∀ p ∈ X, ∀ p' ∈ X,
        JoinedIn (W e) (cutPoint h p) (cutPoint h p') := fun {X} hX' e he p hp p' hp' ↦ by
      refine JoinedIn.of_segment_subset fun z hz ↦ ?_
      have hzX : z ∈ convexHull ℝ (cutPoint h '' ↑X) := (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (mem_image_of_mem (cutPoint h) (show p ∈ (X : Set (E × E)) from hp)))
        (subset_convexHull ℝ _ (mem_image_of_mem (cutPoint h) (show p' ∈ (X : Set (E × E)) from hp'))) hz
      exact ⟨mem_iUnion₂.2 ⟨X, hX', hzX⟩,
        convexHull_mono (Finset.coe_subset.2 he) (hproj hX' z hzX).2.2.1⟩
    have hfibre : ∀ e : Finset E, ∀ p ∈ vertices (boundary D), ∀ p', p.1 ∈ e →
        Relation.ReflTransGen (FibreAdj D Prod.fst) p p' →
        JoinedIn (W e) (cutPoint h p) (cutPoint h p') ∧ p'.1 = p.1 := by
      intro e p hp p' hpe hpp
      induction hpp with
      | refl =>
        obtain ⟨X, hX', hpX⟩ := mem_vertices.1 hp
        refine ⟨JoinedIn.refl ?_, rfl⟩
        have hz : cutPoint h p ∈ convexHull ℝ (cutPoint h '' ↑X) :=
          subset_convexHull ℝ _ ⟨p, hpX, rfl⟩
        refine ⟨mem_iUnion₂.2 ⟨X, hX', hz⟩, ?_⟩
        obtain ⟨u, huK, -, -, rfl, -⟩ := hedge hX'
        obtain ⟨-, hmem, -⟩ := sideProjection_spec (ε := ε) huK hA (hB huK)
          (fun r hr ↦ by
            obtain ⟨⟨-, hrA⟩, hr2, hr2'⟩ := mem_grid.1 hr
            have := hsmall r.1 hrA r.2 (K.down_closed huK (Finset.singleton_subset_iff.2 hr2)
              (Finset.singleton_nonempty _)) hr2'
            rw [abs_of_neg (hB huK _ hr2 hr2')] at this
            exact this.le)
          (hM huK) (Finset.singleton_subset_iff.2 hpX) (w := fun _ ↦ 1) (by simp) (by simp)
        rw [Finset.image_singleton, Finset.sum_singleton, one_smul, Finset.coe_singleton,
          convexHull_singleton, mem_singleton_iff] at hmem
        show sideProjection K A (cutPoint h p) ∈ convexHull ℝ (e : Set E)
        rw [hmem]
        exact subset_convexHull ℝ _ hpe
      | @tail r r' _ hrr ih =>
        obtain ⟨ihj, ihe⟩ := ih
        refine ⟨ihj.trans (hsegW hrr.1 e ?_ r (by simp) r' (by simp)), hrr.2.symm.trans ihe⟩
        rw [Finset.image_insert, Finset.image_singleton]
        simp [← hrr.2, ihe, hpe]
    have hW : ∀ e ∈ B, ∀ a ∈ e, ∀ b ∈ e, a ≠ b → JoinedIn (W e) (P a) (P b) := by
      intro e he a ha b hb _
      obtain ⟨X, hX', hXe⟩ := (huniq e he).exists
      have hend : ∀ c ∈ e, ∃ p ∈ X, p.1 = c ∧ JoinedIn (W e) (P c) (cutPoint h p) := by
        intro c hc
        rw [← hXe] at hc
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
        have hpv : p ∈ vertices (boundary D) := mem_vertices.2 ⟨X, hX', hp⟩
        have hex : ∃ r ∈ vertices (boundary D), r.1 = p.1 := ⟨p, hpv, rfl⟩
        refine ⟨p, hp, rfl, ?_⟩
        simp only [P, dif_pos hex]
        obtain ⟨hrv, hr1⟩ := hex.choose_spec
        refine (hfibre e _ hrv p (by rw [hr1, ← hXe]; exact Finset.mem_image_of_mem _ hp) ?_).1
        exact hD.reflTransGen_fibreAdj Prod.fst (fun e he ↦ (hBK e he).2) hBat hBne hfstB huniq
          hrv hpv hr1
      obtain ⟨p, hp, -, hpa⟩ := hend a ha
      obtain ⟨p', hp', -, hpb⟩ := hend b hb
      exact (hpa.trans (hsegW hX' e hXe.le p hp p' hp')).trans hpb.symm
    obtain ⟨G, hGc, hG⟩ := exists_continuousOn_graph hK hBK W P hW
    refine IsEssential.of_projection hρ (π := π) (G := G) ?_ ?_ hGc ?_ ?_ ?_
    · refine continuousOn_sideProjection hK A (fun z hz ↦ ?_) fun z hz ↦ ?_
      · exact (hRU.subset (hrimR hz)).1.1
      · obtain ⟨X, hX', hzX⟩ := mem_iUnion₂.1 hz
        exact (hproj hX' z hzX).2.1.ne'
    · intro z hz
      obtain ⟨X, hX', hzX⟩ := mem_iUnion₂.1 hz
      obtain ⟨e, he, hsub⟩ := hfstB X hX'
      exact mem_iUnion₂.2 ⟨e, he, convexHull_mono (Finset.coe_subset.2 hsub)
        (hproj hX' z hzX).2.2.1⟩
    · intro x hx
      obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
      exact (hG e he hxe).1
    · intro x hx
      obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
      exact fun y hy ↦ mem_iUnion₂.2
        ⟨e, he, (convex_convexHull ℝ _).segment_subset hxe (hG e he hxe).2 hy⟩
    · intro z hz
      obtain ⟨X, hX', hzX⟩ := mem_iUnion₂.1 hz
      exact (hproj hX' z hzX).2.2.2
  · -- the other components are a closed set off the disc
    refine ⟨(⋃ Z ∈ S \ D, convexHull ℝ (cutPoint h '' ↑Z))ᶜ, ?_, subset_antisymm ?_ ?_⟩
    · exact ((S \ D).finite_toSet.isClosed_biUnion fun Z _ ↦
        (Z.finite_toSet.image _).isClosed_convexHull ℝ).isOpen_compl
    · intro z hz
      refine ⟨fun hzo ↦ ?_, hspace z hz⟩
      rw [himg] at hz
      obtain ⟨Z, hZ, hzZ⟩ := mem_iUnion₂.1 hz
      obtain ⟨Z', hZ', hzZ'⟩ := mem_iUnion₂.1 hzo
      obtain ⟨hZ'S, hZ'D⟩ := Finset.mem_sdiff.1 hZ'
      obtain ⟨p, hp⟩ := Set.Nonempty.of_image (convexHull_nonempty_iff.1
        ⟨z, cutPoint_inter hA hBQ hQK (hsat.1 hZ) hZ'S ⟨hzZ, hzZ'⟩⟩)
      obtain ⟨hp1, hp2⟩ := Finset.mem_inter.1 hp
      exact hZ'D (hsat.2 Z' hZ'S p hp2 (mem_vertices.2 ⟨Z, hZ, hp1⟩))
    · rintro z ⟨hzo, hz, hz0⟩
      rw [himg]
      obtain ⟨Z, hZ, hzZ⟩ := exists_cell_of_eq_zero hQ.card_eq
        (fun s hs ↦ exists_topFace_superset hK hX hs) hA hBQ hz hz0
      exact mem_iUnion₂.2 ⟨Z, by_contra fun hZD ↦ hzo (mem_iUnion₂.2
        ⟨Z, Finset.mem_sdiff.2 ⟨hZ, hZD⟩, hzZ⟩), hzZ⟩

end Order

variable [hdec : DecidableEq E]

/-- A disc of triangles which contains every face on its vertices, in the boundary or meeting it in
its rim, with an essential rim in an open part `R` of the boundary, has parallel discs: for all
vertex values that are positive and small on it and negative elsewhere, a component of the zero set
is a properly embedded disc with essential rim in `R`. -/
theorem exists_pushed_disc (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    {T : Finset (Finset E)} (hT : IsDisc T) (hTK : ∀ t ∈ T, t ∈ K.faces)
    (hfull : ∀ s ∈ K.faces, s ⊆ vertices T → ∃ t ∈ T, s ⊆ t)
    (hbd : (∀ s ∈ simplices T,
        convexHull ℝ (s : Set E) ⊆ plBoundary 3 K.space ↔ s ∈ simplices (boundary T)) ∨
      ∀ t ∈ T, convexHull ℝ (t : Set E) ⊆ plBoundary 3 K.space)
    {R : Set E} (hR : ∃ U, IsOpen U ∧ R = plBoundary 3 K.space ∩ U) (ρ : C(R, Y))
    (hρ : IsEssential R ρ (⋃ e ∈ boundary T, convexHull ℝ (e : Set E))) :
    ∃ ε > (0 : ℝ), ∀ h : E → ℝ, (∀ a ∈ vertices T, 0 < h a) →
      (∀ b, {b} ∈ K.faces → b ∉ vertices T → h b < 0) →
      (∀ a ∈ vertices T, ∀ b, {b} ∈ K.faces → b ∉ vertices T → h a < ε * |h b|) →
      ∃ j, IsPLDiscIn K.space R j ∧ IsEssential R ρ (j '' plSphere 1) ∧
        ∃ U, IsOpen U ∧ j '' plBall 2 = U ∩ {x | x ∈ K.space ∧ vertexMap K h x = 0} := by
  classical
  let : LinearOrder E := linearOrderOfSTO WellOrderingRel
  obtain rfl : hdec = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  exact exists_pushed_disc_of_order hK hX hT hTK hfull hbd hR ρ hρ

end Canon
