/-
Piecewise linear maps of a triangulated surface from arcs and discs.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Discs
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.PAMap
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.PolygonPath

/-!
# Gluing piecewise linear maps over the triangles of a surface

Polygonal arcs for the edges of a triangulated surface and discs between them for its triangles are
the images of the edges and the triangles under a piecewise linear embedding.

## Main results

* `PL.exists_glued_map`
-/

open Set Metric Topology Geometry Canon
open Jordan (IsArc)
open NormalSurfaces.Conjugacy

namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}

/-- Piecewise affine maps of finitely many closed sets that agree on the intersections fit
together. -/
theorem exists_isPiecewiseAffineOn_glue {ι : Type*} [Finite ι] {s : ι → Set E} {φ : ι → E → F}
    (hs : ∀ i, IsClosed (s i)) (hφ : ∀ i, IsPiecewiseAffineOn (φ i) (s i))
    (h : ∀ i j, EqOn (φ i) (φ j) (s i ∩ s j)) :
    ∃ f, IsPiecewiseAffineOn f (⋃ i, s i) ∧ ∀ i, EqOn f (φ i) (s i) := by
  classical
  let f : E → F := fun y => if h : ∃ i, y ∈ s i then φ h.choose y else 0
  have hf : ∀ i, EqOn f (φ i) (s i) := fun i y hy => by
    have hy' : ∃ i, y ∈ s i := ⟨i, hy⟩
    simp only [f, dif_pos hy']
    exact h _ i ⟨hy'.choose_spec, hy⟩
  exact ⟨f, isPiecewiseAffineOn_of_finite_cover hs subset_rfl fun i =>
    ((hφ i).mono inter_subset_right).congr fun x hx => hf i hx.2, hf⟩

/-- A polygonal arc is the image of a segment under a piecewise affine map. -/
theorem exists_bijOn_segment [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hL : L.faces.Finite)
    {a b : E} {p q : F} (hab : a ≠ b) {A : Set F} (hA : IsArc A p q) (hs : InSegments L A) :
    ∃ φ, IsPiecewiseAffineBijOn φ (segment ℝ a b) A ∧ φ a = p ∧ φ b = q := by
  obtain ⟨S, hS, hAS⟩ := hs
  obtain ⟨K', hK', -, hseg⟩ := exists_subdivision_edges hL S hS
  obtain ⟨γ, hγ, hi, rfl, rfl, rfl⟩ := hA
  obtain ⟨P, hP, hP0, hP1⟩ := exists_bijOn_Icc hK' zero_lt_one hγ hi
    (hAS.trans (iUnion₂_subset hseg))
  obtain ⟨δ, hδ, hδi, hδs, hδ0, hδ1⟩ := Jordan.isArc_segment hab
  obtain ⟨R, hR, hR0, hR1⟩ := exists_affine_piece zero_lt_one hδ hδi hδs.le
  obtain ⟨Q, hQ, hinv⟩ := Ends.exists_symm (ι := Unit) (C := fun _ => Icc (0 : ℝ) 1)
    (fun _ => convex_Icc 0 1) (fun _ => isCompact_Icc) (iUnion_const _).symm
    (IsPiecewiseAffineBijOn.of_affine R hR)
  refine ⟨P ∘ Q, hP.comp (hδs ▸ hQ), ?_, ?_⟩
  · rw [Function.comp_apply, ← hδ0, ← hR0, hinv.1 (left_mem_Icc.2 zero_le_one), hP0]
  · rw [Function.comp_apply, ← hδ1, ← hR1, hinv.1 (right_mem_Icc.2 zero_le_one), hP1]

/-- The common points of two different edges, or of two different triangles, are no inner points. -/
theorem notMem_openFace_of_ne {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hst : s ≠ t) (h : s.card = t.card) {x : E} (hx : x ∈ convexHull ℝ (t : Set E)) :
    x ∉ openFace s := fun hxs =>
  hst (Finset.eq_of_subset_of_card_le (face_subset_of_mem hs ht hxs hx) h.ge)

/-- A point of an edge that is no inner point is an end. -/
theorem mem_of_notMem_openFace {e : Finset E} (he : e.card = 2) {x : E}
    (hx : x ∈ convexHull ℝ (e : Set E)) (hx' : x ∉ openFace e) : x ∈ e := by
  obtain ⟨s, hse, hs, hxs⟩ := exists_mem_openFace hx
  have hlt := Finset.card_lt_card (hse.ssubset_of_ne fun h => hx' (h ▸ hxs))
  have := hs.card_pos
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show s.card = 1 by omega)
  rw [openFace_singleton, mem_singleton_iff] at hxs
  exact hxs ▸ hse (Finset.mem_singleton_self v)

/-- The common points of two edges are ends. -/
theorem mem_of_mem_edges {hK : K.faces.Finite} {e e' : topFaces hK 1} (hne : e ≠ e') {x : E}
    (hx : x ∈ convexHull ℝ (e.1 : Set E)) (hx' : x ∈ convexHull ℝ (e'.1 : Set E)) : x ∈ e.1 := by
  obtain ⟨he, he2⟩ := (mem_topFaces hK).1 e.2
  obtain ⟨he', he2'⟩ := (mem_topFaces hK).1 e'.2
  exact mem_of_notMem_openFace he2 hx (notMem_openFace_of_ne he he'
    (fun h => hne (Subtype.ext h)) (he2.trans he2'.symm) hx')

/-- A point of a triangle that is no inner point lies on an edge of it. -/
theorem exists_edge_of_notMem_openFace {t : Finset E} (ht : t.card = 3) {x : E}
    (hx : x ∈ convexHull ℝ (t : Set E)) (hx' : x ∉ openFace t) :
    ∃ e ⊆ t, e.card = 2 ∧ x ∈ convexHull ℝ (e : Set E) := by
  obtain ⟨s, hst, hs, hxs⟩ := exists_mem_openFace hx
  have hlt := Finset.card_lt_card (hst.ssubset_of_ne fun h => hx' (h ▸ hxs))
  obtain ⟨e, hse, het, he⟩ := Finset.exists_subsuperset_card_eq hst (n := 2) (by omega) (by omega)
  exact ⟨e, het, he, convexHull_mono (Finset.coe_subset.2 hse) (openFace_subset_convexHull s hxs)⟩

/-- Arcs that meet in ends only are the images of the edges under an injective piecewise affine map
of the union of the edges. -/
theorem exists_skeleton_map (hK : K.faces.Finite) {p : E → F} {A : Finset E → Set F}
    {φ : topFaces hK 1 → E → F}
    (hφ : ∀ e, IsPiecewiseAffineBijOn (φ e) (convexHull ℝ (e.1 : Set E)) (A e))
    (hφv : ∀ e, ∀ v ∈ e.1, φ e v = p v)
    (hAA : ∀ e ∈ topFaces hK 1, ∀ e' ∈ topFaces hK 1, e ≠ e' → A e ∩ A e' ⊆ p '' (e ∩ e')) :
    ∃ ψ, IsPiecewiseAffineOn ψ (⋃ e : topFaces hK 1, convexHull ℝ (e.1 : Set E)) ∧
      InjOn ψ (⋃ e : topFaces hK 1, convexHull ℝ (e.1 : Set E)) ∧
      ∀ e, EqOn ψ (φ e) (convexHull ℝ (e.1 : Set E)) := by
  obtain ⟨ψ, hψ, hψe⟩ := exists_isPiecewiseAffineOn_glue
    (fun e : topFaces hK 1 => e.1.finite_toSet.isClosed_convexHull ℝ)
    (fun e => (hφ e).isPiecewiseAffineOn) fun e e' x hx => by
      by_cases hne : e = e'
      · rw [hne]
      · rw [hφv e x (mem_of_mem_edges hne hx.1 hx.2),
          hφv e' x (mem_of_mem_edges (Ne.symm hne) hx.2 hx.1)]
  refine ⟨ψ, hψ, fun x hx y hy hxy => ?_, hψe⟩
  obtain ⟨e, he⟩ := mem_iUnion.1 hx
  obtain ⟨e', he'⟩ := mem_iUnion.1 hy
  by_cases hne : e = e'
  · subst hne
    rw [hψe e he, hψe e he'] at hxy
    exact (hφ e).bijOn.injOn he he' hxy
  · rw [hψe e he, hψe e' he'] at hxy
    obtain ⟨v, hv, hvx⟩ := hAA e e.2 e' e'.2 (fun h => hne (Subtype.ext h))
      ⟨(hφ e).bijOn.mapsTo he, hxy ▸ (hφ e').bijOn.mapsTo he'⟩
    have h₁ := (hφ e).bijOn.injOn he (subset_convexHull ℝ _ hv.1) (by rw [hφv e v hv.1, hvx])
    have h₂ := (hφ e').bijOn.injOn he' (subset_convexHull ℝ _ hv.2)
      (by rw [hφv e' v hv.2, hvx, hxy])
    rw [h₁, h₂]

/-- The sides of a triangle lie in the union of the edges. -/
theorem diff_openFace_subset (hK : K.faces.Finite) {t : Finset E} (ht : t ∈ topFaces hK 2) :
    convexHull ℝ (t : Set E) \ openFace t ⊆
      ⋃ e : topFaces hK 1, convexHull ℝ (e.1 : Set E) := fun x hx => by
  obtain ⟨ht, h3⟩ := (mem_topFaces hK).1 ht
  obtain ⟨e, het, he, hxe⟩ := exists_edge_of_notMem_openFace h3 hx.1 hx.2
  exact mem_iUnion.2 ⟨⟨e, (mem_topFaces hK).2 ⟨K.down_closed ht het
    (Finset.card_pos.1 (by omega)), he⟩⟩, hxe⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (hM : TopManifold.IsTopologicalManifold 2 K.space) (hK : K.faces.Finite)
  (hN : TopManifold.IsTopologicalManifold 2 L.space) (hL : L.faces.Finite)

include hM hN hL in
/-- A piecewise affine map of the sides of a triangle onto the rim of a disc fills over the
triangle. -/
theorem exists_triangle_map {φ : E → F}
    (hφ : IsPiecewiseAffineOn φ (⋃ e : topFaces hK 1, convexHull ℝ (e.1 : Set E)))
    (hφi : InjOn φ (⋃ e : topFaces hK 1, convexHull ℝ (e.1 : Set E))) {t : Finset E}
    (ht : t ∈ topFaces hK 2) {D : C((closedBall (0 : ℂ) 1), L.space)} (hD : Function.Injective D)
    (hrim : φ '' (convexHull ℝ (t : Set E) \ openFace t) =
      (fun z => (D z : F)) '' {z | ‖(z : ℂ)‖ = 1})
    (hs : InSegments L ((fun z => (D z : F)) '' {z | ‖(z : ℂ)‖ = 1})) :
    ∃ f, IsPiecewiseAffineBijOn f (convexHull ℝ (t : Set E)) (range fun z => (D z : F)) ∧
      EqOn f φ (convexHull ℝ (t : Set E) \ openFace t) := by
  obtain ⟨htK, h3⟩ := (mem_topFaces hK).1 ht
  obtain ⟨δ, hδ, hδr, hδo⟩ := exists_triangle_disc (K.indep htK) h3 (K.convexHull_subset_space htK)
  have hδi : Function.Injective fun z => (δ z : E) := Subtype.val_injective.comp hδ
  have hδrim : (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ = 1} =
      convexHull ℝ (t : Set E) \ openFace t := by
    rw [← hδr, ← hδo, ← image_univ, ← image_sdiff hδi]
    congr 1
    ext z
    simpa using (mem_closedBall_zero_iff.1 z.2).ge_iff_eq.symm
  obtain ⟨j, hj, hjr⟩ := exists_bijOn_plBall_of_space_eq hM hK rfl hδ fun z hz => by
    obtain ⟨e, he⟩ := mem_iUnion.1 (diff_openFace_subset hK ht (hδrim.subset ⟨z, hz, rfl⟩))
    obtain ⟨heK, he2⟩ := (mem_topFaces hK).1 e.2
    exact mem_biUnion (⟨heK, he2.le⟩ : e.1 ∈ {e ∈ K.faces | e.card ≤ 2}) he
  obtain ⟨S, hS, hSD⟩ := hs
  obtain ⟨L', hL', hsub, hseg⟩ := exists_subdivision_edges hL S hS
  obtain ⟨j', hj', hjr'⟩ := exists_bijOn_plBall_of_space_eq hN hL' hsub.space_eq hD fun z hz =>
    iUnion₂_subset hseg (hSD ⟨z, hz, rfl⟩)
  obtain ⟨f, hf, he⟩ := exists_bijOn_fill (φ := φ) hj hj' (by
    rw [hjr, hjr', hδrim, ← hrim]
    exact ⟨hφ.mono (diff_openFace_subset hK ht),
      (hφi.mono (diff_openFace_subset hK ht)).bijOn_image⟩)
  exact ⟨f, hδr ▸ hf, by rwa [hjr, hδrim] at he⟩

include hM hN hL in
/-- **Gluing over the triangles of a surface.** -/
theorem exists_glued_map {p : E → F} {A : Finset E → Set F}
    (hA : ∀ e ∈ topFaces hK 1, InSegments L (A e)) {φ : topFaces hK 1 → E → F}
    (hφ : ∀ e, IsPiecewiseAffineBijOn (φ e) (convexHull ℝ (e.1 : Set E)) (A e))
    (hφv : ∀ e, ∀ v ∈ e.1, φ e v = p v)
    (hAA : ∀ e ∈ topFaces hK 1, ∀ e' ∈ topFaces hK 1, e ≠ e' → A e ∩ A e' ⊆ p '' (e ∩ e'))
    {D : topFaces hK 2 → C((closedBall (0 : ℂ) 1), L.space)}
    (hD : ∀ t, Function.Injective (D t) ∧ (fun z => (D t z : F)) '' {z | ‖(z : ℂ)‖ = 1} =
      {x | ∃ e ∈ topFaces hK 1, e ⊆ t.1 ∧ x ∈ A e})
    (hDA : ∀ t, ∀ e ∈ topFaces hK 1, ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 →
      (D t z : F) ∉ A e)
    (hDD : ∀ t s, ∀ z w : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 →
      D t z = D s w → t = s) :
    ∃ τ : E → F, IsPiecewiseAffineOn τ K.space ∧ MapsTo τ K.space L.space ∧ InjOn τ K.space ∧
      (∀ e, EqOn τ (φ e) (convexHull ℝ (e.1 : Set E))) ∧
      ∀ t, τ '' convexHull ℝ (t.1 : Set E) = range fun z => (D t z : F) := by
  obtain ⟨ψ, hψ, hψi, hψe⟩ := exists_skeleton_map hK hφ hφv hAA
  have hψA : ∀ e ∈ topFaces hK 1, ψ '' convexHull ℝ (e : Set E) = A e := fun e he =>
    (hψe ⟨e, he⟩).image_eq.trans (hφ ⟨e, he⟩).bijOn.image_eq
  have hrim : ∀ t, ψ '' (convexHull ℝ (t.1 : Set E) \ openFace t.1) =
      (fun z => (D t z : F)) '' {z | ‖(z : ℂ)‖ = 1} := fun t => by
    obtain ⟨htK, h3⟩ := (mem_topFaces hK).1 t.2
    rw [(hD t).2]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨e, het, he, hxe⟩ := exists_edge_of_notMem_openFace h3 hx.1 hx.2
      have he' : e ∈ topFaces hK 1 := (mem_topFaces hK).2
        ⟨K.down_closed htK het (Finset.card_pos.1 (by omega)), he⟩
      exact ⟨e, he', het, (hψA e he').subset (mem_image_of_mem ψ hxe)⟩
    · rintro ⟨e, he, het, hy⟩
      obtain ⟨x, hx, rfl⟩ := (hψA e he).superset hy
      obtain ⟨heK, he2⟩ := (mem_topFaces hK).1 he
      refine ⟨x, ⟨convexHull_mono (Finset.coe_subset.2 het) hx, fun hxt => ?_⟩, rfl⟩
      have := Finset.card_le_card (face_subset_of_mem htK heK hxt hx)
      omega
  have hseg : ∀ t, InSegments L ((fun z => (D t z : F)) '' {z | ‖(z : ℂ)‖ = 1}) := fun t =>
    (InSegments.biUnion hA).mono <| by
      rw [(hD t).2]
      exact fun x ⟨e, he, _, hx⟩ => mem_biUnion he hx
  choose f hf hfe using fun t =>
    exists_triangle_map hM hK hN hL hψ hψi t.2 (hD t).1 (hrim t) (hseg t)
  obtain ⟨τ, hτ, hτe⟩ := exists_isPiecewiseAffineOn_glue
    (fun t : topFaces hK 2 => t.1.finite_toSet.isClosed_convexHull ℝ)
    (fun t => (hf t).isPiecewiseAffineOn) fun t s x hx => by
      by_cases hts : t = s
      · rw [hts]
      obtain ⟨ht, h3⟩ := (mem_topFaces hK).1 t.2
      obtain ⟨hs, h3'⟩ := (mem_topFaces hK).1 s.2
      have hne : t.1 ≠ s.1 := fun h => hts (Subtype.ext h)
      rw [hfe t ⟨hx.1, notMem_openFace_of_ne ht hs hne (h3.trans h3'.symm) hx.2⟩,
        hfe s ⟨hx.2, notMem_openFace_of_ne hs ht hne.symm (h3'.trans h3.symm) hx.1⟩]
  have hcov : ∀ x ∈ K.space, ∃ t : topFaces hK 2, x ∈ convexHull ℝ (t.1 : Set E) := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht, hst⟩ := exists_triangle_superset hK hM hs
    exact ⟨⟨t, ht⟩, convexHull_mono (Finset.coe_subset.2 hst) hxs⟩
  -- the map on inner points of triangles and on edges
  have hin : ∀ (t : topFaces hK 2) (x : E), x ∈ openFace t.1 →
      ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 ∧ (D t z : F) = τ x := fun t x hx => by
    have hxt := openFace_subset_convexHull _ hx
    obtain ⟨z, hz⟩ := (hf t).bijOn.mapsTo hxt
    refine ⟨z, (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h1 => ?_, hz.trans (hτe t hxt).symm⟩
    obtain ⟨y, hy, hyz⟩ := (hrim t).superset ⟨z, h1, rfl⟩
    exact hy.2 ((hf t).bijOn.injOn hxt hy.1 (by rw [hfe t hy, hyz]; exact hz.symm) ▸ hx)
  have hout : ∀ (t : topFaces hK 2) (x : E), x ∈ convexHull ℝ (t.1 : Set E) \ openFace t.1 →
      τ x = ψ x := fun t x hx => (hτe t hx.1).trans (hfe t hx)
  have hne : ∀ (t s : topFaces hK 2) (x y : E), x ∈ openFace t.1 →
      y ∈ convexHull ℝ (s.1 : Set E) \ openFace s.1 → τ x ≠ τ y := fun t s x y hx hy h => by
    obtain ⟨z, hz, hzx⟩ := hin t x hx
    obtain ⟨e, he⟩ := mem_iUnion.1 (diff_openFace_subset hK s.2 hy)
    refine hDA t e e.2 z hz ?_
    rw [hzx, h, hout s y hy]
    exact (hψA e e.2).subset (mem_image_of_mem ψ he)
  refine ⟨τ, hτ.mono fun x hx => mem_iUnion.2 (hcov x hx), fun x hx => ?_, fun x hx y hy h => ?_,
    fun e x hx => ?_, fun t => (hτe t).image_eq.trans (hf t).bijOn.image_eq⟩
  · obtain ⟨t, ht⟩ := hcov x hx
    obtain ⟨z, hz⟩ := (hf t).bijOn.mapsTo ht
    rw [hτe t ht, ← hz]
    exact (D t z).2
  · obtain ⟨t, ht⟩ := hcov x hx
    obtain ⟨s, hs⟩ := hcov y hy
    by_cases hxt : x ∈ openFace t.1 <;> by_cases hys : y ∈ openFace s.1
    · obtain ⟨z, hz, hzx⟩ := hin t x hxt
      obtain ⟨w, hw, hwy⟩ := hin s y hys
      obtain rfl := hDD t s z w hz hw (Subtype.ext (hzx.trans (h.trans hwy.symm)))
      exact (hf t).bijOn.injOn ht hs (by rw [← hτe t ht, h, hτe t hs])
    · exact (hne t s x y hxt ⟨hs, hys⟩ h).elim
    · exact (hne s t y x hys ⟨ht, hxt⟩ h.symm).elim
    · exact hψi (diff_openFace_subset hK t.2 ⟨ht, hxt⟩) (diff_openFace_subset hK s.2 ⟨hs, hys⟩)
        (by rw [← hout t x ⟨ht, hxt⟩, h, hout s y ⟨hs, hys⟩])
  · obtain ⟨heK, he2⟩ := (mem_topFaces hK).1 e.2
    obtain ⟨t, ht, het⟩ := exists_triangle_superset hK hM heK
    obtain ⟨htK, h3⟩ := (mem_topFaces hK).1 ht
    refine (hout ⟨t, ht⟩ x ⟨convexHull_mono (Finset.coe_subset.2 het) hx, fun hxt => ?_⟩).trans
      (hψe e hx)
    have := Finset.card_le_card (face_subset_of_mem htK heK hxt hx)
    omega

end PL
