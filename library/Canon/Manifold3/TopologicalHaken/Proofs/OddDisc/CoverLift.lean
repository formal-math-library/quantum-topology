/-
The boundary of a double cover of a polyhedral three-manifold, and lifted discs.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.CoverSides
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.CoverTransfer
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscZeroSet
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Orientation

/-!
# Boundary cycles and discs in a double cover

A cycle of the boundary that bounds no chain there is odd for a map of the boundary to the circle.
In a double cover the boundary triangles lie over boundary triangles, an orientation of the
tetrahedra lifts, and a disc lifts with the cocycle a coboundary along its rim.

## Main results

* `NormalSurfaces.Haken.exists_angle_of_not_bounding`, `NormalSurfaces.Haken.exists_disc_lift`.
-/

open Set Geometry Topology
open Canon Canon.TriangleSurface Canon.DoubleCover

namespace NormalSurfaces.Haken

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

/-- The boundary triangles fill the boundary. -/
theorem biUnion_boundaryTriangles [DecidableEq E] (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) :
    ⋃ t ∈ boundaryTriangles (topFaces hK 3), convexHull ℝ (t : Set E) =
      plBoundary 3 K.space := by
  refine Subset.antisymm (iUnion₂_subset fun t ht => convexHull_subset_plBoundary hK hX ht)
    fun x hx => ?_
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx.1
  obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset hK hX hs hxs hx
  exact mem_iUnion₂.2
    ⟨u, hu, convexHull_mono (Finset.coe_subset.2 hsu) (openFace_subset_convexHull s hxs)⟩

/-- A cycle on an oriented boundary that bounds no chain there is odd for a map of the boundary to
the circle. -/
theorem exists_angle_of_not_bounding [DecidableEq E] (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) {P : E → E → E → E → Prop}
    (hP : IsTetrahedralOrientation (topFaces hK 3) P) {Z : Finset (Finset E)}
    (hZ : Z ⊆ edges (boundaryTriangles (topFaces hK 3)))
    (heven : ∀ v, edgeSum Z (fun _ => 1) v = 0)
    (hno : ¬ ∃ R, ∀ e ∈ edges (boundaryTriangles (topFaces hK 3)),
      coboundary (boundaryTriangles (topFaces hK 3)) R e = if e ∈ Z then 1 else 0) :
    ∃ θ : E → ℂ, ContinuousOn θ (plBoundary 3 K.space) ∧ (∀ x, θ x ≠ 0) ∧
      ¬ ∃ h : E → ℂ, ContinuousOn h (⋃ e ∈ Z, convexHull ℝ (e : Set E)) ∧
        ∀ x ∈ ⋃ e ∈ Z, convexHull ℝ (e : Set E), h x ^ 2 = θ x := by
  classical
  have hQ := isThreeManifoldComplex_topFaces hK hX
  obtain ⟨hS, hS0⟩ := isSurface_boundaryTriangles hQ (hasVertexLinks_topFaces hK hX)
  set S := boundaryTriangles (topFaces hK 3) with hSdef
  obtain ⟨P₃, hP₃⟩ :=
    hP.exists_isCoherent hQ.card_eq hQ.degree_le hS ⟨subset_rfl, fun t ht _ _ _ => ht⟩
  obtain ⟨f, hf, hone⟩ := exists_cocycle_sum_eq_one hno
  obtain ⟨C, hC, hCf⟩ := exists_integer_lift hP₃ hS.card_eq
    (fun e he => degree_eq_two_of_closed hS hS0 he) hf
  obtain ⟨θ, hθ, hθ0, hodd⟩ := exists_angleMap hK
    (fun t ht => ((mem_boundaryTriangles_topFaces hK).1 ht).1) hC hCf
  refine ⟨θ, biUnion_boundaryTriangles hK hX ▸ hθ, hθ0, fun hroot => ?_⟩
  refine zero_ne_one (α := ZMod 2) (((hodd Z hZ heven hroot).symm.trans ?_).trans hone)
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hZ]

section Cover

variable {V : Finset E} {c : E → E → ZMod 2} (hc : IsEdgeCocycle K c)
  (hV : ∀ s ∈ K.faces, s ⊆ V)

open scoped Classical in
/-- The boundary triangles of a double cover are those over boundary triangles. -/
theorem boundaryTriangles_cover [dE : DecidableEq E]
    (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space) :
    boundaryTriangles (topFaces (finite_faces hc hV hK) 3) =
      liftTriangles (liftVertex V) c (boundaryTriangles (topFaces hK 3)) := by
  classical
  obtain rfl : dE = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨hXW, hbd⟩ := isPLManifoldSet_and_plBoundary hc hV hK hX
  have hlift : ∀ {s v i}, s ∈ K.faces → (liftSimplex (liftVertex V) c s v i).card = s.card :=
    fun {s v i} hs => Finset.card_image_of_injOn fun a ha b _ h =>
      (liftVertex_inj (hV s hs ha) h).1
  have hface : ∀ {s v i}, liftFace V c s v i = liftSimplex (liftVertex V) c s v i :=
      fun {s v i} => by
    unfold liftFace liftSimplex
    congr
  ext u
  simp only [liftTriangles, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, and_true]
  constructor
  · intro hu
    obtain ⟨⟨s, hs, v, hv, i, rfl⟩, hu3, -⟩ := (mem_boundaryTriangles_topFaces _).1 hu
    rw [hface] at hu hu3
    rw [hlift hs] at hu3
    refine ⟨s, (mem_boundaryTriangles_topFaces hK).2 ⟨hs, hu3, ?_⟩, (v, i), hv, hface.symm⟩
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
    refine (mem_plBoundary_iff_isBoundaryFace_topFaces hK hX hs hy).1 ?_
    obtain ⟨w, h0, h1, rfl⟩ := hy
    have hmem := (hbd.subset (convexHull_subset_plBoundary (finite_faces hc hV hK) hXW hu
      (hface ▸ (mem_convexHull_liftFace (hV s hs)).2
        ⟨w, fun x hx => (h0 x hx).le, h1, rfl⟩))).2
    rwa [mem_preimage, fst_sum] at hmem
  · rintro ⟨s, hsS, ⟨v, i⟩, hv, rfl⟩
    obtain ⟨hs, hs3, -⟩ := (mem_boundaryTriangles_topFaces hK).1 hsS
    have hu : liftFace V c s v i ∈ (complex V hc hV).faces := ⟨s, hs, v, hv, i, rfl⟩
    rw [← hface]
    refine (mem_boundaryTriangles_topFaces _).2 ⟨hu, by rw [hface, hlift hs, hs3], ?_⟩
    obtain ⟨y, hy⟩ := openFace_nonempty ((complex V hc hV).nonempty_of_mem_faces hu)
    refine (mem_plBoundary_iff_isBoundaryFace_topFaces _ hXW hu hy).1
      (hbd.symm.subset ⟨openFace_subset_space hu hy, ?_⟩)
    obtain ⟨w, h0, h1, hwy⟩ :=
      (mem_convexHull_liftFace (hV s hs)).1 (openFace_subset_convexHull _ hy)
    rw [mem_preimage, ← hwy, fst_sum]
    exact convexHull_subset_plBoundary hK hX hsS (Finset.mem_convexHull'.2 ⟨w, h0, h1, rfl⟩)

omit [FiniteDimensional ℝ E] in
open scoped Classical in
/-- An orientation of the tetrahedra lifts to a double cover. -/
theorem isTetrahedralOrientation_cover [dE : DecidableEq E]
    (hK : K.faces.Finite) {P : E → E → E → E → Prop}
    (hP : IsTetrahedralOrientation (topFaces hK 3) P) :
    IsTetrahedralOrientation (topFaces (finite_faces hc hV hK) 3)
      fun a b d e => P a.1 b.1 d.1 e.1 := by
  classical
  obtain rfl : dE = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hdown : ∀ {q}, q ∈ topFaces (finite_faces hc hV hK) 3 →
      q.image Prod.fst ∈ topFaces hK 3 := by
    intro q hq
    obtain ⟨⟨s, hs, v, hv, i, rfl⟩, hcard⟩ := (mem_topFaces _).1 hq
    have himg : (liftFace V c s v i).image Prod.fst = s := by
      simp only [liftFace, Finset.image_image]
      exact Finset.image_id
    rw [himg]
    refine (mem_topFaces hK).2 ⟨hs, ?_⟩
    rw [← hcard]
    exact (Finset.card_image_of_injOn fun a ha b _ h => (liftVertex_inj (hV s hs ha) h).1).symm
  have hset : ∀ a b d e : E × (V × ZMod 2 → ℝ),
      ({a, b, d, e} : Finset _) ∈ topFaces (finite_faces hc hV hK) 3 →
        ({a.1, b.1, d.1, e.1} : Finset E) ∈ topFaces hK 3 := fun a b d e h => by
    simpa [Finset.image_insert] using hdown h
  refine ⟨fun a b d e h => hP.swap_fst _ _ _ _ (hset a b d e h),
    fun a b d e h => hP.swap_mid _ _ _ _ (hset a b d e h),
    fun a b d e h => hP.swap_last _ _ _ _ (hset a b d e h), fun a b d e e' h h' hne => ?_⟩
  refine hP.opposite _ _ _ _ _ (hset a b d e h) (hset a b d e' h') fun h1 => hne ?_
  obtain ⟨⟨s, hs, v, hv, i, hsq⟩, -⟩ := (mem_topFaces _).1 h
  obtain ⟨⟨s', hs', v', hv', i', hsq'⟩, -⟩ := (mem_topFaces _).1 h'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hsq ▸ by simp : a ∈ liftFace V c s v i)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hsq ▸ by simp : e ∈ liftFace V c s v i)
  obtain ⟨u', hu', hue⟩ := Finset.mem_image.1 (hsq' ▸ by simp :
    liftVertex V u (i + c v u) ∈ liftFace V c s' v' i')
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 (hsq' ▸ by simp : e' ∈ liftFace V c s' v' i')
  obtain ⟨rfl, hi⟩ := liftVertex_inj (hV s' hs' hu') hue
  obtain rfl : w = w' := h1
  rw [← hc s hs v hv u' hu w hw, ← hc s' hs' v' hv' u' hu' w hw', ← add_assoc, ← add_assoc, hi]

/-- A disc of the complex lifts to the cover, its rim being the rim edges in the sheets of a
function of their vertices, and the cocycle is a coboundary along the rim. -/
theorem exists_disc_lift [DecidableEq E] (hK : K.faces.Finite) {j : (Fin 2 → ℝ) → E}
    (hj : IsPLDiscIn K.space (plBoundary 3 K.space) j) {Z : Finset (Finset E)}
    (hZK : ∀ e ∈ Z, e ∈ K.faces) (hrim : ⋃ e ∈ Z, convexHull ℝ (e : Set E) = j '' plSphere 1) :
    ∃ (J : (Fin 2 → ℝ) → E × (V × ZMod 2 → ℝ)) (φ : E → ZMod 2),
      IsPiecewiseAffineOn J (plBall 2) ∧ MapsTo J (plBall 2) (complex V hc hV).space ∧
      (∀ x ∈ plBall 2, (J x).1 = j x) ∧ (∀ a b, {a, b} ∈ Z → c a b = φ a + φ b) ∧
      J '' plSphere 1 = ⋃ e ∈ Z, convexHull ℝ
        ((fun u => liftVertex V u (φ u)) '' (e : Set E)) := by
  classical
  let o : Fin 2 → ℝ := 0
  have ho : o ∈ plBall 2 := by simp [o, plBall]
  obtain ⟨e₀, he₀, hea⟩ := (image_fst hc hV).symm.subset (hj.mapsTo ho)
  obtain ⟨J, hJ, hJm, hJf, -⟩ :=
    exists_lift hc hV hK (convex_plBall 2) hj.isPiecewiseAffineOn hj.mapsTo ho he₀ hea
  have hinv : ∀ x ∈ plBall 2, Function.invFunOn j (plBall 2) (j x) = x := fun x hx =>
    hj.injOn.leftInvOn_invFunOn hx
  let sec : E → E × (V × ZMod 2 → ℝ) := fun y => J (Function.invFunOn j (plBall 2) y)
  have hsecJ : ∀ x ∈ plBall 2, sec (j x) = J x := fun x hx => congrArg J (hinv x hx)
  have hsecc : ContinuousOn sec (j '' plBall 2) := by
    have : CompactSpace (plBall 2) := isCompact_iff_compactSpace.1 (isCompact_plBall 2)
    let e : plBall 2 ≃ₜ (j '' plBall 2 : Set E) := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn j (plBall 2) hj.injOn)
      ((continuousOn_iff_continuous_domRestrict.1 hj.isPiecewiseAffineOn.1).subtype_mk _)
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuousOn_iff_continuous_domRestrict.1 hJ.1).comp e.symm.continuous).congr
      fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [Function.comp_apply, e.symm_apply_apply]
    exact (hsecJ x x.2).symm
  have hsub : ∀ e ∈ Z, convexHull ℝ (e : Set E) ⊆ j '' plBall 2 := fun e he y hy => by
    obtain ⟨x, hx, rfl⟩ := hrim.subset (mem_iUnion₂.2 ⟨e, he, hy⟩)
    exact mem_image_of_mem _ (plSphere_subset_plBall 1 hx)
  let φ : E → ZMod 2 := fun v => if sec v = liftVertex V v 0 then 0 else 1
  have hsec : ∀ e ∈ Z, ∀ a ∈ e, (∀ b ∈ e, c a b = φ a + φ b) ∧
      ∀ z ∈ convexHull ℝ (e : Set E),
        sec z = vertexMap K (fun u => liftVertex V u (φ a + c a u)) z := by
    intro e he a ha
    have hsW : ∀ y ∈ j '' plBall 2, sec y ∈ (complex V hc hV).space ∧ (sec y).1 = y := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hsecJ x hx]
      exact ⟨hJm hx, hJf x hx⟩
    have hvert : ∀ b ∈ e, sec b = liftVertex V b (φ b) := by
      intro b hb
      have hbD := hsub e he (subset_convexHull ℝ _ hb)
      have hb' := K.down_closed (hZK e he) (Finset.singleton_subset_iff.2 hb)
        (Finset.singleton_nonempty b)
      have hmem : liftVertex V b 0 ∈ (complex V hc hV).space := by
        simpa [hc.self_eq_zero (hZK e he) hb] using
          sum_mem_space hc hV hb' (Finset.mem_singleton_self b) 0 (w := fun _ => 1) (by simp)
            (by simp)
      simp only [φ]
      split_ifs with h
      · exact h
      · rcases eq_or_eq_deck hc hV hmem (hsW b hbD).1 (hsW b hbD).2.symm with h' | h'
        · exact absurd h' h
        · rw [h', deck_liftVertex, zero_add]
    let G := vertexMap K fun u => liftVertex V u (φ a + c a u)
    have hG : ∀ z ∈ convexHull ℝ (e : Set E), G z ∈ (complex V hc hV).space ∧ (G z).1 = z := by
      intro z hz
      obtain ⟨w, h0, h1, rfl⟩ := Finset.mem_convexHull'.1 hz
      rw [show G (∑ u ∈ e, w u • u) = _ from vertexMap_eq (hZK e he) h0 h1 a (φ a)]
      exact ⟨sum_mem_space hc hV (hZK e he) ha _ h0 h1, fst_sum ..⟩
    have hGv : ∀ b ∈ e, G b = liftVertex V b (φ a + c a b) := fun b hb =>
      vertexMap_vertex (hZK e he) hb _
    have heq := eqOn_of_fst_eq hc hV hK (convex_convexHull ℝ (e : Set E)).isPreconnected
      (hsecc.mono (hsub e he))
      ((isPiecewiseAffineOn_vertexMap hK _).1.mono fun z hz =>
        SimplicialComplex.mem_space_iff.2 ⟨e, hZK e he, hz⟩)
      (fun z hz => (hsW z (hsub e he hz)).1) (fun z hz => (hG z hz).1)
      (fun z hz => by rw [(hsW z (hsub e he hz)).2, (hG z hz).2]) (subset_convexHull ℝ _ ha)
      (show sec a = G a by rw [hvert a ha, hGv a ha, hc.self_eq_zero (hZK e he) ha, add_zero])
    refine ⟨fun b hb => ?_, fun z hz => heq hz⟩
    have h := ((hvert b hb).symm.trans (heq (subset_convexHull ℝ _ hb))).trans (hGv b hb)
    have := (liftVertex_inj (hV e (hZK e he) hb) h).2
    rw [this, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  refine ⟨J, φ, hJ, hJm, hJf, fun a b he => (hsec _ he a (by simp)).1 b (by simp), ?_⟩
  have hJsec : J '' plSphere 1 = sec '' (j '' plSphere 1) := by
    rw [image_image]
    exact image_congr fun x hx => (hsecJ x (plSphere_subset_plBall 1 hx)).symm
  rw [hJsec, ← hrim, image_iUnion₂]
  refine iUnion₂_congr fun e he => ?_
  obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces (hZK e he)
  obtain ⟨A, hA⟩ :=
    exists_affine_interpolation (K.indep (hZK e he)) fun u => liftVertex V u (φ u)
  rw [show sec '' convexHull ℝ (e : Set E) = A '' convexHull ℝ (e : Set E) from
    image_congr fun z hz => by
      rw [(hsec e he a ha).2 z hz]
      refine vertexMap_eq_affine (hZK e he) hz fun u hu => ?_
      rw [hA u hu, (hsec e he a ha).1 u hu, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]]
  exact (A.toAffineMap.image_convexHull _).trans (congrArg _ (image_congr fun u hu => hA u hu))

end Cover

end NormalSurfaces.Haken
