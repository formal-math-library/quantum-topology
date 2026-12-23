/-
Tests for Seifert surfaces capped off in the zero surgery.
-/
import Canon.Manifold3.CappedSurface
import Canon.Knot.Framing.Sanity
import Canon.Lemmas.Knot.HandleTube
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.OpenBookFibration
import Canon.Lemmas.Manifold3.CappedSurfaceType
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.Surgery.UnknotSpanningDisc
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Surface.Basic.Witnesses.Genus
import Canon.TopManifold.Witnesses.ClosedSurface

/-!
# Tests for `Manifold3.IsCappedOff`

* First properties: a capped-off surface lies in a space obtained by the surgery along the
  parallel of the tube; the Seifert surface meets the solid torus of the tube in the annulus
  between the knot and the parallel, and the boundary torus in the parallel; the capped-off
  surface meets the exterior of the knot exactly in the Seifert surface and the new solid torus
  exactly in one meridian disc; it does not depend on the gluing maps, up to a homeomorphism of
  the surgered spaces, and its images under homeomorphisms are again capped-off surfaces; it is
  compact, not empty and not the whole space; in a second countable Hausdorff manifold it exists
  for every Seifert surface that meets the solid torus in that annulus.
* Capping off keeps the genus: if the part of the Seifert surface in the exterior of the knot has
  genus `g` and one boundary circle, lying on the boundary torus, then the capped-off surface is
  a closed surface of genus `g`, and of no other genus.  The hypotheses hold for the spanning
  disc of the unknot.
* The example of the sources: the spanning disc of the unknot of the 3-sphere is a Seifert surface
  of least genus; capped off in the zero surgery `S¹ × S²` along the standard zero-framed tube it
  is the sphere `{1} × S²`, and every capping off of it is a non-separating sphere.
* Non-examples: the parallel of the tube alone, the empty set and the whole manifold are not
  Seifert surfaces, and the opposite spanning disc of the unknot is a Seifert surface that meets
  the solid torus in another annulus; none of them can be capped off.
* An example of genus one: the unknot of `ℝ³` bounds a torus with one hole, which crosses the
  boundary torus of a suitable tube in the parallel and can be capped off; every capping off of
  it is a closed surface of genus one, not a sphere.  With respect to that tube the flat spanning
  disc cannot be capped off.
-/

namespace Manifold3

open Set Metric Topology

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M 1} {T : Knot.Tube K}
  {F : Set M} {W W' : Type*} [TopologicalSpace W] [TopologicalSpace W']
  {S : Set W} {S' : Set W'}

/-- Property. In a second countable Hausdorff 3-manifold, where the exterior of the knot is a
topological 3-manifold with boundary, a capped-off surface lies in a space obtained by the Dehn
surgery on the knot with coefficient `0/1` with respect to the tube. -/
theorem IsCappedOff.isDehnSurgery [T2Space M] [SecondCountableTopology M]
    (h : IsCappedOff T F S) : IsDehnSurgery T (fun _ => 0) (fun _ => 1) W := by
  obtain ⟨-, -, j, g, hv, -⟩ := h
  exact hv.isDehnSurgery

/-- Property. Inside the solid torus of the tube a Seifert surface that is capped off is the
union of the half-lines `w ≥ 0` of the discs: a point `T (t, w)` of the solid torus lies on the
surface if and only if its disc coordinate `w` is a real number `≥ 0`.  So the surface capped
off is the surface itself with a disc in place of a collar of its boundary. -/
theorem IsCappedOff.mem_iff (h : IsCappedOff T F S) (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    T 0 (t, w) ∈ F ↔ w.im = 0 ∧ 0 ≤ w.re :=
  inter_closedTube_eq_iff.1 h.2.1 t w hw

/-- Property. A Seifert surface that is capped off meets the boundary torus of the tube exactly in
the parallel of the tube, the curve along which the surgery is done. -/
theorem IsCappedOff.inter_boundaryTorus (h : IsCappedOff T F S) :
    F ∩ T.boundaryTorus 0 = range fun t : ℝ => T 0 (t, 1) :=
  h.inter_boundaryTorus_eq

/-- Property. A capped-off surface closes up: for suitable gluing maps `j` of the exterior and `g`
of the solid torus, it meets the exterior exactly in the part of the Seifert surface there, and
the new solid torus exactly in the meridian disc `D² × {1}`. -/
theorem IsCappedOff.exists_preimage_eq (h : IsCappedOff T F S) :
    ∃ (j : T.exterior → W) (g : closedBall (0 : ℂ) 1 × Circle → W),
      IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) j (fun _ => g) ∧
        j ⁻¹' S = Subtype.val ⁻¹' F ∧ g ⁻¹' S = {x | x.2 = 1} := by
  have hF := h.inter_boundaryTorus_eq
  obtain ⟨-, -, j, g, hv, rfl⟩ := h
  rw [← range_tubeCurve_zero_one] at hF
  refine ⟨j, g, hv, ?_, ?_⟩
  all_goals obtain ⟨c, hc, hj, hg, -, -, hint, hbd, hmer⟩ := hv
  · ext y
    constructor
    · rintro (⟨y', hy', hyy⟩ | ⟨x, hx, hxy⟩)
      · rwa [← hj.injective hyy]
      · have h1 : j y ∈ range j ∩ range g := ⟨mem_range_self y, x, hxy⟩
        have h2 : g x ∈ g '' {x | ‖(x.1 : ℂ)‖ = 1} := by
          rw [hbd 0, ← hint 0, hxy]; exact h1
        obtain ⟨x', hx', hxx⟩ := h2
        have hx'' := (hg 0).injective hxx
        subst hx''
        have hx1 : x'.2 = 1 := hx
        obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = (x'.1 : ℂ) :=
          ⟨⟨(x'.1 : ℂ), mem_sphere_zero_iff_norm.2 hx'⟩, rfl⟩
        have hmem : x' = solidTorusMeridian u := Prod.ext (Subtype.ext hu.symm) hx1
        have h3 := hmer 0 u
        rw [← hmem] at h3
        have h4 : y = c 0 u := hj.injective (hxy.symm.trans h3)
        have h5 : (y : M) ∈ F ∩ T.boundaryTorus 0 := by
          rw [hF, h4, hc 0]; exact mem_range_self _
        exact h5.1
    · intro hy
      exact Or.inl ⟨y, hy, rfl⟩
  · ext x
    constructor
    · rintro (⟨y, hy, hyx⟩ | ⟨x', hx', hxx⟩)
      · have h1 : g x ∈ range j ∩ range g := ⟨⟨y, hyx⟩, mem_range_self x⟩
        rw [hint 0] at h1
        obtain ⟨y', hy', hyy⟩ := h1
        have h2 : y' = y := hj.injective (hyy.trans hyx.symm)
        subst h2
        have h3 : (y' : M) ∈ F ∩ T.boundaryTorus 0 := ⟨hy, hy'⟩
        rw [hF] at h3
        obtain ⟨u, hu⟩ := h3
        have h4 : y' = c 0 u := Subtype.ext (hu.symm.trans (hc 0 u).symm)
        have h5 : g x = g (solidTorusMeridian u) := by
          rw [← hyx, h4]; exact (hmer 0 u).symm
        rw [(hg 0).injective h5]
        rfl
      · rwa [← (hg 0).injective hxx]
    · intro hx
      exact Or.inr ⟨x, hx, rfl⟩

/-- Property. The capped-off surface does not depend on the gluing maps of the surgery: two
subsets obtained by capping off the same Seifert surface, in two spaces, correspond under a
homeomorphism of the spaces. -/
theorem IsCappedOff.exists_homeomorph (h : IsCappedOff T F S) (h' : IsCappedOff T F S') :
    ∃ e : W ≃ₜ W', e '' S = S' := by
  obtain ⟨-, -, j, g, hv, rfl⟩ := h
  obtain ⟨-, -, j', g', hv', rfl⟩ := h'
  obtain ⟨e, -, he⟩ := hv.exists_homeomorph_image_union hv' F
  rw [iUnion_const, iUnion_const] at he
  exact ⟨e, he⟩

/-- Property. The image of a capped-off surface under a homeomorphism of the surgered space is
again the surface capped off. -/
theorem IsCappedOff.image_homeomorph (h : IsCappedOff T F S) (e : W ≃ₜ W') :
    IsCappedOff T F (e '' S) := by
  obtain ⟨hK, hF, j, g, ⟨c, hc, hfill⟩, rfl⟩ := h
  refine ⟨hK, hF, e ∘ j, e ∘ g, ⟨c, hc, hfill.of_homeomorph_right e⟩, ?_⟩
  rw [image_union, image_comp, image_comp]

/-- Value. Once one capped-off surface `S` is known, the capped-off surfaces are exactly the
images of `S` under homeomorphisms of the surgered space. -/
theorem IsCappedOff.iff_exists_homeomorph (h : IsCappedOff T F S) :
    IsCappedOff T F S' ↔ ∃ e : W ≃ₜ W', e '' S = S' :=
  ⟨fun h' => h.exists_homeomorph h', fun ⟨e, he⟩ => he ▸ h.image_homeomorph e⟩

/-- Non-example. The parallel of the tube alone cannot be capped off: it does not contain the
knot, so it is not a Seifert surface, although it meets the boundary torus in the parallel. -/
theorem not_isCappedOff_range_parallel :
    ¬ IsCappedOff T (Set.range fun t : ℝ => T 0 (t, 1)) S := by
  rintro ⟨hK, -, -⟩
  obtain ⟨t, ht⟩ := hK.carrier_subset (mem_iUnion.2 ⟨0, mem_range_self 0⟩)
  have h1 : T 0 (t, 1) = T 0 (0, 0) := ht.trans (T.core 0 0).symm
  exact one_ne_zero (T.disc_eq_of_apply_eq h1)

/-- Non-example. The empty set cannot be capped off. -/
theorem not_isCappedOff_empty : ¬ IsCappedOff T (∅ : Set M) S := by
  rintro ⟨hK, -, -⟩
  exact hK.nonempty.ne_empty rfl

/-- Non-example. The whole manifold cannot be capped off: it contains the whole solid torus of
the tube, not only an annulus. -/
theorem not_isCappedOff_univ : ¬ IsCappedOff T (univ : Set M) S := by
  intro h
  have h2 := ((inter_closedTube_eq_iff.1 h.2.1 0 (-1) (by simp)).1 trivial).2
  norm_num at h2

/-- Property. A capped-off surface contains a meridian disc, so it is not empty. -/
theorem IsCappedOff.nonempty (h : IsCappedOff T F S) : S.Nonempty := by
  obtain ⟨-, -, j, g, -, rfl⟩ := h
  exact ⟨g (⟨0, by simp⟩, 1), Or.inr ⟨_, rfl, rfl⟩⟩

/-- Property. A capped-off surface is not the whole surgered space: it misses the centre of the
meridian disc opposite to the cap. -/
theorem IsCappedOff.ne_univ (h : IsCappedOff T F S) : S ≠ univ := by
  obtain ⟨j, g, -, -, hg⟩ := h.exists_preimage_eq
  intro hS
  have hx : ((⟨0, by simp⟩, -1) : closedBall (0 : ℂ) 1 × Circle) ∈ g ⁻¹' S := by
    rw [hS]; trivial
  rw [hg] at hx
  have h2 : (-1 : Circle) = 1 := hx
  have h3 := congrArg (fun u : Circle => (u : ℂ)) h2
  norm_num at h3

/-- Property. A capped-off surface is compact. -/
theorem IsCappedOff.isCompact (h : IsCappedOff T F S) : IsCompact S := by
  obtain ⟨hK, -, j, g, ⟨c, -, hj, hg, -⟩, rfl⟩ := h
  have hval : IsClosedEmbedding (Subtype.val : T.exterior → M) :=
    T.isClosed_exterior.isClosedEmbedding_subtypeVal
  refine ((hval.isCompact_preimage hK.isCompact).image hj.continuous).union ?_
  refine IsCompact.image ?_ (hg 0).continuous
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact (isClosed_eq continuous_snd continuous_const).isCompact

/-- Existence. In a second countable Hausdorff 3-manifold every Seifert surface of a knot that
meets the solid torus of a tube exactly in the annulus between the knot and the parallel of the
tube can be capped off: some space obtained by the surgery along the parallel contains a
capped-off surface of it.  Together with `IsCappedOff.exists_homeomorph` this says that the
capped-off surface exists and is unique up to a homeomorphism of the surgered spaces. -/
theorem exists_isCappedOff.{u} {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M 1} (T : Knot.Tube K)
    {F : Set M} (hF : Knot.IsSeifertSurface K F)
    (hFT : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (T 0 (t, w) ∈ F ↔ w.im = 0 ∧ 0 ≤ w.re)) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (S : Set W), IsCappedOff T F S := by
  obtain ⟨W, _, hW⟩ := (exists_isDehnSurgery_iff T (fun _ => 0) (fun _ => 1)).2
    fun _ => isCoprime_zero_left.2 isUnit_one
  obtain ⟨j, g, hv⟩ := hW.exists_via
  have hg : g = fun _ => g 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hg] at hv
  exact ⟨W, inferInstance, _, hF, inter_closedTube_eq_iff.2 hFT, j, g 0, hv, rfl⟩

/-- Property. Capping off keeps the genus.  Suppose that the part of the Seifert surface in the
exterior of the knot is a compact connected orientable surface of genus `g` with one boundary
circle, and that its boundary points, the points without a neighbourhood homeomorphic to an open
subset of the plane, are exactly its points on the boundary torus.  Then every capping off is a
closed connected orientable surface of genus `g`: the meridian disc of the new solid torus fills
the hole. -/
theorem IsCappedOff.isOfType {g : ℕ} (h : IsCappedOff T F S)
    (hF : Surface.IsOfType ↥(Subtype.val ⁻¹' F : Set T.exterior) g 1 0)
    (hb : ∀ x : ↥(Subtype.val ⁻¹' F : Set T.exterior),
      ((x : T.exterior) : M) ∈ T.boundaryTorus 0 ↔
        ¬ ∃ φ : OpenPartialHomeomorph ↥(Subtype.val ⁻¹' F : Set T.exterior)
          (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source) :
    Surface.IsOfType S g 0 0 :=
  h.isOfType_of_isOfType hF hb

/-- Property. The genus of a capped-off surface is determined: under the hypotheses of the
previous test the capped-off surface is not a closed surface of any other genus. -/
theorem IsCappedOff.isOfType_iff {g g' : ℕ} (h : IsCappedOff T F S)
    (hF : Surface.IsOfType ↥(Subtype.val ⁻¹' F : Set T.exterior) g 1 0)
    (hb : ∀ x : ↥(Subtype.val ⁻¹' F : Set T.exterior),
      ((x : T.exterior) : M) ∈ T.boundaryTorus 0 ↔
        ¬ ∃ φ : OpenPartialHomeomorph ↥(Subtype.val ⁻¹' F : Set T.exterior)
          (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source) :
    Surface.IsOfType S g' 0 0 ↔ g' = g :=
  ⟨fun h' => Surface.IsOfType.genus_eq h' (h.isOfType_of_isOfType hF hb),
    fun hg => hg ▸ h.isOfType_of_isOfType hF hb⟩

end General

section Unknot

open Surgery.Unknot

/-- The hemisphere disc `x₃ = 0`, `x₂ ≥ 0` is a Seifert surface of the great circle. -/
theorem isSeifertSurface_hemisphereDisc :
    Knot.IsSeifertSurface Knot.SphereTube.greatCircle hemisphereDisc := by
  rw [greatCircle_eq_unknot_toSphere, hemisphereDisc_eq_page_one]
  exact Knot.OpenBook.isSeifertSurface_page 1

/-- Value. In the standard tube `(t, w) ↦ (e^{it}, w) / √(1 + |w|²)` of the great circle the
hemisphere disc `x₃ = 0`, `x₂ ≥ 0` is the union of the half-lines `w ≥ 0` of the discs: a point
of the tube lies on the disc if and only if its disc coordinate is a real number `≥ 0`. -/
theorem tube_zero_mem_hemisphereDisc_iff (t : ℝ) (w : ℂ) :
    Knot.SphereTube.tube 0 0 (t, w) ∈ hemisphereDisc ↔ w.im = 0 ∧ 0 ≤ w.re := by
  have e : Knot.SphereTube.tube 0 0 (t, w) = tubeFun (Circle.exp t) w := tubeMap_zero_eq t w
  have hp := hyp_pos w
  rw [e]
  show w.im / hyp w = 0 ∧ 0 ≤ w.re / hyp w ↔ _
  rw [div_eq_zero_iff, le_div_iff₀ hp, zero_mul]
  exact ⟨fun h => ⟨h.1.resolve_right hp.ne', h.2⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩

/-- Example. The spanning disc of the unknot, capped off in the zero surgery: the hemisphere disc
`x₃ = 0`, `x₂ ≥ 0` bounded by the great circle, capped off in `S¹ × S²` along the standard tube of
the great circle, is the sphere `{1} × S²`. -/
theorem isCappedOff_hemisphereDisc :
    IsCappedOff (Knot.SphereTube.tube 0) hemisphereDisc
      ({q | q.1 = 1} : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  ⟨isSeifertSurface_hemisphereDisc,
    inter_closedTube_eq_iff.2 fun t w _ => tube_zero_mem_hemisphereDisc_iff t w,
    extGlue, torusEmb, isDehnSurgeryVia_tube_zero, extGlue_image_union_torusEmb_image.symm⟩

/-- Example. The hypotheses of the test that capping off keeps the genus hold together for the
spanning disc of the unknot, which is capped off to the sphere `{1} × S²`: the part of the disc
in the exterior of the standard tube is a closed disc, a surface of genus zero with one boundary
circle, and its boundary points, the points without a neighbourhood homeomorphic to an open
subset of the plane, are exactly its points on the boundary torus. -/
theorem isCappedOff_hemisphereDisc_isOfType_exterior :
    IsCappedOff (Knot.SphereTube.tube 0) hemisphereDisc
        ({q | q.1 = 1} : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      Surface.IsOfType
        ↥(Subtype.val ⁻¹' hemisphereDisc : Set (Knot.SphereTube.tube 0).exterior) 0 1 0 ∧
      ∀ x : ↥(Subtype.val ⁻¹' hemisphereDisc : Set (Knot.SphereTube.tube 0).exterior),
        ((x : (Knot.SphereTube.tube 0).exterior) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
            (Knot.SphereTube.tube 0).boundaryTorus 0 ↔
          ¬ ∃ φ : OpenPartialHomeomorph
              ↥(Subtype.val ⁻¹' hemisphereDisc : Set (Knot.SphereTube.tube 0).exterior)
              (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source :=
  ⟨isCappedOff_hemisphereDisc, isOfType_hemisphereDisc_exterior,
    mem_boundaryTorus_iff_not_isPlanarAt⟩

/-- Example of the kind that the sources use. The great circle is the unknot of the 3-sphere, its
standard tube is zero-framed, and the hemisphere disc is a Seifert surface of the great circle
whose genus is the genus of the knot; capped off in the zero surgery it is the sphere
`{1} × S²`, a closed surface of the genus of the knot. -/
theorem isCappedOff_seifertSurface_greatCircle :
    Knot.SphereTube.greatCircle = Knot.unknot.toSphere ∧
      (Knot.SphereTube.tube 0).IsZeroFramed ∧
      Knot.IsSeifertSurface Knot.SphereTube.greatCircle hemisphereDisc ∧
      Surface.IsOfType hemisphereDisc (Knot.genus Knot.SphereTube.greatCircle) 1 0 ∧
      IsCappedOff (Knot.SphereTube.tube 0) hemisphereDisc
        ({q | q.1 = 1} : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      Surface.IsOfType
        ({q | q.1 = 1} : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        (Knot.genus Knot.SphereTube.greatCircle) 0 0 := by
  refine ⟨greatCircle_eq_unknot_toSphere, Knot.SphereTube.isZeroFramed_tube_zero,
    isSeifertSurface_hemisphereDisc, ?_, isCappedOff_hemisphereDisc, ?_⟩
  · rw [greatCircle_eq_unknot_toSphere, Knot.OpenBook.genus_unknot_toSphere,
      hemisphereDisc_eq_page_one]
    exact Knot.OpenBook.isOfType_page 1
  · rw [greatCircle_eq_unknot_toSphere, Knot.OpenBook.genus_unknot_toSphere]
    exact (TopManifold.isOfType_singleton_prod_sphere 1).of_homeomorph
      (Homeomorph.setCongr (by ext q; simp))

/-- Value. The cappings off of the spanning disc of the unknot in the zero surgery are exactly
the images of the sphere `{1} × S²` under the homeomorphisms from `S¹ × S²`. -/
theorem isCappedOff_hemisphereDisc_iff {W : Type*} [TopologicalSpace W] (S : Set W) :
    IsCappedOff (Knot.SphereTube.tube 0) hemisphereDisc S ↔
      ∃ e : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ W, e '' {q | q.1 = 1} = S :=
  isCappedOff_hemisphereDisc.iff_exists_homeomorph

/-- The sphere `{1} × S²`, as a set cut out by an equation, is the product of a point and the
sphere. -/
theorem setOf_fst_eq_one :
    ({q | q.1 = 1} : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
      ({1} : Set Circle) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  ext q
  simp

/-- Example. A capped-off spanning disc of the unknot is a non-separating sphere in the zero
surgery: a locally flat closed surface of genus zero whose complement is connected. -/
theorem IsCappedOff.isProperSubmanifold_of_hemisphereDisc {W : Type*} [TopologicalSpace W]
    {S : Set W} (h : IsCappedOff (Knot.SphereTube.tube 0) hemisphereDisc S) :
    TopManifold.IsProperSubmanifold 3 2 S ∧ Surface.IsOfType S 0 0 0 ∧ IsConnected Sᶜ := by
  obtain ⟨e, rfl⟩ := (isCappedOff_hemisphereDisc_iff S).1 h
  rw [setOf_fst_eq_one]
  refine ⟨(TopManifold.isProperSubmanifold_singleton_prod_sphere 1).image_homeomorph e,
    (TopManifold.isOfType_singleton_prod_sphere 1).of_homeomorph (e.image _), ?_⟩
  rw [← image_compl_eq e.bijective]
  exact (TopManifold.isConnected_compl_singleton_prod_sphere 1).image e e.continuous.continuousOn

/-- Property. Every capping off of the spanning disc of the unknot in `S¹ × S²` is connected. -/
theorem isConnected_of_isCappedOff_hemisphereDisc :
    ∀ S : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsCappedOff (Knot.SphereTube.tube 0) hemisphereDisc S → IsConnected S := by
  intro S h
  obtain ⟨e, rfl⟩ := (isCappedOff_hemisphereDisc_iff S).1 h
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    simp
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  rw [setOf_fst_eq_one]
  exact (isConnected_singleton.prod isConnected_univ).image e e.continuous.continuousOn

/-- Non-example. The opposite spanning disc of the unknot, the hemisphere disc `x₃ = 0`,
`x₂ ≤ 0`, is a Seifert surface of the great circle, but it meets the solid torus of the standard
tube in the annulus opposite to the one between the knot and the parallel: it cannot be capped
off along this tube. -/
theorem not_isCappedOff_page_neg_one :
    ∀ S : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ¬ IsCappedOff (Knot.SphereTube.tube 0) (Knot.OpenBook.page (-1)) S := by
  intro S hS
  have h1 : Knot.SphereTube.tube 0 0 (0, -1) ∈ Knot.OpenBook.page (-1) := by
    have e : Knot.SphereTube.tube 0 0 (0, -1) = tubeFun (Circle.exp 0) (-1) :=
      tubeMap_zero_eq 0 (-1)
    rw [e]
    refine ⟨1 / hyp (-1), by have := hyp_pos (-1); positivity, ?_⟩
    apply Complex.ext
    · rw [Knot.OpenBook.z₂_re]
      show (-1 : ℂ).re / hyp (-1) = _
      simp
      ring
    · rw [Knot.OpenBook.z₂_im]
      show (-1 : ℂ).im / hyp (-1) = _
      simp
  have h2 := ((hS.mem_iff 0 (-1) (by simp)).1 h1).2
  norm_num at h2

/-- Non-example. The parallel of the standard tube of the great circle is not capped off to
anything in the zero surgery on the unknot. -/
theorem not_isCappedOff_range_parallel_tube_zero :
    ∀ S : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ¬ IsCappedOff (Knot.SphereTube.tube 0)
        (Set.range fun t : ℝ => Knot.SphereTube.tube 0 0 (t, 1)) S :=
  fun _ => not_isCappedOff_range_parallel

end Unknot

section HoledTorus

/-- Example of genus one. The unknot of `ℝ³`, the unit circle of the plane `x₂ = 0`, also bounds a
torus with one hole: the part `x₂ ≤ 0` of the torus `x₁² (7 + x₀²) = (9 - s) (s - 1)`, where
`s = 8 (1 + x₂)² + x₀²`, a Seifert surface of genus one.  In the tube `Knot.handleTube` of the
unknot it is the union of the half-lines `w ≥ 0` of the discs, so it meets the solid torus in the
annulus between the knot and the parallel, and it can be capped off in the surgery along this
parallel. -/
theorem exists_isCappedOff_handleSurface :
    Knot.handleSurface = {q : EuclideanSpace ℝ (Fin 3) | q 1 ^ 2 * (7 + q 0 ^ 2) -
        (9 - (8 * (1 + q 2) ^ 2 + q 0 ^ 2)) * (8 * (1 + q 2) ^ 2 + q 0 ^ 2 - 1) = 0 ∧ q 2 ≤ 0} ∧
      Knot.IsSeifertSurface Knot.unknot Knot.handleSurface ∧
      Surface.IsOfType ↥Knot.handleSurface 1 1 0 ∧
      (∀ (t : ℝ) (w : ℂ), Knot.handleTube 0 (t, w) ∈ Knot.handleSurface ↔ w.im = 0 ∧ 0 ≤ w.re) ∧
      ∃ (W : Type) (_ : TopologicalSpace W) (S : Set W),
        IsCappedOff Knot.handleTube Knot.handleSurface S :=
  ⟨rfl, Knot.isSeifertSurface_unknot_handleSurface, Knot.isOfType_handleSurface,
    Knot.handleTube_mem_handleSurface_iff,
    exists_isCappedOff Knot.handleTube Knot.isSeifertSurface_unknot_handleSurface
      fun t w _ => Knot.handleTube_mem_handleSurface_iff t w⟩

/-- Non-example. The flat unit disc is a Seifert surface of the unknot of `ℝ³`, of least genus,
but the parallel of the tube `Knot.handleTube` runs outside the unit circle and so off the disc:
with respect to this tube no set is the disc capped off. -/
theorem not_isCappedOff_disc_handleTube {W : Type*} [TopologicalSpace W] (S : Set W) :
    ¬ IsCappedOff Knot.handleTube
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} S := by
  intro h
  have h1 := (h.mem_iff 0 1 (by simp)).2 ⟨Complex.one_im, by simp⟩
  exact absurd h1.2 (not_le.2 (Knot.one_lt_sq_add_sq_handleTube 0))

/-- Example of genus one, the genus is kept. The hypotheses of the test that capping off keeps the
genus hold for the torus with one hole and the tube `Knot.handleTube`: the part of the holed torus
in the exterior of the tube is again a surface of genus one with one boundary circle, and its
boundary points, the points without a neighbourhood homeomorphic to an open subset of the plane,
are exactly its points on the boundary torus.  So every capping off of the holed torus along this
tube is a closed surface of genus one and of no other genus; in particular it is not a sphere,
although the knot is the unknot. -/
theorem IsCappedOff.isOfType_handleSurface_iff {W : Type*} [TopologicalSpace W] {S : Set W}
    (h : IsCappedOff Knot.handleTube Knot.handleSurface S) (g : ℕ) :
    Surface.IsOfType S g 0 0 ↔ g = 1 :=
  h.isOfType_iff Knot.isOfType_handleSurface_exterior
    Knot.mem_boundaryTorus_handleTube_iff_not_isPlanarAt

/-- Example of genus one, in full. Some set is the holed torus capped off along the tube
`Knot.handleTube`, and it is a closed surface of genus one. -/
theorem exists_isCappedOff_handleSurface_isOfType :
    ∃ (W : Type) (_ : TopologicalSpace W) (S : Set W),
      IsCappedOff Knot.handleTube Knot.handleSurface S ∧ Surface.IsOfType S 1 0 0 ∧
        ¬ Surface.IsOfType S 0 0 0 := by
  obtain ⟨W, _, S, hS⟩ := exists_isCappedOff_handleSurface.2.2.2.2
  exact ⟨W, inferInstance, S, hS, (hS.isOfType_handleSurface_iff 1).2 rfl,
    fun h0 => absurd ((hS.isOfType_handleSurface_iff 0).1 h0) (by norm_num)⟩

end HoledTorus

end Manifold3
