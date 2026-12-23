/-
Polyhedral surfaces with half bands, in general position to graphs.
-/
import Canon.Manifold3.Hierarchy.Proofs.Realise
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.Levels
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.PolyhedralModel
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.PolyhedralNear
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.SegmentGraphs

/-!
# Polyhedral surfaces in general position

A smooth witness surface in a component of a manifold is carried by a homeomorphism to a polyhedral
surface in any polyhedron homeomorphic to the component, with a polyhedral half band, that crosses
a given polyhedral graph and two given polyhedral parts of it transversally.  A compact part of the
rims that a given homeomorphism puts into an open part of the boundary stays in that part.

## Main definitions and results

* `Manifold3.Hyperbolisation.IsPolyhedralBand A S H`.
* `Manifold3.Hyperbolisation.IsTransverseBand S H P`.
* `Manifold3.Hyperbolisation.IsPolyhedralBand.image`: polyhedral bands move along piecewise-affine
  bijections.
* `Manifold3.Hyperbolisation.exists_polyhedralBand`.
-/

open Set Function Topology Geometry Geometry.SimplicialComplex NormalSurface NormalSurfaces
open NormalSurfaces.Retriangulate TetrahedralGluing NormalSurfaces.Haken
open NormalSurfaces.Haken.Hierarchy Canon
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The surface `S` is a connected witness of the polyhedron `A`, and `H` is the polyhedral upper
half of one of its bands. -/
structure IsPolyhedralBand (A S H : Set E) : Prop where
  subset : H ⊆ A
  surface_subset : S ⊆ H
  isCompactPolyhedron : IsCompactPolyhedron H
  surface_isCompactPolyhedron : IsCompactPolyhedron S
  witness : IsTopologicalHaken.IsWitness (Subtype.val ⁻¹' S : Set A)
  isConnected : IsConnected S
  exists_collar : ∃ c : (Subtype.val ⁻¹' S : Set A) × ℝ → A, IsOpenEmbedding c ∧
    (∀ y, c (y, 0) = y) ∧ Subtype.val '' (c '' {p | p.2 ∈ Icc (0 : ℝ) 1}) = H

/-- The graph `P` crosses the surface `S` with the half band `H` at finitely many points, each
reached from both sides. -/
def IsTransverseBand (S H P : Set E) : Prop :=
  (P ∩ S).Finite ∧ ∀ z ∈ P ∩ S, z ∈ closure (P ∩ (H \ S)) ∧ z ∈ closure (P \ H)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A map continuous on a closed set carries closures there to closures. -/
theorem mem_closure_image {A B : Set E} {f : E → F} (hf : ContinuousOn f A) (hA : IsClosed A)
    (hB : B ⊆ A) {z : E} (hz : z ∈ closure B) : f z ∈ closure (f '' B) :=
  ((hf z (closure_minimal hB hA hz)).mono hB).mem_closure_image hz

/-- Transversality moves along a piecewise-affine bijection. -/
theorem IsTransverseBand.image [FiniteDimensional ℝ E] {A S H P : Set E}
    (h : IsTransverseBand S H P) (hA : IsCompactPolyhedron A) {f : E → F}
    (hf : IsPiecewiseAffineOn f A) (hinj : InjOn f A) (hS : S ⊆ A) (hH : H ⊆ A) (hP : P ⊆ A) :
    IsTransverseBand (f '' S) (f '' H) (f '' P) := by
  have hAc : IsClosed A := (GluingSpines.isCompact_of_isCompactPolyhedron hA).isClosed
  have hPS : f '' P ∩ f '' S = f '' (P ∩ S) := (hinj.image_inter hP hS).symm
  refine ⟨hPS ▸ h.1.image f, fun z hz => ?_⟩
  rw [hPS] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  constructor
  · refine closure_mono ?_ (mem_closure_image hf.1 hAc (inter_subset_left.trans hP) (h.2 x hx).1)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨mem_image_of_mem f hy.1, mem_image_of_mem f hy.2.1, fun ⟨w, hw, e⟩ =>
      hy.2.2 (hinj (hS hw) (hH hy.2.1) e ▸ hw)⟩
  · refine closure_mono ?_ (mem_closure_image hf.1 hAc (sdiff_subset.trans hP) (h.2 x hx).2)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨mem_image_of_mem f hy.1, fun ⟨w, hw, e⟩ => hy.2 (hinj (hH hw) (hP hy.1) e ▸ hw)⟩

/-- Polyhedral bands move along piecewise-affine bijections. -/
theorem IsPolyhedralBand.image [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {A S H : Set E}
    {B : Set F} (h : IsPolyhedralBand A S H) (hA : IsCompactPolyhedron A) {f : E → F}
    (hf : IsPiecewiseAffineBijOn f A B) (hB : TopManifold.IsTopologicalManifold 3 B) :
    IsPolyhedralBand B (f '' S) (f '' H) ∧
      ∃ e : A ≃ₜ B, (∀ x, (e x : F) = f x) ∧
        e '' (Subtype.val ⁻¹' S) = Subtype.val ⁻¹' (f '' S) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1
    (GluingSpines.isCompact_of_isCompactPolyhedron hA)
  let e : A ≃ₜ B := Continuous.homeoOfEquivCompactToT2 (f := hf.bijOn.equiv f)
    ((continuousOn_iff_continuous_domRestrict.1 hf.isPiecewiseAffineOn.1).subtype_mk _)
  have he : ∀ x, (e x : F) = f x := fun x => rfl
  have hSA : S ⊆ A := h.surface_subset.trans h.subset
  have himg : e '' (Subtype.val ⁻¹' S) = Subtype.val ⁻¹' (f '' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨⟨x, hSA hx⟩, hx, Subtype.ext hy⟩
  refine ⟨⟨(image_mono h.subset).trans hf.bijOn.image_eq.le, image_mono h.surface_subset,
    GluingSpines.isCompactPolyhedron_image h.isCompactPolyhedron
      (hf.isPiecewiseAffineOn.mono h.subset),
    GluingSpines.isCompactPolyhedron_image h.surface_isCompactPolyhedron
      (hf.isPiecewiseAffineOn.mono hSA), himg ▸ isWitness_image_of_isOpenEmbedding h.witness
        e.isOpenEmbedding e.isClosedEmbedding.isClosed_range hB,
    h.isConnected.image f (hf.isPiecewiseAffineOn.1.mono hSA), ?_⟩, e, he, himg⟩
  obtain ⟨c, hc, hc0, hcH⟩ := h.exists_collar
  let κ : (Subtype.val ⁻¹' S : Set A) ≃ₜ (Subtype.val ⁻¹' (f '' S) : Set B) :=
    (e.image _).trans (Homeomorph.setCongr himg)
  refine ⟨fun p => e (c (κ.symm p.1, p.2)),
    e.isOpenEmbedding.comp (hc.comp (κ.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id)),
    fun y => ?_, ?_⟩
  · show e (c (κ.symm y, 0)) = y
    rw [hc0]
    exact congrArg Subtype.val (κ.apply_symm_apply y)
  · rw [← hcH]
    ext z
    constructor
    · rintro ⟨_, ⟨⟨y, t⟩, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨(κ.symm y, t), ht, rfl⟩, rfl⟩, (he _).symm⟩
    · rintro ⟨_, ⟨_, ⟨⟨y, t⟩, ht, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨(κ y, t), ht, rfl⟩, by simp [he]⟩

/-- A flat tetrahedron is a compact polyhedron. -/
theorem isCompactPolyhedron_placeMap_image {N : ℕ} {τ : Type} (V : τ → Fin 4 → Fin N) (t : τ) :
    IsCompactPolyhedron (placeMap V t '' stdSimplex ℝ (Fin 4)) := by
  rw [← convexHull_basis_eq_stdSimplex, LinearMap.image_convexHull]
  exact GluingSpines.isCompactPolyhedron_convexHull ((finite_range _).image _)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [FiniteDimensional ℝ E]

/-- **A witness in general position.** The surface becomes a polyhedral one that crosses the graph
and two polyhedral parts of it transversally, by a homeomorphism of its component to the polyhedron
that keeps a compact part of the rims where a given one puts it in the boundary. -/
theorem exists_polyhedralBand (hor : Canon.IsOrientableManifold 3 M) {S₀ : Set M}
    (hS₀ : IsCompact S₀) (D : CutFrame S₀) (hw : IsTopologicalHaken.IsWitness S₀)
    (hconn : IsConnected S₀) {U : Set M} (hU : IsClopen U) (hUc : IsConnected U) (hSU : S₀ ⊆ U)
    {A : Set E} (hA : IsCompactPolyhedron A) (e : U ≃ₜ A) {P : Set E} (hP : IsPolyhedralGraph P)
    (hPA : P ⊆ A) {Q : Set E} (hQ : IsCompactPolyhedron Q) (hQP : Q ⊆ P) {L : Set E}
    (hL : IsCompactPolyhedron L) (hLP : L ⊆ P) {Z : Set M}
    (hZ : IsCompact Z) (hZS : Z ⊆ S₀) (hZb : Z ⊆ TopManifold.boundary 3 M) {Y : Set A}
    (hY : IsOpen (Subtype.val ⁻¹' Y : Set (TopManifold.boundary 3 A)))
    (hZY : ∀ u : U, (u : M) ∈ Z → e u ∈ Y) :
    ∃ S H : Set E, IsPolyhedralBand A S H ∧ IsTransverseBand S H P ∧ IsTransverseBand S H Q ∧
      IsTransverseBand S H L ∧
      ∃ g : U ≃ₜ A, g '' (Subtype.val ⁻¹' S₀) = Subtype.val ⁻¹' S ∧
        ∀ u : U, (u : M) ∈ Z → g u ∈ Y := by
  classical
  obtain ⟨d, V, y, f, hd, hlab, hy, hfS, hfZ⟩ := exists_flatRealisation hS₀ D
  have hX := hor.of_homeomorph f
  have hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) := .ofOther hX.1
  have hflat : f '' S₀ = flatSet V y := by
    refine Subtype.val_injective.image_injective ?_
    rw [← image_comp, hfS]
    ext w
    simp only [mem_iUnion, mem_image, flatSet, mem_ofPred_eq]
    constructor
    · rintro ⟨t, v, hv, rfl⟩
      have hin : placeMap V t v ∈ Subtype.val '' (f '' S₀) := by
        rw [← image_comp, hfS]
        exact mem_iUnion.2 ⟨t, v, hv, rfl⟩
      obtain ⟨p, -, hp⟩ := hin
      exact ⟨p, ⟨t, v, hv, hp.symm⟩, hp⟩
    · rintro ⟨p, ⟨t, v, hv, hp⟩, rfl⟩
      exact ⟨t, v, hv, hp⟩
  have hwd : IsTopologicalHaken.IsWitness (flatSet V y) := hflat ▸
    isWitness_image_of_isOpenEmbedding hw f.isOpenEmbedding f.isClosedEmbedding.isClosed_range hM
  have hconnd : IsConnected (flatSet V y) := hflat ▸ hconn.image _ f.continuous.continuousOn
  -- the component
  set U₁ : Set (tetrahedraSpace d) := f '' U
  have hU₁ : IsClopen U₁ := ⟨f.isClosedMap _ hU.1, f.isOpenMap _ hU.2⟩
  have hU₁c : IsConnected U₁ := hUc.image _ f.continuous.continuousOn
  set Ud : Set (Fin (d.1 + 1) → ℝ) := Subtype.val '' U₁
  have hUd : IsCompactPolyhedron Ud :=
    isCompactPolyhedron_of_isClopen isCompactPolyhedron_tetrahedraSpace hU₁
  let ι : Ud ≃ₜ U₁ := (IsEmbedding.subtypeVal.homeomorphImage U₁).symm
  have hUdM : TopManifold.IsTopologicalManifold 3 Ud := by
    refine hM.of_isOpenEmbedding (f := fun x => (ι x : tetrahedraSpace d)) ?_
    exact hU₁.2.isOpenEmbedding_subtypeVal.comp ι.isOpenEmbedding
  -- the part to be kept, with room around it
  obtain ⟨O, hO, hOY⟩ := isOpen_induced_iff.1 hY
  have hYO : ∀ a ∈ TopManifold.boundary 3 A, a ∈ Y ↔ a ∈ O := fun a ha =>
    (Set.ext_iff.1 hOY ⟨a, ha⟩).symm
  have hbdU : ∀ u : U, e u ∈ TopManifold.boundary 3 A ↔ (u : M) ∈ TopManifold.boundary 3 M :=
    fun u => by
    rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding,
      ← TopManifold.mem_boundary_iff_of_isOpenEmbedding hU.2.isOpenEmbedding_subtypeVal]
  obtain ⟨K₀, hK₀W, hK₀, hlevel⟩ := exists_levelCut hd hX hlab hy hwd hconnd
    (W := f '' (Subtype.val '' (e ⁻¹' O))) (hZ.image f.continuous) (hflat ▸ image_mono hZS)
    (f.isOpenMap _ (hU.2.isOpenMap_subtype_val _ (hO.preimage e.continuous)))
    (image_mono fun z hz => ⟨⟨z, hSU (hZS hz)⟩,
      (hYO _ ((hbdU _).2 (hZb hz))).1 (hZY ⟨z, hSU (hZS hz)⟩ hz), rfl⟩)
  have hK₀U : K₀ ⊆ U₁ := hK₀W.trans (image_mono (Subtype.coe_image_subset _ _))
  let Kd : Set Ud := (fun x : Ud => (ι x : tetrahedraSpace d)) ⁻¹'
    (K₀ ∩ TopManifold.boundary 3 (tetrahedraSpace d))
  have hiU : IsOpenEmbedding fun x : Ud => (ι x : tetrahedraSpace d) :=
    hU₁.2.isOpenEmbedding_subtypeVal.comp ι.isOpenEmbedding
  have hKd : IsCompact Kd := (hiU.isEmbedding.toIsInducing.isCompact_preimage_iff fun z hz =>
    ⟨ι.symm ⟨z, hK₀U hz.1⟩, congrArg Subtype.val (ι.apply_symm_apply _)⟩).2
      (hK₀.inter_right (by
        rw [← TopManifold.image_boundary f, TopManifold.boundary_eq_modelBoundary]
        exact f.isClosedMap _ ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp))))
  have hKdb : Kd ⊆ TopManifold.boundary 3 Ud := fun x hx =>
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding hiU x).1 hx.2
  have hKdY : MapsTo (ι.trans ((f.image U).symm.trans e)) Kd Y := fun x hx => by
    refine (hYO _ ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (ι.trans ((f.image U).symm.trans e)).isOpenEmbedding x).2 (hKdb hx))).2 ?_
    obtain ⟨_, ⟨u, hu, rfl⟩, hux⟩ := hK₀W hx.1
    have he' : (f.image U).symm (ι x) = u :=
      (f.image U).symm_apply_eq.2 (Subtype.ext hux.symm)
    show e ((f.image U).symm (ι x)) ∈ O
    rw [he']
    exact hu
  obtain ⟨fA, gA, hfA, hgA, hinv, hfAK⟩ := exists_piecewiseAffine_bijOn_near hUd hA hUdM
    (hU₁c.image _ continuous_subtype_val.continuousOn) (ι.trans ((f.image U).symm.trans e)) hKd
    hKdb hY hKdY
  -- the pulled back graph, cut into segments inside tetrahedra
  obtain ⟨V₀, hlab₀, -, -, -, -, hspace⟩ := exists_cornerLabels hd
  obtain rfl : V = V₀ :=
    funext fun t => funext fun b => Fin.ext ((hlab t b).symm.trans (hlab₀ t b))
  have hspace' : tetrahedraSpace d = ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4) := by
    rw [hspace]
    refine iUnion_congr fun t => ?_
    rw [image_univ]
    ext w
    exact ⟨fun ⟨v, hv⟩ => ⟨v, v.2, hv⟩, fun ⟨v, hv, hw⟩ => ⟨⟨v, hv⟩, hw⟩⟩
  have hP' : IsPolyhedralGraph (gA '' P) := hP.image hA hPA hgA.isPiecewiseAffineOn
  have hP'U : gA '' P ⊆ Ud := (image_mono hPA).trans hgA.bijOn.image_eq.le
  obtain ⟨K, hK, hKsp, hfull⟩ := CommonTriangulation.exists_triangulation
    (isCompactPolyhedron_tetrahedraSpace (d := d))
    (B := fun i : Option (Option (Option (Fin (tetraList d).length))) =>
      i.elim (gA '' Q) fun j => j.elim (gA '' L) fun k =>
        k.elim (gA '' P) fun t => placeMap V t '' stdSimplex ℝ (Fin 4))
    (fun i => by
      rcases i with _ | _ | _ | t
      exacts [GluingSpines.isCompactPolyhedron_image hQ
        (hgA.isPiecewiseAffineOn.mono (hQP.trans hPA)), GluingSpines.isCompactPolyhedron_image hL
        (hgA.isPiecewiseAffineOn.mono (hLP.trans hPA)), hP'.1,
        isCompactPolyhedron_placeMap_image V t])
    (fun i => by
      rcases i with _ | _ | _ | t
      exacts [((image_mono hQP).trans hP'U).trans (Subtype.coe_image_subset _ _),
        ((image_mono hLP).trans hP'U).trans (Subtype.coe_image_subset _ _),
        hP'U.trans (Subtype.coe_image_subset _ _),
        hspace'.symm ▸ subset_iUnion (fun t => placeMap V t '' stdSimplex ℝ (Fin 4)) t])
  have hPf : IsFullIn K (gA '' P) := hfull (some (some none))
  have hends : ∀ s ∈ {s ∈ K.faces | ↑s ⊆ gA '' P}, ∃ σ : (Fin (d.1 + 1) → ℝ) × (Fin (d.1 + 1) → ℝ),
      convexHull ℝ (↑s : Set (Fin (d.1 + 1) → ℝ)) = segment ℝ σ.1 σ.2 ∧ σ.1 ∈ s ∧ σ.2 ∈ s := by
    intro s hs
    rcases Nat.lt_or_ge s.card 2 with h2 | h2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
        (le_antisymm (by omega) (K.nonempty_of_mem_faces hs.1).card_pos)
      exact ⟨(a, a), by simp, by simp, by simp⟩
    · obtain ⟨a, b, -, rfl⟩ :=
        Finset.card_eq_two.1 (le_antisymm (hP'.card_le_two hPf hs.1 hs.2) h2)
      exact ⟨(a, b), by simp [convexHull_pair], by simp, by simp⟩
  choose σ hσ hσ₁ hσ₂ using hends
  let σs := (hK.sep fun s => ↑s ⊆ gA '' P).toFinset.attach.image fun s =>
    σ s.1 ((hK.sep _).mem_toFinset.1 s.2)
  have hσs : ∀ p ∈ σs, ∃ t, p.1 ∈ placeMap V t '' stdSimplex ℝ (Fin 4) ∧
      p.2 ∈ placeMap V t '' stdSimplex ℝ (Fin 4) := by
    intro p hp
    obtain ⟨⟨s, hs⟩, -, rfl⟩ := Finset.mem_image.1 hp
    have hs' := ((hK.sep _).mem_toFinset.1 hs : s ∈ K.faces ∧ ↑s ⊆ gA '' P)
    obtain ⟨c, hc⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs'.1)
    have hcd : c ∈ tetrahedraSpace d := hKsp ▸ openFace_subset_space hs'.1 hc
    rw [hspace'] at hcd
    obtain ⟨t, ht⟩ := mem_iUnion.1 hcd
    have hft : IsFullIn K (placeMap V t '' stdSimplex ℝ (Fin 4)) := hfull (some (some (some t)))
    have hsub := hft.subset_of_mem hs'.1 hc ht
    exact ⟨t, hsub (hσ₁ s hs'), hsub (hσ₂ s hs')⟩
  obtain ⟨S, c, ⟨Θ, hΘ, hΘZ⟩, hSw, hSc, -, hc, hc0, hSp, hHp, hcompl, hcross⟩ := hlevel σs hσs
  set H := Subtype.val '' (c '' {p | p.2 ∈ Icc (0 : ℝ) 1})
  -- the level lies in the component
  have hband : c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = f '' (D.slab '' {p | |(p.2 : ℝ)| < 1}) := by
    refine compl_injective (Subtype.val_injective.image_injective ?_)
    rw [hcompl, ← hfZ, image_comp, f.image_compl]
  have hcol : ∀ (x : S) (s : ℝ), c (x, s) ∈ U₁ := fun x s => by
    have hx : c (x, 0) ∈ U₁ := by
      have hx' : c (x, 0) ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := ⟨(x, 0), by norm_num, rfl⟩
      rw [hband] at hx'
      obtain ⟨_, ⟨⟨x₀, r⟩, -, rfl⟩, hxe⟩ := hx'
      refine ⟨_, ?_, hxe⟩
      have hpre : IsPreconnected (range fun r : Ioo (-3 : ℝ) 3 => D.slab (x₀, r)) := by
        have : PreconnectedSpace (Ioo (-3 : ℝ) 3) :=
          isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
        exact isPreconnected_range (D.isOpenEmbedding.continuous.comp (by fun_prop))
      refine hpre.subset_isClopen hU ⟨x₀, ⟨⟨0, by norm_num⟩, ?_⟩, hSU x₀.2⟩ ⟨r, rfl⟩
      exact D.slab_zero x₀
    exact (isPreconnected_range (hc.continuous.comp (continuous_const.prodMk continuous_id))
      ).subset_isClopen hU₁ ⟨c (x, 0), ⟨0, rfl⟩, hx⟩ ⟨s, rfl⟩
  have hSU₁ : S ⊆ U₁ := fun x hx => by
    have h := hcol ⟨x, hx⟩ 0
    rwa [hc0] at h
  have hΘU : Θ '' U₁ = U₁ := by
    have hne : (Θ '' U₁ ∩ U₁).Nonempty := by
      obtain ⟨x, hx⟩ := hSc.nonempty
      refine ⟨x, ?_, hSU₁ hx⟩
      rw [hΘ] at hx
      refine image_mono (fun z hz => ?_) hx
      rw [← hflat] at hz
      exact image_mono hSU hz
    exact Subset.antisymm
      ((hU₁c.image _ Θ.continuous.continuousOn).isPreconnected.subset_isClopen hU₁ hne)
      (hU₁c.isPreconnected.subset_isClopen ⟨Θ.isClosedMap _ hU₁.1, Θ.isOpenMap _ hU₁.2⟩
        (inter_comm (Θ '' U₁) U₁ ▸ hne))
  -- the band in the component
  have hSd : Subtype.val '' S ⊆ Ud := image_mono hSU₁
  have hHd : H ⊆ Ud := image_mono (by
    rintro _ ⟨p, -, rfl⟩
    exact hcol p.1 p.2)
  have hbandd : IsPolyhedralBand Ud (Subtype.val '' S) H := by
    have hi : IsOpenEmbedding fun x : Ud => (ι x : tetrahedraSpace d) :=
      hU₁.2.isOpenEmbedding_subtypeVal.comp ι.isOpenEmbedding
    have hiv : ∀ x : Ud, ((ι x : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) = x := fun x =>
      congrArg Subtype.val ((IsEmbedding.subtypeVal.homeomorphImage U₁).apply_symm_apply x)
    have himg : (fun x : Ud => (ι x : tetrahedraSpace d)) '' (Subtype.val ⁻¹' (Subtype.val '' S))
        = S := by
      ext z
      constructor
      · rintro ⟨x, ⟨z', hz', hzx⟩, rfl⟩
        show (ι x : tetrahedraSpace d) ∈ S
        rwa [show (ι x : tetrahedraSpace d) = z' from Subtype.ext ((hiv x).trans hzx.symm)]
      · exact fun hz => ⟨⟨z, hSd ⟨z, hz, rfl⟩⟩, ⟨z, hz, rfl⟩, Subtype.ext (hiv _)⟩
    have hrange : range (fun x : Ud => (ι x : tetrahedraSpace d)) = U₁ := by
      rw [range_comp' Subtype.val ι, ι.surjective.range_eq, image_univ, Subtype.range_coe]
    refine ⟨hHd, fun z hz => ?_, hHp, hSp, ?_, hSc.image _ continuous_subtype_val.continuousOn,
      ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hz
      exact ⟨z, ⟨(⟨z, hz⟩, 0), by norm_num, hc0 _⟩, rfl⟩
    · exact ⟨(himg.symm ▸ hSw.1 : TopManifold.IsProperSubmanifold 3 2 _
          ).of_image_of_isOpenEmbedding hi,
        (himg.symm ▸ hSw.2.1 : IsTwoSided _).of_image_of_isOpenEmbedding hi
          (by rw [hrange]; exact hU₁.1),
        (himg.symm ▸ hSw.2.2 : IsIncompressible _).of_image_of_isOpenEmbedding hi⟩
    · let κ : (Subtype.val ⁻¹' (Subtype.val '' S) : Set Ud) ≃ₜ S :=
        (hi.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr himg)
      let c' : (Subtype.val ⁻¹' (Subtype.val '' S) : Set Ud) × ℝ → Ud := fun p =>
        ⟨c (κ p.1, p.2), mem_image_of_mem _ (hcol _ _)⟩
      have hval : ∀ p, ((ι (c' p) : tetrahedraSpace d)) = c (κ p.1, p.2) := fun p =>
        Subtype.ext (hiv _)
      refine ⟨c', IsOpenEmbedding.of_comp _ hi ?_, fun x => ?_, ?_⟩
      · rw [show (fun x : Ud => (ι x : tetrahedraSpace d)) ∘ c' = c ∘ Prod.map κ id from funext hval]
        exact hc.comp (κ.isOpenEmbedding.prodMap IsOpenEmbedding.id)
      · refine Subtype.ext ?_
        show (c (κ x, 0) : Fin (d.1 + 1) → ℝ) = _
        rw [hc0]
        exact hiv x.1
      · ext z
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨_, ⟨(κ p.1, p.2), hp, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨⟨x, s⟩, hs, rfl⟩, rfl⟩
          exact ⟨_, ⟨(κ.symm x, s), hs, rfl⟩, by simp [c']⟩
  have htransverse : ∀ B ⊆ gA '' P, IsFullIn K B →
      IsTransverseBand (Subtype.val '' S) H B := fun B hBP hBf => by
    have hcover : ∀ z ∈ B, ∃ p ∈ σs, z ∈ segment ℝ p.1 p.2 ∧
        segment ℝ p.1 p.2 ⊆ B := fun z hz => by
      obtain ⟨s, hs, hsB, hzs⟩ := hBf.exists_face hz
      have hsP : ↑s ⊆ gA '' P := hsB.trans hBP
      refine ⟨σ s ⟨hs, hsP⟩, Finset.mem_image.2 ⟨⟨s, (hK.sep _).mem_toFinset.2 ⟨hs, hsP⟩⟩,
        Finset.mem_attach _ _, rfl⟩, hσ s ⟨hs, hsP⟩ ▸ hzs, ?_⟩
      exact hσ s ⟨hs, hsP⟩ ▸ hBf.convexHull_subset hs hsB
    refine ⟨(σs.finite_toSet.biUnion fun p hp => (hcross p hp).1).subset fun z hz => ?_,
      fun z hz => ?_⟩
    · obtain ⟨p, hp, hzp, -⟩ := hcover z hz.1
      exact mem_biUnion hp ⟨hzp, hz.2⟩
    · obtain ⟨p, hp, hzp, hpP⟩ := hcover z hz.1
      obtain ⟨h1, h2⟩ := (hcross p hp).2.2.2 z ⟨hzp, hz.2⟩
      exact ⟨closure_mono (inter_subset_inter_left _ hpP) h1,
        closure_mono (sdiff_subset_sdiff_left hpP) h2⟩
  have : Nonempty U := hUc.nonempty.to_subtype
  obtain ⟨hbandA, eA, heA, -⟩ := hbandd.image hUd hfA (.ofOther
    ((hor.of_isOpenEmbedding hU.2.isOpenEmbedding_subtypeVal).of_homeomorph e).1)
  have himage : ∀ B ⊆ P, fA '' (gA '' B) = B := fun B hB => by
    rw [← image_comp]
    exact (image_congr fun x hx => hinv.2 (hPA (hB hx))).trans (image_id' B)
  refine ⟨_, _, hbandA, ?_, ?_, ?_, ?_⟩
  · have := (htransverse _ subset_rfl hPf).image hUd hfA.isPiecewiseAffineOn hfA.bijOn.injOn hSd
      hHd hP'U
    rwa [himage P subset_rfl] at this
  · have := (htransverse _ (image_mono hQP) (hfull none)).image hUd hfA.isPiecewiseAffineOn
      hfA.bijOn.injOn hSd hHd ((image_mono hQP).trans hP'U)
    rwa [himage Q hQP] at this
  · have := (htransverse _ (image_mono hLP) (hfull (some none))).image hUd hfA.isPiecewiseAffineOn
      hfA.bijOn.injOn hSd hHd ((image_mono hLP).trans hP'U)
    rwa [himage L hLP] at this
  · let g : U ≃ₜ A := (f.image U).trans (((Θ.image U₁).trans (Homeomorph.setCongr hΘU)).trans
      (ι.symm.trans eA))
    have hg : ∀ u : U, (g u : E) = fA (Θ (f u) : tetrahedraSpace d) := fun u => (heA _).trans rfl
    refine ⟨g, ?_, fun u hu => ?_⟩
    swap
    · have hΘu : Θ (f u) ∈ K₀ := hΘZ (mem_image_of_mem f hu)
      have hΘb : Θ (f u) ∈ TopManifold.boundary 3 (tetrahedraSpace d) :=
        (TopManifold.mem_boundary_iff_of_isOpenEmbedding (Θ.isOpenEmbedding.comp f.isOpenEmbedding)
          (u : M)).2 (hZb hu)
      let x : Ud := ι.symm ⟨Θ (f u), hK₀U hΘu⟩
      have hx : (ι x : tetrahedraSpace d) = Θ (f u) := congrArg Subtype.val (ι.apply_symm_apply _)
      obtain ⟨a, ha, hax⟩ := hfAK x ⟨show (ι x : tetrahedraSpace d) ∈ K₀ by rwa [hx],
        show (ι x : tetrahedraSpace d) ∈ _ by rwa [hx]⟩
      have hag : a = g u := Subtype.ext (hax.trans (hg u).symm)
      exact hag ▸ ha
    ext a
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(Θ (f u) : tetrahedraSpace d), ⟨_, ?_, rfl⟩, (hg u).symm⟩
      rw [hΘ, ← hflat]
      exact mem_image_of_mem _ (mem_image_of_mem _ hu)
    · rintro ⟨_, ⟨z, hz, rfl⟩, hza⟩
      rw [hΘ, ← hflat] at hz
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hz
      exact ⟨⟨x, hSU hx⟩, hx, Subtype.ext ((hg _).trans hza)⟩

end Manifold3.Hyperbolisation
