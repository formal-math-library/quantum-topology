/-
A smoothly triangulated surface is diffeomorphic to the glued space of its triangles.
-/
import Canon.Lemmas.Surface.FlatComparison.Correction
import Canon.Lemmas.Surface.FlatComparison.OffEdges
import Canon.Lemmas.Surface.FlatComparison.TriangleCorrection
import Canon.Lemmas.Manifold.PatchDiffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces
import Canon.Lemmas.Surface.IdealTriangulation.GlueSide

/-!
# A smoothly triangulated surface is the glued space of its triangles

An ideal triangulation `lam` of a surface `S` is a homeomorphism from the glued space of its
triangles onto `S`.  The glued space carries a smooth structure and an orientation of its own,
in which the triangles are glued affinely (`Surface.IdealRealization.instIsManifold`,
`Surface.IdealRealization.orientation`).  When `lam` is smooth, its homeomorphism is smooth off
the edges with two sides, but along such an edge the two faces of `S` need not fit the way they
do in the glued space.  This file corrects the homeomorphism near the edges with two sides and
obtains a diffeomorphism which preserves the orientations.

The correction is made in the chart `Surface.IdealRealization.edgeStrip` around each edge with
two sides, on the side of one of the two faces, by the bijection of the plane given by
`Surface.IdealTriangulation.IsSmooth.exists_isCollarCorrection_edgeParam`; the corrections are
assembled by `Manifold.exists_diffeomorph_patch`.  On each triangle the corrected map is the
characteristic map of the face composed with the homeomorphism `Surface.triangleCorrection` of
the ideal triangle.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_idealRealization_faceMap`: for a
  smooth ideal triangulation `lam` of `S` there is an orientation-preserving diffeomorphism from
  the glued space of the triangles of `lam` onto `S` which is, on every triangle, the
  characteristic map of the face composed with a homeomorphism of the triangle fixing its sides.
* `Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_idealRealization`: the diffeomorphism
  alone.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Surface

/-- The centre of the ideal triangle is near no side. -/
theorem not_nearSide_centre (j : Fin 3) :
    ¬ NearSide (IdealRealization.centre : Fin 3 → ℝ) j :=
  fun h => lt_irrefl _ h.1

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A point near an edge with two sides which the chart around a side of that edge sends into
the collar of the line, on or above the line, is a point of the collar of that side. -/
theorem mem_image_sideCollar [hs : Fact (SideLeTwo side)] {f : F} {k : Fin 3}
    (hb : ¬ IsBoundarySide side f k) {z : IdealRealization side}
    (hz : z ∈ edgeNhd side (side f k)) (hc : edgeStrip f k hb z ∈ stripCollar)
    (h0 : 0 ≤ (edgeStrip f k hb z).2) : z ∈ mk side f '' sideCollar k := by
  have hpr : edgeStrip f k hb z ∈ stripRegion := stripCollar_subset_stripRegion hc
  have hz' : (edgeStrip f k hb).symm (edgeStrip f k hb z) = z := (edgeStrip f k hb).left_inv hz
  have hmem := sidePoint_mem_idealTriangle hpr (by rwa [stripInv_zero]) k
  rw [edgeStrip_symm_of_nonneg f k hb h0, mkOfPlane_of_mem f hmem.1] at hz'
  refine ⟨⟨sidePoint k (stripInv (edgeStrip f k hb z)), hmem.1⟩, ?_, hz'⟩
  obtain ⟨c1, c2⟩ := hc
  rw [abs_of_nonneg h0] at c1 c2
  constructor
  · change 4 * sidePoint k (stripInv (edgeStrip f k hb z)) (k + 2) ≤
      sidePoint k (stripInv (edgeStrip f k hb z)) (k + 1)
    rw [sidePoint_add_two, sidePoint_add_one, stripInv_zero]
    linarith
  · change 3 * sidePoint k (stripInv (edgeStrip f k hb z)) (k + 2) ≤
      sidePoint k (stripInv (edgeStrip f k hb z)) k
    rw [sidePoint_add_two, sidePoint_self, stripInv_zero]
    linarith

end IdealRealization

namespace IdealTriangulation

open IdealRealization

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  {lam : IdealTriangulation S F E} [hs : Fact (SideLeTwo lam.side)]

/-- **A smoothly triangulated surface is the glued space of its triangles, face by face.**  For
a smooth ideal triangulation `lam` of an oriented surface `S` there is a diffeomorphism `Θ` from
the glued space of the triangles of `lam`, with the smooth structure in which the triangles are
glued affinely, onto `S`, which preserves the orientations and carries every triangle onto the
face it parametrises: on the triangle `f` it is the characteristic map of the face `f` composed
with a homeomorphism of the ideal triangle which fixes the three sides pointwise. -/
theorem IsSmooth.exists_diffeomorph_idealRealization_faceMap (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ Θ : IdealRealization lam.side ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S,
      (IdealRealization.orientation (side := lam.side)).Preserves o Θ ∧
      ∀ f, ∃ κ : idealTriangle ≃ₜ idealTriangle,
        (∀ x, Θ (IdealRealization.mk lam.side f x) = lam.faceMap f (κ x)) ∧
        ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 → κ x = x := by
  have hfinE : Finite E := lam.finite_edges
  -- a side of each edge with two sides
  have hside : ∀ e : {e : E // ¬ lam.IsBoundaryEdge e}, ∃ f k, lam.side f k = e.1 :=
    fun e => lam.side_surjective e.1
  choose sf sk hse using hside
  have hsb : ∀ e, ¬ IsBoundarySide lam.side (sf e) (sk e) := fun e hb =>
    e.2 (by rw [← hse e]; exact ⟨(sf e, sk e), rfl, fun q hq => hb q hq⟩)
  choose J hJ hJ3 using fun e => h.exists_isCollarCorrection_edgeParam (sf e) (sk e) (hsb e)
  have hdisj : ∀ (e e' : {e : E // ¬ lam.IsBoundaryEdge e}) (z : IdealRealization lam.side),
      z ∈ (edgeStrip (sf e) (sk e) (hsb e)).source →
      z ∈ (edgeStrip (sf e') (sk e') (hsb e')).source → e = e' := fun e e' z hz hz' =>
    Subtype.ext (by
      rw [← hse e, ← hse e']
      exact edgeNhd_disjoint hs.out hz hz')
  have hnear : ∀ z : IdealRealization lam.side,
      (∀ e, z ∉ (edgeStrip (sf e) (sk e) (hsb e)).source) →
      ∀ f k, z ∈ edgeNhd lam.side (lam.side f k) → IsBoundarySide lam.side f k := by
    intro z hz f k hzfk
    by_contra hb
    have he : ¬ lam.IsBoundaryEdge (lam.side f k) := fun hbe => hb (by
      obtain ⟨p₀, hp₀, hu⟩ := hbe
      exact fun p hp => (hu p hp).trans (hu (f, k) rfl).symm)
    refine hz ⟨lam.side f k, he⟩ ?_
    change z ∈ edgeNhd lam.side (lam.side (sf _) (sk _))
    rw [hse]
    exact hzfk
  obtain ⟨Θ, hΘpatch, hΘ⟩ := Manifold.exists_diffeomorph_patch lam.toHomeomorph
    (fun e => edgeStrip (sf e) (sk e) (hsb e)) hdisj
    (fun e => (J e).toEquiv) (fun e p => (hJ e).mem_stripRegion_iff p)
    (fun e => IdealRealization.mk lam.side (sf e) '' sideCollar (sk e))
    (fun e => by
      rw [← lam.toHomeomorph.isClosed_image, image_image]
      exact lam.isClosedMap_faceMap (sf e) _ (isClosed_sideCollar (sk e)))
    (fun e => by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨sf e, x, sk e, rfl, nearSide_of_mem_sideCollar hx, rfl⟩)
    (fun e z hz hzC => by
      refine (hJ e).eq_self _ ?_
      by_contra hcon
      push Not at hcon
      exact hzC (mem_image_sideCollar (hsb e) hz hcon.1 hcon.2.le))
    (fun e p hp => hJ3 e p hp)
    (fun z hz => ⟨h.contMDiffAt_toHomeomorph (hnear z hz),
      h.bijective_mfderiv_toHomeomorph (hnear z hz)⟩)
    (fun z hz e hze => (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint z).1 hz)
      (isInteriorPoint_of_mem_edgeNhd (hsb e) hze))
  refine ⟨Θ, ?_, fun f => ?_⟩
  · -- the points where the orientation is preserved form an open and closed set
    set oX : Manifold.Orientation (𝓡∂ 2) (IdealRealization lam.side) :=
      IdealRealization.orientation (side := lam.side) with hoX
    have hsm : ∀ z, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) 1 Θ z := fun z => (Θ.contMDiff z).of_le (by simp)
    have hbij : ∀ z, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) Θ z) := fun z =>
      (Θ.mfderivToContinuousLinearEquiv (by simp) z).bijective
    have hopen : IsOpen {z | oX.PreservesAt o Θ z} :=
      isOpen_iff_mem_nhds.2 fun z hz => hz.eventually (hsm z)
    have hclosed : IsClosed {z | oX.PreservesAt o Θ z} := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      have hneg : oX.PreservesAt (-o) Θ z :=
        (Manifold.Orientation.preservesAt_or_neg oX o (hbij z)).resolve_left hz
      filter_upwards [hneg.eventually (hsm z)] with y hy hy'
      exact hy'.not_neg hy
    -- the orientation is preserved at the centre of every face
    have hcentre : ∀ f, oX.PreservesAt o Θ (IdealRealization.mk lam.side f centre) := by
      intro f
      have hno : ∀ g k, IdealRealization.mk lam.side f centre ∈
          edgeNhd lam.side (lam.side g k) → IsBoundarySide lam.side g k := by
        intro g k hz
        obtain ⟨j, hj, -⟩ := (mk_mem_edgeNhd_iff hs.out).1 hz
        exact absurd hj (not_nearSide_centre j)
      have hC : ∀ e, IdealRealization.mk lam.side f centre ∉
          IdealRealization.mk lam.side (sf e) '' sideCollar (sk e) := by
        rintro e ⟨x, hx, hxe⟩
        have h1 : IdealRealization.mk lam.side f centre ∈
            edgeNhd lam.side (lam.side (sf e) (sk e)) :=
          hxe ▸ ⟨sf e, x, sk e, rfl, nearSide_of_mem_sideCollar hx, rfl⟩
        obtain ⟨j, hj, -⟩ := (mk_mem_edgeNhd_iff hs.out).1 h1
        exact not_nearSide_centre j hj
      have hflat := isSmooth_ofSideEquiv (side := lam.side) (ε := Equiv.refl F)
        lam.finite_faces lam.side_surjective
      have h1 : oX.PreservesAt o lam.toHomeomorph (IdealRealization.mk lam.side f centre) :=
        hflat.preservesAt_of_faceMap h f f (fun x => rfl) centre
          ((h.contMDiffAt_toHomeomorph hno).mdifferentiableAt (by simp))
      exact h1.congr_of_eventuallyEq ((hΘ _ hC).mono fun y hy => hy.symm)
    -- every point is joined to the centre of its face inside the face
    intro z
    obtain ⟨g, x, rfl⟩ := exists_rep z
    have hpre : IsPreconnected (range (IdealRealization.mk lam.side g)) := by
      have : PreconnectedSpace idealTriangle :=
        isPreconnected_iff_preconnectedSpace.1 convex_idealTriangle.isPreconnected
      exact isPreconnected_range (IdealRealization.continuous_mk lam.side g)
    exact hpre.subset_isClopen ⟨hclosed, hopen⟩ ⟨_, mem_range_self centre, hcentre g⟩
      (mem_range_self x)
  · -- the face `f`: the corrections of its chosen sides
    classical
    let Jf : Fin 3 → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun k =>
      if hk : ∃ e, sf e = f ∧ sk e = k then J hk.choose else Homeomorph.refl _
    have hJf : ∀ k, IsCollarCorrection (Jf k) := fun k => by
      by_cases hk : ∃ e, sf e = f ∧ sk e = k
      · simp only [Jf, dif_pos hk]
        exact hJ _
      · simp only [Jf, dif_neg hk]
        exact IsCollarCorrection.refl
    have hJfe : ∀ e, sf e = f → Jf (sk e) = J e := fun e he => by
      have hk : ∃ e', sf e' = f ∧ sk e' = sk e := ⟨e, he, rfl⟩
      have hch : hk.choose = e := Subtype.ext (by
        rw [← hse hk.choose, ← hse e, hk.choose_spec.1, hk.choose_spec.2, he])
      simp only [Jf, dif_pos hk, hch]
    have hJfn : ∀ k, (¬ ∃ e, sf e = f ∧ sk e = k) → Jf k = Homeomorph.refl _ := fun k hk => by
      simp only [Jf, dif_neg hk]
    refine ⟨triangleCorrection Jf hJf, fun x => ?_,
      fun k x hx => triangleCorrection_of_eq_zero Jf hJf hx⟩
    rw [hΘpatch]
    change lam.toHomeomorph _ = lam.toHomeomorph (IdealRealization.mk lam.side f _)
    congr 1
    by_cases hx : ∃ k, NearSide x k
    · obtain ⟨k, hk⟩ := hx
      by_cases hch : ∃ e, sf e = f ∧ sk e = k
      · obtain ⟨e, rfl, rfl⟩ := hch
        have hz : IdealRealization.mk lam.side (sf e) x ∈
            (edgeStrip (sf e) (sk e) (hsb e)).source := ⟨sf e, x, sk e, rfl, hk, rfl⟩
        rw [PartialEquiv.patch_of_mem hdisj _ hz, triangleCorrection_of_nearSide Jf hJf hk,
          hJfe e rfl]
        change (edgeStrip (sf e) (sk e) (hsb e)).symm (J e (edgeStrip (sf e) (sk e) (hsb e)
          (IdealRealization.mk lam.side (sf e) x))) = _
        rw [edgeStrip_mk_of_nearSide (hsb e) hk]
        exact edgeStrip_symm_eq_mk (hsb e)
          (((hJ e).mem_upper_iff _).2 ((sideStrip (sk e)).map_source hk))
      · rw [triangleCorrection_of_eq Jf hJf hk (by rw [hJfn k hch]; rfl)]
        by_cases hex : ∃ e, IdealRealization.mk lam.side f x ∈
            (edgeStrip (sf e) (sk e) (hsb e)).source
        · obtain ⟨e, hze⟩ := hex
          obtain ⟨j, hj, hje⟩ := (mk_mem_edgeNhd_iff hs.out).1 hze
          obtain rfl : j = k := hj.unique hk
          have hne : (f, j) ≠ (sf e, sk e) := fun heq =>
            hch ⟨e, (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
          rw [PartialEquiv.patch_of_mem hdisj _ hze]
          change (edgeStrip (sf e) (sk e) (hsb e)).symm (J e (edgeStrip (sf e) (sk e) (hsb e)
            (IdealRealization.mk lam.side f x))) = _
          rw [(hJ e).eq_self _ (Or.inr (edgeStrip_mk_snd_nonpos (hsb e) hne hje hj))]
          exact (edgeStrip (sf e) (sk e) (hsb e)).left_inv hze
        · push Not at hex
          exact PartialEquiv.patch_of_forall_notMem _ hex
    · push Not at hx
      rw [triangleCorrection_of_forall_not_nearSide Jf hJf hx]
      refine PartialEquiv.patch_of_forall_notMem _ fun e hze => ?_
      obtain ⟨j, hj, -⟩ := (mk_mem_edgeNhd_iff hs.out).1 hze
      exact hx j hj

/-- **A smoothly triangulated surface is the glued space of its triangles.**  For a smooth
ideal triangulation `lam` of an oriented surface `S` there is a diffeomorphism from the glued
space of the triangles of `lam`, with the smooth structure in which the triangles are glued
affinely, onto `S`, which preserves the orientations. -/
theorem IsSmooth.exists_diffeomorph_idealRealization (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ Θ : IdealRealization lam.side ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S,
      (IdealRealization.orientation (side := lam.side)).Preserves o Θ :=
  let ⟨Θ, hΘ, _⟩ := h.exists_diffeomorph_idealRealization_faceMap
  ⟨Θ, hΘ⟩

end IdealTriangulation

end Surface
