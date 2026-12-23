/-
Cutting a smooth ideal triangulation and its straight diagonal exchange along an edge other
than the diagonal.
-/
import Canon.Lemmas.Surface.Cut.SelfGluing
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Skein.Cut.Inverse

/-!
# Cutting a diagonal exchange along an edge other than the diagonal

Let `lam` be a smooth ideal triangulation of an oriented surface `S`, and let two different
faces `f₁`, `f₂` of `lam` be glued along a diagonal.  The straight diagonal exchange
`Surface.IdealTriangulation.diagonalExchange` of `lam` in the square of `f₁` and `f₂` moves
nothing outside the square, so it can be cut along any other interior edge of `lam` together
with `lam`: the surface cut open along that edge carries the cut triangulation `lam₁`, the
diagonal exchange of `lam₁` in the same square projects, face by face, onto the diagonal
exchange of `lam`, and it is smooth when the diagonal exchange of `lam` is.

This is the inductive step by which a statement on a smooth triangulation and its diagonal
exchange is reduced to the case in which only the diagonal is glued, a square and separate
triangles.

## Main definitions

* `Surface.IdealTriangulation.cutSelfGluingDiagonalExchange`: the self-gluing of the exchanged
  cut triangulation into the exchanged triangulation.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.of_comp_faceMap`: a triangulation carried face by face
  onto a smooth triangulation by a smooth orientation preserving map is smooth.
* `Surface.IdealTriangulation.isBoundaryEdge_diagonalExchange_iff`: a diagonal exchange has the
  same boundary edges.
* `Surface.IdealTriangulation.IsSmooth.exists_selfGluing_diagonalExchange`: a smooth ideal
  triangulation with a smooth diagonal exchange is, with its exchange, a self-gluing of a smooth
  ideal triangulation with a smooth diagonal exchange in which two more sides are free.
* `Surface.IdealTriangulation.induction_selfGluing_diagonalExchange`: induction along the chain
  of these self-gluings, down to the triangulations in which only the diagonal is glued.
-/

open scoped Manifold ContDiff
open Module

universe u v w

noncomputable section

namespace Surface

namespace IdealTriangulation

open IdealRealization

/-- A triangulation that a smooth orientation preserving map carries, face by face, onto a
smooth triangulation is smooth. -/
theorem IsSmooth.of_comp_faceMap {S₁ S : Type*} [TopologicalSpace S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡∂ 2) S}
    {F₁ E₁ F E : Type*} {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}
    (h : T.IsSmooth (𝓡∂ 2) o) {j : S₁ → S} (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (ho : o₁.Preserves o j) (φ : F₁ → F)
    (hφ : ∀ f x, j (T₁.faceMap f x) = T.faceMap (φ f) x) : T₁.IsSmooth (𝓡∂ 2) o₁ := by
  have hbij : ∀ x, Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) j x) := fun x => by
    obtain ⟨A, hA, -⟩ := ho x
    have e : ⇑(mfderiv (𝓡∂ 2) (𝓡∂ 2) j x) = ⇑A := funext fun v => (hA v).symm
    rw [e]
    exact A.bijective
  obtain rfl : o₁ = o.comap j (hj.of_le (by simp)) hbij :=
    Manifold.Orientation.eq_comap_of_preserves _ _ ho
  obtain ⟨hdim, hf⟩ := h
  refine ⟨hdim, fun f => ?_⟩
  obtain ⟨g, hg, hsm, hb⟩ := hf (φ f)
  set g₁ : EuclideanSpace ℝ (Fin 2) → S₁ := fun p => T₁.toHomeomorph (planeFace T₁.side f p)
    with hg₁def
  have hg₁ : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      g₁ p = T₁.faceMap f ⟨planeToTriangle p, hp⟩ := fun p hp => by
    rw [hg₁def]
    change T₁.toHomeomorph (planeFace T₁.side f p) = _
    rw [planeFace_of_mem f hp]
    rfl
  have hcomp : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, g p = (j ∘ g₁) p := fun p hp => by
    rw [Function.comp_apply, hg₁ p hp, hφ, hg p hp]
  have hc : ContinuousOn g₁ (planeToTriangle ⁻¹' idealTriangle) :=
    T₁.toHomeomorph.continuous.comp_continuousOn (continuousOn_planeFace T₁.side f)
  have hsm₁ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ g₁
      (planeToTriangle ⁻¹' idealTriangle) :=
    Skein.contMDiffOn_of_comp hj (fun x => (hbij x).1) hc
      (hsm.congr fun p hp => (hcomp p hp).symm)
  refine ⟨g₁, hg₁, hsm₁, fun p hp => ?_⟩
  obtain ⟨b, hb1, hb2⟩ := hb p hp
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
      (planeToTriangle ⁻¹' idealTriangle) p =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) j (g₁ p)).comp
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g₁
          (planeToTriangle ⁻¹' idealTriangle) p) := by
    rw [mfderivWithin_congr hcomp (hcomp p hp)]
    exact mfderiv_comp_mfderivWithin p (hj.mdifferentiableAt (by simp))
      ((hsm₁ p hp).mdifferentiableWithinAt (by simp))
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp))
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) j (g₁ p)).toLinearMap (hbij (g₁ p))
  let b' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  refine ⟨b'.map A.symm, fun i => ?_, ?_⟩
  · have hA : b' i = A (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g₁
        (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) := by
      change b i = mfderiv (𝓡∂ 2) (𝓡∂ 2) j (g₁ p)
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g₁
          (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ)))
      rw [hb1 i, hchain]
      rfl
    exact (Basis.map_apply b' A.symm i).trans (A.symm_apply_eq.2 hA)
  · have e1 : (o.comap j (hj.of_le (by simp)) hbij).toFun (g₁ p) =
        (Orientation.congr A).symm (o.toFun (j (g₁ p))) := rfl
    have e2 : j (g₁ p) = g p := (hcomp p hp).symm
    rw [e1, e2, ← hb2]
    exact (Orientation.congr_symm_reindex_orientation A hdim hdim b').symm

end IdealTriangulation

namespace DiagonalExchange

/-- The position of a point of an exchanged triangle is a point of one of the old triangles,
the same for all labellings of the sides. -/
theorem exists_face_eq_mk {F : Type*} [DecidableEq F] (f₁ : F) (k₁ : Fin 3) (f₂ : F)
    (k₂ : Fin 3) (f : F) (x : idealTriangle) :
    ∃ (g : F) (y : idealTriangle), ∀ {E : Type w} (side : F → Fin 3 → E),
      face side f₁ k₁ f₂ k₂ f x = IdealRealization.mk side g y := by
  by_cases h₁ : f = f₁
  · by_cases hx : (x : Fin 3 → ℝ) k₁ ≤ (x : Fin 3 → ℝ) (k₁ + 1)
    · exact ⟨f₁, pieceA k₁ k₁ x, fun side => by rw [face, if_pos h₁, if_pos hx]⟩
    · exact ⟨f₂, pieceB k₁ k₂ x, fun side => by rw [face, if_pos h₁, if_neg hx]⟩
  · by_cases h₂ : f = f₂
    · by_cases hx : (x : Fin 3 → ℝ) (k₂ + 1) ≤ (x : Fin 3 → ℝ) k₂
      · exact ⟨f₁, pieceB k₂ k₁ x, fun side => by
          rw [face, if_neg h₁, if_pos h₂, if_pos hx]⟩
      · exact ⟨f₂, pieceA k₂ k₂ x, fun side => by
          rw [face, if_neg h₁, if_pos h₂, if_neg hx]⟩
    · exact ⟨f, x, fun side => by rw [face, if_neg h₁, if_neg h₂]⟩

end DiagonalExchange

namespace IdealTriangulation

open DiagonalExchange

/-- A diagonal exchange has the same boundary edges. -/
theorem isBoundaryEdge_diagonalExchange_iff {S : Type*} [TopologicalSpace S] {F E : Type*}
    [DecidableEq F] (T : IdealTriangulation S F E) {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂)
    (hd : T.side f₁ k₁ = T.side f₂ k₂) (e : E) :
    (T.diagonalExchange hf hd).IsBoundaryEdge e ↔ T.IsBoundaryEdge e := by
  have hside : ∀ q : F × Fin 3, (T.diagonalExchange hf hd).side q.1 q.2 =
      T.side (perm f₁ k₁ f₂ k₂ q).1 (perm f₁ k₁ f₂ k₂ q).2 := fun q =>
    flipSide_eq k₁ k₂ T.side hf q
  unfold IsBoundaryEdge
  simp only [hside]
  exact ((perm f₁ k₁ f₂ k₂).bijective.existsUnique_iff
    (p := fun q : F × Fin 3 => T.side q.1 q.2 = e)).symm

section Cut

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type w} [DecidableEq F]
  {lam : IdealTriangulation S F E} [Small.{u} F] {f₁ f₂ : F} {k₁ k₂ : Fin 3}

omit [DecidableEq F] in
/-- In the triangulation cut open along a side which is not one of the two sides of a diagonal,
these two sides still carry the same label. -/
theorem cutSide_triangulation_side_diag {p p' : F × Fin 3} (hne : p ≠ p')
    (hside : lam.side p.1 p.2 = lam.side p'.1 p'.2) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hp₁ : p ≠ (f₁, k₁)) (hp₂ : p ≠ (f₂, k₂)) :
    ((lam.cutSide p).triangulation (cutSide_side_surjective hne hside)).side f₁ k₁ =
      ((lam.cutSide p).triangulation (cutSide_side_surjective hne hside)).side f₂ k₂ := by
  have h1 := lam.cutSide_side_of_ne (p := p) (q := (f₁, k₁)) (Ne.symm hp₁)
  have h2 := lam.cutSide_side_of_ne (p := p) (q := (f₂, k₂)) (Ne.symm hp₂)
  exact h1.trans ((congrArg some hd).trans h2.symm)

/-- The self-gluing that recovers the diagonal exchange of an ideal triangulation from the
diagonal exchange of the triangulation cut open along a side `p` which is not a side of the
diagonal, when `p` shares its label with another side `p'`: it has the edges, the map of faces,
the map of edges and the map of surfaces of `Surface.IdealTriangulation.cutSelfGluing`. -/
def cutSelfGluingDiagonalExchange (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    {p p' : F × Fin 3} (hne : p ≠ p') (hside : lam.side p.1 p.2 = lam.side p'.1 p'.2)
    (hp₁ : p ≠ (f₁, k₁)) (hp₂ : p ≠ (f₂, k₂)) :
    SelfGluing
      (((lam.cutSide p).triangulation (cutSide_side_surjective hne hside)).diagonalExchange hf
        (cutSide_triangulation_side_diag hne hside hd hp₁ hp₂))
      (lam.diagonalExchange hf hd) where
  edge₁ := none
  edge₂ := some (lam.side p.1 p.2)
  faceMap := id
  edgeMap := (lam.cutSide p).edge
  map := (lam.cutSide p).proj
  edge_ne := by simp
  faceMap_bijective := Function.bijective_id
  side_faceMap f k := by
    change flipSide lam.side f₁ k₁ f₂ k₂ f k =
      (lam.cutSide p).edge (flipSide _ f₁ k₁ f₂ k₂ f k)
    rw [flipSide_eq k₁ k₂ lam.side hf (f, k), flipSide_eq k₁ k₂ _ hf (f, k)]
    exact (cutSelfGluing hne hside).side_faceMap _ _
  edgeMap_eq_iff := (cutSelfGluing hne hside).edgeMap_eq_iff
  isBoundaryEdge₁ :=
    (isBoundaryEdge_diagonalExchange_iff _ hf _ _).2 (cutSelfGluing hne hside).isBoundaryEdge₁
  isBoundaryEdge₂ :=
    (isBoundaryEdge_diagonalExchange_iff _ hf _ _).2 (cutSelfGluing hne hside).isBoundaryEdge₂
  map_faceMap f x := by
    obtain ⟨g, y, hgy⟩ := exists_face_eq_mk f₁ k₁ f₂ k₂ f x
    change (lam.cutSide p).proj ((((lam.cutSide p).triangulation
      (cutSide_side_surjective hne hside)).diagonalExchange hf
        (cutSide_triangulation_side_diag hne hside hd hp₁ hp₂)).faceMap f x) =
      (lam.diagonalExchange hf hd).faceMap f x
    rw [diagonalExchange_faceMap, diagonalExchange_faceMap, hgy, hgy]
    exact (lam.cutSide p).proj_triangulation_faceMap _ g y

end Cut

attribute [local instance] Ungluing.chartedSpace

/-- **Cutting a diagonal exchange along an interior edge.**  Let `lam` be a smooth ideal
triangulation of an oriented surface `S` whose straight diagonal exchange in the square of the
faces `f₁ ≠ f₂` is smooth too, and let `p` and `p'` be two different sides of faces on the same
edge, `p` being none of the two sides of the diagonal.  Then the pair of `lam` and its diagonal
exchange is obtained from a smooth triangulated oriented surface `(S₁, lam₁)` with the same
faces and from its straight diagonal exchange in the same square, which is smooth too, by
gluing two boundary edges: there are self-gluings `G` of `lam₁` into `lam` and `G'` of the
exchange of `lam₁` into the exchange of `lam` with the same map `S₁ → S`, smooth and
orientation preserving, the same map of faces, the identity, the same map of edges and the same
glued edges.  The edges of `lam₁` are labelled by `Option E`: the side `p` lies on the new edge
`none`, every other side keeps its label. -/
theorem IsSmooth.exists_selfGluing_diagonalExchange {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type w} [DecidableEq F]
    {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o) {p p' : F × Fin 3} (hne : p ≠ p')
    (hside : lam.side p.1 p.2 = lam.side p'.1 p'.2) (hp₁ : p ≠ (f₁, k₁))
    (hp₂ : p ≠ (f₂, k₂)) :
    ∃ (S₁ : Type u) (_ : TopologicalSpace S₁) (_ : ChartedSpace (EuclideanHalfSpace 2) S₁)
      (_ : IsManifold (𝓡∂ 2) ∞ S₁) (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
      (lam₁ : IdealTriangulation S₁ F (Option E)) (hd₁ : lam₁.side f₁ k₁ = lam₁.side f₂ k₂)
      (G : SelfGluing lam₁ lam)
      (G' : SelfGluing (lam₁.diagonalExchange hf hd₁) (lam.diagonalExchange hf hd)),
      lam₁.IsSmooth (𝓡∂ 2) o₁ ∧ (lam₁.diagonalExchange hf hd₁).IsSmooth (𝓡∂ 2) o₁ ∧
        ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map ∧ o₁.Preserves o G.map ∧
        G'.map = G.map ∧ G'.faceMap = G.faceMap ∧ G'.edgeMap = G.edgeMap ∧
        G'.edge₁ = G.edge₁ ∧ G'.edge₂ = G.edge₂ ∧
        G.faceMap = id ∧ G.edge₁ = none ∧ G.edge₂ = some (lam.side p.1 p.2) ∧
        lam₁.side p.1 p.2 = none ∧
        ∀ q : F × Fin 3, q ≠ p → lam₁.side q.1 q.2 = some (lam.side q.1 q.2) := by
  have := lam.finite_faces
  have : Small.{u} F := Countable.toSmall F
  have := (lam.cutSide p).isManifold h
  refine ⟨IdealRealization (lam.cutSide p).side, inferInstance, (lam.cutSide p).chartedSpace,
    (lam.cutSide p).isManifold h, (lam.cutSide p).orientation h,
    (lam.cutSide p).triangulation (cutSide_side_surjective hne hside),
    cutSide_triangulation_side_diag hne hside hd hp₁ hp₂, cutSelfGluing hne hside,
    cutSelfGluingDiagonalExchange hf hd hne hside hp₁ hp₂,
    (lam.cutSide p).isSmooth_triangulation h _, ?_, (lam.cutSide p).contMDiff_proj h,
    (lam.cutSide p).preserves_proj h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    lam.cutSide_side_self p, fun _ hq => lam.cutSide_side_of_ne hq⟩
  exact IsSmooth.of_comp_faceMap h' ((lam.cutSide p).contMDiff_proj h)
    ((lam.cutSide p).preserves_proj h) id
    (cutSelfGluingDiagonalExchange hf hd hne hside hp₁ hp₂).map_faceMap

/-- **The chain of self-gluings of a diagonal exchange.**  Fix a set `F` of faces and a square
of two faces `f₁ ≠ f₂`.  A property of the smooth triangulated oriented surfaces with faces `F`
whose straight diagonal exchange in the square is smooth holds for all of them as soon as it
holds for those in which only the two sides of the diagonal are glued, and passes from
`(S₁, lam₁)` to `(S, lam)` whenever `lam` and its exchange are self-gluings of `lam₁` and its
exchange by one smooth orientation preserving map, with the identity as map of faces, the same
map of edges and the same glued edges, none of which is the diagonal. -/
theorem induction_selfGluing_diagonalExchange {F : Type v} [DecidableEq F] {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂)
    {P : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type w)
      (lam : IdealTriangulation S F E) (hd : lam.side f₁ k₁ = lam.side f₂ k₂),
      lam.IsSmooth (𝓡∂ 2) o → (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o → Prop}
    (base : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type w)
      (lam : IdealTriangulation S F E) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
      (h : lam.IsSmooth (𝓡∂ 2) o) (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o),
      (∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
        (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) → P S o E lam hd h h')
    (step : ∀ (S₁ S : Type u) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
      (o : Manifold.Orientation (𝓡∂ 2) S) (E₁ E : Type w) (lam₁ : IdealTriangulation S₁ F E₁)
      (lam : IdealTriangulation S F E) (hd₁ : lam₁.side f₁ k₁ = lam₁.side f₂ k₂)
      (hd : lam.side f₁ k₁ = lam.side f₂ k₂) (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁)
      (h₁' : (lam₁.diagonalExchange hf hd₁).IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o)
      (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o) (G : SelfGluing lam₁ lam)
      (G' : SelfGluing (lam₁.diagonalExchange hf hd₁) (lam.diagonalExchange hf hd)),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map → o₁.Preserves o G.map → G'.map = G.map →
      G.faceMap = id → G'.faceMap = id → G'.edgeMap = G.edgeMap → G'.edge₁ = G.edge₁ →
      G'.edge₂ = G.edge₂ → G.edge₁ ≠ lam₁.side f₁ k₁ → G.edge₂ ≠ lam₁.side f₁ k₁ →
      P S₁ o₁ E₁ lam₁ hd₁ h₁ h₁' → P S o E lam hd h h')
    (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type w)
    (lam : IdealTriangulation S F E) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o) :
    P S o E lam hd h h' := by
  have key : ∀ (n : ℕ) (S : Type u) [TopologicalSpace S]
      [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
      (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type w) (lam : IdealTriangulation S F E)
      (hd : lam.side f₁ k₁ = lam.side f₂ k₂) (h : lam.IsSmooth (𝓡∂ 2) o)
      (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o),
      Set.ncard {q : (F × Fin 3) × (F × Fin 3) |
        q.1 ≠ q.2 ∧ lam.side q.1.1 q.1.2 = lam.side q.2.1 q.2.2} = n →
      P S o E lam hd h h' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S _ _ _ o E lam hd h h' hn
      have := lam.finite_faces
      by_cases hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
          (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))
      · exact base S o E lam hd h h' hbase
      · push Not at hbase
        obtain ⟨p, p', hside, hne, hn1, hn2⟩ := hbase
        have hff : ((f₁, k₁) : F × Fin 3) ≠ (f₂, k₂) := fun e => hf (congrArg Prod.fst e)
        -- the side `p` is none of the two sides of the diagonal
        have hp₁ : p ≠ (f₁, k₁) := by
          rintro rfl
          rcases lam.side_le_two p' (f₁, k₁) (f₂, k₂) hside.symm hd with e | e | e
          · exact hne e.symm
          · exact hff e
          · exact hn1 rfl e
        have hp₂ : p ≠ (f₂, k₂) := by
          rintro rfl
          rcases lam.side_le_two p' (f₂, k₂) (f₁, k₁) hside.symm hd.symm with e | e | e
          · exact hne e.symm
          · exact hff e.symm
          · exact hn2 rfl e
        have hpd : lam.side p.1 p.2 ≠ lam.side f₁ k₁ := by
          intro e
          rcases lam.side_le_two p (f₁, k₁) (f₂, k₂) e hd with e' | e' | e'
          · exact hp₁ e'
          · exact hff e'
          · exact hp₂ e'
        obtain ⟨S₁, _, _, _, o₁, lam₁, hd₁, G, G', h₁, h₁', hG, hGo, e1, e2, e3, e4, e5, e6,
          e7, e8, hp, hq⟩ := h.exists_selfGluing_diagonalExchange hf hd h' hne hside hp₁ hp₂
        have hdiag : lam₁.side f₁ k₁ = some (lam.side f₁ k₁) := hq (f₁, k₁) (Ne.symm hp₁)
        refine step S₁ S o₁ o (Option E) E lam₁ lam hd₁ hd h₁ h₁' h h' G G' hG hGo e1 e6
          (e2.trans e6) e3 e4 e5 ?_ ?_ (ih _ ?_ S₁ o₁ (Option E) lam₁ hd₁ h₁ h₁' rfl)
        · rw [e7, hdiag]
          exact fun e => Option.some_ne_none _ e.symm
        · rw [e8, hdiag]
          exact fun e => hpd (Option.some_injective _ e)
        · rw [← hn]
          refine Set.ncard_lt_ncard ⟨fun q hq' => ?_, fun hsub => ?_⟩
          · obtain ⟨hq1, hq2⟩ := hq'
            have h1 : q.1 ≠ p := by
              intro e
              rw [e, hp] at hq2
              by_cases h2 : q.2 = p
              · exact hq1 (e.trans h2.symm)
              · rw [hq q.2 h2] at hq2
                exact Option.some_ne_none _ hq2.symm
            have h2 : q.2 ≠ p := by
              intro e
              rw [e, hp, hq q.1 h1] at hq2
              exact Option.some_ne_none _ hq2
            rw [hq q.1 h1, hq q.2 h2] at hq2
            exact ⟨hq1, Option.some_injective _ hq2⟩
          · have hmem := hsub (show (p, p') ∈ _ from ⟨hne, hside⟩)
            have h3 := hmem.2
            rw [hp, hq p' (Ne.symm hne)] at h3
            exact Option.some_ne_none _ h3.symm
  exact key _ S o E lam hd h h' rfl

end IdealTriangulation

end Surface
