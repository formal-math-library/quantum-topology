import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SliceDiscretePoints
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.ImageFunctor
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.PointFunctions
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.AffineImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients

/-!
# Identity points of affine prestacks over a prestack

The affine prestack of a point over an ordinary algebra has an identity point. A map of such
prestacks that comes from an edge sends functions along the map of algebras, and a point of the
first is equivalent to the image of the identity point of the second if the algebras are
isomorphic.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pointSliceOrigin`
* `SatakeTheory.MainEquivalence.exists_isInvertibleEdge_pointSlice`
* `SatakeTheory.MainEquivalence.pullFunction_eq_zero_and_pointImages`
-/

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory.CoarseFunctor
open InfinityCat hiding IsInvertibleEdge

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Maps of a category over algebras and their images in a space over animated algebras have the
same map of algebras. -/
theorem hom_app_edgeMk {k : Type u} [CommRing k] {J : Type (u + 1)} [Category.{u} J]
    {F : J ⥤ CommAlgCat.{u} k} {S : Over (animatedAlgebras k : SSet.{u + 1})}
    (f : Over.mk (nerveMap F ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ S) {a b : J} (m : a ⟶ b) :
    S.hom.app _ ((nerve.edgeMk m).map f.left).edge = (discreteEdge (F.map m)).edge :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋1⦌)) (nerve.edgeMk m).edge).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
      (show (nerveMap F).app (op ⦋1⦌) (nerve.edgeMk m).edge = (nerve.edgeMk (F.map m)).edge
        from ComposableArrows.ext₁ rfl rfl (by simp; rfl)))

section

variable {k : Type u} [CommRing k] {Y : Prestack k} (p : DiscretePoint Y.proj)

/-- The identity point of the affine prestack of a point over an ordinary algebra. -/
abbrev pointSliceOrigin : DiscretePoint (pointSlice Y p.pt).proj := DiscretePoint.identity p

variable {p} {p' : DiscretePoint Y.proj} {γ : Edge p.pt p'.pt} {φ : p.R ⟶ p'.R}
  (hγ : Y.proj.app _ γ.edge = (discreteEdge φ).edge)
  {j : pointSlice Y p'.pt ⟶ pointSlice Y p.pt}
  (hj : (Hom.points j).app _ (pointSlice.identityPoint Y p'.pt) = altSlice.edgeVertex p.pt γ)

include hγ hj

/-- The identity point of an affine prestack over `Y` has an edge to the image of that of another
one, over the map of algebras. -/
theorem exists_edge_pointSliceOrigin :
    ∃ ζ : Edge (pointSliceOrigin p).pt ((Hom.points j).app _ (pointSliceOrigin p').pt),
      DiscretePoint.hom (x := pointSliceOrigin p)
        (y := (pointSliceOrigin p').map (Hom.points j) (Hom.points_proj j)) ζ = φ := by
  obtain ⟨ζ, hζ⟩ := altSlice.exists_edge_identity γ
  exact ⟨ζ.ofEq rfl hj.symm, DiscretePoint.hom_eq_of_edge
    ((congrArg (Y.proj.app _) hζ).trans hγ)⟩

/-- A point of an affine prestack over `Y` is equivalent to the image of the identity point of
another one if it has the same algebra. -/
theorem exists_isInvertibleEdge_pointSlice {T : Prestack k} {z : DiscretePoint T.proj}
    {σ : T ⟶ pointSlice Y p.pt} (ε : Edge (pointSliceOrigin p).pt ((Hom.points σ).app _ z.pt))
    (i : p'.R ≅ z.R) (hi : φ ≫ i.hom = DiscretePoint.hom (x := pointSliceOrigin p)
      (y := z.map (Hom.points σ) (Hom.points_proj σ)) ε) :
    ∃ w : Edge p'.pt ((Hom.points (σ ≫ pointSlice.toBase Y p.pt)).app _ z.pt),
      Y.points.IsInvertibleEdge w.edge := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations (pointSlice Y p.pt).property
  obtain ⟨ζ, hζ⟩ := exists_edge_pointSliceOrigin hγ hj
  obtain ⟨w, hw, -⟩ := DiscretePoint.exists_factor (pointSlice Y p.pt).property
    (x := pointSliceOrigin p) (y := (pointSliceOrigin p').map (Hom.points j) (Hom.points_proj j))
    (z := z.map (Hom.points σ) (Hom.points_proj σ)) ζ ε (φ := i.hom)
    ((congrArg (· ≫ i.hom) hζ).trans hi)
  have hw' : DiscretePoint.hom (x := (pointSliceOrigin p').map (Hom.points j) (Hom.points_proj j))
    (y := z.map (Hom.points σ) (Hom.points_proj σ)) w = i.hom := DiscretePoint.hom_eq_of_edge hw
  have : IsIso (DiscretePoint.hom
      (x := (pointSliceOrigin p').map (Hom.points j) (Hom.points_proj j))
      (y := z.map (Hom.points σ) (Hom.points_proj σ)) w) := hw' ▸ i.isIso_hom
  have hi' := DiscretePoint.isInvertibleEdge (pointSlice Y p.pt).property
    (x := (pointSliceOrigin p').map (Hom.points j) (Hom.points_proj j))
    (y := z.map (Hom.points σ) (Hom.points_proj σ)) w
  have ht : (Hom.points (pointSlice.toBase Y p.pt)).app _
      ((Hom.points j).app _ (pointSliceOrigin p').pt) = p'.pt := by
    obtain ⟨η, hη⟩ := altSlice.exists_edge_identity γ
    exact (congrArg ((altSlice.forget _).app _) (hj.trans η.tgt_eq.symm)).trans
      ((δ_naturality_apply (altSlice.forget _) 0 η.edge).trans
        ((congrArg (Y.points.δ 0) hη).trans γ.tgt_eq))
  refine ⟨(w.map (Hom.points (pointSlice.toBase Y p.pt))).ofEq ht rfl, ?_⟩
  exact (isInvertibleEdge_iff_edge (w.map (Hom.points (pointSlice.toBase Y p.pt)))).1 (hi'.map _)

end

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {p p' : DiscretePoint Y.proj}
  {γ : Edge p.pt p'.pt} {φ : p.R ⟶ p'.R} (hγ : Y.proj.app _ γ.edge = (discreteEdge φ).edge)
  {j : pointSlice Y p'.pt ⟶ pointSlice Y p.pt}
  (hj : (Hom.points j).app _ (pointSlice.identityPoint Y p'.pt) = altSlice.edgeVertex p.pt γ)

include hγ hj in
/-- Functions on affine prestacks over `Y`, pulled back along the map of an edge. -/
theorem pointFunctions_sliceMap (a : End (unitObject (pointSlice Y p.pt))) :
    pointFunctions (pointSliceOrigin p') (pullFunction j a) =
      φ.hom (pointFunctions (pointSliceOrigin p) a) := by
  obtain ⟨ζ, rfl⟩ := exists_edge_pointSliceOrigin hγ hj
  exact pointFunctions_pullFunction j (x := pointSliceOrigin p) (y := pointSliceOrigin p') ζ a

include hγ hj in
/-- Points of an affine prestack over `Y` at which a function vanishes: the function vanishes on the
affine prestack of each point of `Y` with the same algebra, and the direct images are among those
from this point. -/
theorem pullFunction_eq_zero_and_pointImages {T : Prestack k} {z : DiscretePoint T.proj}
    (hz : IsStronglyInitial z.pt) {σ : T ⟶ pointSlice Y p.pt}
    (ε : Edge (pointSliceOrigin p).pt ((Hom.points σ).app _ z.pt)) (i : p'.R ≅ z.R)
    (hi : φ ≫ i.hom = DiscretePoint.hom (x := pointSliceOrigin p)
      (y := z.map (Hom.points σ) (Hom.points_proj σ)) ε)
    {a : End (unitObject (pointSlice Y p.pt))} (ha : pullFunction σ a = 0)
    {Q : StableHomotopy (isStableCategory_qcoh (pointSlice Y p.pt)) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adjQ : hoPull (pointSlice.toBase Y p.pt) ⊣ Q)
    {G : StableHomotopy (isStableCategory_qcoh T) ⥤
      StableHomotopy (isStableCategory_qcoh (pointSlice Y p.pt))} (adj : hoPull σ ⊣ G)
    (N : StableHomotopy (isStableCategory_qcoh T)) :
    pullFunction j a = 0 ∧ pointImages Y p'.pt (Q.obj (G.obj N)) := by
  constructor
  · refine (bijective_pointFunctions (x := pointSliceOrigin p')
      (HomInitial.isStronglyInitial_identity _)).1 ?_
    rw [pointFunctions_sliceMap hγ hj, map_zero]
    have h : i.hom.hom (φ.hom (pointFunctions (pointSliceOrigin p) a)) = 0 := by
      refine (congrArg (fun g => g.hom (pointFunctions (pointSliceOrigin p) a)) hi).trans ?_
      exact (pointFunctions_pullFunction σ (x := pointSliceOrigin p) (y := z) ε a).symm.trans
        ((congrArg (pointFunctions z) ha).trans (map_zero _))
    exact (ConcreteCategory.bijective_of_isIso i.hom).1 (h.trans (map_zero i.hom.hom).symm)
  · obtain ⟨w, hw⟩ := exists_isInvertibleEdge_pointSlice hγ hj ε i hi
    exact pointImages_obj hz w hw ((adjQ.comp adj).ofNatIsoLeft (hoPullComp rfl)) N

end SatakeTheory.MainEquivalence
