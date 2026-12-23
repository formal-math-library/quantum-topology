import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.SlicePoints
import Canon.Lemmas.MainEquivalence.Separated.Proofs.FunctionMaps
import Canon.Lemmas.MainEquivalence.Slice.Proofs.FixedSections
import Canon.Lemmas.MainEquivalence.Slice.Proofs.LocalisedImages

/-!
# Direct images from affines over an affine base

Let `S` be the affine prestack of an algebra `R`, and `p` a point of `S × Y` over an algebra. The
functions on `S` act on the direct image of the functions on the affine of `p` through the map from
`R` to this algebra.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pointSliceFunctions`: the functions on the affine of a point.
* `SatakeTheory.MainEquivalence.finite_sections_of_point`: sections of the cone of an automorphism.
* `SatakeTheory.MainEquivalence.exists_pow_eq_zero_of_point`: localisations.
-/

noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated Simplicial Opposite MonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap hasCoproductsColours linearColours

section Functions

variable {V : Prestack k}

/-- The functions on the affine of a point. -/
def pointSliceFunctions (p : DiscretePoint V.proj) :
    p.R ≃ₐ[k] End (𝟙_ (ColoursQCoh hm (pointSlice V p.pt))) :=
  functionsAt hm (pointSliceOrigin p) (HomInitial.isStronglyInitial_identity _)

/-- **Functions on the affines of points are pulled back** as the maps of algebras do. -/
theorem mapUnit_pointSliceFunctions {p p' : DiscretePoint V.proj} {γ : Edge p.pt p'.pt}
    {φ : p.R ⟶ p'.R} (hγ : V.proj.app _ γ.edge = (discreteEdge φ).edge)
    {j : pointSlice V p'.pt ⟶ pointSlice V p.pt}
    (hj : (Hom.points j).app _ (pointSlice.identityPoint V p'.pt) = altSlice.edgeVertex p.pt γ)
    (a : p.R) : mapUnit (pullbackColourMap hm j) (pointSliceFunctions hm p a) =
      pointSliceFunctions hm p' (φ.hom a) := by
  obtain ⟨ζ, rfl⟩ := exists_edge_pointSliceOrigin hγ hj
  exact mapUnit_functionsAt hm j (pointSliceOrigin p) (pointSliceOrigin p') _ _ ζ a

/-- **Functions on an affine base** are functions on the affines of points. -/
theorem mapUnit_toBase {T : Prestack k} (σ : V ⟶ T) {x : DiscretePoint T.proj}
    (hx : IsStronglyInitial x.pt) {p : DiscretePoint V.proj}
    {a : Edge x.pt ((Hom.points σ).app _ p.pt)} {φ : x.R ⟶ p.R}
    (ha : T.proj.app _ a.edge = (discreteEdge φ).edge) (r : x.R) :
    mapUnit (pullbackColourMap hm (pointSlice.toBase V p.pt ≫ σ)) (functionsAt hm x hx r) =
      pointSliceFunctions hm p (φ.hom r) :=
  mapUnit_functionsAt_of_edge hm _ hx (x' := pointSliceOrigin p) _ (ε :=
    a.ofEq rfl (congrArg ((Hom.points σ).app _) (pointSlice.toBase_identityPoint _ _)).symm) ha r

end Functions

variable {S Y : Prestack k} {x : DiscretePoint S.proj} (hx : IsStronglyInitial x.pt)

variable (Y) in
/-- Functions on the base, on the product. -/
abbrev baseFunctions : x.R →+* End (𝟙_ (ColoursQCoh hm (Prestack.prod S Y))) :=
  (mapUnit (pullbackColourMap hm (Prestack.prod.fst S Y))).comp (functionsAt hm x hx : _ →+* _)

variable {p : DiscretePoint (Prestack.prod S Y).proj}
  {a : Edge x.pt ((Hom.points (Prestack.prod.fst S Y)).app _ p.pt)} {α : x.R ⟶ p.R}
  (ha : S.proj.app _ a.edge = (discreteEdge α).edge)

include ha

theorem mapUnit_baseFunctions (r : x.R) :
    mapUnit (pullbackColourMap hm (pointSlice.toBase _ p.pt)) (baseFunctions hm Y hx r) =
      pointSliceFunctions hm p (α.hom r) :=
  (mapUnit_mapUnit _ (pullbackColourMapComp hm _ _).hom _).trans
    (mapUnit_toBase hm (Prestack.prod.fst S Y) hx ha r)

variable {G : ColoursQCoh hm (pointSlice _ p.pt) ⥤ ColoursQCoh hm (Prestack.prod S Y)}
  (adj : pullbackColourMap hm (pointSlice.toBase _ p.pt) ⊣ G)

/-- **Sections of the cone of an automorphism** of a point: finite over the base if the fixed
functions come from there. -/
theorem finite_sections_of_point {γ : Edge p.pt p.pt} {φ : p.R ⟶ p.R}
    (hγ : (Prestack.prod S Y).proj.app _ γ.edge = (discreteEdge φ).edge)
    {h : pointSlice _ p.pt ⟶ pointSlice _ p.pt}
    (hh : (Hom.points h).app _ (pointSlice.identityPoint _ p.pt) = altSlice.edgeVertex p.pt γ)
    (w : h ≫ pointSlice.toBase _ p.pt = pointSlice.toBase _ p.pt)
    (hf : ∀ b, φ.hom b = b → ∃ r, α.hom r = b)
    (hf' : ∀ b, ∃ r z, α.hom r + (φ.hom z - z) = b)
    {N : ColoursQCoh hm (Prestack.prod S Y)} {q : G.obj (𝟙_ _) ⟶ N}
    {d : N ⟶ (G.obj (𝟙_ _))⟦(1 : ℤ)⟧}
    (hN : Triangle.mk (directImageMap adj adj h w - 𝟙 _) q d ∈ distTriang _) (i : ℤ) :
    letI := linearOfUnit (baseFunctions hm Y hx)
    Module.Finite x.R (𝟙_ (ColoursQCoh hm (Prestack.prod S Y)) ⟶ N⟦i⟧) := by
  refine finite_sections_of_fixedFunctions (HomInitial.isStronglyInitial_identity p.pt)
    (pointSliceOrigin p).over adj w (baseFunctions hm Y hx) (fun c hc => ?_) (fun c => ?_) hN i
  · obtain ⟨b, rfl⟩ := (pointSliceFunctions hm p).surjective c
    obtain ⟨r, rfl⟩ := hf b ((pointSliceFunctions hm p).injective
      ((mapUnit_pointSliceFunctions hm hγ hh b).symm.trans hc))
    exact ⟨r, mapUnit_baseFunctions hm hx ha r⟩
  · obtain ⟨b, rfl⟩ := (pointSliceFunctions hm p).surjective c
    obtain ⟨r, z, rfl⟩ := hf' b
    refine ⟨r, pointSliceFunctions hm p z, ?_⟩
    rw [map_add, map_sub, mapUnit_baseFunctions hm hx ha r, mapUnit_pointSliceFunctions hm hγ hh z]

variable {p' : DiscretePoint (Prestack.prod S Y).proj}
  {a' : Edge x.pt ((Hom.points (Prestack.prod.fst S Y)).app _ p'.pt)} {α' : x.R ⟶ p'.R}
  (ha' : S.proj.app _ a'.edge = (discreteEdge α').edge)
  {G' : ColoursQCoh hm (pointSlice _ p'.pt) ⥤ ColoursQCoh hm (Prestack.prod S Y)}
  (adj' : pullbackColourMap hm (pointSlice.toBase _ p'.pt) ⊣ G')

include ha' in
/-- **The localisation of a point** differs from the point by torsion. -/
theorem exists_pow_eq_zero_of_point {γ : Edge p.pt p'.pt} {l : p.R ⟶ p'.R}
    (hγ : (Prestack.prod S Y).proj.app _ γ.edge = (discreteEdge l).edge)
    {h : pointSlice _ p'.pt ⟶ pointSlice _ p.pt}
    (hh : (Hom.points h).app _ (pointSlice.identityPoint _ p'.pt) = altSlice.edgeVertex p.pt γ)
    (w : h ≫ pointSlice.toBase _ p.pt = pointSlice.toBase _ p'.pt)
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G] {t : x.R}
    (hl : ∀ b, l.hom b = 0 → ∃ n : ℕ, α.hom t ^ n * b = 0)
    (hl' : ∀ b', ∃ (n : ℕ) (b : _), l.hom b = α'.hom t ^ n * b')
    {L : ColoursQCoh hm (Prestack.prod S Y)} {q : G'.obj (𝟙_ _) ⟶ L}
    {d : L ⟶ (G.obj (𝟙_ _))⟦(1 : ℤ)⟧}
    (hL : Triangle.mk (directImageMap adj adj' h w) q d ∈ distTriang _) {R : Type*} [Ring R]
    (H : ColoursQCoh hm (Prestack.prod S Y) ⥤ ModuleCat.{w} R) [H.Additive]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) H] (y : H.obj L) :
    ∃ n : ℕ, H.map (unitScalar (baseFunctions hm Y hx (t ^ n)) L) y = 0 := by
  suffices ∃ n : ℕ, H.map (unitScalar (baseFunctions hm Y hx t) L ^ n) y = 0 by
    obtain ⟨n, hn⟩ := this
    refine ⟨n, ?_⟩
    rwa [map_pow, ← unitScalar_pow]
  refine exists_map_pow_unitScalar_eq_zero (HomInitial.isStronglyInitial_identity p.pt)
    (pointSliceOrigin p).over adj w (HomInitial.isStronglyInitial_identity p'.pt)
    (pointSliceOrigin p').over adj' (fun c hc => ?_) (fun c => ?_) hL H y
  · obtain ⟨b, rfl⟩ := (pointSliceFunctions hm p).surjective c
    obtain ⟨n, hn⟩ := hl b ((pointSliceFunctions hm p').injective
      ((mapUnit_pointSliceFunctions hm hγ hh b).symm.trans (hc.trans (map_zero _).symm)))
    refine ⟨n, ?_⟩
    rw [mapUnit_baseFunctions hm hx ha t, ← map_pow, ← map_mul, hn, map_zero]
  · obtain ⟨b, rfl⟩ := (pointSliceFunctions hm p').surjective c
    obtain ⟨n, b', hb⟩ := hl' b
    refine ⟨n, pointSliceFunctions hm p b', ?_⟩
    rw [mapUnit_pointSliceFunctions hm hγ hh, hb, mapUnit_baseFunctions hm hx ha' t, map_mul,
      map_pow]

include adj in
/-- Functions on the base that are invertible at a point are so on its direct image. -/
theorem isIso_unitScalar_of_point {t : x.R} (ht : IsUnit (α.hom t)) :
    IsIso (unitScalar (baseFunctions hm Y hx t) (G.obj (𝟙_ _))) := by
  have h : unitScalar (baseFunctions hm Y hx t) (G.obj (𝟙_ _)) =
      G.map (pointSliceFunctions hm p (α.hom t)) := by
    rw [unitScalar_rightAdjoint adj, mapUnit_baseFunctions hm hx ha t, unitScalar_unit]
  have : IsIso (pointSliceFunctions hm p (α.hom t)) :=
    (isUnit_iff_isIso _).1 (ht.map (pointSliceFunctions hm p))
  rw [h]
  infer_instance

end SatakeTheory.MainEquivalence
