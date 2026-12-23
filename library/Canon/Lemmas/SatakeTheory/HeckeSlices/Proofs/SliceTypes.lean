import Canon.LanglandsStatement.StackLine.Operations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCrystals
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedSlice

/-!
# Modifications of a bundle of given types

The lattice of a modification of a bundle with a frame on the disc at a point is that of its class.
The modifications with a lattice in an open part of a scheme of lattices come with a map to this
part, and with the bundle that is modified.  A line on the stack of bundles gives a gerbe of roots
over them.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  HopfAlgebra
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι elementsProj)
open SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.Transforms

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Slice

variable (b : BunPoint X (hopfGroup k H)) (x : specOver b.algebra ⟶ X)

/-- The bundle before a modification. -/
abbrev sliceSource : (Hecke.targetSlice b (oneTuple x)).toBasedCategory ⥤ᵇ
    (bunStack X (hopfGroup k H)).toBasedCategory :=
  (elementsProj _ _).comp (heckeSource X (hopfGroup k H) PUnit.{u + 1})

/-- The parameters of a modification. -/
abbrev sliceBase : (Hecke.targetSlice b (oneTuple x)).toBasedCategory ⥤ᵇ
    (schemePoints (testScheme b.algebra)).toBasedCategory :=
  ClassicalPrestack.toFunctor (F := (Scheme.schemePoints (.of k)).obj (testScheme b.algebra))
    (fun z => testHom (Hecke.paramHom z)) fun φ => (testHom_comp _ _).symm.trans
      (congrArg testHom (congrArg BunPoint.Hom.map (Hecke.bundleHom_comp φ)))

end Slice

variable {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  (σ : DiscFrame hV hs hx b.torsor) [Algebra.FinitePresentation k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {Γ : Over (Spec (CommRingCat.of k))} (i : Γ ⟶ ρ.latticeAmbient N k) (U : Γ.left.Opens)

/-- The lattice of a modification lies in an open part of a scheme of lattices. -/
def IsTypeIn (z : (Hecke.targetSlice b (oneTuple x)).obj) : Prop :=
  ∃ (h : IsLoopClass ρ N ((sliceClass σ).cls z))
    (u : testScheme (Hecke.heckePt z).algebra ⟶ openPart U), u ≫ openPartι U ≫ i = classWindow h

variable {σ i U} in
theorem IsTypeIn.map {z z' : (Hecke.targetSlice b (oneTuple x)).obj} (φ : z ⟶ z')
    (h : IsTypeIn σ i U z) : IsTypeIn σ i U z' := by
  obtain ⟨h, u, hu⟩ := h
  exact ⟨(sliceClass σ).level_of_hom φ h,
    testHom ((Hecke.targetSlice b (oneTuple x)).p.map φ) ≫ u, (Category.assoc _ _ _).trans
      ((congrArg (testHom _ ≫ ·) hu).trans ((map_classWindow h _).trans ((classWindow_eq_iff _
        ((sliceClass σ).level_of_hom φ h)).2 ((sliceClass σ).map_cls φ))))⟩

/-- **The modifications with a lattice in an open part.** -/
abbrev typedSlice : ClassicalPrestack k :=
  restrictPoints (Hecke.targetSlice b (oneTuple x)) (IsTypeIn σ i U) IsTypeIn.map

/-- They are modifications. -/
abbrev typedι : (typedSlice σ i U).toBasedCategory ⥤ᵇ
    (Hecke.targetSlice b (oneTuple x)).toBasedCategory :=
  restrictPointsι _ _ _

/-- The lattice of a modification. -/
def latticePoint (z : (typedSlice σ i U).obj) :
    testScheme (Hecke.heckePt z.obj).algebra ⟶ openPart U :=
  z.property.choose_spec.choose

theorem latticePoint_comp (z : (typedSlice σ i U).obj) :
    latticePoint σ i U z ≫ openPartι U ≫ i = classWindow z.property.choose :=
  z.property.choose_spec.choose_spec

/-- The lattices of modifications are natural. -/
theorem testHom_latticePoint [IsClosedImmersion i.left] {z z' : (typedSlice σ i U).obj}
    (φ : z ⟶ z') : testHom ((Hecke.targetSlice b (oneTuple x)).p.map φ.hom) ≫
      latticePoint σ i U z = latticePoint σ i U z' :=
  have : Mono i := Over.mono_of_mono_left _
  have : Mono (openPartι U) := Over.mono_of_mono_left _
  (cancel_mono (openPartι U)).1 ((cancel_mono i).1 ((Category.assoc _ _ _).trans
    ((Category.assoc _ _ _).trans ((congrArg (testHom _ ≫ ·) (latticePoint_comp σ i U z)).trans
      (((map_classWindow _ _).trans ((classWindow_eq_iff _ _).2
        ((sliceClass σ).map_cls φ.hom))).trans ((latticePoint_comp σ i U z').symm.trans
          (Category.assoc _ _ _).symm))))))

/-- **The parameters and the lattice of a modification.** -/
def typedForget [IsClosedImmersion i.left] : (typedSlice σ i U).toBasedCategory ⥤ᵇ
    (schemePoints (testScheme b.algebra ⨯ openPart U)).toBasedCategory :=
  ClassicalPrestack.toFunctor
    (F := (Scheme.schemePoints (.of k)).obj (testScheme b.algebra ⨯ openPart U))
    (fun z => prod.lift (testHom (Hecke.paramHom z.obj)) (latticePoint σ i U z)) fun φ =>
      (prod.comp_lift _ _ _).trans (congrArg₂ prod.lift ((testHom_comp _ _).symm.trans
        (congrArg testHom (congrArg BunPoint.Hom.map (Hecke.bundleHom_comp φ.hom))))
          (testHom_latticePoint σ i U φ))

variable (L : StackLine (bunStack X (hopfGroup k H)))

/-- The bundle before a modification with a lattice in an open part. -/
abbrev typedSource : (typedSlice σ i U).toBasedCategory ⥤ᵇ
    (bunStack X (hopfGroup k H)).toBasedCategory :=
  (typedι σ i U).comp (sliceSource b x)

/-- **The modifications with a root of a line at the bundle before it.** -/
abbrev typedRoots : ClassicalPrestack k :=
  squareRootGerbe (L.pullback (typedSource σ i U))

/-- The root at the bundle before a modification. -/
abbrev typedResult : (typedRoots σ i U L).toBasedCategory ⥤ᵇ
    (squareRootGerbe L).toBasedCategory :=
  squareRootGerbeMap (typedSource σ i U) (StackLine.Iso.refl _)

/-- There is a loop of the level over an open part with the lattices of its points. -/
def HasLoop : Prop :=
  ∃ (C : CommAlgCat.{u} k) (e : testScheme C ≅ openPart U) (g : LoopGroup k H C)
    (h : IsLoopClass ρ N (loopTorsorClass k H C g)), classWindow h = e.hom ≫ openPartι U ≫ i

end SatakeTheory.HeckeSlices

end
