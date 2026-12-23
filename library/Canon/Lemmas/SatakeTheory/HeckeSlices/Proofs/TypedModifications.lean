import Canon.LanglandsStatement.StackLine.Operations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemePoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceTypes

/-!
# Crystals described by modifications of a bundle of given types

## Main definition

* `SatakeTheory.HeckeSlices.typedModification`: a crystal on the product of the parameters of a bundle
  and a scheme of lattices, given over an open part by the modifications with lattices in this part.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
  LanglandsStatement.PuncturedDiscData SatakeTheory.Transforms

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} (σ : DiscFrame hV hs hx b.torsor) {ρ : MatrixRealisation k H} {N : ℕ}
  {Γ : Over (Spec (CommRingCat.of k))} (i : Γ ⟶ ρ.latticeAmbient N k) [IsClosedImmersion i.left]
  (U : Γ.left.Opens) (L : StackLine (bunStack X (hopfGroup k H)))

/-- The parameters with a lattice in an open part. -/
abbrev typedInclusion (R : CommAlgCat.{u} k) {Γ : Over (Spec (CommRingCat.of k))}
    (U : Γ.left.Opens) : (schemePoints (testScheme R ⨯ openPart U)).toBasedCategory ⥤ᵇ
      (schemePoints (testScheme R ⨯ Γ)).toBasedCategory :=
  schemeMap (prod.map (𝟙 _) (openPartι U))

/-- The parameters and the lattice of a modification with a root. -/
abbrev typedRootForget : (typedRoots σ i U L).toBasedCategory ⥤ᵇ
    (schemePoints (testScheme b.algebra ⨯ openPart U)).toBasedCategory :=
  (squareRootGerbeProj _).comp (typedForget σ i U)

/-- The parameters of a modification with a root. -/
abbrev typedBase : (typedRoots σ i U L).toBasedCategory ⥤ᵇ
    (schemePoints (testScheme b.algebra)).toBasedCategory :=
  (typedRootForget σ i U L).comp ((typedInclusion b.algebra U).comp (schemeMap prod.fst))

/-- The lattice of a modification with a root. -/
abbrev typedKind : (typedRoots σ i U L).toBasedCategory ⥤ᵇ
    (schemePoints (openPart U)).toBasedCategory :=
  (typedRootForget σ i U L).comp (schemeMap prod.snd)

variable {σ i U L} {A : Type u} [CommRing A] [Algebra k A] {F : Crystals (squareRootGerbe L)}
  {ν : A →ₐ[k] End F} {P : Crystals (schemePoints (testScheme b.algebra ⨯ Γ))} {π : A →ₐ[k] End P}
  {K : Crystals (schemePoints (openPart U))}

/-- **A description by modifications** with lattices in an open part. -/
@[simps]
def typedModification (h : IsModified (typedRootForget σ i U L) (schemeMap prod.snd)
    (typedResult σ i U L) K ν (mapAction (Crystals.pull (typedInclusion b.algebra U)) π)) :
    LocalModification (schemeMap (prod.fst : testScheme b.algebra ⨯ Γ ⟶ _)) (schemeMap prod.snd) ν π
      U K where
  part := schemePoints (testScheme b.algebra ⨯ openPart U)
  points := typedRoots σ i U L
  inclusion := typedInclusion b.algebra U
  type := schemeMap prod.snd
  isProduct := by
    rw [schemeMap_comp, prod.map_fst, Category.comp_id]
    exact isProduct_schemeMap (Over.isPullback_of_binaryFan_isLimit _ (limit.isLimit _))
  inclusion_comp := by
    rw [schemeMap_comp, schemeMap_comp, prod.map_snd]
  forget := typedRootForget σ i U L
  result := typedResult σ i U L
  isModified := h

end SatakeTheory.HeckeSlices

end
