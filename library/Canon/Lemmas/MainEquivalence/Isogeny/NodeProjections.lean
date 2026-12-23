import Canon.Lemmas.MainEquivalence.Isogeny.ProductSections
import Canon.Lemmas.MainEquivalence.Isogeny.SectionsRetraction

/-!
# Projections of bundles at the nodes of a chain

Let the bundles of a second group at the nodes of a chain map to those of the chain along a
homomorphism, as products do to one of their factors.  The images of adjoint sections are compatible
with restriction, and with all maps of the bundles that lie over maps of the chains.  So are the
relative determinants, if these images give them.

## Main definitions

* `MainEquivalence.NodeProjection`: maps of the bundles to those of the chain.
* `MainEquivalence.NodeProjection.sections`: the images of adjoint sections.

## Main results

* `MainEquivalence.NodeProjection.pushSections_sections`,
  `MainEquivalence.NodeProjection.isRunPushed_runDet_iff`: maps of bundles over maps of chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  FactorisationOperation

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₁ →ₐc[k] H₂} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} {T : NodeBundles H₂ A} {S : NodeBundles H₂ B}

variable (φ T) in
/-- Maps of the bundles of a second group to those of a chain along a homomorphism of groups,
compatible with restriction. -/
structure NodeProjection where
  /-- The map at a node. -/
  along (n : ChainNode A.operation) : TorsorMapAlong φ (T.torsor n) (A.torsor n)
  restrict_along {n n' : ChainNode A.operation} (h : n ≤ n') :
    (T.restrict h).hom ≫ (along n).hom = (along n').hom ≫ (A.restrict h).hom

namespace NodeProjection

variable [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] (π : NodeProjection φ T)
  (ρ : NodeProjection φ S)

/-- The images of adjoint sections. -/
def sections (L : Set (Label A.operation)) (n : ChainNode A.operation) :
    T.chain.SectionsOn L n →ₗ[PuncturedDiscData.functionsFunctor.obj (A.discOn L)]
      A.SectionsOn L n :=
  sectionsAlong (D := A.discOn L) (π.along (n.around L))

/-- Restriction to fewer labels is compatible. -/
theorem sectionsRestrict_sections {L L' : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (hL : L' ⊆ L) (h : n.around L ≤ n'.around L') (s : T.chain.SectionsOn L n) :
    A.sectionsRestrict hL h (π.sections L n s) =
      π.sections L' n' (T.chain.sectionsRestrict hL h s) :=
  pullback_sectionsAlong (f := A.discOnHom hL) (π.along (n.around L)) (π.along (n'.around L'))
    (T.restrict h) (A.restrict h) (π.restrict_along h) s

/-- The images of agreeing pairs agree. -/
theorem mem_agreeing {L : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) (q) (hq : q ∈ T.chain.agreeing h) :
    (π.sections L n q.1, π.sections L n' q.2) ∈ A.agreeing h := by
  have h₁ := pullback_sectionsAlong
    (f := (ChainNode.discHom A.disjoint (n'.around_le_offPoints L) :
      A.discOn L ⟶ (n'.offPoints L).disc A.points)) (π.along (n.around L))
    (π.along (n'.offPoints L)) (T.restrict h.around_le) (A.restrict h.around_le)
    (π.restrict_along h.around_le) q.1
  have h₂ := pullback_sectionsAlong
    (f := (ChainNode.discHom A.disjoint (n'.around_le_offPoints L) :
      A.discOn L ⟶ (n'.offPoints L).disc A.points)) (π.along (n'.around L))
    (π.along (n'.offPoints L)) (T.restrict (n'.around_le_offPoints L))
    (A.restrict (n'.around_le_offPoints L)) (π.restrict_along (n'.around_le_offPoints L)) q.2
  exact h₁.trans ((congrArg _ hq).trans h₂.symm)

/-- **Maps of the bundles over maps of chains** are compatible with the images. -/
theorem pushSections_sections {f : ChainPoint.Hom A B} (F : NodeBundles.HomOver T S f)
    (hF : ∀ n, (F.torsor n).hom ≫ (π.along (n.lift f.operation)).hom =
      (ρ.along n).hom ≫ (f.torsor n).hom) {L : Set (Label A.operation)}
    {L' : Set (Label B.operation)} {n : ChainNode A.operation} {n' : ChainNode B.operation}
    (h : n.around L ≤ (n'.around L').lift f.operation) (s : T.chain.SectionsOn L n) :
    ChainPoint.pushSections f h (π.sections L n s) =
      ρ.sections L' n' (ChainPoint.pushSections F.hom h s) :=
  pullback_sectionsAlong (π.along (n.around L)) (ρ.along (n'.around L'))
    (ChainPoint.pushTorsor F.hom h) (ChainPoint.pushTorsor f h)
    ((CommSq.mk (hF (n'.around L'))).horiz_comp ⟨π.restrict_along h⟩).w s

/-- **Pushes of relative determinants along maps of the bundles over maps of chains** are those of
the chains, for projections of adjoint sections that are these images. -/
theorem isRunPushed_runDet_iff {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)]
    [ConnectedSpace (PrimeSpectrum H₂)] (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} {T : NodeBundles H₂ A} {S : NodeBundles H₂ B}
    {π : NodeProjection φ T} {ρ : NodeProjection φ S} {r : SectionsRetraction T}
    {r' : SectionsRetraction S} (hr : r.map = π.sections) (hr' : r'.map = ρ.sections)
    {f : ChainPoint.Hom A B} (F : NodeBundles.HomOver T S f)
    (hF : ∀ n, (F.torsor n).hom ≫ (π.along (n.lift f.operation)).hom =
      (ρ.along n).hom ≫ (f.torsor n).hom) {D : RootSet A.operation} {D' : RootSet B.operation}
    (h : RootSet.IsComap f.operation D D') {ω : A.RunDet D} {ω' : B.RunDet D'} :
    ChainPoint.IsRunPushed F.hom h (r.runDet hH₁ hH₂ D ω) (r'.runDet hH₁ hH₂ D' ω') ↔
      ChainPoint.IsRunPushed f h ω ω' :=
  r.isRunPushed_runDet_iff r' hH₁ hH₂ F
    (fun h s => by rw [hr, hr', π.pushSections_sections ρ F hF h s]) h

end NodeProjection

end MainEquivalence
