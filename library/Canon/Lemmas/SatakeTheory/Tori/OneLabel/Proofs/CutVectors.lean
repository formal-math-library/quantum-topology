import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RunVectors
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.TrivialRoots

/-!
# The vectors one of trivial roots

The trivial roots at the cuts of a chain on the curve are the algebra of the chain.  Their elements
one square to the trivialisation and are kept by maps of chains.

## Main definitions and results

* `SatakeTheory.Tori.cutVector`: the vectors, with `SatakeTheory.Tori.rootMap_cutVector`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory.Hecke

namespace SatakeTheory.Tori

section Point

variable {k : Type u} [CommRing k] {Z : ClassicalPrestack k} {L : StackLine Z}
  (t : StackLine.Iso (StackLine.trivial Z) L) {P Q : SquareRootPoint L} {b c : Z.obj}

/-- One, in a root that is the trivial one. -/
def unitAt (h : P = sqrtSectionPoint t b) : P.root :=
  (eqToHom h.symm).root (1 : Z.p.obj b)

/-- It squares to the trivialisation. -/
theorem square_unitAt (h : P = sqrtSectionPoint t b) :
    P.square (unitAt t h) (unitAt t h) = trivialisingVector t P.point := by
  subst h
  exact congrArg (trivialisationAt t b) (mul_one (1 : Z.p.obj b))

/-- Maps of trivial roots keep it. -/
theorem root_unitAt (h : P = sqrtSectionPoint t b) (h' : Q = sqrtSectionPoint t c) (φ : b ⟶ c) :
    (eqToHom h ≫ (sqrtSection t).map φ ≫ eqToHom h'.symm).root (unitAt t h) = unitAt t h' := by
  subst h h'
  exact map_one (Z.p.map φ).hom

end Point

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  (t : StackLine.Iso (StackLine.trivial (bunStack X G)) L) {ρ : ModuleOperation.{u + 1}}
  {a b : (curveFibre X G ρ).obj}

/-- The root at a cut of the chain is the trivial one. -/
theorem rootPoint_eq_sqrtSectionPoint (a : (curveFibre X G ρ).obj) (c : GlobalCut a.1.operation) :
    ((trivialRoots t ρ).obj a).1.rootPoint c = sqrtSectionPoint t (a.1.cutBundle c.1 c.2) := by
  obtain ⟨D, rfl⟩ := exists_cutAt_eq a c
  exact rootPoint_trivialRoots t a D

/-- **The vectors one** of the trivial roots at the cuts. -/
def cutVector (a : (curveFibre X G ρ).obj) (c : GlobalCut a.1.operation) :
    ((trivialRoots t ρ).obj a).1.rootModule c :=
  unitAt t (rootPoint_eq_sqrtSectionPoint t a c)

/-- Maps of chains keep them. -/
theorem rootMap_cutVector (φ : a ⟶ b) {D : GlobalCut a.1.operation} {c : GlobalCut b.1.operation}
    (e : D = c.lift (RootedGlobalChain.Hom.chain ((trivialRoots t ρ).map φ).1).operation) :
    RootedGlobalChain.Hom.rootMap ((trivialRoots t ρ).map φ).1 e (cutVector t a D) =
      cutVector t b c := by
  obtain ⟨E, rfl⟩ := exists_cutAt_eq b c
  obtain rfl : D = cutAt a E := e.trans (cutAt_lift ((forgetCurveRoots L ρ).map
    ((trivialRoots t ρ).map φ)) E).symm
  exact (congrArg (fun m => SquareRootPoint.Hom.root m (cutVector t a _))
    (rootHom_trivialRoots t φ E)).trans (root_unitAt t _ _ _)

end SatakeTheory.Tori
