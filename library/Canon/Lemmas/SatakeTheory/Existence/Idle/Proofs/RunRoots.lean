import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RunLines
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence

/-!
# The roots of the runs of an operation

On the chains over an operation every run has a line, its relative determinant, and chains with
roots carry a square root of it.

## Main definitions and results

* `SatakeTheory.runLine`: the line of a run on the chains over an operation.
* `SatakeTheory.runRoots`: the roots of the runs of chains with roots.
* `SatakeTheory.reachesPoints_fibreRoots`: when all chains with a root of a run come from chains with
  roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory.BunPicard LanglandsTheory.Hecke
open scoped TensorProduct

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  {ρ : FactorisationOperation.{u + 1}}

section General

variable {M : ∀ A : ChainPoint.{u, u + 1} X (hopfGroup k H),
    RootSet A.operation → ModuleCat.{u} A.algebra}
  (hM : ∀ A D, Module.Invertible A.algebra (M A D))
  (m : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation},
    RootSet.IsComap g.operation D E → (M A D →ₛₗ[g.map.hom.toRingHom] M B E))
  (hspan : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap g.operation D E),
    Submodule.span B.algebra (Set.range (m g h)) = ⊤)
  (hid : ∀ {A : ChainPoint.{u, u + 1} X (hopfGroup k H)} {D : RootSet A.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D) (x : M A D),
    m (ChainPoint.Hom.id A) h x = x)
  (hcomp : ∀ {A B C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    (g' : ChainPoint.Hom B C) {D : RootSet A.operation} {E : RootSet B.operation}
    {F : RootSet C.operation} (h : RootSet.IsComap g.operation D E)
    (h' : RootSet.IsComap g'.operation E F)
    (h'' : RootSet.IsComap (ChainPoint.Hom.comp g g').operation D F) (x : M A D),
    m (ChainPoint.Hom.comp g g') h'' x = m g' h' (m g h x))

/-- A line at the runs of chains, on the chains over an operation. -/
def fibreLine (D : RootSet ρ) : StackLine (operationFibre (chainBase k H X) hC hC' ρ) where
  module A := M A.1 (runAt A D)
  invertible A := hM A.1 (runAt A D)
  map φ := (m φ.1 (isComap_runAt φ D)).toAddMonoidHom
  map_smul φ r x := (m φ.1 (isComap_runAt φ D)).map_smulₛₗ r x
  span_range_map φ := hspan φ.1 (isComap_runAt φ D)
  map_id A x := hid (isComap_runAt (𝟙 A) D) x
  map_comp φ ψ x := hcomp φ.1 ψ.1 (isComap_runAt φ D) (isComap_runAt ψ D)
    (isComap_runAt (φ ≫ ψ) D) x

section Roots

variable
  (sq : ∀ (A : RootedChainPoint.{u, u + 1} k H X) (D : RootSet A.chain.operation),
    A.root D →ₗ[A.chain.algebra] A.root D →ₗ[A.chain.algebra] M A.chain D)
  (hsq : ∀ A D, Function.Surjective (TensorProduct.lift (sq A D)))
  (hnat : ∀ {A B : RootedChainPoint.{u, u + 1} k H X} (φ : A ⟶ B)
    {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
    (h : RootSet.IsComap φ.chain.operation D E) (x y : A.root D),
    m φ.chain h (sq A D x y) = sq B E (φ.root h x) (φ.root h y))

/-- Roots at the runs of chains with roots, with a pairing to a line at the runs of chains. -/
def fibreRoots : RootFamily (forgetRoots hR hR' hC hC' ρ)
    (fibreLine hC hC' hM m hspan hid hcomp (ρ := ρ)) where
  root D A := RootAt.mk (A.1.root (runAt (forgetObj A) D)) (A.1.invertible _) (sq A.1 _) (hsq A.1 _)
  map D {_ _} φ := (φ.1.root (isComap_runAt (forgetMap φ) D)).toAddMonoidHom
  map_smul D {_ _} φ r x := (φ.1.root (isComap_runAt (forgetMap φ) D)).map_smulₛₗ r x
  map_square D {_ _} φ x y := hnat φ.1 (isComap_runAt (forgetMap φ) D) x y
  map_id D A x := A.1.rootCast_rfl (RootSet.isComap_id_iff.1
    (isComap_runAt (forgetMap (𝟙 A)) D)) x
  map_comp D {_ _ _} φ ψ x :=
    RootedChainPoint.Hom.comp_root φ.1 ψ.1 (isComap_runAt (forgetMap (φ ≫ ψ)) D)
      (isComap_runAt (forgetMap φ) D) (isComap_runAt (forgetMap ψ) D) x

/-- All chains with a root of a run come from chains with roots when they do over every chain. -/
theorem reachesPoints_fibreRoots (D : RootSet ρ)
    (h : ∀ (c : ChainFibre k H X ρ) (N : ModuleCat.{u} c.1.algebra)
      (_ : Module.Invertible c.1.algebra N)
      (s : N →ₗ[c.1.algebra] N →ₗ[c.1.algebra] M c.1 (runAt c D))
      (_ : Function.Surjective (TensorProduct.lift s)),
      ∃ (w : RootedFibre k H X ρ) (χ : forgetObj w ⟶ c)
        (f : w.1.root (runAt (forgetObj w) D) →+ N),
        (operationFibre (chainBase k H X) hC hC' ρ).p.IsHomLift (𝟙 c.1.algebra) χ ∧
          (∀ (r : w.1.chain.algebra) x, f (r • x) = (ChainPoint.Hom.map χ.1).hom r • f x) ∧
            ∀ x y, m χ.1 (isComap_runAt χ D) (sq w.1 _ x y) = s (f x) (f y)) :
    ReachesPoints
      ((fibreRoots hR hR' hC hC' hM m hspan hid hcomp sq hsq hnat (ρ := ρ)).toGerbe D) := by
  intro P
  obtain ⟨w, χ, f, hχ, hs, hf⟩ := h P.point P.root P.invertible P.square P.square_surjective
  obtain ⟨μ, rfl, -⟩ := exists_squareRootPoint_hom
    (P := ((fibreRoots hR hR' hC hC' hM m hspan hid hcomp sq hsq hnat (ρ := ρ)).root D w).point)
    (Q := P) χ f hs hf
  exact ⟨w, μ, ((squareRootGerbeProj _).isHomLift_iff _ μ).1 hχ⟩

end Roots

end General

/-- **The line of a run** on the chains over an operation. -/
def runLine (D : RootSet ρ) : StackLine (operationFibre (chainBase k H X) hC hC' ρ) :=
  fibreLine hC hC' (M := fun A D => A.RunDet D) hinv (fun {_ _} g {_ _} h => runPush hpush g h)
    (fun {_ _} g {_ _} h => span_runPush hpush g h) (fun {_ _} h x => runPush_id hpush h x)
    (fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm) D

/-- **The roots of the runs** of chains with roots over an operation. -/
def runRoots : RootFamily (forgetRoots hR hR' hC hC' ρ) (runLine hinv hpush hC hC' (ρ := ρ)) :=
  fibreRoots hR hR' hC hC' (M := fun A D => A.RunDet D) hinv
    (fun {_ _} g {_ _} h => runPush hpush g h)
    (fun {_ _} g {_ _} h => span_runPush hpush g h) (fun {_ _} h x => runPush_id hpush h x)
    (fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm)
    squarePairing surjective_squarePairing
    (fun {_ _} φ {_ _} h x y => (square_root hpush φ h x y).symm)

end SatakeTheory

end
