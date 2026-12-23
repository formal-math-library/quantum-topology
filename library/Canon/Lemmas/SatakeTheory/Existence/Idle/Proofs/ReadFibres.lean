import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.Forget
import Canon.Lemmas.SatakeTheory.Existence.Idle.ReadChains

/-!
# Chains over an operation read over another one, as a functor

## Main definitions and results

* `SatakeTheory.readFibre`: the functor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory.Hecke

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  {ρ : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ ρ.tgt}
  (r : NodeReading ρ h)

/-- An identity of objects factors through an object equal to both. -/
theorem eqToHom_eq_comp {D : Type*} [Category D] {a b c : D} (e : a = b) (p : a = c) (q : c = b) :
    eqToHom e = eqToHom p ≫ 𝟙 c ≫ eqToHom q := by
  subst p q
  simp

/-- The operations of chains over one operation read over another are equal. -/
theorem otherOperation_fibre (A B : ChainFibre k H X ρ) (h : Y ⟶ ρ.tgt) :
    otherOperation A.1.operation (castHom A.2.symm h) =
      otherOperation B.1.operation (castHom B.2.symm h) :=
  (otherOperation_castHom A.2.symm h).trans (otherOperation_castHom B.2.symm h).symm

/-- The operation of a morphism of chains over an operation goes with the identity of the operation
read. -/
theorem follows_fibre {A B : ChainFibre k H X ρ} (φ : A ⟶ B) :
    (r.cast A.2.symm).Follows (r.cast B.2.symm)
      (eqToHom (otherOperation_fibre A B h))
      (ChainPoint.Hom.operation φ.1) :=
  (NodeReading.Follows.id r).cast A.2.symm B.2.symm
    (eqToHom_eq_comp _ _ _) ((chainFibre_hom_operation φ).trans (eqToHom_eq_comp _ _ _))

/-- **Chains over an operation read over another one.** -/
def readFibre : (operationFibre (chainBase k H X) hC hC' ρ).toBasedCategory ⥤ᵇ
    (operationFibre (chainBase k H X) hC hC' (otherOperation ρ h)).toBasedCategory where
  obj A := ⟨readChain A.1 (r.cast A.2.symm), otherOperation_castHom A.2.symm h⟩
  map {A B} φ := ⟨readMap φ.1 (follows_fibre r φ), IsHomLift.of_fac' _ _ _
    (otherOperation_castHom A.2.symm h) (otherOperation_castHom B.2.symm h)
    (eqToHom_eq_comp (otherOperation_fibre A B h) _ _)⟩
  map_id _ := Subtype.ext (readMap_id _)
  map_comp φ ψ := Subtype.ext (readMap_comp φ.1 ψ.1 (follows_fibre r φ) (follows_fibre r ψ)
    (eqToHom_trans _ _).symm (follows_fibre r (φ ≫ ψ)))
  w := rfl

end SatakeTheory

end
