import Canon.Lemmas.SatakeTheory.Existence.Idle.ReadChains

/-!
# Squares of chains read over other operations

Maps of operations that go together compose, and a commutative square of chains is read as one.

## Main results

* `SatakeTheory.NodeReading.Follows.comp`, `SatakeTheory.NodeReading.follows_self`
* `SatakeTheory.readMap_self`, `SatakeTheory.readMap_square`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.FactorisationOperation

namespace SatakeTheory

namespace NodeReading

/-- Maps that go together compose. -/
theorem Follows.comp {ρ ρ' ρ'' : FactorisationOperation.{w}} {Y Y' Y'' : FactorisationOperad.{w}}
    {h : Y ⟶ ρ.tgt} {h' : Y' ⟶ ρ'.tgt} {h'' : Y'' ⟶ ρ''.tgt} {r : NodeReading ρ h}
    {r' : NodeReading ρ' h'} {r'' : NodeReading ρ'' h''}
    {f : otherOperation ρ h ⟶ otherOperation ρ' h'}
    {f' : otherOperation ρ' h' ⟶ otherOperation ρ'' h''} {o : ρ ⟶ ρ'} {o' : ρ' ⟶ ρ''}
    (H : r.Follows r' f o) (H' : r'.Follows r'' f' o') : r.Follows r'' (f ≫ f') (o ≫ o') where
  labelMap_eq j := by rw [labelMap_comp, labelMap_comp, H'.labelMap_eq, H.labelMap_eq]
  node_lift_le n := (r.node_mono (ChainNode.lift_comp_le f f' n).1).trans
    ((H.node_lift_le _).trans ((ChainNode.lift_monotone o (H'.node_lift_le n)).trans
      (ChainNode.lift_comp_le o o' _).2))

/-- A map to an operation that is read as it is, for equal operations. -/
theorem Follows.castSelf {ρ ρ₁ σ σ₁ : FactorisationOperation.{w}} {Y : FactorisationOperad.{w}}
    {h : Y ⟶ ρ.tgt} {r : NodeReading ρ h} {f : otherOperation ρ h ⟶ σ} {o : ρ ⟶ σ}
    (H : r.Follows (.self σ) f o) (e : ρ = ρ₁) (e' : σ = σ₁)
    {f₁ : otherOperation ρ₁ (castHom e h) ⟶ σ₁} {o₁ : ρ₁ ⟶ σ₁}
    (hf : f₁ = eqToHom (otherOperation_castHom e h) ≫ f ≫ eqToHom e')
    (ho : o₁ = eqToHom e.symm ≫ o ≫ eqToHom e') : (r.cast e).Follows (.self σ₁) f₁ o₁ := by
  subst e e'
  obtain rfl : f₁ = f := hf.trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain rfl : o₁ = o := by simpa using ho
  exact H

/-- Every map goes with itself when the nodes are read as they are. -/
theorem follows_self {ρ σ : FactorisationOperation.{w}} (f : ρ ⟶ σ) :
    (NodeReading.self ρ).Follows (.self σ) f f where
  labelMap_eq _ := rfl
  node_lift_le _ := le_refl _

end NodeReading

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A map is read as it is when the nodes are. -/
theorem readMap_self {A B : ChainPoint.{u, w} X G} (g : ChainPoint.Hom A B)
    (h : (NodeReading.self A.operation).Follows (.self B.operation) g.operation g.operation) :
    readMap g h = g :=
  ChainPoint.Hom.ext' (A := A) (B := B) rfl rfl fun n =>
    (ChainPoint.comp_restrict_self (A := A) _ _).trans
      (ChainPoint.comp_restrict_self (A := A) (g.torsor n).hom _)

/-- **Squares of chains are read as squares.** -/
theorem readMap_square {A B B' C : ChainPoint.{u, w} X G} {YA YB YB' YC : FactorisationOperad.{w}}
    {hA : YA ⟶ A.operation.tgt} {hB : YB ⟶ B.operation.tgt} {hB' : YB' ⟶ B'.operation.tgt}
    {hC : YC ⟶ C.operation.tgt} {rA : NodeReading A.operation hA} {rB : NodeReading B.operation hB}
    {rB' : NodeReading B'.operation hB'} {rC : NodeReading C.operation hC}
    {f : otherOperation A.operation hA ⟶ otherOperation B.operation hB}
    {g : otherOperation B.operation hB ⟶ otherOperation C.operation hC}
    {f' : otherOperation A.operation hA ⟶ otherOperation B'.operation hB'}
    {g' : otherOperation B'.operation hB' ⟶ otherOperation C.operation hC}
    {m : ChainPoint.Hom A B} {n : ChainPoint.Hom B C} {m' : ChainPoint.Hom A B'}
    {n' : ChainPoint.Hom B' C} (hm : rA.Follows rB f m.operation)
    (hn : rB.Follows rC g n.operation) (hm' : rA.Follows rB' f' m'.operation)
    (hn' : rB'.Follows rC g' n'.operation)
    (e : ChainPoint.Hom.comp m n = ChainPoint.Hom.comp m' n') (e' : f ≫ g = f' ≫ g') :
    ChainPoint.Hom.comp (readMap m hm) (readMap n hn) =
      ChainPoint.Hom.comp (readMap m' hm') (readMap n' hn') := by
  rw [← readMap_comp m n hm hn rfl (hm.comp hn), ← readMap_comp m' n' hm' hn' e' (e ▸ hm.comp hn)]
  congr 1

end SatakeTheory

end
