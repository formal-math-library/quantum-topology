import Canon.Lemmas.Supergeometry.Line.FermionClosed
import Canon.Lemmas.Supergeometry.Line.Partition
import Canon.Lemmas.Supergeometry.Line.PointRank

/-!
# The constant twist is not fermionic

The fermionic twist assigns an odd line to a circle on which the odd coordinate can be chosen
globally, the constant twist an even one.

## Main results

* `Supermanifold.FermionicPowers.IsConstant.isEmpty_fermion`
-/

open TopologicalSpace Set
open scoped Manifold

noncomputable section

namespace Supermanifold

open ModuleSheaf

theorem FermionicPowers.IsConstant.isEmpty_fermion {T : LineTwist.{0} 𝓘(ℝ, PUnit.{1}) PUnit.{1}}
    (hT : IsConstant T) : IsEmpty (Fermion T) := ⟨fun F => by
  obtain ⟨e, he, -⟩ := hT
  let c := LineFamily.productCoords (p := 0) 0 ⊤
  let B := (c.spinCircleBordism one_pos 1).overPoint
  have h : (T.obj B).HasDegree (e B) 1 :=
    (F.isLine_spinCircle isPoint_superDomain c one_pos 1).2 (e B)
  have : IsAddTorsionFree ((T.obj B).sections ⊤) := .of_isTorsionFree ℝ _
  have h₀ : e B = 0 := self_eq_neg.1 <| (one_smul ℤ _).symm.trans <| (he B).1.symm.trans <|
    h.trans ((congrArg (· • e B) (pow_one (-1 : ℤ))).trans (neg_one_smul ℤ _))
  have h₁ (a : (superDomain 0 0 ⊤).functions ⊤) : a • (T.obj B).restrict (le_refl ⊤) (e B) = 0 := by
    rw [h₀, map_zero, smul_zero]
  exact one_ne_zero_functions (S := superDomain 0 0 ⊤) ⟨0, trivial⟩
    (((he B).2.bijective ⊤).1 ((h₁ 1).trans (h₁ 0).symm))⟩

end Supermanifold

end
