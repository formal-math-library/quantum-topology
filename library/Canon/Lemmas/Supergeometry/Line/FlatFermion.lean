import Canon.Lemmas.Supergeometry.Line.FermionPowers
import Canon.Lemmas.Supergeometry.Line.SpinorAlgebra

/-!
# The twist of Fock spaces is the fermionic twist

## Main definitions

* `Supermanifold.flatFermion`: the data that make the twist of Fock spaces of degree `-1` the
  fermionic twist.
-/

open TopologicalSpace
open scoped Manifold

noncomputable section

namespace Supermanifold

open LineBordism LineBordism.Over

/-- The data that make the twist of Fock spaces of degree `-1` the fermionic twist. -/
def flatFermion : Fermion ((flatCliffordTwist (-1)).toLineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}) where
  spinor hS A := A.1.fockSpinor hS hS.2.2.some.default
  vacuum hS _ _ B _ hk := B.vacuum hS hS.2.2.some.default hk
  hasDegree_spinor hS A a := (A.1.parity_fockSpinor hS _ a).trans
    ((neg_one_smul ℤ _).symm.trans (congrArg (· • _) (pow_one _).symm))
  hasDegree_vacuum hS _ _ B _ hk := B.hasDegree_vacuum hS _ hk
  isCliffordAlgebra hS _ _ := isCliffordAlgebra_fockSpinor hS _
  bijective_vacuum hS _ _ B h₀ h₁ _ := B.bijective_vacuum hS _ h₀ h₁
  isFockModule hS _ _ _ _ _ _ _ h₀ h₁ hl hr _ := isFockModule_vacuum hS _ h₀ h₁ hl hr
  map_spinor {S' S} hS' hS f A' A φ U b a a' ha ha' := by
    have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
    exact Subsingleton.elim (f hS'.2.2.some.default) hS.2.2.some.default ▸
      LineObject.map_fockSpinor hS' hS φ.isFibrewise _ ha ha'
  union_spinor hS A A' A'' w U b a a' a'' h ha ha' := by
    rw [flatCliffordTwist_one (-1) hS hS.2.2.some.default, flatCliffordTwist_one (-1) hS
      hS.2.2.some.default]
    exact LineObject.union_fockSpinor hS _ w.isUnion h ha ha'
  map_vacuum {S' S} hS' hS f _ _ _ _ _ _ φ _ hk' hk _ hp d := by
    have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
    exact Subsingleton.elim (f hS'.2.2.some.default) hS.2.2.some.default ▸
      LineBordism.map_vacuum hS hS' φ.isFibrewise _ hk' hk hp d
  union_vacuum hS _ _ _ _ _ _ _ _ _ w _ _ hB hC hD _ _ h _ _ _ :=
    LineBordism.union_vacuum hS _ w.isUnion hB hC hD (fun a => (h a).1) fun a => (h a).2
  glue_vacuum hS A₀ A₁ A₂ B₁ B₂ B g l m hl hm k h₁ h₂ hk b d hd := by
    rw [flatCliffordTwist_one (-1) hS hS.2.2.some.default] at hd
    exact LineBordism.glue_vacuum hS g.isGluing l.isGluing hl m.isGluing hm
      ⟨hS.2.2.some.default, trivial⟩ h₁ h₂ hk b hd

end Supermanifold

end
