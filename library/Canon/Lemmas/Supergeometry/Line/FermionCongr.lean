import Canon.Lemmas.Supergeometry.Line.FermionAlongIso
import Canon.Lemmas.Supergeometry.Line.FermionDuality

/-!
# Free fermions in isomorphic twists

## Main definitions

* `Supermanifold.FreeFermions.congr`: a twist that is isomorphic to the twist of degree `n` is of
  degree `n`.
-/

open scoped Manifold

noncomputable section

namespace Supermanifold

variable {n : ℤ} {T T' : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}}

/-- A twist that is isomorphic to the twist of degree `n` is of degree `n`. -/
def FreeFermions.congr (F : FreeFermions n T) (θ : T.Iso T') : FreeFermions n T' where
  insert B _ L := (θ.hom B).app _ (F.insert B L)
  restrict_insert B _ _ h L := ((θ.hom B).natural h _).symm.trans
    (congrArg _ (F.restrict_insert B h L))
  sum_insert B _ _ _ c L h := by
    simpa using congrArg ((θ.hom B).app _) (F.sum_insert B c L h)
  isBasis_insert B _ _ _ L h := (F.isBasis_insert B L h).map fun U =>
    (Homeomorph.mk ⟨_, _, θ.inv_hom B U, θ.hom_inv B U⟩ ((θ.hom B).continuous U)
      ((θ.inv B).continuous U)).isHomeomorph
  map_insert {_ _ _ _ _ _ _ B' _} φ _ _ h L' L hL := (congrArg _ (θ.hom_map φ _ _).symm).trans
    (((θ.hom B').natural h _).symm.trans (congrArg _ (F.map_insert φ h L' L hL)))
  union_insert w _ L L' M M' h h' := (θ.hom_union w _ _ _).symm.trans
    (congrArg _ (F.union_insert w L L' M M' h h'))
  glue_insert g _ L₂ L₁ M₂ M₁ h₂ h₁ h := (θ.hom_glue g _ _ _).symm.trans
    (congrArg _ (F.glue_insert g L₂ L₁ M₂ M₁ h₂ h₁ h))
  glue_insert_self A m hm _ p ε h := (θ.hom_glue m _ _ _).symm.trans
    ((congrArg _ (F.glue_insert_self A m hm p ε h)).trans (map_zsmul _ _ _))
  isPower :=
    let ⟨P, h⟩ := F.isPower
    P.exists_twist_eq (h ▸ θ)

end Supermanifold

end
