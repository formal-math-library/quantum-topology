/-
The core of the discrete category on two objects is a discrete simplicial set.
-/
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.Quasicategory.TwoPointCore

/-!
# The core with two points is discrete

The core `SSet.twoPointCore` of the nerve of the discrete category on `Fin 2` is isomorphic to
the discrete simplicial set on `Fin 2` (`SSet.twoPointCore.discreteIso`): a chain of the
discrete category is constant, and it is sent to its first object.
-/

noncomputable section

open CategoryTheory Opposite Simplicial

namespace SSet

namespace twoPointCore

/-- The map from the core of the discrete category on `Fin 2` to the discrete simplicial set
on `Fin 2`: a chain is sent to its first object. -/
def toDiscrete : twoPointCore ⟶ HigherCat.discrete.obj (Fin 2) where
  app _ := TypeCat.ofHom fun σ => (σ.1.obj 0).as
  naturality m m' f := by
    ext σ
    show (σ.1.obj (f.unop.toOrderHom 0)).as = (σ.1.obj 0).as
    exact (Discrete.eq_of_hom (σ.1.map (homOfLE (Fin.zero_le _)))).symm

/-- The map to the discrete simplicial set is an isomorphism: a bijection in each degree. -/
theorem isIso_toDiscrete : IsIso toDiscrete := by
  have : ∀ m, IsIso (toDiscrete.app m) := fun m => by
    refine (isIso_iff_bijective _).2 ⟨fun σ τ h => ?_, fun a => ?_⟩
    · have h0 : (σ.1.obj 0).as = (τ.1.obj 0).as := h
      refine Subtype.ext (ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _))
      have hσ := Discrete.eq_of_hom (σ.1.map (homOfLE (Fin.zero_le i)))
      have hτ := Discrete.eq_of_hom (τ.1.map (homOfLE (Fin.zero_le i)))
      exact Discrete.ext (hσ.symm.trans (h0.trans hτ))
    · exact ⟨twoPointCore.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (vtx a), rfl⟩
  exact NatIso.isIso_of_isIso_app _

/-- The core of the discrete category on `Fin 2` is the discrete simplicial set on `Fin 2`. -/
def discreteIso : twoPointCore ≅ HigherCat.discrete.obj (Fin 2) :=
  have := isIso_toDiscrete
  asIso toDiscrete

end twoPointCore

end SSet

end
