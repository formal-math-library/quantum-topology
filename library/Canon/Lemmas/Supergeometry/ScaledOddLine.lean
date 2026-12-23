import Canon.Lemmas.Supergeometry.OddLine

/-!
# The odd line with a scaled coordinate

## Main results

* `Supermanifold.existsUnique_hom_scaled`: for a number `r ≠ 0` a morphism to `S × ℝ^{0|1}` is given
  by a morphism to `S` and its coordinate `r θ`.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra

variable {S T : Supermanifold.{u}}

/-- Multiplication of odd functions by a number. -/
def scaleOdd {A : SuperCommAlgebra.{u}} (r : ℝ) (η : A.oddPart) : A.oddPart :=
  ⟨r • η.1, (map_smul A.parity r η.1).trans ((congrArg (r • ·) η.2).trans (smul_neg r η.1))⟩

/-- The coordinate `r θ`. -/
def scaledTheta (S : Supermanifold.{u}) (r : ℝ) : ((oddLine S).functions ⊤).oddPart :=
  scaleOdd r ⟨oddTheta ⊤, oddTheta_mem ⊤⟩

theorem restrict_scaledTheta (r : ℝ) {U : Opens (oddLine S).space} (h : U ≤ ⊤) :
    (oddLine S).restrict h (scaledTheta S r).1 =
      r • (oddLine S).restrict h (scaledTheta S 1).1 := by
  refine Eq.trans (congrArg _ ?_) (map_smul ((oddLine S).restrict h).toAlgHom r _)
  exact congrArg (r • ·) (one_smul ℝ _).symm

theorem existsUnique_hom_scaled {r : ℝ} (hr : r ≠ 0) (f : Hom T S) (η : (T.functions ⊤).oddPart) :
    ∃! g : Hom T (oddLine S), (∀ t, g.toContinuousMap t ∈ (⊤ : Opens (oddLine S).space)) ∧
      (oddLineProj S).comp g = f ∧ g.pullback ⊤ (scaledTheta S r).1 = T.restrict le_top η.1 := by
  have h (k : Hom T (oddLine S)) : k.pullback ⊤ (scaledTheta S r).1 =
      r • k.pullback ⊤ (oddTheta ⊤) := map_smul (k.pullback ⊤).toAlgHom r (oddTheta ⊤)
  have hη {U : Opens T.space} : T.restrict (le_top : U ≤ ⊤) η.1 =
      r • T.restrict le_top (scaleOdd r⁻¹ η).1 :=
    (congrArg (T.restrict le_top) (smul_inv_smul₀ hr η.1).symm).trans
      (map_smul (T.restrict le_top).toAlgHom r _)
  refine ⟨toOddLine f (scaleOdd r⁻¹ η), ⟨fun _ => trivial, oddLineProj_comp_toOddLine _ _, ?_⟩,
    fun k hk => oddLine_hom_ext (hk.2.1.trans (oddLineProj_comp_toOddLine _ _).symm) ?_⟩
  · exact (h _).trans ((congrArg (r • ·) (toOddLine_pullback_theta f _ ⊤)).trans hη.symm)
  · refine congrArg (T.restrict _) ((smul_right_injective _ hr ?_).trans
      (toOddLine_pullback_theta f (scaleOdd r⁻¹ η) ⊤).symm)
    exact (h k).symm.trans (hk.2.2.trans hη)

end Supermanifold

end
