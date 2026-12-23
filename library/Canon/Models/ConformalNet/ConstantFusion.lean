/-
Fusions of constant defects between trivial nets.
-/
import Canon.ConformalNet.Fusion
import Canon.Models.ConformalNet.ConstantDefect

/-!
# Fusions of constant defects

Over the trivial net a defect fused with the identity defect is itself.

## Main definitions

* `ConformalNet.Constant.lineFusion`, `ConformalNet.Constant.diagFusion`.
-/

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule

noncomputable section

namespace ConformalNet.Constant

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The fusion of the identity defect of the trivial net with itself. -/
def lineFusion : BicolouredNet.Fusion lineDefect lineDefect lineDefect where
  left _ := NormalStarAlgHom.id _
  right _ := NormalStarAlgHom.id _
  left_natural _ _ _ _ := rfl
  right_natural _ _ _ _ := rfl
  left_white _ _ _ _ := rfl
  right_black _ _ _ _ := rfl
  generate _ := by
    refine ⟨?_, fun Q hQ z hz => hQ (Or.inl ⟨⟨z, hz⟩, rfl⟩)⟩
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact x.2
  realised := by
    refine ⟨lineSector ℂ, lineSector ℂ, isVacuum_lineSector, isVacuum_lineSector,
      ⟨standard, lineRight (ofSpace ℂ)⟩, act ℂ, standard.rep_injective, isNormalMap_act ℂ,
      fun x ξ ξ' η h => ?_, fun y ξ η => ?_⟩
    · exact (lineRight (ofSpace ℂ)).left_tmul x ξ ξ' η h
    · exact (lineRight (ofSpace ℂ)).tmul_right y ξ η

/-- The fusion of `ℂ²` with the identity defect of the trivial net. -/
def diagFusion : BicolouredNet.Fusion diag lineDefect diag where
  left _ := NormalStarAlgHom.id _
  right _ := unitHom diagAlgebra
  left_natural _ _ _ _ := rfl
  right_natural _ _ _ _ := rfl
  left_white _ _ _ _ := rfl
  right_black _ _ _ _ := rfl
  generate _ := by
    refine ⟨?_, fun Q hQ z hz => hQ (Or.inl ⟨⟨z, hz⟩, rfl⟩)⟩
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact x.2
    · exact ((unitHom diagAlgebra).toStarAlgHom x).2
  realised := by
    refine ⟨diagSector, lineSector ℂ, isVacuum_diagSector, isVacuum_lineSector,
      ⟨standard, lineRight _⟩, diagRep, Subtype.val_injective,
      StandardForm.diagStd.rep_normal, fun x ξ ξ' η h => ?_, fun y ξ η => ?_⟩
    · exact (lineRight _).left_tmul x ξ ξ' η h
    · exact (congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 =>
        T ((lineRight diagSector.firstBimodule).tmul ξ η)) (rep_unitMap diagRep y)).trans
          ((lineRight diagSector.firstBimodule).tmul_right y ξ η)

end ConformalNet.Constant

end
