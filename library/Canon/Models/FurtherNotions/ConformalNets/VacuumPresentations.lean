/-
The vacuum sectors of the line and of a constant defect fused horizontally.
-/
import Canon.Models.ConformalNet.ConstantFusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.FieldTheoryResults.ConformalNets.Fused

/-!
# The line fused with a constant defect

Over the trivial net the identity defect fused with the constant defect `ℂ²` is that defect again,
and so are the vacuum sectors.

## Main definitions

* `FurtherNotions.ConformalNets.VacuumPresentations.fusionDiag`: the fusion of the defects.
* `FurtherNotions.ConformalNets.VacuumPresentations.lineDiag`: the fusion of the vacuum sectors.
-/

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule ConformalNet ConformalNet.Constant
open FieldTheoryResults.ConformalNets
open scoped InnerProductSpace ComplexConjugate ComplexOrder

noncomputable section

namespace FurtherNotions.ConformalNets.VacuumPresentations

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P : VonNeumannAlgebra K}

/-- The fusion over scalars of `ℂ` with a bimodule is the bimodule. -/
def lineLeft (Y : Bimodule scalar P) : RelativeTensorProduct standard (ofSpace ℂ) Y where
  toBimodule :=
    { space := Y.space
      left := act Y.space
      right := Y.right
      left_normal := isNormalMap_act Y.space
      right_normal := Y.right_normal
      left_right_comm := fun x y => act_mul_comm x _ }
  tmul ξ η := (show ℂ from value ξ) • η
  inner_tmul ξ ξ' η η' := by
    rw [eq_smul_one (StandardForm.innerN ξ ξ'), apply_one_innerN, map_smul, map_one]
    show ⟪(show ℂ from value ξ) • η, (show ℂ from value ξ') • η'⟫_ℂ =
      ⟪η, ⟪(show ℂ from value ξ), (show ℂ from value ξ')⟫_ℂ • η'⟫_ℂ
    rw [inner_smul_left, inner_smul_right, inner_smul_right, RCLike.inner_apply', mul_assoc]
  dense_span := by
    refine dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun y => subset_closure ?_)
    refine Submodule.subset_span ⟨(isScalar.vector standard (ofSpace ℂ) (1 : ℂ) (1 : ℂ), y), ?_⟩
    show (⟪(1 : ℂ), (1 : ℂ)⟫_ℂ • (1 : ℂ)) • (show Y.space from y) = y
    simp
  left_tmul x ξ ξ' η h := by
    have h' : (show ℂ from value ξ') = coeff x • (show ℂ from value ξ) :=
      congrArg (fun A : standard.space →L[ℂ] (ofSpace ℂ).space =>
        A (show standard.space from (1 : ℂ))) h
    show coeff x • ((show ℂ from value ξ) • η) = (show ℂ from value ξ') • η
    rw [h', smul_assoc]
  tmul_right z ξ η := map_smul (Y.right z).unop _ η

/-- The identity defect of the trivial net fused with `ℂ²` is `ℂ²`. -/
def fusionDiag : BicolouredNet.Fusion lineDefect diag diag where
  left _ := unitHom diagAlgebra
  right _ := NormalStarAlgHom.id _
  left_natural _ _ _ _ := rfl
  right_natural _ _ _ _ := rfl
  left_white _ _ _ _ := rfl
  right_black _ _ _ _ := rfl
  generate _ := by
    refine ⟨?_, fun Q hQ z hz => hQ (Or.inr ⟨⟨z, hz⟩, rfl⟩)⟩
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ((unitHom diagAlgebra).toStarAlgHom x).2
    · exact x.2
  realised := by
    refine ⟨lineSector ℂ, diagSector, isVacuum_lineSector, isVacuum_diagSector,
      ⟨standard, lineLeft _⟩, diagRep, Subtype.val_injective,
      StandardForm.diagStd.rep_normal, fun x ξ ξ' η h => ?_, fun y ξ η => ?_⟩
    · exact (congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 =>
        T ((lineLeft diagSector.secondBimodule).tmul ξ η)) (rep_unitMap diagRep x)).trans
          ((lineLeft diagSector.secondBimodule).left_tmul x ξ ξ' η h)
    · exact map_smul (diagRep y) (show ℂ from value ξ) (show StandardForm.C2 from η)

/-- The line fused with `ℂ²` is `ℂ²`, by the identity. -/
def lineDiag : HorizontalFusion standard fusionDiag fusionDiag (lineSector ℂ) diagSector
    diagSector where
  product := lineLeft diagSector.secondBimodule
  iso := LinearIsometryEquiv.refl ℂ _
  isHorizontalFusionUnitary := by
    refine ⟨fun _ _ x ξ ξ' η h => (lineLeft diagSector.secondBimodule).left_tmul x ξ ξ' η h,
      fun _ _ y ξ η => map_smul (act StandardForm.C2 y) (show ℂ from value ξ)
        (show StandardForm.C2 from η),
      fun _ _ x ξ ξ' η h => ?_, fun _ _ y ξ η => ?_, fun _ _ x ξ ξ' η h => ?_, fun _ _ y ξ η => ?_⟩
    · exact (congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 =>
        T ((lineLeft diagSector.secondBimodule).tmul ξ η)) (rep_unitMap diagRep x)).trans
          ((lineLeft diagSector.secondBimodule).left_tmul x ξ ξ' η h)
    · exact map_smul (diagRep y) (show ℂ from value ξ) (show StandardForm.C2 from η)
    · exact (congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 =>
        T ((lineLeft diagSector.secondBimodule).tmul ξ η)) (rep_unitMap diagRep x)).trans
          ((lineLeft diagSector.secondBimodule).left_tmul x ξ ξ' η h)
    · exact map_smul (diagRep y) (show ℂ from value ξ) (show StandardForm.C2 from η)

/-- On the two halves of the circle `ℂ²` acts on the fused sector through the two factors. -/
theorem lineDiag.isHorizontalFusionUnitary : IsRealisedBy fusionDiag fusionDiag
    ⟨standard, lineDiag.product⟩ diagSector lineDiag.iso :=
  (lineDiag).isHorizontalFusionUnitary.halves

end FurtherNotions.ConformalNets.VacuumPresentations

end
