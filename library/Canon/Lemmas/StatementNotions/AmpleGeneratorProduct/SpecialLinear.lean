import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearLie
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PrincipalTriple
import Canon.Lemmas.LieSuper.SlTrace.Simple
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.SimpleEquiv

/-!
# The special linear group is simple

## Main results

* `StatementNotions.isSimple_specialLinear`: the Lie algebra of `SL₃` is simple.
-/

open HopfAlgebra SpecialLinearFunctions LieAlgebra.SpecialLinear

namespace StatementNotions

/-- The Lie algebra of `SL₃` is simple. -/
theorem isSimple_specialLinear :
    LieAlgebra.IsSimple ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ 3)) := by
  let f : PointDerivation ℂ (SpecialLinearFunctions ℂ 3) →ₗ⁅ℂ⁆ sl (Fin 3) ℂ :=
    { toFun ξ := ⟨tangentMatrix ξ, trace_tangentMatrix ξ⟩
      map_add' ξ η := Subtype.ext (map_add _ _ _)
      map_smul' c ξ := Subtype.ext (map_smul _ _ _)
      map_lie' := Subtype.ext (tangentMatrix_lie _ _) }
  refine LieAlgebra.isSimple_of_lieEquiv (LieEquiv.ofBijective f ⟨fun ξ η h =>
    tangentMatrix_injective (congrArg Subtype.val h), fun M => ?_⟩) (SlTrace.isSimple_sl 1)
  obtain ⟨ξ, hξ⟩ := exists_tangent M.2
  exact ⟨ξ, Subtype.ext hξ⟩

/-- The functions on `SL₃` form a domain. -/
theorem isDomain_specialLinear : IsDomain (SpecialLinearFunctions ℂ 3) :=
  GarsideBaxter.MooreTachikawa.SlThree.isDomain_functions

end StatementNotions
