import Canon.Lemmas.StatementNotions.GenusOne.CentreHopf
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrixLaws
import Canon.Lemmas.StatementNotions.GenusOne.PowerCentre
import Canon.Lemmas.StatementNotions.GenusOne.SemilinearLattice

/-!
# The coproduct over a base ring

The objects of `Rep_q(G)` are trivial on the `l`-centre `Z` of the quantum group `U`.  So the
coproduct with its first leg on an object extends to the algebra `R ⊗ U` over any ring `R` above
`Z`.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.exists_coaction`: the coproduct over `R`.
-/

open ChainFactorization QuantumGroup TensorProduct

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}
  {P : HalfRMatrix G q} {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}

namespace HalfRMatrix.IsClassicalMap

variable (hj : P.IsClassicalMap hq.1 j) (hj' : Function.Injective j) (hP : P.IsQuasi)
  (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (V : FreeLusztigRep G ℂ q)

include hj hj' hP hD

/-- **The `l`-centre is trivial on the first leg.** -/
theorem firstLeg_eq {z : Uq.latticeSpecialization ℂ G.weightDatum q} (hz : z ∈ powerPart G q) :
    firstLeg (weightAction D V.obj) z = 1 ⊗ₜ z := by
  obtain ⟨Y, hY⟩ := hj.comul_mem hj' hP.isRMatrix (hP.isRMatrixLeg D) hz
  have h (Y : powerPart G q ⊗[ℂ] powerPart G q) :
      Algebra.TensorProduct.map (weightAction D V.obj) (.id ℂ _)
        (TensorProduct.map (powerPart G q).val.toLinearMap (powerPart G q).val.toLinearMap Y) =
      1 ⊗ₜ TensorProduct.lid ℂ _ (LinearMap.rTensor _ (Coalgebra.counit (R := ℂ))
        (TensorProduct.map (powerPart G q).val.toLinearMap
          (powerPart G q).val.toLinearMap Y)) := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY, tmul_add]
    | tmul a b =>
      have h1 := hj.weightAction_eq hj' hP.isRMatrix (hP.isRMatrixLeg D) a.2 hD V
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        Algebra.TensorProduct.map_tmul]
      refine (congrArg (· ⊗ₜ _) h1).trans ?_
      rw [smul_tmul]
      rfl
  change Algebra.TensorProduct.map _ _ (Coalgebra.comul z) = _
  rw [← hY, h, hY, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- **The coproduct over a base ring**, with its first leg on an object of `Rep_q(G)`. -/
theorem exists_coaction [DecidableEq I] {w : List I} (hw : G.cartan.IsLongestWord w)
    (hg : Uq.IsGoodValue G.cartan q) {Z : Type*} [CommRing Z] [Algebra ℂ Z]
    [Algebra Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    (hZ' : ∀ x, x ∈ (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        Uq.latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    (R : Type*) [CommRing R] [Algebra ℂ R] [Algebra Z R] [IsScalarTower ℂ Z R] :
    ∃ δ : R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] Module.End ℂ V.obj.V ⊗[ℂ]
        (R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q),
      (∀ r, δ (r ⊗ₜ 1) = 1 ⊗ₜ (r ⊗ₜ 1)) ∧
      ∀ u, δ (1 ⊗ₜ u) = secondLeg _ ((Algebra.TensorProduct.includeRight :
        _ →ₐ[Z] R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q).restrictScalars ℂ)
          (firstLeg (weightAction D V.obj) u) := by
  obtain ⟨δ, hδ⟩ := exists_coaction_tmul (S := R) (δ := firstLeg (weightAction D V.obj))
    fun z => hj.firstLeg_eq hj' hP hD V (by
      rw [← Subalgebra.mem_toSubmodule, toSubmodule_powerPart hq.1 hw hg]
      exact (hZ' _).1 ⟨z, rfl⟩)
  refine ⟨δ, fun r => ?_, fun u => ?_⟩
  · rw [hδ, map_one, map_one, mul_one]
  · rw [hδ]
    exact one_mul _

end HalfRMatrix.IsClassicalMap

end StatementNotions.GenusOne
