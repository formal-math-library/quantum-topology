import Canon.CategoryTheory.Monoidal.Braided.Reverse
import Canon.Lemmas.Links3.Proofs.Hopf.ComodulePivotal
import Canon.Lemmas.VerlindeSL.Negligible
import Canon.Lemmas.VerlindeSL.PivotalStructure
import Canon.Lemmas.VerlindeSL.Trace

/-!
# Negligible endomorphisms of comodules of quantum `SL_n`

An endomorphism `f` of a comodule of `O_q(SL_n)` is negligible in the sense of
`VerlindeSL.IsNegligible` when the quantum trace of `f ≫ g` vanishes for all endomorphisms `g`. The
quantum trace is the trace weighted with the action of the pivot. This action makes the category of
finite-dimensional comodules pivotal, the quantum trace is its right trace, and the negligible
endomorphisms are those of the pivotal category.

## Main results

* `Published3.Links.NegligibleComodule.exists_pivotalCategory`
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Published3.Links.NegligibleComodule

/-- The action of the pivot of quantum `SL_n` on comodules. -/
noncomputable def pivot (q : ℂˣ) (n : ℕ) : ComodulePivotal.Pivot ℂ (OqSL ℂ q n).1 where
  op := VerlindeSL.pivotMap
  bijective := VerlindeSL.pivotMap_bijective
  natural := VerlindeSL.pivotMap_comp
  tensor := VerlindeSL.pivotMap_tensor
  antipode X := LinearMap.congr_fun (VerlindeSL.lTensor_antipodeSq_coact_pivotMap X)

/-- The finite-dimensional comodules of quantum `SL_n` have left duals. -/
theorem nonempty_leftRigidCategory (q : ℂˣ) (n : ℕ) :
    Nonempty (LeftRigidCategory (FDComod ℂ (OqSL ℂ q n).1)) :=
  ComodulePivotal.nonempty_leftRigidCategory (pivot q n)

/-- **Negligible endomorphisms.** For all left duals, the finite-dimensional comodules of quantum
`SL_n` have a pivotal structure for which the right trace is the quantum trace and an endomorphism
is negligible exactly when it is so in the sense of `VerlindeSL.IsNegligible`. -/
theorem exists_pivotalCategory (q : ℂˣ) (n : ℕ)
    [LeftRigidCategory (FDComod ℂ (OqSL ℂ q n).1)] :
    ∃ _ : PivotalCategory (FDComod ℂ (OqSL ℂ q n).1),
      ∀ (X : FDComod ℂ (OqSL ℂ q n).1) (f : X ⟶ X),
        PivotalCategory.rightTrace f = VerlindeSL.quantumTraceB X f • 𝟙 _ ∧
          (VerlindeSL.IsNegligible f ↔ PivotalCategory.IsNegligible f) := by
  obtain ⟨P, hP⟩ := ComodulePivotal.exists_pivotalCategory (pivot q n)
  have h0 (a : ℂ) : a • 𝟙 (𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) = 0 ↔ a = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
    have h1 := LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap h) (1 : ℂ)
    exact (mul_one a).symm.trans h1
  refine ⟨P, fun X f => ⟨hP X f, forall_congr' fun g => ?_⟩⟩
  exact ((h0 _).symm.trans (Eq.congr_left (hP X (f ≫ g)).symm))

end Published3.Links.NegligibleComodule
