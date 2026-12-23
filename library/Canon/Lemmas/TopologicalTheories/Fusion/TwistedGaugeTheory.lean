/-
Nondegenerate braided fusion 2-categories with Tannakian point particles are Drinfeld centres.
-/
import Canon.HigherFusion.FusionTwo.Nondegenerate
import Canon.HigherFusion.FusionTwo.PointParticles
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.AlphaLinear
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairHom
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaCentral
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaCell
import Canon.Lemmas.TopologicalTheories.Fusion.Assembly
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.BaseEquation
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Fusion
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.AlgEvaluation
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.AlphaPoint
import Canon.Lemmas.TopologicalTheories.Fusion.SupportSubgroup
import Canon.Lemmas.TopologicalTheories.Fusion.TannakianDual
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Recognition

/-!
# Tannakian point particles: the order is a twisted gauge theory

* `FarTopology.Fusion.exists_centre_gradedTwoVect`: a nondegenerate braided fusion 2-category over
  the complex numbers whose point particles are Tannakian is the Drinfeld centre of the graded
  2-vector spaces of a finite group, twisted by a 4-cocycle. In particular it has a boundary.
-/

universe w v u

open CategoryTheory Bicategory TensorCat HigherFusion HigherFusion.Reduction

namespace FarTopology.Fusion

/-- A nondegenerate braided fusion 2-category whose point particles are Tannakian is the Drinfeld
centre of the twisted graded 2-vector spaces of a finite group: alpha induction into the dual along
the algebra of a fibre functor of the point particles exhibits it. -/
theorem exists_centre_gradedTwoVect {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear ℂ (a ⟶ b)] (MB : MonoidalBicategory B)
    (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors)
    (hB : IsFusionTwoCategory ℂ MB) (hnd : IsNondegenerate ℂ Br)
    (hT : HasTannakianPointParticles ℂ MB) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (ω : (Fin 4 → G) → ℂˣ)
      (hω : IsNormalizedCocycle ω),
      IsLinearDrinfeldCentre Br ℂ (GradedTwoVect.monoidal ω hω) := by
  have := hB.isLinear.toLocallyLinear
  have := isFusion_endUnit hB
  let _ := Supplements.endUnitBraided MB
  let θ := MB.twoUnitors.unitorsIso
  -- the dual along an algebra as large as the point particles is graded 2-vector spaces
  obtain ⟨A, _, ⟨hc, hs, h1⟩, hdim⟩ := exists_isCondensable_of_isTannakian hT
  have hA : letI := UnitBraiding.endSwapBraided MB.tensorUnit θ; IsCondensable ℂ A :=
    ⟨@IsCommMonObj.mk _ _ _ (_) _ _ ((Iso.inv_comp_eq _).1 hc.mul_comm).symm, hs, h1⟩
  obtain ⟨_, _, hD, hΩ⟩ := exists_dual_of_FPdimCat_le hB θ A hA hdim.le
  obtain ⟨G, _, _, ω, hω, hG⟩ := exists_gradedTwoVect_equivalence
    (OppEnd.monoidal ℂ (algModule MB (monadMul A) (monadUnit A))) (OppEnd.isFusionTwoCategory hD) hΩ
  -- alpha induction is a central homomorphism to the dual
  obtain ⟨_, Sp, R, _, -, hfree, hforget, -, -, hu⟩ := exists_freeRetraction_alg hB θ A hA
  have hψ := fun x y => isPairing_alphaPairHom (μ := monadMul A) (η := monadUnit A)
    Br.hexagonators Br.shuffleThreeOne Br.shuffleTwoTwo x y ℂ hB.isLinear
  let K := alphaCentral Br ℂ hB.isLinear _ hψ
    (bijective_endEval_algModule hB (J := freeAlg MB.tensorUnit _ _ Sp θ (endSwap_monadMul θ A hA))
      R hfree hforget hu)
    fun x y z => reads_assocCellAt Br.hexagonators
      (joinSquares_pairingEquivalence Br ℂ hB.isLinear _ hψ) hψ
      fun c => legsComm_baseJoin Br.hexagonators c x y z Br.shuffleOneThree
  -- the degrees that it reaches form a subgroup
  obtain ⟨S, K', hK', hcov, hpt, hdom⟩ := exists_central_restrict hω hG K
    (alphaPseudo_isLinear Br.hexagonators ℂ hB.isLinear)
  have hZ := isDrinfeldCentre_of_countingPoint hB hnd K' hK' hcov
    (hpt (hasCountingPoint_alphaPseudo hB Br R hfree hforget hu θ))
    (hdom (hasDominantImages_alphaPseudo hB Br R hfree hforget hu))
  exact ⟨S, inferInstance, inferInstance, _, _, hB.isLinear, GradedTwoVect.monoidal_isLinear _ _,
    K', hZ, hK'⟩

end FarTopology.Fusion
