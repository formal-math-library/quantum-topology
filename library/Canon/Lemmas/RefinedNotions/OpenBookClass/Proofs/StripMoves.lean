/-
Other paths of almost complex structures and stabilisations over the integers, modulo two.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ReducedCount
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PointMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.StabilisationInverse

/-!
# Counts of strips over the integers reduce to moves

The signed count of the strips between two paths of almost complex structures reduces to the count
modulo two, which is the map of a move. With it stabilisations over the integers reduce to those
modulo two.

## Main results

* `RefinedNotions.OpenBookClass.reducesToMoves_of_isSignedStripCount`: another path.
* `RefinedNotions.OpenBookClass.reducesToMoves_of_stabilisation`: stabilisations with a long neck.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set StatementNotions
open FurtherTheory.FloerNaturality RefinedNotions.SignedNaturality
open FurtherProofs.ContactClass hiding integralGroup
open FurtherProofs.FloerNaturality
open FloerAnalysis.AnalyticBridge (pointed data)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- **A signed count of strips reduces to a continuation map.** -/
theorem exists_isContinuationMap_of_isSignedStripCount [Fact (1 ≤ (3 : ℝ≥0∞))]
    {D : AnalyticDiagram X.orientation} (hd : 0 < D.genus + 1 - 1)
    (hadm : D.IsAdmissibleFor Flavour.hat s) {J J' : D.StructurePath} (hJ : (data D hd).IsPath J)
    (hr : IsLowRegular (D := pointed D hd) 3 (D.spinGenerators s) J)
    (hr' : IsLowRegular (D := pointed D hd) 3 (D.spinGenerators s) J') {o : D.Orientations}
    {c : D.integralHomology o J Flavour.hat (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J' Flavour.hat (D.spinGenerators s)}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hc : IsSignedStripCount o J J' c U) :
    ∃ m : D.homology J Flavour.hat (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J' Flavour.hat (D.spinGenerators s),
      IsContinuationMap D univ Flavour.hat s J J' m ∧ Function.Bijective m ∧
        ∀ h g, IsModTwoReduction h g → IsModTwoReduction (c h) (m g) := by
  have := AnalyticBridge.finite_generator D
  obtain ⟨T, K, ⟨hK₀, hK₁⟩, hreg, hc⟩ := hc
  have hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ
      J J' T K := ⟨hK₀, fun r hr t => (hK₁ r hr t).imp_left fun h => ⟨h.1, trivial⟩⟩
  have hanti := FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor' hd hadm
  obtain ⟨m, hm, -, hb⟩ := exists_bijective_of_isStripFamily (A := data D hd) rfl
    (0 : Fin 1) (by norm_num) ENNReal.ofNat_ne_top (isClassClosed_spinGenerators' hd s) .hat hanti
    (hasStrongDomainAntichain_of_isAdmissibleFor D hd hadm) hr hr' hK
    fun x _ y _ φ u hu => hreg.1 x.1 x.2 y.1 y.2 φ u hu
  refine ⟨m, ⟨T, K, hK, hreg, hm⟩, hb, fun h g hg => ?_⟩
  exact isModTwoReduction_of_inducesOnHomology
    (f := fun x y : D.spinGenerators s => signedStripCount D.basepoint o J K T x.1 y.1)
    (fun x y => cast_signedStripCount hd hanti hJ hr hr' hK hreg o x y) hc hm hg

/-- **Another path of almost complex structures.** -/
theorem reducesToMoves_of_isSignedStripCount {n : FloerVertex X .hat s}
    {J : n.diagram.StructurePath} {hJ : J ∈ GenericPaths n.diagram} {o : n.diagram.Orientations}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct)}
    (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup { n with path := J, mem_generic := hJ } o)
    (he : IsSignedStripCount o n.path J e.toLinearMap U) : ReducesToMoves e := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  by_cases hd : 0 < n.diagram.genus + 1 - 1
  · obtain ⟨m, hm, hb, hr⟩ := exists_isContinuationMap_of_isSignedStripCount hd n.isAdmissible
      (FloerTheory.GenericPaths.isRegular_of_mem hd n.mem_generic).1 (isLowRegular_vertex n hd _)
      (isLowRegular_vertex { n with path := J, mem_generic := hJ } hd _) he
    exact .of_isStepMap (.continuation (hJ := hJ) m hm) hb hr
  · exact reducesToMoves_of_genus_eq_zero (n' := { n with path := J, mem_generic := hJ }) (by omega)
      (by dsimp only; omega) e

/-- **Stabilisations** with a long neck. -/
theorem reducesToMoves_of_stabilisation {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} {K : StabilisationDatum n.diagram n.path}
    (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s) {ε : ℝ}
    {J' : n'.diagram.StructurePath} (stretched : IsStretchedStabilisation K ε n'.diagram J')
    (long : IsLongNeck K ε s J')
    {m : n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s)}
    (hm : IsSignedStabilisationMap K ε J' o o' m)
    {c : n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path .hat (n'.diagram.spinGenerators s)}
    (hc : IsSignedStripCount o' J' n'.path c) {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : e.toLinearMap = c ∘ₗ m) : ReducesToMoves e := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd : 0 < n'.diagram.genus + 1 - 1 := by have := long.1.1; omega
  obtain ⟨c₂, hc₂, hcb, hcr⟩ := exists_isContinuationMap_of_isSignedStripCount hd n'.isAdmissible
    long.2.1 (isLowRegular_of_isLongNeck long hd (by norm_num) ENNReal.ofNat_ne_top)
    (isLowRegular_vertex n' hd _) hc
  obtain ⟨σ, hσ, hσb, -⟩ := existsUnique_isStabilisationMap_of_isLongNeck (f := .hat) n long
  refine .of_isStepMap (.stabilisation K hs hK ε J' stretched long _ ⟨σ, c₂, hσ, hc₂, rfl⟩)
    (hcb.comp hσb) fun h g hg => ?_
  obtain ⟨-, hε, k, hp, -, hm⟩ := hm
  obtain ⟨-, _, k', hp', hσ⟩ := hσ
  have key : IsModTwoReduction (m h) (σ g) := by
    refine isModTwoReduction_of_isInducedBySignedRelation hm ?_ hg
    simp only [FloerTheory.NaturalityStabilisation.appendsCrossing_iff hp hp']
    exact hσ
  exact (LinearMap.congr_fun he h).symm ▸ hcr _ _ key

end RefinedNotions.OpenBookClass

end
