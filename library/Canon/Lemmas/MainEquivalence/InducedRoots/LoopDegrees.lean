import Canon.Lemmas.MainEquivalence.Slice.LoopTranslations
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ChartedChain
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.PositionDegree
import Canon.MainEquivalence.InducedLoops

/-!
# The degrees of the loops of chains on the curve

Over a field each loop has a degree for every character.  If a chain on a disc with a coordinate and
frames comes from one on the curve, the degrees of its loops are the differences of the degrees of
the bundles on the curve.

## Main results

* `SatakeTheory.OneLabel.LoopChain.exists_hasDegree`: loops over a field.
* `MainEquivalence.degree_eq_add_of_hasDegree`: the bundles on the curve.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.ChainMoves PositiveGradedBialgebra
  SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.OneLabel
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (Label)
open scoped MonObj PowerSeries LaurentSeries

/-- **Over a field the loops have a degree** for every character. -/
theorem SatakeTheory.OneLabel.LoopChain.exists_hasDegree {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {C : Type v} {P : LoopChain k H C} (hP : IsField P.base) {x : H}
    (hx : IsGroupLikeElem k x) (i j : C) : ∃ d, hasDegree x d i j P := by
  let f := pointHom (P.between i j) x
  have := hP.nontrivial
  have hf : f ≠ 0 := left_ne_zero_of_mul_eq_one (b := pointHom (P.between i j)⁻¹ x) (by
    rw [← pointHom_mul_of_isGroupLikeElem hx, mul_inv_cancel, pointHom_one, hx.counit_eq_one,
      map_one])
  refine ⟨-f.order, f.powerSeriesPart, PowerSeries.isUnit_iff_constantCoeff.2 ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    obtain ⟨y, hy⟩ := hP.mul_inv_cancel (HahnSeries.coeff_order_eq_zero.not.2 hf)
    exact .of_mul_eq_one y hy
  · rw [neg_neg]
    exact f.single_order_mul_powerSeriesPart.symm

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {I : Type v} (P : ChartedChain.{u, v, u + 1} X H I)

/-- The coordinate is a unit on the punctured disc. -/
theorem exists_unit_coordinate :
    ∃ v : (functionsFunctor.obj ((topNode P.isHecke).disc P.chain.points) : Type u)ˣ,
      v.val = (functionsFunctor.map (wholePuncture P.chain)).hom P.coordinate ∧
        ∀ n : ℤ, P.laurent (v ^ n :
          (functionsFunctor.obj ((topNode P.isHecke).disc P.chain.points) : Type u)ˣ) =
            HahnSeries.single n 1 := by
  have h : P.laurent ((functionsFunctor.map (wholePuncture P.chain)).hom P.coordinate) =
      variableUnit P.chain.algebra := by
    rw [P.laurent_puncture, P.series_coordinate]
    exact HahnSeries.ofPowerSeries_X
  refine ⟨Units.mapEquiv P.laurent.symm.toMulEquiv (variableUnit P.chain.algebra),
    (AlgEquiv.symm_apply_eq _).2 h.symm, fun n => ?_⟩
  rw [← map_zpow]
  exact (P.laurent.apply_symm_apply _).trans (coe_variableUnit_zpow n)

variable {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {τ : ColourOperation.{u + 1}}
  {e : P.chain.operation = ColourOperation.toFactorisation.obj τ}
  (x : CrossChain A ⟨τ, P.chain, e⟩) [Subsingleton (Label P.chain.operation)]

omit [IsAlgClosed k] in
/-- The point of the disc comes from one of the curve. -/
theorem points_wholeDisc_eq :
    (wholeDisc P.chain).points = {testHom x.map ≫ A.points (x.operation.labelMap 0)} := by
  refine Finset.ext fun q => (ChainNode.mem_pointsAt _).trans (Iff.trans ?_
    Finset.mem_singleton.symm)
  have h := x.points_eq 0
  constructor
  · rintro ⟨i, -, rfl⟩
    rw [← h]
    exact congrArg P.chain.points (Subsingleton.elim _ _)
  · rintro rfl
    exact ⟨_, trivial, h⟩

omit [IsAlgClosed k] in
/-- Off it the curve is punctured there. -/
theorem puncturedPoints_topNode_eq :
    (x.operation.lift (ColourChain.node ⟨τ, P.chain, e⟩ (topNode P.isHecke))).puncturedPoints
      A.points = {A.points (x.operation.labelMap 0)} := by
  have : Subsingleton (Label (ColourOperation.toFactorisation.obj τ)) := e ▸ inferInstance
  refine Finset.ext fun p => (GlobalNode.mem_puncturedPoints _).trans ?_
  rw [Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨i, -, rfl⟩, rfl⟩
    rw [Subsingleton.elim i 0]
  · rintro rfl
    exact ⟨_, ⟨0, (ColourChain.mem_node_punctured _).2 trivial, rfl⟩, rfl⟩

variable [Nontrivial P.chain.algebra] [IsReduced (testScheme A.algebra).left]
  [Subsingleton (testScheme A.algebra).left] {i j : I} {c₀ c₁ : GlobalCut A.operation}
  (h₀ : c₀.1 ≤ x.operation.lift (ColourChain.node ⟨τ, P.chain, e⟩ (aroundAll (P.cut i) ∅)))
  (h₁ : c₁.1 ≤ x.operation.lift (ColourChain.node ⟨τ, P.chain, e⟩ (aroundAll (P.cut j) ∅)))
  (χ : AddMonoidAlgebra k ℤ →ₐc[k] H)

include h₀ h₁

/-- **The degree of a loop of a chain on the curve** for a character is the difference of the
degrees of the bundles. -/
theorem degree_eq_add_of_hasDegree {l : ℤ}
    (h : LoopChain.hasDegree (χ (AddMonoidAlgebra.single 1 1)) l i j (ChartedChain.toLoops.obj P))
    {d d' : ℤ} (hd : HasFibreDegree (characterTorsor χ (cutWhole A c₀)).characterLine d)
    (hd' : HasFibreDegree (characterTorsor χ (cutWhole A c₁)).characterLine d') : d' = d + l := by
  have hN : (topNode P.isHecke).support.Nonempty := ⟨0, trivial⟩
  have hi := le_topNode P.isHecke (P.cut i) ∅
  have hj := le_topNode P.isHecke (P.cut j) ∅
  have h₀' := h₀.trans (x.operation.lift_mono (ColourChain.node_mono ⟨τ, P.chain, e⟩ hi)
    (ColourChain.node_support_nonempty ⟨τ, P.chain, e⟩ hN))
  have h₁' := h₁.trans (x.operation.lift_mono (ColourChain.node_mono ⟨τ, P.chain, e⟩ hj)
    (ColourChain.node_support_nonempty ⟨τ, P.chain, e⟩ hN))
  have hb := (P.exists_loop i).choose_spec.symm.trans (P.exists_loop j).choose_spec
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, hvn⟩ := exists_unit_coordinate P
  have key := degree_eq_add_of_disc χ (wholeDisc_punctured P.chain) (i := wholePuncture P.chain) rfl
    (points_wholeDisc_eq P x) (range_nodeι (puncturedPoints_topNode_eq P x)) (nodeToCut h₀')
    (nodeToCut h₁') hd hd' (x.restriction (aroundAll (P.cut i) ∅)).isDiscToCurve
    (section_nodeToCut_proj x h₀ (P.frame_proj i))
    ((section_nodeToCut_proj x h₁ (P.frame_proj j)).trans (discToCurve_eq
      (x.restriction (aroundAll (P.cut j) ∅)).isDiscToCurve
        (x.restriction (aroundAll (P.cut i) ∅)).isDiscToCurve))
    (sectionAt_nodeToCut x h₀ (P.frame_proj i) hi hN h₀')
    (by
      rw [lift_act_mapOver]
      exact Eq.trans (congrArg (fun f => (f ≫ _) ≫ _) hb)
        (sectionAt_nodeToCut x h₁ (P.frame_proj j) hj hN h₁'))
    P.span_coordinate hv (hu.map P.series.symm).unit (l := -l) ?_
  · omega
  · refine P.laurent.injective ?_
    rw [map_mul, hvn]
    have hm : (P.loop i)⁻¹ * P.loop j = pointMap P.laurent.toAlgHom
        ((P.exists_loop i).choose⁻¹ * (P.exists_loop j).choose) := by
      rw [map_mul, map_inv]
      rfl
    exact (congrArg (fun g => pointHom g (χ (AddMonoidAlgebra.single 1 1))) hm).symm.trans
      (h.trans ((mul_comm _ _).trans (congrArg (· * _)
        ((congrArg _ (P.series.apply_symm_apply u).symm).trans (P.laurent_puncture _).symm))))

end MainEquivalence
