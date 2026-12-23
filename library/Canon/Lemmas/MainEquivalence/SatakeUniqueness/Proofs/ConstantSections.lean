import Canon.Lemmas.LanglandsTheory.ChainMoves.Position
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.GroundCrystals
import Canon.Lemmas.MainEquivalence.CurveClasses.AffineParts
import Canon.Lemmas.MainEquivalence.Hecke.GluedChainMaps
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.DiagonalCharts
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops

/-!
# Chains of modifications with constant loops

Trivial bundles glued by a loop off a point with a coordinate are a chain of modifications with this
loop.  So a loop over the ground field is that of a chain with a chart with spinors at the points of
an affine open part of the curve.

## Main definitions

* `SatakeTheory.MainEquivalence.gluedChart`: the chart of trivial bundles glued off a point.

## Main results

* `SatakeTheory.MainEquivalence.exists_gluedChart`: each loop is that of such a chain.
* `SatakeTheory.MainEquivalence.exists_constantSection`: the chains with constant loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory SatakeTheory.OneLabel
open LanglandsTheory.ChainMoves (isMove_one pointMap pointMap_toAlgHom sectionAt sectionAt_proj)
open LanglandsTheory.Grassmannian (disjoint_familyTuple familyTuple gluedChain isMove_gluedChain
  offLabel startAround startAround_le_offLabel unitSectionAt unitSectionAt_proj)
open LanglandsTheory.Hecke (le_topNode)
open LanglandsStatement.FactorisationOperation (Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory.MainEquivalence

section Chart

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {x : testScheme R ⟶ X}
  (b : testScheme (functionsFunctor.obj (offLabel.disc (familyTuple x))) ⟶ hopfGroup k H)
  {a : (functionsFunctor.obj (startAround.disc (familyTuple x)) : Type u)}
  (ha : graphsFunctionsIdeal (startAround.disc (familyTuple x)) = Ideal.span {a})

/-- The chart of trivial bundles glued off a point with a coordinate: their unit sections. -/
def gluedChart : ChartedChain.{u, 0, u + 1} X H (Fin 2) where
  chain := gluedChain (x := x) b
  isHecke := rfl
  card_points := (isDiscIn_startAround (V := ⊤) (x := x) fun _ _ => trivial).card_points
  cut := startEnd
  coordinate := a
  span_coordinate := ha
  frame _ := unitSectionAt b _
  frame_proj _ := unitSectionAt_proj b _
  outer := sectionAt (le_topNode rfl (ChainPoint.startNode rfl) ∅) _ (unitSectionAt_proj b _)
  outer_proj := sectionAt_proj _ _ _

variable [IsAlgClosed k]

/-- The loop of the first bundle is `1`. -/
theorem loop_gluedChart_zero : (gluedChart b ha).loop 0 = 1 :=
  let P := gluedChart b ha
  (congrArg (pointMap P.laurent.toAlgHom) ((P.exists_loop 0).choose_spec.unique
    (isMove_sectionAt_left (isMove_one (le_topNode P.isHecke (P.cut 0) ∅) (P.frame_proj 0))))).trans
    (map_one _)

/-- The loop of the second bundle is that of the point of the group, read in series that take the
coordinate to the variable. -/
theorem loop_gluedChart_one
    {φ : (functionsFunctor.obj (startAround.disc (familyTuple x)) : Type u) →ₐ[k] (R : Type u)⟦X⟧}
    (hφ : φ a = PowerSeries.X)
    (hc : ∀ c, φ ((startAround.disc (familyTuple x)).baseHom c) = PowerSeries.C c)
    {ψ : (functionsFunctor.obj (offLabel.disc (familyTuple x)) : Type u) →ₐ[k] (R : Type u)⸨X⸩}
    (hψ : ∀ r, ψ ((functionsFunctor.map (ChainNode.discHom (disjoint_familyTuple x)
      startAround_le_offLabel)).hom r) = LaurentSeries.ofPowerSeriesAlgHom k _ (φ r)) :
    (gluedChart b ha).loop 1 = pointMap ψ b := by
  let P := gluedChart b ha
  have hid : functionsTestHom X (ChainNode.discHom P.chain.disjoint
      (le_topNode P.isHecke (ChainPoint.endNode P.isHecke) Set.univ)) =
        𝟙 (testScheme (functionsFunctor.obj (offLabel.disc (familyTuple x)))) := by
    refine (ChainPoint.functionsTestHom_congr (g := 𝟙 _) rfl).trans ?_
    rw [functionsTestHom, CategoryTheory.Functor.map_id]
    exact PuncturedDiscData.testHom_id _
  have h : (P.exists_loop 1).choose = b := by
    refine ((P.exists_loop 1).choose_spec.unique (isMove_sectionAt_left
      ((isMove_gluedChain b).restrict
        (le_topNode P.isHecke (ChainPoint.endNode P.isHecke) Set.univ)))).trans ?_
    exact (congrArg (· ≫ b) hid).trans (Category.id_comp b)
  have hP : P.laurent.toAlgHom = ψ := ChartedChain.laurent_ext (P := P) fun r =>
    (P.laurent_puncture r).trans ((congrArg (fun f => LaurentSeries.ofPowerSeriesAlgHom k _ (f r))
      (P.series_eq hφ hc).symm).trans (hψ r).symm)
  exact (congrArg (pointMap P.laurent.toAlgHom) h).trans (congrArg (pointMap · b) hP)

/-- **Each loop is that of a chain** of trivial bundles at a point with a coordinate. -/
theorem exists_gluedChart (g : LoopGroup k H R) :
    ∃ b, (gluedChart b ha).loop 0 = 1 ∧ (gluedChart b ha).loop 1 = g := by
  have hD := isDiscIn_startAround (V := ⊤) (x := x) fun _ _ => trivial
  obtain ⟨φ, ψ, hφ, hc, hψ⟩ := exists_discSeries hD.punctured hD.card_points ha
    (ChainNode.discHom (disjoint_familyTuple x) startAround_le_offLabel) rfl
  refine ⟨(testPointsEquiv ψ).symm g, loop_gluedChart_zero _ ha, ?_⟩
  refine (loop_gluedChart_one _ ha (φ := φ.toAlgHom) (ψ := ψ.toAlgHom) hφ hc hψ).trans ?_
  exact (pointMap_toAlgHom ψ _).trans ((testPointsEquiv ψ).apply_symm_apply g)

end Chart

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)

/-- A chart of the half forms contains the points of an affine open part of the curve. -/
theorem exists_affinePart_mem : ∃ (R : CommAlgCat.{u} k) (x : testScheme R ⟶ X) (i : 𝒜.Chart),
    IsDomain R ∧ IsOpenImmersion x.left ∧ 𝒜.mem i (startAround.disc (familyTuple x)) := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨q⟩ : Nonempty X.left := inferInstance
  obtain ⟨S, x, -, -, hx, ⟨p, -⟩, -⟩ := DiagonalChart.exists_coordinateChart q
  have : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨p⟩
  have := (isDomain_and_ringKrullDim_eq_one x).1
  have hD := isDiscIn_startAround (V := ⊤) (x := x) fun _ _ => trivial
  have : (⊥ : Ideal (startAround.disc (familyTuple x)).algebra).IsPrime :=
    inferInstanceAs (⊥ : Ideal S).IsPrime
  obtain ⟨i, (r : S), (hr : r ≠ 0), hi⟩ := 𝒜.exists_mem _ hD.punctured hD.card_points ⊥
  let φ : S ⟶ CommAlgCat.of k (Localization.Away r) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k S (Localization.Away r))
  have hφ : IsOpenImmersion (testHom φ).left := IsOpenImmersion.of_isLocalization (R := S) r
  refine ⟨_, testHom φ ≫ x, i, IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hr),
    inferInstanceAs (IsOpenImmersion ((testHom φ).left ≫ x.left)),
    hi _ ⟨φ, fun q hq => ?_, fun q hq => ?_⟩
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r)⟩
  · obtain ⟨l, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨x, (ChainNode.mem_pointsAt _).2 ⟨l, trivial, rfl⟩, rfl⟩
  · rw [hD.punctured] at hq
    cases hq

variable {H : Type u} [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (F : AdjointForm k H)

/-- **Chains with constant loops**: at the points of an affine open part of the curve, which is not
empty, there is a chain with a chart with spinors whose loop is a given one over the ground field,
up to changes of the coordinate and the frames. -/
theorem exists_constantSection (g : LoopGroup k H k) :
    ∃ z : (spinorChains hH 𝒜 F hasOneLabel_identity).obj, Nontrivial z.obj.1.algebra ∧
      (∀ i, IsOpenImmersion (z.obj.1.points i).left) ∧
      ∃ α : (groundPairAt g 0).obj ((spinorChains hH 𝒜 F hasOneLabel_identity).p.obj z) ⟶
          (spinorLoops hH 𝒜 F hasOneLabel_identity startEnd).obj z,
        (loopPrestack k H (Fin 2)).p.IsHomLift
          (𝟙 ((spinorChains hH 𝒜 F hasOneLabel_identity).p.obj z)) α := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨R, x, i, hR, hx, hi⟩ := exists_affinePart_mem 𝒜
  have hD := isDiscIn_startAround (V := ⊤) (x := x) fun _ _ => trivial
  have ha := 𝒜.span_coordinate hi hD.punctured hD.card_points
  obtain ⟨b, h₀, h₁⟩ := exists_gluedChart (H := H) ha ((LoopFamily.ofGround g).loop R)
  let A := gluedChain (x := x) b
  have hA : Subsingleton (Label A.operation) := inferInstanceAs (Subsingleton (Fin 1))
  have : (⊥ : Ideal A.algebra).IsPrime := inferInstanceAs (⊥ : Ideal R).IsPrime
  obtain ⟨(r : R), (hr : r ≠ 0), key⟩ := exists_isSpinorChart_locally hH F (𝒜 := 𝒜) (A := A) rfl hi
    (fun n => ⟨_, unitSectionAt_proj _ _⟩) ⊥
  let S : CommAlgCat.{u} k := .of k (Localization.Away r)
  let φ : R ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away r))
  have : IsOpenImmersion (testHom φ).left := IsOpenImmersion.of_isLocalization (R := R) r
  have : IsDomain S := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  let f : A ⟶ ChainPoint.push A (𝟙 _) φ := ChainPoint.toPush A (𝟙 _) φ
  have hB : Subsingleton (Label (ChainPoint.push A (𝟙 _) φ).operation) :=
    inferInstanceAs (Subsingleton (Fin 1))
  let z : (spinorChains hH 𝒜 F hasOneLabel_identity).obj := ⟨⟨ChainPoint.push A (𝟙 _) φ, rfl⟩, i,
    key f rfl (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r)⟩
  refine ⟨z, inferInstanceAs (Nontrivial S),
    fun l => inferInstanceAs (IsOpenImmersion ((testHom φ).left ≫ x.left)), ?_⟩
  have := hasOneLabel_identity.subsingleton
  let m : gluedChart b ha ⟶ (toCharted startEnd hasOneLabel_identity.isHecke).obj
      ⟨z.obj, isCharted_of_hasSpinorChart startEnd z.property⟩ :=
    { chain := f
      cut_le := Fin.forall_fin_two.2 ⟨(ChainNode.lift_id _).ge, (ChainNode.lift_id _).ge⟩
      top_le := (ChainNode.lift_id _).ge }
  have harc {g g' : LoopGroup k H R} (h : g = g') :
      g⁻¹ * 1 * (DiscChange.id R).loops H g' ∈ (ArcGroup.toLoopGroup k H R).range := by
    subst h
    simp [one_mem]
  let c : (groundPairAt g 0).obj R ⟶ ChartedChain.toLoops.obj (gluedChart b ha) :=
    (⟨DiscChange.id R, 1, Fin.forall_fin_two.2 ⟨harc (h₀.trans (map_one _).symm), harc h₁⟩⟩ :
      LoopChain.Hom ((groundPairAt g 0).obj R) (ChartedChain.toLoops.obj (gluedChart b ha)))
  obtain ⟨α, ⟨hα, -⟩, -⟩ := LoopChain.existsUnique_hom
    (R := (spinorLoops hH 𝒜 F hasOneLabel_identity startEnd).obj z) ((groundPairAt g 0).map φ) (𝟙 S)
    (c ≫ ChartedChain.toLoops.map m) ((Category.id_comp φ).trans (Category.comp_id φ).symm)
  have hα' : (loopPrestack k H (Fin 2)).p.map α = 𝟙 S := hα
  exact ⟨α, hα' ▸ IsHomLift.map (loopPrestack k H (Fin 2)).p α⟩

end SatakeTheory.MainEquivalence

end
