import Canon.Lemmas.MainEquivalence.MovingSteps.ChartRatios
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.LineUnits

/-!
# Composites of chains of spaced steps in several charts

Maps of spaced steps to parts in other charts give maps of chains, by the ratios of the coordinates
less their values.  These ratios are unique, so they are one in one chart and multiply along
composites.  Maps of chains compose when the second part holds all steps; otherwise the composite is
the direct map, turned by the ratios at the steps before the second part.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `SatakeTheory.SpacedSteps.ChartHom.chain_toChart`: maps of chains in one chart.
* `SatakeTheory.SpacedSteps.ChartHom.comp_chain`: composites.
* `SatakeTheory.SpacedSteps.ChartHom.comp_chain_of_single`: composites with one step before the second
  part.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation HopfAlgebra
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

/-- Products of powers along a map of the indices. -/
theorem prod_zpow_fiberwise {I J M M' : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [CommGroup M] [CommGroup M'] (φ : M →* M') (f : I → J) (α : J → M) (β : I → M') (m : I → ℤ)
    (e : J → ℤ) : (∏ i, (φ (α (f i)) * β i) ^ m i) * ∏ j, φ (α j) ^ e j =
      φ (∏ j, α j ^ (∑ i with f i = j, m i + e j)) * ∏ i, β i ^ m i := by
  have h : ∏ i, φ (α (f i)) ^ m i = ∏ j, φ (α j) ^ ∑ i with f i = j, m i := by
    rw [← Finset.prod_fiberwise Finset.univ f]
    refine Finset.prod_congr rfl fun j _ => ?_
    refine (Finset.prod_congr rfl fun i hi => ?_).trans
      (map_sum (zmultiplesHom (Additive M') (Additive.ofMul (φ (α j)))) m _).symm
    rw [(Finset.mem_filter.1 hi).2]
    rfl
  simp only [mul_zpow, Finset.prod_mul_distrib, zpow_add, h, map_mul, map_prod φ, map_zpow φ]
  exact mul_right_comm _ _ _

/-- Functions restrict along composites. -/
theorem functionsFunctor_map_map {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {D D' D'' : PuncturedDiscData X} (f : D ⟶ D') (g : D' ⟶ D'') (h : D ⟶ D'')
    (e : f.map ≫ g.map = h.map) (s : functionsFunctor.obj D) :
    (functionsFunctor.map g).hom ((functionsFunctor.map f).hom s) =
      (functionsFunctor.map h).hom s := by
  obtain rfl : f ≫ g = h := PuncturedDiscData.Hom.ext e
  rw [functionsFunctor.map_comp]
  rfl

/-- Units at equal nodes correspond. -/
theorem mapUnit_apply_of_eq {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    {x : Label ρ → (testScheme R ⟶ X)} (a : ∀ n : ChainNode ρ, (NodeFunctions x n)ˣ)
    {m n : ChainNode ρ} (e : m = n) (g : m.disc x ⟶ n.disc x) (hg : g.map = 𝟙 R) :
    mapUnit g (a m) = a n := by
  subst e
  obtain rfl : g = 𝟙 _ := PuncturedDiscData.Hom.ext hg
  refine Units.ext ?_
  change (functionsFunctor.map (𝟙 _)).hom _ = _
  rw [functionsFunctor.map_id]
  rfl

namespace SpacedSteps

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {K₀ K₁ K₂ : CommAlgCat.{u} k} {p : ChartedPoint K₀ X}
  {q : ChartedPoint K₁ X} {r : ChartedPoint K₂ X}

namespace ChartHom

variable {A : SpacedSteps.{u, w} p.value} {B : SpacedSteps.{u, w} q.value}
  {C : SpacedSteps.{u, w} r.value} (f : ChartHom p q A B) (g : ChartHom q r B C)

/-- The cocycle of a part is carried to that of the whole by the powers of the ratios. -/
theorem carries : NodeUnits.Carries (A.units p) (B.units q) f.operation f.map f.points_eq
    (LabelFunctions.ratioUnit B.multiplicity f.ratio) :=
  LabelFunctions.carries_ratioUnit f.isRatio_ratio
    fun n n' _ j => setMultiplicity_lift_sub f.multiplicity_eq n n' j

section Composites

variable {f g} (h : ChartHom p r A C) (ho : f.operation ≫ g.operation = h.operation)
  (hm : f.map ≫ g.map = h.map)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
include ho in
/-- The two lifts of a node along a composite restrict to each other. -/
theorem lift_le (n : ChainNode C.operation) :
    n.lift h.operation ≤ (n.lift g.operation).lift f.operation := by
  rw [← ho]
  exact (ChainNode.lift_comp_le f.operation g.operation n).1

include ho hm in
/-- The functions along a composite. -/
theorem map_map_fn (j : Label A.operation) (n : ChainNode C.operation) :
    (functionsFunctor.map (nodeLift g.operation g.map g.points_eq n)).hom
      ((functionsFunctor.map (nodeLift f.operation f.map f.points_eq (n.lift g.operation))).hom
        ((A.functions p).fn j ((n.lift g.operation).lift f.operation))) =
      (functionsFunctor.map (nodeLift h.operation h.map h.points_eq n)).hom
        ((A.functions p).fn j (n.lift h.operation)) := by
  rw [← (A.functions p).map_fn j (lift_le h ho n)]
  refine (congrArg (functionsFunctor.map _).hom (functionsFunctor_map_map _ _
    (ChainNode.discHom (A.disjoint_points p) (lift_le h ho n) ≫ nodeLift f.operation f.map
      f.points_eq (n.lift g.operation)) rfl _)).trans ?_
  exact functionsFunctor_map_map _ _ _ ((congrArg (· ≫ g.map) (Category.id_comp f.map)).trans hm) _

include ho hm in
/-- The ratios along a composite are the products. -/
theorem ratio_comp (i : Label C.operation) (n : ChainNode C.operation) :
    (h.ratio i).unit n = mapUnit (nodeLift g.operation g.map g.points_eq n)
      ((f.ratio (labelMap g.operation i)).unit (n.lift g.operation)) * (g.ratio i).unit n := by
  let v (i : Label C.operation) : DiscUnits (C.disjoint_points r) :=
    { unit := fun n => mapUnit (nodeLift g.operation g.map g.points_eq n)
        ((f.ratio (labelMap g.operation i)).unit (n.lift g.operation))
      map_unit := fun {n n'} hn => by
        rw [← (f.ratio _).map_unit (ChainNode.lift_monotone g.operation hn), mapUnit_mapUnit _ _
            (nodeLift g.operation g.map g.points_eq n ≫ ChainNode.discHom _ hn) rfl,
          mapUnit_mapUnit _ _ (nodeLift g.operation g.map g.points_eq n ≫ ChainNode.discHom _ hn)]
        exact (Category.id_comp g.map).trans (Category.comp_id g.map).symm }
  refine congrArg (fun w => (w i).unit n) (h.ratio_eq (g := fun i => v i * g.ratio i) fun i n => ?_)
  have e : labelMap f.operation (labelMap g.operation i) = labelMap h.operation i := by
    rw [← ho, labelMap_comp]
  rw [g.isRatio_ratio, f.isRatio_ratio, map_mul, map_map_fn h ho hm, e, mul_assoc]
  rfl

include ho hm in
/-- The units of the maps of chains along a composite. -/
theorem ratioUnit_comp (n : ChainNode C.operation) :
    LabelFunctions.ratioUnit C.multiplicity h.ratio n *
        ∏ j, mapUnit (nodeLift g.operation g.map g.points_eq n)
          ((f.ratio j).unit (n.lift g.operation)) ^
            setMultiplicity B.multiplicity (predecessors B.operation (inputsBelow g.operation)) j =
      mapUnit (nodeLift g.operation g.map g.points_eq n)
        (LabelFunctions.ratioUnit B.multiplicity f.ratio (n.lift g.operation)) *
          LabelFunctions.ratioUnit C.multiplicity g.ratio n := by
  have h₁ : ∀ j, setMultiplicity B.multiplicity (n.lift g.operation).inputs j =
      ∑ i with labelMap g.operation i = j, setMultiplicity C.multiplicity n.inputs i +
        setMultiplicity B.multiplicity (predecessors B.operation (inputsBelow g.operation)) j :=
    fun j => by
      rw [← setMultiplicity_inputsOver g.multiplicity_eq n.inputs_subset]
      exact finsum_mem_union (Set.disjoint_left.2 fun a ha ha' => ha'.1 (mem_inputsBelow ha))
        (Set.toFinite _) (Set.toFinite _)
  have h₂ := prod_zpow_fiberwise (mapUnit (nodeLift g.operation g.map g.points_eq n))
    (labelMap g.operation) (fun j => (f.ratio j).unit (n.lift g.operation))
    (fun i => (g.ratio i).unit n) (setMultiplicity C.multiplicity n.inputs)
    (setMultiplicity B.multiplicity (predecessors B.operation (inputsBelow g.operation)))
  simp only [← h₁, ← ratio_comp h ho hm] at h₂
  exact h₂

section Chains

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (T : BorelTorus k H Λ) (l : Λ →+ ℤ)

include ho hm

/-- **A composite of maps of chains between charts** is the direct map, turned by the ratios at the
steps before the last part, when the lifts of nodes hold the same steps. -/
theorem comp_chain_eq (hx : ∀ n : ChainNode C.operation, (n.lift h.operation).inputs =
      ((n.lift g.operation).lift f.operation).inputs) {e : Label B.operation → ℤ}
    (he : ∀ j, setMultiplicity B.multiplicity
      (predecessors B.operation (inputsBelow g.operation)) j = e j)
    (w : DiscUnits (C.disjoint_points r))
    (hw : ∀ n, w.unit n = ∏ j, mapUnit (nodeLift g.operation g.map g.points_eq n)
      ((f.ratio j).unit (n.lift g.operation)) ^ e j) :
    ChainPoint.Hom.comp (f.chain T l) (g.chain T l) =
      ChainPoint.Hom.comp (h.chain T l) (turn r T l w) := by
  obtain rfl : _ = e := funext he
  refine (NodeUnits.hom_comp_of_eq T l ho hm f.carries g.carries (h.carries.mul_unit w)
    fun n => ?_).trans (NodeUnits.hom_comp_of_eq T l (Category.comp_id _) (Category.comp_id _)
      h.carries (w.carries (C.units r)) (h.carries.mul_unit w) fun n => ?_).symm
  · rw [hw, ratioUnit_comp h ho hm, A.unit_eq_one p (hx n), map_one, one_mul]
  · refine congrArg (· * w.unit n) (Eq.symm ?_)
    refine (congrArg _ ((congrArg (· * _) ((congrArg _ (A.unit_eq_one p
      (congrArg (fun m => (ChainNode.lift h.operation m).inputs)
        (ChainNode.lift_id n).symm))).trans (map_one _))).trans (one_mul _))).trans ?_
    exact mapUnit_apply_of_eq _ (ChainNode.lift_id n) _ rfl

/-- Maps of chains compose when no steps count before the last part. -/
theorem comp_chain_of_eq_zero (hx : ∀ n : ChainNode C.operation, (n.lift h.operation).inputs =
      ((n.lift g.operation).lift f.operation).inputs)
    (he : ∀ j, setMultiplicity B.multiplicity
      (predecessors B.operation (inputsBelow g.operation)) j = 0) :
    ChainPoint.Hom.comp (f.chain T l) (g.chain T l) = h.chain T l := by
  rw [comp_chain_eq h ho hm T l hx he 1 fun _ => (Finset.prod_eq_one fun _ _ => zpow_zero _).symm,
    turn_one, ChainPoint.Hom.comp_id]

/-- One step before the last part turns the composite by its ratio. -/
theorem comp_chain_of_single (hx : ∀ n : ChainNode C.operation, (n.lift h.operation).inputs =
      ((n.lift g.operation).lift f.operation).inputs) {i : Label B.operation}
    (he : ∀ j, setMultiplicity B.multiplicity
      (predecessors B.operation (inputsBelow g.operation)) j = if i = j then 1 else 0)
    (w : DiscUnits (C.disjoint_points r))
    (hw : ∀ n, w.unit n = mapUnit (nodeLift g.operation g.map g.points_eq n)
      ((f.ratio i).unit (n.lift g.operation))) :
    ChainPoint.Hom.comp (f.chain T l) (g.chain T l) =
      ChainPoint.Hom.comp (h.chain T l) (turn r T l w) := by
  refine comp_chain_eq h ho hm T l hx he w fun n => (hw n).trans ?_
  refine ((Finset.prod_eq_single i (fun j _ hj => ?_)
    fun h => (h (Finset.mem_univ i)).elim).trans ?_).symm
  · rw [if_neg hj.symm, zpow_zero]
  · rw [if_pos rfl, zpow_one]

end Chains

end Composites

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (T : BorelTorus k H Λ) (l : Λ →+ ℤ)

/-- **Maps of chains compose** when the second part holds all steps. -/
theorem comp_chain (h : ChartHom p r A C) (ho : f.operation ≫ g.operation = h.operation)
    (hm : f.map ≫ g.map = h.map) (hg : heckeInputs B.operation ⊆ inputsBelow g.operation) :
    ChainPoint.Hom.comp (f.chain T l) (g.chain T l) = h.chain T l := by
  have h₁ : predecessors B.operation (inputsBelow g.operation) = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun a ha => by
      obtain ⟨b, -, hab⟩ := ha.2
      obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 hab
      exact ha.1 (hg (mem_heckeInputs_of_precedes hc).1)
  exact comp_chain_of_eq_zero h ho hm T l (ho ▸ isExact_of_subset f.operation hg) fun j => by
    rw [h₁]
    exact finsum_mem_empty

/-- In one chart the ratios are one. -/
theorem ratio_toChart {A B : SpacedSteps.{u, w} p.value} (f : A.Hom B) :
    f.toChart.ratio = fun _ => 1 :=
  f.toChart.ratio_eq fun j n => (map_coordinateFunctions p.isAffineOpen (A.top_le_points p)
    (B.top_le_points p) p.isCoordinate (A.isSeparatedBy_points p) (B.isSeparatedBy_points p)
      j n).symm.trans (mul_one _).symm

/-- In one chart the map of chains is that of the map. -/
theorem chain_toChart {A B : SpacedSteps.{u, w} p.value} (f : A.Hom B) :
    f.toChart.chain T l = f.chain p T l :=
  NodeUnits.hom_congr T l f.toChart.carries (f.carries_one p) fun n =>
    Finset.prod_eq_one fun j _ => (congrArg (fun w => (w j).unit n ^ _) (ratio_toChart f)).trans
      (one_zpow _)

end ChartHom

end SpacedSteps

end SatakeTheory
