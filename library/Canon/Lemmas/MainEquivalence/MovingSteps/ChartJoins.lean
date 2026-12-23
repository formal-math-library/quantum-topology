import Canon.Lemmas.MainEquivalence.MovingSteps.ChartChains
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignOrder

/-!
# The joins of two steps in two charts

The joins of two steps at two moving places in one chart go to those in another one.  Their outputs
and first steps correspond, and the second steps do so up to units on the discs whose value is the
ratio of the differences of the values of the coordinates.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions

* `SatakeTheory.SpacedSteps.stepChange`, `SatakeTheory.SpacedSteps.joinChange`,
  `SatakeTheory.SpacedSteps.twoChange`: the steps, the joins and the output in two charts.

## Main results

* `SatakeTheory.SpacedSteps.joinChange_comp_joinToTwoAt`: the outputs correspond.
* `SatakeTheory.SpacedSteps.exists_joinChange_comp_joinToStepAt`: the steps correspond up to units.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation FactorisationOperad HopfAlgebra
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

/-- Functions on the disc around one point vanish at the point when they do so after multiplication
by a function of the parameters that is no zero divisor. -/
theorem mem_graphsFunctionsIdeal_of_mul_mem {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X}
    (hD : D.punctured = ∅) (hone : D.points.card = 1) {d : D.algebra}
    (hd : d ∈ nonZeroDivisors (D.algebra : Type u)) {s : (functionsFunctor.obj D : Type u)}
    (h : D.baseHom d * s ∈ graphsFunctionsIdeal D) : s ∈ graphsFunctionsIdeal D := by
  obtain ⟨π, hπ, -⟩ := LanglandsTheory.exists_retraction_disc hD hone
  refine (hπ s).1 ((mul_left_mem_nonZeroDivisors_eq_zero_iff hd).1 (Eq.trans ?_ ((hπ _).2 h)))
  exact (congrArg (· * π s) (π.commutes d).symm).trans (map_mul π _ _).symm

namespace SpacedSteps

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {K₀ K₁ : CommAlgCat.{u} k} {p : ChartedPoint K₀ X}
  {q : ChartedPoint K₁ X}

/-- Functions of two labels differ by the difference of the values. -/
theorem fn_sub_fn (A : SpacedSteps.{u, w} p.value) (i j : Label A.operation)
    (n : ChainNode A.operation) : (A.functions p).fn i n - (A.functions p).fn j n =
      (n.disc (A.points p)).baseHom ((A.place j).hom p.value - (A.place i).hom p.value) := by
  refine (sub_sub_sub_cancel_left _ _ _).trans ?_
  rw [A.curveValue_points p j, A.curveValue_points p i, map_sub]

/-- **The value of a ratio at another label** is the ratio of the differences of the values of the
coordinates, up to zero divisors. -/
theorem ChartHom.mul_ratio_sub_mem {A : SpacedSteps.{u, w} p.value}
    {B : SpacedSteps.{u, w} q.value} (f : ChartHom p q A B) {i j : Label B.operation}
    {d c : B.algebra}
    (hd : f.map.hom ((A.place (labelMap f.operation j)).hom p.value -
      (A.place (labelMap f.operation i)).hom p.value) = d)
    (hc : (B.place j).hom q.value - (B.place i).hom q.value = d * c)
    (n : ChainNode B.operation) : (n.disc (B.points q)).baseHom d *
      (((f.ratio i).unit n : NodeFunctions (B.points q) n) - (n.disc (B.points q)).baseHom c) ∈
        Ideal.span {(B.functions q).fn j n} := by
  have h₁ := f.isRatio_ratio i n
  have h₂ := f.isRatio_ratio j n
  have h₃ := B.fn_sub_fn i j n
  have h₄ := congrArg (functionsFunctor.map (nodeLift f.operation f.map f.points_eq n)).hom
    (A.fn_sub_fn (labelMap f.operation i) (labelMap f.operation j) (n.lift f.operation))
  rw [map_sub, PuncturedDiscData.functionsFunctor_baseHom, hd] at h₄
  rw [hc, map_mul] at h₃
  have h₅ := ((f.ratio j).unit n).mul_inv
  refine Ideal.mem_span_singleton.2 ⟨(((f.ratio j).unit n)⁻¹ :
    (NodeFunctions (B.points q) n)ˣ).val * (((f.ratio j).unit n).val - ((f.ratio i).unit n).val),
      ?_⟩
  linear_combination -((f.ratio i).unit n).val * h₄ + h₃ - h₁ + h₂ -
    (((f.ratio j).unit n)⁻¹ : (NodeFunctions (B.points q) n)ˣ).val *
      (((f.ratio j).unit n).val - ((f.ratio i).unit n).val) * h₂ -
    (functionsFunctor.map (nodeLift f.operation f.map f.points_eq n)).hom
      ((A.functions p).fn (labelMap f.operation j) (n.lift f.operation)) *
        (((f.ratio j).unit n).val - ((f.ratio i).unit n).val) * h₅

/-- Units at one label have a given value when this is so after multiplication by a function of the
parameters that is no zero divisor. -/
theorem hasValue_of_mul_mem {A : SpacedSteps.{u, w} p.value} {v : DiscUnits (A.disjoint_points p)}
    {c : A.algebraˣ} {j : Label A.operation} (hj : ∀ i, i = j) {d : A.algebra}
    (hd : d ∈ nonZeroDivisors (A.algebra : Type u))
    (h : ∀ n, (n.disc (A.points p)).baseHom d * ((v.unit n : NodeFunctions (A.points p) n) -
      (n.disc (A.points p)).baseHom (c : A.algebra)) ∈ Ideal.span {(A.functions p).fn j n}) :
    A.HasValue p v c := fun n i => by
  obtain rfl := hj i
  let N := LanglandsTheory.aroundAll n ∅
  have hN : (N.disc (A.points p)).punctured = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun q hq =>
    ((ChainNode.mem_pointsAt _).1 hq).elim fun _ h => h.1.elim
  have hone : (N.disc (A.points p)).points = {A.points p i} := by
    refine Finset.ext fun q => (ChainNode.mem_pointsAt _).trans (Iff.trans ⟨?_, fun hq =>
      ⟨i, trivial, hq.symm⟩⟩ Finset.mem_singleton.symm)
    rintro ⟨i, -, rfl⟩
    exact congrArg (A.points p) (hj i)
  have e : graphsFunctionsIdeal (N.disc (A.points p)) = Ideal.span {(A.functions p).fn i N} :=
    graphsFunctionsIdeal_eq_span_coordinate hN (congrArg Finset.card hone)
      (hone.ge (Finset.mem_singleton_self _)) p.isAffineOpen (A.top_le_points p i)
      (le_preimage_discCurvePoint (le_preimage_of_mem_disc (A.top_le_points p) N)) p.isCoordinate
  have h₁ := map_dvd (functionsFunctor.map (ChainNode.discHom (A.disjoint_points p)
    (LanglandsTheory.cut_le n))).hom (Ideal.mem_span_singleton.1 (e.le
      (mem_graphsFunctionsIdeal_of_mul_mem hN (congrArg Finset.card hone) hd (e.ge (h N)))))
  rw [(A.functions p).map_fn, map_sub, PuncturedDiscData.functionsFunctor_baseHom] at h₁
  rw [← v.map_unit (LanglandsTheory.cut_le n)]
  exact Ideal.mem_span_singleton.2 h₁

/-- The unit has value one. -/
theorem hasValue_one (A : SpacedSteps.{u, w} p.value) :
    A.HasValue p (1 : DiscUnits (A.disjoint_points p)) 1 := fun n j => by
  rw [Units.val_one, map_one]
  exact (sub_self (1 : NodeFunctions (A.points p) n)).symm ▸ zero_mem _

/-- The value of the images of units, up to zero divisors. -/
theorem Hom.mul_mapUnits_sub_mem {A B : SpacedSteps.{u, w} p.value} (f : A.Hom B)
    {v : DiscUnits (A.disjoint_points p)} {d c : A.algebra} {j : Label B.operation}
    {n : ChainNode B.operation} (h : ((n.lift f.operation).disc (A.points p)).baseHom d *
      ((v.unit (n.lift f.operation)).val - ((n.lift f.operation).disc (A.points p)).baseHom c) ∈
        Ideal.span {(A.functions p).fn (labelMap f.operation j) (n.lift f.operation)}) :
    (n.disc (B.points p)).baseHom (f.map.hom d) * (((f.mapUnits p v).unit n).val -
      (n.disc (B.points p)).baseHom (f.map.hom c)) ∈ Ideal.span {(B.functions p).fn j n} := by
  let g := nodeLift f.operation f.map (f.points_eq p) n
  have e : (functionsFunctor.map g).hom ((A.functions p).fn (labelMap f.operation j)
      (n.lift f.operation)) = (B.functions p).fn j n :=
    map_coordinateFunctions p.isAffineOpen (A.top_le_points p) (B.top_le_points p) p.isCoordinate
      (A.isSeparatedBy_points p) (B.isSeparatedBy_points p) j n
  have h₁ := map_dvd (functionsFunctor.map g).hom (Ideal.mem_span_singleton.1 h)
  rw [e, map_mul, map_sub, PuncturedDiscData.functionsFunctor_baseHom,
    PuncturedDiscData.functionsFunctor_baseHom] at h₁
  exact Ideal.mem_span_singleton.2 h₁

/-- **The value of the image of a ratio** at one label is the ratio of the differences of the values
of the coordinates. -/
theorem ChartHom.hasValue_mapUnits_ratio {A : SpacedSteps.{u, w} p.value}
    {B C : SpacedSteps.{u, w} q.value} (f : ChartHom p q A B) (g : B.Hom C) {i : Label B.operation}
    {j : Label C.operation} (hj : ∀ j', j' = j) {d c : B.algebra}
    (hd : f.map.hom ((A.place (labelMap f.operation (labelMap g.operation j))).hom p.value -
      (A.place (labelMap f.operation i)).hom p.value) = d)
    (hc : (B.place (labelMap g.operation j)).hom q.value - (B.place i).hom q.value = d * c)
    (hg : g.map.hom d ∈ nonZeroDivisors (C.algebra : Type u)) {c' : C.algebraˣ}
    (hc' : g.map.hom c = c') : C.HasValue q (g.mapUnits q (f.ratio i)) c' :=
  hasValue_of_mul_mem hj hg fun _ => hc' ▸ g.mul_mapUnits_sub_mem (f.mul_ratio_sub_mem hd hc _)

section Joins

variable {R R' : CommAlgCat.{u} k} (φ : R ⟶ R')

/-- A step in two charts. -/
@[simps]
def stepChange (a : Fin 2) {σ : K₀ ⟶ R} {σ' : K₁ ⟶ R'}
    (h : testHom σ' ≫ q.point = testHom φ ≫ testHom σ ≫ p.point) :
    ChartHom p q (stepAt.{u, w} a σ) (stepAt a σ') where
  operation := 𝟙 _
  map := φ
  points_eq _ := h
  multiplicity_eq := (Hom.id (stepAt (c := p.value) a σ)).multiplicity_eq

variable {τ : Fin 2 → (K₀ ⟶ R)} (hτ : IsPair p.value τ) {τ' : Fin 2 → (K₁ ⟶ R')}
  (hτ' : IsPair q.value τ')
  (h : ∀ a, testHom (τ' a) ≫ q.point = testHom φ ≫ testHom (τ a) ≫ p.point)

/-- A join in two charts. -/
@[simps]
def joinChange (i : Fin 2) : ChartHom p q (joinAt.{u, w} hτ i) (joinAt hτ' i) where
  operation := 𝟙 _
  map := φ
  points_eq a := (h a).trans
    (congrArg (fun b => testHom φ ≫ testHom (τ b) ≫ p.point) (labelMap_id a).symm)
  multiplicity_eq := (Hom.id (joinAt hτ i)).multiplicity_eq

/-- The output of the joins in two charts. -/
@[simps]
def twoChange : ChartHom p q (twoAt.{u, w} hτ) (twoAt hτ') where
  operation := 𝟙 _
  map := φ
  points_eq a := (h a).trans
    (congrArg (fun b => testHom φ ≫ testHom (τ b) ≫ p.point) (labelMap_id a).symm)
  multiplicity_eq := (Hom.id (twoAt hτ)).multiplicity_eq

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (T : BorelTorus k H Λ) (l : Λ →+ ℤ)

/-- The outputs of the joins correspond. -/
theorem joinChange_comp_joinToTwoAt (i : Fin 2) :
    ChainPoint.Hom.comp ((joinChange.{u, w} φ hτ hτ' h i).chain T l)
        ((joinToTwoAt hτ' i).chain q T l) =
      ChainPoint.Hom.comp ((joinToTwoAt hτ i).chain p T l) ((twoChange φ hτ hτ' h).chain T l) := by
  let D : ChartHom p q (joinAt.{u, w} hτ i) (twoAt hτ') :=
    ⟨joinToTwo i, φ, h, (joinToTwoAt hτ i).multiplicity_eq⟩
  rw [← ChartHom.chain_toChart, ← ChartHom.chain_toChart]
  refine (ChartHom.comp_chain _ _ T l D (Category.id_comp _) (Category.comp_id _) ?_).trans
    (ChartHom.comp_chain _ _ T l D (Category.comp_id _) (Category.id_comp _) ?_).symm
  · exact fun b _ => ⟨rfl, (0 : Fin 1), trivial, index_join i b, rfl⟩
  · exact fun b hb => ⟨hb.1, b, trivial, rfl, hb.2⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Before a step of a join comes the first step alone. -/
theorem setMultiplicity_predecessors_joinAt (i a : Fin 2) (j : Fin 2) :
    setMultiplicity (joinAt.{u, w} hτ i).multiplicity
      (predecessors (partAt (join.{w} i) (0 : Fin 1)) (inputsBelow (joinToStep i a))) j =
        if i = a then 0 else if i = j then 1 else 0 := by
  have h₁ : predecessors (partAt (join.{w} i) (0 : Fin 1)) (inputsBelow (joinToStep i a)) =
      ↑(Finset.univ.filter fun b : Fin 2 => b = i ∧ b ≠ a) := by
    refine Set.ext fun (b : Fin 2) => (mem_predecessors_join_iff i).trans (Iff.trans ?_
      (Finset.mem_coe.trans (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))).symm)
    have h : ∀ b : Fin 2, b ∈ inputsBelow (joinToStep.{w} i a) ↔ b = a :=
      fun _ => mem_inputsBelow_joinToStep_iff i a
    simp only [h]
    have key : ∀ i a b : Fin 2, (¬ b = a ∧ ∃ d, d = a ∧ (orderOf i b).val < (orderOf i d).val) ↔
        b = i ∧ b ≠ a := by decide
    exact key i a b
  refine (congrArg (setMultiplicity (joinAt.{u, w} hτ i).multiplicity · j) h₁).trans
    ((finsum_mem_coe_finset _ _).trans ?_)
  have key : ∀ i a j : Fin 2, ∑ b : Fin 2 with b = i ∧ b ≠ a, (if b = j then (1 : ℤ) else 0) =
      if i = a then 0 else if i = j then 1 else 0 := by decide
  exact key i a j

/-- A step of a join in another chart, up to the ratio at the first step. -/
theorem joinChange_comp_joinToStepAt (i a : Fin 2) :
    ChainPoint.Hom.comp ((joinChange.{u, w} φ hτ hτ' h i).chain T l)
        ((joinToStepAt hτ' i a).chain q T l) =
      ChainPoint.Hom.comp (ChainPoint.Hom.comp ((joinToStepAt hτ i a).chain p T l)
        ((stepChange φ a (h a)).chain T l)) (turn q T l (if i = a then 1 else
          (joinToStepAt hτ' i a).mapUnits q ((joinChange φ hτ hτ' h i).ratio i))) := by
  let D : ChartHom p q (joinAt.{u, w} hτ i) (stepAt a (τ' a)) :=
    ⟨joinToStep i a, φ, fun _ => by
      match i with
      | 0 => exact h a
      | 1 => exact h a, (joinToStepAt hτ i a).multiplicity_eq⟩
  have e := (joinToStepAt hτ i a).toChart.comp_chain (stepChange φ a (h a)) T l D
    (Category.comp_id _) (Category.id_comp _) fun b hb => ⟨hb.1, b, trivial, rfl, hb.2⟩
  have hx : ∀ n : ChainNode (partAt (𝟙 (steps.{w} 2)) a), (n.lift (joinToStep i a)).inputs =
      ((n.lift (joinToStep i a)).lift (𝟙 _)).inputs :=
    fun n => congrArg ChainNode.inputs (ChainNode.lift_id _).symm
  rw [← ChartHom.chain_toChart, ← ChartHom.chain_toChart, e]
  split_ifs with hia
  · rw [turn_one, ChainPoint.Hom.comp_id]
    exact ChartHom.comp_chain_of_eq_zero (f := joinChange φ hτ hτ' h i)
      (g := (joinToStepAt hτ' i a).toChart) D (Category.id_comp _) (Category.comp_id _) T l hx
      fun j => (setMultiplicity_predecessors_joinAt hτ' i a j).trans (if_pos hia)
  · exact ChartHom.comp_chain_of_single (f := joinChange φ hτ hτ' h i)
      (g := (joinToStepAt hτ' i a).toChart) D (Category.id_comp _) (Category.comp_id _) T l hx
      (fun j => (setMultiplicity_predecessors_joinAt hτ' i a j).trans (if_neg hia)) _ fun n => rfl

/-- The ratio at the first step of a join has the ratio of the differences of the values of the
coordinates as value at the second step. -/
theorem hasValue_mapUnits_ratio {c : R'ˣ}
    (hc : (τ' 0).hom q.value - (τ' 1).hom q.value =
      φ.hom ((τ 0).hom p.value - (τ 1).hom p.value) * c)
    (hφ : φ.hom ((τ 0).hom p.value - (τ 1).hom p.value) ∈ nonZeroDivisors R') {i a : Fin 2}
    (hia : i ≠ a) : (stepAt.{u, w} a (τ' a)).HasValue q
      ((joinToStepAt hτ' i a).mapUnits q ((joinChange φ hτ hτ' h i).ratio i)) c := by
  have h₁ : (τ' a).hom q.value - (τ' i).hom q.value =
      φ.hom ((τ a).hom p.value - (τ i).hom p.value) * c ∧
        φ.hom ((τ a).hom p.value - (τ i).hom p.value) ∈ nonZeroDivisors (R' : Type u) := by
    match i, a with
    | 0, 0 => exact (hia rfl).elim
    | 1, 1 => exact (hia rfl).elim
    | 1, 0 => exact ⟨hc, hφ⟩
    | 0, 1 =>
      rw [← neg_sub ((τ' 0).hom q.value), hc, ← neg_sub ((τ 0).hom p.value), map_neg, neg_mul]
      exact ⟨rfl, neg_one_mul (φ.hom _) ▸ mul_mem isUnit_one.neg.mem_nonZeroDivisors hφ⟩
  have e := labelMap_id (ρ := partAt (join.{w} i) (0 : Fin 1))
  have ha : labelMap (joinToStep.{w} i a) (0 : Fin 1) = a := by
    match i with
    | 0 => rfl
    | 1 => rfl
  refine (joinChange.{u, w} φ hτ hτ' h i).hasValue_mapUnits_ratio (joinToStepAt hτ' i a)
    (j := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (d := φ.hom ((τ a).hom p.value - (τ i).hom p.value)) (c := (c : R')) ?_ ?_ h₁.2 rfl
  · exact congrArg₂ (fun b b' => φ.hom ((τ b).hom p.value - (τ b').hom p.value))
      ((e _).trans ha) (e i)
  · exact (congrArg (fun b => (τ' b).hom q.value - (τ' i).hom q.value) ha).trans h₁.1

/-- **The steps of the joins correspond**, the second one up to units whose value is the ratio of
the differences of the values of the coordinates. -/
theorem exists_joinChange_comp_joinToStepAt {c : R'ˣ}
    (hc : (τ' 0).hom q.value - (τ' 1).hom q.value =
      φ.hom ((τ 0).hom p.value - (τ 1).hom p.value) * c)
    (hφ : φ.hom ((τ 0).hom p.value - (τ 1).hom p.value) ∈ nonZeroDivisors R') (i a : Fin 2) :
    ∃ v : DiscUnits ((stepAt.{u, w} a (τ' a)).disjoint_points q),
      (stepAt a (τ' a)).HasValue q v (if i = a then 1 else c) ∧
        ChainPoint.Hom.comp ((joinChange φ hτ hτ' h i).chain T l)
            ((joinToStepAt hτ' i a).chain q T l) =
          ChainPoint.Hom.comp (ChainPoint.Hom.comp ((joinToStepAt hτ i a).chain p T l)
            ((stepChange φ a (h a)).chain T l)) (turn q T l v) := by
  refine ⟨_, ?_, joinChange_comp_joinToStepAt φ hτ hτ' h T l i a⟩
  by_cases hia : i = a
  · rw [if_pos hia]
    exact (congrArg (HasValue q _ _) (if_pos hia)).mpr (hasValue_one _)
  · rw [if_neg hia]
    exact (congrArg (HasValue q _ _) (if_neg hia)).mpr
      (hasValue_mapUnits_ratio φ hτ hτ' h hc hφ hia)

end Joins

end SpacedSteps

end SatakeTheory
