import Canon.Lemmas.MainEquivalence.MovingSteps.CoordinateRatios

/-!
# Spaced steps in two charts of a curve

Steps are placed at images of a point of a curve in a chart.  The same steps in another chart have
other functions at their labels, which differ by units on all discs.  So a cocharacter glues trivial
bundles to the same chains in both charts, up to powers of these units.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `SatakeTheory.LabelFunctions.IsRatio`: units by which the functions of the labels differ.
* `SatakeTheory.SpacedSteps.ChartHom`: maps of spaced steps between two charts.
* `SatakeTheory.SpacedSteps.ChartHom.ratio`: the ratios of the coordinates less their values.
* `SatakeTheory.SpacedSteps.ChartHom.chain`: the maps of chains.

## Main results

* `SatakeTheory.LabelFunctions.carries_ratioUnit`: the cocycle of a part.
* `SatakeTheory.SpacedSteps.ChartHom.exists_isRatio`: coordinates in two charts differ by units.
* `SatakeTheory.SpacedSteps.ChartHom.ratio_eq`: the ratios are unique.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry LanglandsStatement FactorisationOperation HopfAlgebra
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

namespace LabelFunctions

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {ρ ρ' : FactorisationOperation.{w}} {R R' : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} {x' : Label ρ' → (testScheme R' ⟶ X)}
  {hx : IsClusterDisjoint X (colour ρ) x} {hx' : IsClusterDisjoint X (colour ρ') x'}
  {z : LabelFunctions hx} {z' : LabelFunctions hx'} {f : ρ ⟶ ρ'} {φ : R ⟶ R'}
  {hp : ∀ i, x' i = testHom φ ≫ x (labelMap f i)}

variable (z z' f φ hp) in
/-- The functions of the labels of a part are those of the whole, times units. -/
def IsRatio (g : Label ρ' → DiscUnits hx') : Prop :=
  ∀ j n, z'.fn j n = (functionsFunctor.map (nodeLift f φ hp n)).hom
    (z.fn (labelMap f j) (n.lift f)) * ((g j).unit n : NodeFunctions x' n)

variable {e : Fin ρ.src.index.card → Label ρ → ℤ}
  {he : ∀ a j, e a j ≠ 0 → Reaches ρ a j} {e' : Fin ρ'.src.index.card → Label ρ' → ℤ}
  {he' : ∀ a j, e' a j ≠ 0 → Reaches ρ' a j}

/-- The units at the nodes. -/
def ratioUnit (e' : Fin ρ'.src.index.card → Label ρ' → ℤ) (g : Label ρ' → DiscUnits hx')
    (n : ChainNode ρ') : (NodeFunctions x' n)ˣ :=
  ∏ j, (g j).unit n ^ setMultiplicity e' n.inputs j

/-- **The cocycle of a part** is carried to that of the whole by products of powers of units when
the functions of the labels correspond up to these. -/
theorem carries_ratioUnit {g : Label ρ' → DiscUnits hx'} (hg : IsRatio z z' f φ hp g)
    (hm : ∀ (n n' : ChainNode ρ') (_ : n ≤ n') (j : Label ρ),
      setMultiplicity e (n'.lift f).inputs j - setMultiplicity e (n.lift f).inputs j =
        ∑ i with labelMap f i = j,
          (setMultiplicity e' n'.inputs i - setMultiplicity e' n.inputs i)) :
    NodeUnits.Carries (z.units e he) (z'.units e' he') f φ hp (ratioUnit e' g) := by
  intro n n' h
  have h₁ : mapUnit (nodeLift f φ hp n') ((z.units e he).unit (n.lift f) (n'.lift f)) =
      ∏ i, unitOrOne ((functionsFunctor.map (nodeLift f φ hp n')).hom
        (z.fn (labelMap f i) (n'.lift f))) ^
          (setMultiplicity e' n'.inputs i - setMultiplicity e' n.inputs i) := by
    refine (map_prod (mapUnit (nodeLift f φ hp n')) _ _).trans ?_
    refine Eq.trans ?_ (Finset.prod_fiberwise Finset.univ (labelMap f) _)
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_zpow]
    refine Eq.trans ?_ (Finset.prod_congr rfl fun i hi => ?_ : ∏ i with labelMap f i = j,
      unitOrOne ((functionsFunctor.map (nodeLift f φ hp n')).hom (z.fn j (n'.lift f))) ^
        (setMultiplicity e' n'.inputs i - setMultiplicity e' n.inputs i) = _)
    · refine Eq.trans ?_ (map_prod (zpowersHom _ (unitOrOne ((functionsFunctor.map
        (nodeLift f φ hp n')).hom (z.fn j (n'.lift f))))) (fun i => Multiplicative.ofAdd
          (setMultiplicity e' n'.inputs i - setMultiplicity e' n.inputs i)) _)
      rw [← ofAdd_sum, ← hm n n' h, zpowersHom_apply, toAdd_ofAdd]
      by_cases hj : setMultiplicity e (n'.lift f).inputs j -
          setMultiplicity e (n.lift f).inputs j = 0
      · rw [hj, zpow_zero, zpow_zero]
      · exact congrArg (· ^ _) (map_unitOrOne _
          (z.isUnit_of_multiplicity_ne e he (ChainNode.lift_monotone f h) hj))
    · obtain rfl := (Finset.mem_filter.1 hi).2
      rfl
  have h₂ : mapUnit (ChainNode.discHom hx' h) (ratioUnit e' g n) =
      ∏ i, (g i).unit n' ^ setMultiplicity e' n.inputs i := by
    rw [ratioUnit, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_zpow, (g i).map_unit h]
  rw [h₁, h₂]
  refine Finset.prod_mul_distrib.symm.trans (Eq.trans (Finset.prod_congr rfl fun i _ => ?_)
    Finset.prod_mul_distrib)
  by_cases hi : setMultiplicity e' n'.inputs i - setMultiplicity e' n.inputs i = 0
  · rw [hi, zpow_zero, zpow_zero, one_mul, mul_one, sub_eq_zero.1 hi]
  · have hu := z'.isUnit_of_multiplicity_ne e' he' h hi
    rw [hg] at hu
    have e₁ : unitOrOne (z'.fn i n') = unitOrOne ((functionsFunctor.map (nodeLift f φ hp n')).hom
        (z.fn (labelMap f i) (n'.lift f))) * (g i).unit n' := by
      refine Units.ext ?_
      rw [Units.val_mul, val_unitOrOne (isUnit_of_mul_isUnit_left hu), hg,
        val_unitOrOne hu]
    rw [e₁, mul_zpow, mul_left_comm, ← zpow_add, add_sub_cancel]

/-- **Units by which the functions of the labels differ are unique**, when these are no zero
divisors on the discs around their labels. -/
theorem IsRatio.unique {g g' : Label ρ' → DiscUnits hx'} (hg : IsRatio z z' f φ hp g)
    (hg' : IsRatio z z' f φ hp g')
    (h : ∀ j n, j ∈ n.support → z'.fn j n ∈ nonZeroDivisors (NodeFunctions x' n)) : g = g' := by
  refine funext fun j => DiscUnits.ext (funext fun n => ?_)
  have hn : n.around Set.univ ≤ n :=
    ⟨Set.subset_univ _, fun _ hj => hj.elim, fun _ ha => absurd Iff.rfl ha⟩
  rw [← (g j).map_unit hn, ← (g' j).map_unit hn]
  congr 1
  set m := n.around Set.univ
  have e : ∀ {g : Label ρ' → DiscUnits hx'}, IsRatio z z' f φ hp g →
      z'.fn j m * (((g j).unit m)⁻¹ : (NodeFunctions x' m)ˣ) =
        (functionsFunctor.map (nodeLift f φ hp m)).hom (z.fn (labelMap f j) (m.lift f)) :=
    fun hg => by rw [hg, mul_assoc, Units.mul_inv, mul_one]
  exact inv_injective (Units.ext ((mul_cancel_left_mem_nonZeroDivisors
    (h j m (Set.mem_univ j))).1 ((e hg).trans (e hg').symm)))

end LabelFunctions

section Separated

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {ρ ρ' : FactorisationOperation.{w}} {R R' : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} {x' : Label ρ' → (testScheme R' ⟶ X)} {V : X.left.Opens}

/-- An open that contains a point over an algebra contains its images. -/
theorem top_le_preimage_testHom_comp (φ : R ⟶ R') {q : testScheme R ⟶ X} (h : ⊤ ≤ q.left ⁻¹ᵁ V) :
    ⊤ ≤ (testHom φ ≫ q).left ⁻¹ᵁ V :=
  (testHom φ).left.preimage_mono h

/-- Functions that separate points with labels separate their images. -/
theorem IsSeparatedBy.comp {hV : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ V} {t : Γ(X.left, V)}
    (h : IsSeparatedBy hV t) {φ : R ⟶ R'} {l : Label ρ' → Label ρ}
    (hp : ∀ i, x' i = testHom φ ≫ x (l i)) (hV' : ∀ j, ⊤ ≤ (x' j).left ⁻¹ᵁ V) :
    IsSeparatedBy hV' t := by
  intro i j m _ hm a
  have e : ∀ a, curveValue (x' i) (hV' i) a - curveValue (x' j) (hV' j) a =
      φ.hom (curveValue (x (l i)) (hV (l i)) a - curveValue (x (l j)) (hV (l j)) a) := fun a => by
    rw [map_sub, map_curveValue (hp i).symm _ (hV' i), map_curveValue (hp j).symm _ (hV' j)]
  rw [e] at hm ⊢
  exact h (l i) (l j) (m.comap φ.hom.toRingHom) hm a

end Separated

namespace SpacedSteps

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {K₀ K₁ : CommAlgCat.{u} k} {p : ChartedPoint K₀ X}
  {q : ChartedPoint K₁ X}

variable (p q) in
/-- A map of spaced steps to a part with the same multiplicities, between two charts. -/
structure ChartHom (A : SpacedSteps.{u, w} p.value) (B : SpacedSteps.{u, w} q.value) where
  /-- The map of operations. -/
  operation : A.operation ⟶ B.operation
  /-- The map of algebras. -/
  map : A.algebra ⟶ B.algebra
  points_eq (i : Label B.operation) :
    B.points q i = testHom map ≫ A.points p (labelMap operation i)
  multiplicity_eq (b : Fin B.operation.src.index.card) (hb : b ∈ heckeInputs B.operation)
    (j : Label A.operation) : setMultiplicity A.multiplicity (inputsOver operation {b}) j =
      ∑ i with labelMap operation i = j, B.multiplicity b i

/-- A map in one chart. -/
@[simps]
def Hom.toChart {A B : SpacedSteps.{u, w} p.value} (f : A.Hom B) : ChartHom p p A B :=
  ⟨f.operation, f.map, f.points_eq p, f.multiplicity_eq⟩

namespace ChartHom

variable {A : SpacedSteps.{u, w} p.value} {B : SpacedSteps.{u, w} q.value} (f : ChartHom p q A B)

/-- **Coordinates less their values in two charts** differ by units on all discs. -/
theorem exists_isRatio : ∃ g : Label B.operation → DiscUnits (B.disjoint_points q),
    LabelFunctions.IsRatio (A.functions p) (B.functions q) f.operation f.map f.points_eq g := by
  have hV : ∀ j, ⊤ ≤ (B.points q j).left ⁻¹ᵁ p.opens := fun j => by
    rw [f.points_eq]
    exact top_le_preimage_testHom_comp _ (A.top_le_points p _)
  have hsep := (A.isSeparatedBy_points p).comp f.points_eq hV
  choose g hg using exists_discUnits_eq_mul (B.disjoint_points q) p.isAffineOpen q.isAffineOpen hV
    (B.top_le_points q) p.isCoordinate q.isCoordinate hsep (B.isSeparatedBy_points q)
  exact ⟨g, fun j n => (hg j n).trans (congrArg (· * _) (map_coordinateFunctions p.isAffineOpen
    (A.top_le_points p) hV p.isCoordinate (A.isSeparatedBy_points p) hsep j n).symm)⟩

/-- The ratios of the coordinates less their values in two charts. -/
def ratio (j : Label B.operation) : DiscUnits (B.disjoint_points q) :=
  f.exists_isRatio.choose j

theorem isRatio_ratio :
    LabelFunctions.IsRatio (A.functions p) (B.functions q) f.operation f.map f.points_eq f.ratio :=
  f.exists_isRatio.choose_spec

/-- **The ratios are unique.** -/
theorem ratio_eq {g : Label B.operation → DiscUnits (B.disjoint_points q)}
    (hg : LabelFunctions.IsRatio (A.functions p) (B.functions q) f.operation f.map f.points_eq g) :
    f.ratio = g :=
  f.isRatio_ratio.unique hg fun _ _ => coordinateFunctions_mem_nonZeroDivisors q.isAffineOpen
    (B.top_le_points q) q.isCoordinate (B.isSeparatedBy_points q)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (T : BorelTorus k H Λ) (l : Λ →+ ℤ)

/-- **The map of chains between two charts.** -/
def chain : ChainPoint.Hom (A.chain p T l) (B.chain q T l) :=
  NodeUnits.hom T l (LabelFunctions.carries_ratioUnit f.isRatio_ratio
    fun n n' _ j => setMultiplicity_lift_sub f.multiplicity_eq n n' j)

end ChartHom

end SpacedSteps

end SatakeTheory
