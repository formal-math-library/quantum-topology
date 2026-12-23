import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.CoordinateFunctions

/-!
# Steps placed at images of one point of a curve

Let a coordinate of a curve have the value `c` at a point over `K`.  Steps of an operation are
placed at the images of this point under maps from `K`, with multiplicities, such that the images of
`c` separate them.  A cocharacter glues trivial bundles at powers of the coordinate less its values,
and maps to parts with the same multiplicities are maps of these chains.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `SatakeTheory.SpacedSteps c`: spaced steps, placed where the images of `c` are apart.
* `SatakeTheory.SpacedSteps.Hom`: maps to parts with the same multiplicities.
* `SatakeTheory.SpacedSteps.units`: the cocycle of units.

## Main results

* `SatakeTheory.SpacedSteps.Hom.carries_one`: the cocycles of the parts.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

section Disjoint

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  {q q' : testScheme R ⟶ X} {V : X.left.Opens}

/-- Points at which a function has values with an invertible difference do not meet. -/
theorem liesOffGraphs_of_isUnit_sub (hq : ⊤ ≤ q.left ⁻¹ᵁ V) (hq' : ⊤ ≤ q'.left ⁻¹ᵁ V)
    {a : Γ(X.left, V)} (h : IsUnit (curveValue q hq a - curveValue q' hq' a)) :
    LiesOffGraphs (fun _ : PUnit.{1} => q.left) (𝟙 _) q'.left := by
  intro s _ e
  rw [Category.id_comp] at e
  let f := (testScheme R).left.fromSpecResidueField s
  let ψ : R →+* Γ(Spec ((testScheme R).left.residueField s), ⊤) :=
    f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  have key : ∀ (p : testScheme R ⟶ X) (hp : ⊤ ≤ p.left ⁻¹ᵁ V),
      ψ (curveValue p hp a) = (f ≫ p.left).appLE V ⊤ (f.preimage_mono hp) a := fun p hp => by
    have e : p.left.appLE V ⊤ hp ≫ f.appTop = (f ≫ p.left).appLE V ⊤ (f.preimage_mono hp) := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      exact Scheme.Hom.appLE_comp_appLE ..
    refine Eq.trans ?_ (ConcreteCategory.congr_hom e a)
    exact congrArg f.appTop
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id _)
  refine (h.map ψ).ne_zero ?_
  rw [map_sub, key, key, sub_eq_zero]
  congr 3
  exact e.symm

end Disjoint

section Multiplicity

variable {ρ ρ' : FactorisationOperation.{w}} {f : ρ ⟶ ρ'}
  {e : Fin ρ.src.index.card → Label ρ → ℤ} {e' : Fin ρ'.src.index.card → Label ρ' → ℤ}

/-- The multiplicity of the inputs over a set is that of the set, when it is for single inputs. -/
theorem setMultiplicity_inputsOver
    (h : ∀ b ∈ heckeInputs ρ', ∀ j, setMultiplicity e (inputsOver f {b}) j =
      ∑ i with labelMap f i = j, e' b i)
    {U : Set (Fin ρ'.src.index.card)} (hU : U ⊆ heckeInputs ρ') (j : Label ρ) :
    setMultiplicity e (inputsOver f U) j = ∑ i with labelMap f i = j, setMultiplicity e' U i := by
  have e₁ : inputsOver f U = ⋃ b ∈ U, inputsOver f {b} := by
    refine Set.ext fun a => ⟨fun ⟨hk, b, hb, h⟩ => Set.mem_iUnion₂.2 ⟨b, hb, hk, b, rfl, h⟩,
      fun h => ?_⟩
    obtain ⟨b, hb, hk, _, rfl, h⟩ := Set.mem_iUnion₂.1 h
    exact ⟨hk, _, hb, h⟩
  have e₂ : U.PairwiseDisjoint fun b => inputsOver f {b} := by
    rintro b - b' - hne
    refine Set.disjoint_left.2 ?_
    rintro a ⟨-, _, rfl, h, -⟩ ⟨-, _, rfl, h', -⟩
    exact hne (Option.some_injective _ (h.symm.trans h'))
  rw [setMultiplicity, e₁, finsum_mem_biUnion e₂ (Set.toFinite _) fun _ _ => Set.toFinite _]
  refine (finsum_mem_congr rfl fun b hb => h b (hU hb) j).trans ?_
  simp only [setMultiplicity, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite U)]
  exact Finset.sum_comm

/-- Multiplicities of the lifts of nodes change as those of the nodes. -/
theorem setMultiplicity_lift_sub
    (h : ∀ b ∈ heckeInputs ρ', ∀ j, setMultiplicity e (inputsOver f {b}) j =
      ∑ i with labelMap f i = j, e' b i) (n n' : ChainNode ρ') (j : Label ρ) :
    setMultiplicity e (n'.lift f).inputs j - setMultiplicity e (n.lift f).inputs j =
      ∑ i with labelMap f i = j,
        (setMultiplicity e' n'.inputs i - setMultiplicity e' n.inputs i) := by
  have key : ∀ n : ChainNode ρ', setMultiplicity e (n.lift f).inputs j =
      ∑ i with labelMap f i = j, setMultiplicity e' n.inputs i +
        setMultiplicity e (predecessors ρ (inputsBelow f)) j := fun n => by
    rw [← setMultiplicity_inputsOver h n.inputs_subset]
    exact finsum_mem_union (Set.disjoint_left.2 fun a ha ha' => ha'.1 (mem_inputsBelow ha))
      (Set.toFinite _) (Set.toFinite _)
  rw [key, key, Finset.sum_sub_distrib]
  ring

end Multiplicity

variable {k : Type u} [Field k] {K : CommAlgCat.{u} k} {c : K}

variable (c) in
/-- Steps of an operation placed at images of a point over `K`, with multiplicities, such that the
images of `c` separate them. -/
structure SpacedSteps where
  /-- The operation. -/
  operation : FactorisationOperation.{w}
  /-- The algebra. -/
  algebra : CommAlgCat.{u} k
  /-- The places of the labels. -/
  place (j : Label operation) : K ⟶ algebra
  isUnit_sub (i j : Label operation) : ¬ (colour operation).cluster i j →
    IsUnit ((place i).hom c - (place j).hom c)
  sub_mem (i j : Label operation) (a : K) :
    (place i).hom a - (place j).hom a ∈ Ideal.span {(place i).hom c - (place j).hom c}
  /-- The multiplicities of the steps at the labels. -/
  multiplicity : Fin operation.src.index.card → Label operation → ℤ
  reaches (a : Fin operation.src.index.card) (j : Label operation) :
    multiplicity a j ≠ 0 → Reaches operation a j

namespace SpacedSteps

/-- A map to a part with the same places and multiplicities. -/
@[ext]
structure Hom (A B : SpacedSteps.{u, w} c) where
  /-- The map of operations. -/
  operation : A.operation ⟶ B.operation
  /-- The map of algebras. -/
  map : A.algebra ⟶ B.algebra
  place_comp (i : Label B.operation) : A.place (labelMap operation i) ≫ map = B.place i
  multiplicity_eq (b : Fin B.operation.src.index.card) (hb : b ∈ heckeInputs B.operation)
    (j : Label A.operation) : setMultiplicity A.multiplicity (inputsOver operation {b}) j =
      ∑ i with labelMap operation i = j, B.multiplicity b i

end SpacedSteps

variable (K) in
/-- A point of a curve in an affine open with a coordinate. -/
structure ChartedPoint (X : Over (Spec (CommRingCat.of k))) where
  /-- The point. -/
  point : testScheme K ⟶ X
  /-- The affine open. -/
  opens : X.left.Opens
  isAffineOpen : IsAffineOpen opens
  top_le : ⊤ ≤ point.left ⁻¹ᵁ opens
  /-- The coordinate. -/
  coordinate : Γ(X.left, opens)
  isCoordinate : IsCoordinate X.hom coordinate

namespace SpacedSteps

variable {X : Over (Spec (CommRingCat.of k))} (p : ChartedPoint K X)

/-- The value of the coordinate. -/
@[reducible] def _root_.SatakeTheory.ChartedPoint.value : K :=
  curveValue p.point p.top_le p.coordinate

variable (A B : SpacedSteps.{u, w} p.value)

/-- The points of the curve at which the steps are placed. -/
def points (j : Label A.operation) : testScheme A.algebra ⟶ X :=
  testHom (A.place j) ≫ p.point

theorem top_le_points (j : Label A.operation) : ⊤ ≤ (A.points p j).left ⁻¹ᵁ p.opens :=
  (testHom (A.place j)).left.preimage_mono p.top_le

theorem curveValue_points (j : Label A.operation) (a : Γ(X.left, p.opens)) :
    curveValue (A.points p j) (A.top_le_points p j) a =
      (A.place j).hom (curveValue p.point p.top_le a) :=
  (map_curveValue rfl p.top_le _ a).symm

theorem disjoint_points : IsClusterDisjoint X (colour A.operation) (A.points p) := fun i j h => by
  refine liesOffGraphs_of_isUnit_sub (a := p.coordinate) (A.top_le_points p i)
    (A.top_le_points p j) ?_
  rw [curveValue_points, curveValue_points]
  exact A.isUnit_sub i j h

theorem isSeparatedBy_points : IsSeparatedBy (A.top_le_points p) p.coordinate :=
  fun i j m _ h a => by
    rw [curveValue_points, curveValue_points] at h
    rw [curveValue_points, curveValue_points]
    exact (Ideal.span_singleton_le_iff_mem m).2 h (A.sub_mem i j _)

variable {A B} in
theorem Hom.points_eq (f : A.Hom B) (i : Label B.operation) :
    B.points p i = testHom f.map ≫ A.points p (labelMap f.operation i) := by
  rw [points, points, ← f.place_comp, PuncturedDiscData.testHom_comp, Category.assoc]

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- The coordinate less its values at the places. -/
def functions : LabelFunctions (A.disjoint_points p) :=
  coordinateFunctions _ p.isAffineOpen (A.top_le_points p) p.isCoordinate (A.isSeparatedBy_points p)

/-- **The cocycle of the spaced steps**: products of powers of the coordinate less its values. -/
def units : NodeUnits (A.disjoint_points p) :=
  (A.functions p).units A.multiplicity A.reaches

variable {A B} in
/-- **Along a map to a part the cocycle goes to that of the part.** -/
theorem Hom.carries_one (f : A.Hom B) :
    NodeUnits.Carries (A.units p) (B.units p) f.operation f.map (f.points_eq p) fun _ => 1 :=
  LabelFunctions.carries_one _ _ _ _ _ _
    (map_coordinateFunctions p.isAffineOpen (A.top_le_points p) (B.top_le_points p) p.isCoordinate
      (A.isSeparatedBy_points p) (B.isSeparatedBy_points p))
    fun n n' _ j => setMultiplicity_lift_sub f.multiplicity_eq n n' j

end SpacedSteps

end SatakeTheory
