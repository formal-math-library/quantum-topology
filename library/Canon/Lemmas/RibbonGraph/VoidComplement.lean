/-
Classes of the complement of the empty ribbon graph, and loops in a disjoint union.
-/
import Canon.Lemmas.AlgebraicTopology.RelativePath
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.SingularCohomology.LoopKronecker
import Canon.Manifold.Orientation.Sum

/-!
# The complement of the empty ribbon graph

The complement of the empty ribbon graph of a manifold `M` is all of `M`, as a subspace of `M`.

* `AlgebraicTopology.singularCohomologyB.evalLoop_refl`, `evalLoop_congr`: a class of the first
  cohomology vanishes on constant loops and takes the same value on loops that are equal as maps.
* `RibbonGraphB.InManifold.voidComplVal o`, `RibbonGraphB.InManifold.voidComplMk o`: the two
  identifications of the complement of the empty graph with `M`.
* `RibbonGraphB.InManifold.evalLoop_voidComplMk`: the value on a loop of `M` of a class of `M`
  read in the complement of the empty graph.
* `Sum.range_subset_range_inr_of_path`, `Sum.connectedComponent_inr_subset`,
  `Sum.inl_mem_connectedComponent_inl`: loops and connected components of a disjoint union lie in
  one summand.
* `RibbonGraphB.preconnectedSpace_circle_prod_sphere`: the product `S¹ × S²` is connected.
* `AlgebraicTopology.exists_evalLoop_circleFactorLoop`, `exists_evalLoop_sum_circleFactorLoop`,
  `exists_evalLoop_sum_circleFactorLoop_zero`: classes of `S¹ × Y` and of the disjoint union of
  two such products with prescribed values on the loops around the circle factors.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold

universe u v w

noncomputable section

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A]

/-- A `1`-cocycle is a cocycle in the sense of the alternating sum over the faces of a singular
triangle. -/
theorem singularCocyclesB_mem_oneCocycles (φ : singularCocyclesB R X A 1) :
    (φ : singularCochain X A 1) ∈ SingularCochain.oneCocycles X A := by
  obtain ⟨φ, hφ⟩ := φ
  rw [singularCocycles_one_eq] at hφ
  exact hφ

/-- A class of the first cohomology vanishes on the constant loop. -/
theorem singularCohomologyB.evalLoop_refl (x : X) (c : singularCohomologyB R X A 1) :
    singularCohomologyB.evalLoop R A (Path.refl x) c = 0 := by
  induction c using Submodule.Quotient.induction_on with
  | H φ => exact SingularCochain.map_ofPath_refl (singularCocyclesB_mem_oneCocycles φ) x

/-- Two loops which are equal as maps, possibly with base points that are only propositionally
equal, have the same value. -/
theorem singularCohomologyB.evalLoop_congr {x x' : X} (γ : Path x x) (γ' : Path x' x')
    (h : ∀ s, γ s = γ' s) (c : singularCohomologyB R X A 1) :
    singularCohomologyB.evalLoop R A γ c = singularCohomologyB.evalLoop R A γ' c := by
  obtain rfl : x = x' := by rw [← γ.source, h 0, γ'.source]
  rw [Path.ext (funext h)]

/-- A class vanishes on a loop that stays at one point. -/
theorem singularCohomologyB.evalLoop_eq_zero_of_forall_eq {x : X} (γ : Path x x)
    (h : ∀ s, γ s = x) (c : singularCohomologyB R X A 1) :
    singularCohomologyB.evalLoop R A γ c = 0 := by
  rw [singularCohomologyB.evalLoop_congr γ (Path.refl x) h, singularCohomologyB.evalLoop_refl]

end AlgebraicTopology

namespace RibbonGraphB.InManifold

open AlgebraicTopology

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (C) in
/-- The complement of the empty ribbon graph of `M`, as a subspace of `M`: the inclusion, which
is onto.  A class of `M` is read in the complement of the empty graph by pulling it back along
this map. -/
def voidComplVal (o : Manifold.Orientation I M) :
    C(↥((void o : InManifold C o).support)ᶜ, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable (C) in
/-- Every point of `M` lies in the complement of the empty ribbon graph of `M`. -/
theorem mem_compl_void_support (o : Manifold.Orientation I M) (x : M) :
    x ∈ ((void o : InManifold C o).support)ᶜ := by
  rw [void_support]
  exact Set.notMem_empty x

variable (C) in
/-- A point of `M` as a point of the complement of the empty ribbon graph of `M`. -/
def voidComplMk (o : Manifold.Orientation I M) :
    C(M, ↥((void o : InManifold C o).support)ᶜ) :=
  ⟨fun x => ⟨x, mem_compl_void_support C o x⟩, continuous_id.subtype_mk _⟩

/-- The map `voidComplVal` takes a point of the complement of the empty ribbon graph to the same
point of `M`. -/
@[simp]
theorem voidComplVal_apply (o : Manifold.Orientation I M)
    (y : ↥((void o : InManifold C o).support)ᶜ) : voidComplVal C o y = y :=
  rfl

/-- As a point of `M`, the point `voidComplMk C o x` of the complement of the empty ribbon graph is
`x`. -/
@[simp]
theorem coe_voidComplMk (o : Manifold.Orientation I M) (x : M) :
    ((voidComplMk C o x : ↥((void o : InManifold C o).support)ᶜ) : M) = x :=
  rfl

/-- The value, on a loop of `M` read in the complement of the empty graph, of a class of `M`
read in the complement of the empty graph is the value of the class on the loop. -/
theorem evalLoop_voidComplMk (o : Manifold.Orientation I M) {A : Type v} [AddCommGroup A]
    (w : singularCohomologyB ℤ M A 1) {x : M} (γ : Path x x) :
    singularCohomologyB.evalLoop ℤ A (γ.map (voidComplMk C o).continuous)
        (singularCohomologyB.map ℤ A 1 (voidComplVal C o) w) =
      singularCohomologyB.evalLoop ℤ A γ w := by
  rw [singularCohomologyB.evalLoop_map]
  exact singularCohomologyB.evalLoop_congr _ _ (fun s => rfl) w

end RibbonGraphB.InManifold

namespace Sum

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- The connected component of a point of the second summand of a disjoint union lies in the
second summand. -/
theorem connectedComponent_inr_subset (b : Y) :
    connectedComponent (Sum.inr b : X ⊕ Y) ⊆ range Sum.inr :=
  isClopen_range_inr.connectedComponent_subset (mem_range_self b)

/-- A path of a disjoint union that starts in the second summand stays in it. -/
theorem range_subset_range_inr_of_path {y z : X ⊕ Y} (γ : Path y z) (hy : y ∈ range Sum.inr) :
    range γ ⊆ range (Sum.inr : Y → X ⊕ Y) := by
  have h1 : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have h2 : (range γ ∩ range (Sum.inr : Y → X ⊕ Y)).Nonempty :=
    ⟨y, ⟨0, γ.source⟩, hy⟩
  exact h1.subset_isClopen isClopen_range_inr h2

/-- Two points of the first summand of a disjoint union, the summand being connected, lie in the
same connected component. -/
theorem inl_mem_connectedComponent_inl [PreconnectedSpace X] (a a' : X) :
    (Sum.inl a' : X ⊕ Y) ∈ connectedComponent (Sum.inl a : X ⊕ Y) := by
  have h : IsPreconnected (range (Sum.inl : X → X ⊕ Y)) := isPreconnected_range continuous_inl
  exact h.subset_connectedComponent (mem_range_self a) (mem_range_self a')

/-- Two points of the second summand of a disjoint union, the summand being connected, lie in
the same connected component. -/
theorem inr_mem_connectedComponent_inr [PreconnectedSpace Y] (b b' : Y) :
    (Sum.inr b' : X ⊕ Y) ∈ connectedComponent (Sum.inr b : X ⊕ Y) := by
  have h : IsPreconnected (range (Sum.inr : Y → X ⊕ Y)) := isPreconnected_range continuous_inr
  exact h.subset_connectedComponent (mem_range_self b) (mem_range_self b')

end Sum

namespace AlgebraicTopology

variable {A : Type v} [AddCommGroup A]

/-- The loop of `S¹ × Y` that runs once counterclockwise around the circle factor, at the point
`p` of `Y`. -/
def circleFactorLoop {Y : Type*} [TopologicalSpace Y] (p : Y) :
    Path ((Circle.exp 0, p) : Circle × Y) (Circle.exp 0, p) :=
  (Circle.loop 0 1).prod (Path.refl p)

/-- For every `c` the product `S¹ × Y` carries a class of the first cohomology that takes the
value `c` on the loops around the circle factor: the pull-back of a class of the circle. -/
theorem exists_evalLoop_circleFactorLoop {Y : Type} [TopologicalSpace Y] (c : A) :
    ∃ w : singularCohomologyB ℤ (Circle × Y) A 1,
      ∀ p : Y, singularCohomologyB.evalLoop ℤ A (circleFactorLoop p) w = c := by
  obtain ⟨w₀, -, hc, -⟩ := exists_kronecker_circle_eq ℤ c
  refine ⟨singularCohomologyB.map ℤ A 1 ⟨Prod.fst, continuous_fst⟩ w₀, fun p => ?_⟩
  rw [singularCohomologyB.evalLoop_map, ← hc]
  exact singularCohomologyB.evalLoop_congr _ _ (fun s => rfl) w₀

/-- For every `c` the disjoint union of `S¹ × Y` and a space `Z` carries a class of the first
cohomology that takes the value `c` on the loops around the circle factor of the first summand
and the value `0` on every loop of the second summand. -/
theorem exists_evalLoop_sum_circleFactorLoop_zero {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] (c : A) :
    ∃ w : singularCohomologyB ℤ ((Circle × Y) ⊕ Z) A 1,
      (∀ p : Y, singularCohomologyB.evalLoop ℤ A
        ((circleFactorLoop p).map continuous_inl) w = c) ∧
      ∀ (b : Z) (γ : Path b b),
        singularCohomologyB.evalLoop ℤ A (γ.map continuous_inr) w = 0 := by
  obtain ⟨w₀, -, hc, -⟩ := exists_kronecker_circle_eq ℤ c
  let f : C((Circle × Y) ⊕ Z, Circle) :=
    ⟨Sum.elim Prod.fst fun _ => Circle.exp 0, continuous_fst.sumElim continuous_const⟩
  refine ⟨singularCohomologyB.map ℤ A 1 f w₀, fun p => ?_, fun b γ => ?_⟩
  · rw [singularCohomologyB.evalLoop_map, ← hc]
    exact singularCohomologyB.evalLoop_congr _ _ (fun s => rfl) w₀
  · rw [singularCohomologyB.evalLoop_map]
    exact singularCohomologyB.evalLoop_eq_zero_of_forall_eq _ (fun s => rfl) w₀

/-- For all `c` and `c'` the disjoint union of `S¹ × Y` and `S¹ × Y'` carries a class of the
first cohomology that takes the value `c` on the loops around the circle factor of the first
summand and the value `c'` on the loops around the circle factor of the second summand. -/
theorem exists_evalLoop_sum_circleFactorLoop {Y Y' : Type} [TopologicalSpace Y]
    [TopologicalSpace Y'] (c c' : A) :
    ∃ w : singularCohomologyB ℤ ((Circle × Y) ⊕ (Circle × Y')) A 1,
      (∀ p : Y, singularCohomologyB.evalLoop ℤ A
        ((circleFactorLoop p).map continuous_inl) w = c) ∧
      ∀ p' : Y', singularCohomologyB.evalLoop ℤ A
        ((circleFactorLoop p').map continuous_inr) w = c' := by
  obtain ⟨w₀, -, hc, -⟩ := exists_kronecker_circle_eq ℤ c
  obtain ⟨w₁, -, hc', -⟩ := exists_kronecker_circle_eq ℤ c'
  let f : C((Circle × Y) ⊕ (Circle × Y'), Circle) :=
    ⟨Sum.elim Prod.fst fun _ => Circle.exp 0, continuous_fst.sumElim continuous_const⟩
  let g : C((Circle × Y) ⊕ (Circle × Y'), Circle) :=
    ⟨Sum.elim (fun _ => Circle.exp 0) Prod.fst, continuous_const.sumElim continuous_fst⟩
  refine ⟨singularCohomologyB.map ℤ A 1 f w₀ + singularCohomologyB.map ℤ A 1 g w₁,
    fun p => ?_, fun p' => ?_⟩
  · rw [map_add, singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map, ← hc,
      singularCohomologyB.evalLoop_eq_zero_of_forall_eq _ (fun s => rfl) w₁, add_zero]
    exact singularCohomologyB.evalLoop_congr _ _ (fun s => rfl) w₀
  · rw [map_add, singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map, ← hc',
      singularCohomologyB.evalLoop_eq_zero_of_forall_eq _ (fun s => rfl) w₀, zero_add]
    exact singularCohomologyB.evalLoop_congr _ _ (fun s => rfl) w₁

end AlgebraicTopology

namespace RibbonGraphB

/-- The product `S¹ × S²` is connected. -/
instance preconnectedSpace_circle_prod_sphere :
    PreconnectedSpace (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  infer_instance

end RibbonGraphB
