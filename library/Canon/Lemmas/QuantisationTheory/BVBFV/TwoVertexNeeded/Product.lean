/-
The integrand of the graphs with a triple edge.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Graphs
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Hidden

/-!
# The integrand of the graphs with a triple edge

Of the product of the factors of a graph only the coefficient `dt` has positive degree; the rest is
the product of the values of the boundary fields and of the propagators, which sees nothing but
the order of the two bulk points.

## Main definitions

* `QuantisationTheory.BVBFV.TwoVertexNeeded.endsValue`: the product of the boundary fields.
* `QuantisationTheory.BVBFV.TwoVertexNeeded.stepValue`: that of the propagators.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexNeeded.wedgeValue_valueList`: **the integrand.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexNeeded

open _root_.BVBFV Manifold IntervalForms IntervalModel IntervalPropagator IntervalBoundary

section Wedge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Factors of degree zero behind a factor multiply. -/
theorem wedgeValue_cons_scalars {J : Type*} (a : HomForm V) (g : J → V [⋀^Fin 0]→L[ℝ] ℝ)
    (L : List J) {N : ℕ} (w : Fin N → V) :
    wedgeValue (a :: L.map fun j => (⟨0, g j⟩ : HomForm V)) w =
      (L.map fun j => g j ![]).prod * wedgeValue [a] w := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.map_cons, wedgeValue_swap, Nat.mul_zero, pow_zero, one_mul, wedgeValue_cons_scalar, ih,
      List.map_cons, List.prod_cons, mul_assoc]

/-- The product of one covector. -/
theorem wedgeValue_covector (a : V [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin 1 → V) :
    wedgeValue [(⟨1, a⟩ : HomForm V)] w = a w := by
  rw [wedgeValue_cons _ [] (d := 0) (N := 1) rfl rfl]
  have : ∀ σ : Equiv.Perm (Fin (1 + 0)), σ = 1 := fun σ =>
    Equiv.ext fun i => Subsingleton.elim (α := Fin 1) _ _
  rw [Fintype.sum_eq_single 1 fun σ h => absurd (this σ) h]
  simp only [wedgeValue_nil, if_true, mul_one, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_mul, Equiv.Perm.sign_one, Units.val_one, Int.cast_one]
  exact congrArg a (funext fun i => congrArg w (Subsingleton.elim _ _))

end Wedge

/-- The vertex with coefficient `dt`. -/
def lengthVertex : Bool → Fin 2
  | true => 1
  | false => 0

/-- The vertex with the constant coefficient. -/
def constantVertex : Bool → Fin 2
  | true => 0
  | false => 1

/-- The product of the boundary fields at two ends. -/
def endsValue (y : Fin 2 → space.N) : ℝ :=
  endFun 1 0 (y 0) ![] * endFun 0 1 (y 1) ![]

/-- The product of the propagators at two bulk points. -/
def stepValue (o : Bool) (z : Fin 2 × Fin 2) (x : Fin 2 → space.M) : ℝ :=
  if z = (0, 0) then (if coord (x (lengthVertex o)) < coord (x (constantVertex o)) then 1 else 0)
  else 0

/-- The value of the propagator at two points. -/
def step (p q : space.M) : ℝ :=
  if coord q < coord p then 1 else 0

/-- Where an insertion stands: a bulk vertex, or an end, `true` the left one. -/
def shape {τ : Fin 2 → interaction.Monomial} : Insertion τ → Fin 2 ⊕ Bool
  | Sum.inl g => Sum.inl g.1
  | Sum.inr g => Sum.inr (g.1 == ⟨0, Nat.two_pos⟩)

/-- The point of a shape. -/
def shapePoint (x : Fin 2 → space.M) : Fin 2 ⊕ Bool → space.M
  | Sum.inl v => x v
  | Sum.inr true => (show space.M from (0 : unitInterval))
  | Sum.inr false => (show space.M from (1 : unitInterval))

/-- An edge goes between the vertices, from the left end or from the right one. -/
theorem shape_data : ∀ (o : Bool) (z : Fin 2 × Fin 2) (h : Insertion (choice o z)),
    h.field.isLeft = true →
      (directed true h = true ∧ shape h = Sum.inl (constantVertex o) ∧
        shape (partner h) = Sum.inl (lengthVertex o)) ∨
      (directed false h = true ∧ shape h = Sum.inl (lengthVertex o) ∧
        shape (partner h) = Sum.inl (constantVertex o)) ∨
      (directed true h = false ∧ directed false h = false ∧
        ((∃ v, shape h = Sum.inl v ∧ shape (partner h) = Sum.inr true) ∨
          ∃ v, shape h = Sum.inr false ∧ shape (partner h) = Sum.inl v)) := by
  decide +kernel

/-- No edge has both directions. -/
theorem directed_exclusive : ∀ (o : Bool) (z : Fin 2 × Fin 2) (h : Insertion (choice o z)),
    directed false h = true → directed true h = false := by
  decide +kernel

/-- The point of an insertion when the boundary points are the two ends. -/
theorem point_eq_shapePoint {τ : Fin 2 → interaction.Monomial} (h : Insertion τ)
    (x : Fin 2 → space.M) (y : Fin 2 → space.N) {a b : EuclideanSpace ℝ (Fin 0)}
    (hy0 : y 0 = Sum.inl a) (hy1 : y 1 = Sum.inr b) : h.point x y = shapePoint x (shape h) := by
  rcases h with g | ⟨c, p⟩
  · rfl
  · rcases (show ∀ c : Fin (boundaryCount data ends),
      c = ⟨0, Nat.two_pos⟩ ∨ c = ⟨1, Nat.one_lt_two⟩ by decide) c with rfl | rfl
    · show data.incl (y (0 : Fin 2)) = _
      rw [hy0]
      rfl
    · show data.incl (y (1 : Fin 2)) = _
      rw [hy1]
      rfl

/-- The product of the propagators of a graph. -/
theorem prod_steps (o : Bool) (z : Fin 2 × Fin 2) (x : Fin 2 → space.M)
    (hx : ∀ v, 0 < coord (x v) ∧ coord (x v) < 1) (y : Fin 2 → space.N)
    {a b : EuclideanSpace ℝ (Fin 0)} (hy0 : y 0 = Sum.inl a) (hy1 : y 1 = Sum.inr b) :
    (((insertionList interaction data (choice o z) ends).filter
        (HalfEdge.hasFactor (graph (choice o z)))).map fun h =>
      step (h.point x y) ((partner h).point x y)).prod = stepValue o z x := by
  set L := (insertionList interaction data (choice o z) ends).filter
    (HalfEdge.hasFactor (graph (choice o z)))
  have hleft : ∀ h : Insertion (choice o z), h ∈ L → h.field.isLeft = true := fun h hh => by
    have := (List.mem_filter.1 hh).2
    revert this
    rw [HalfEdge.hasFactor, graph]
    rcases h.field with i | i <;> simp
  have hmem : ∀ (d : Bool) (h : Insertion (choice o z)), directed d h = true → h ∈ L :=
    fun d h hd => by
      refine List.mem_filter.2 ⟨mem_insertionList h, ?_⟩
      have := (Bool.and_eq_true_iff.1 hd).1
      rw [HalfEdge.hasFactor, graph]
      revert this
      rcases h.field with i | i <;> simp
  set F : ℝ := if coord (x (lengthVertex o)) < coord (x (constantVertex o)) then 1 else 0 with hF
  set B : ℝ := if coord (x (constantVertex o)) < coord (x (lengthVertex o)) then 1 else 0 with hB
  have hval : ∀ h : Insertion (choice o z), h ∈ L →
      step (h.point x y) ((partner h).point x y) =
      if directed true h then F else if directed false h then B else 1 := by
    intro h hh
    rw [point_eq_shapePoint h x y hy0 hy1, point_eq_shapePoint (partner h) x y hy0 hy1]
    rcases shape_data o z h (hleft h hh) with ⟨hd, e1, e2⟩ | ⟨hd, e1, e2⟩ | ⟨hd, hd', he⟩
    · rw [e1, e2, if_pos hd]
      exact if_congr Iff.rfl rfl rfl
    · rw [e1, e2, if_neg (Bool.eq_false_iff.1 (directed_exclusive o z h hd)), if_pos hd]
      exact if_congr Iff.rfl rfl rfl
    · rw [hd, hd', if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      rcases he with ⟨v, e1, e2⟩ | ⟨v, e1, e2⟩
      · rw [e1, e2]
        simp [step, coord, shapePoint, (hx v).1]
      · rw [e1, e2]
        simp [step, coord, shapePoint, (hx v).2]
  rw [List.map_congr_left hval]
  obtain ⟨⟨h₁, hd₁⟩, hback⟩ := directed_data o z
  by_cases hz : z = (0, 0)
  · have hno : ∀ h : Insertion (choice o z), directed false h = false := fun h =>
      Bool.eq_false_iff.2 fun hd => hback.1 ⟨h, hd⟩ hz
    rw [stepValue, if_pos hz]
    simp only [hno, Bool.false_eq_true, if_false]
    by_cases hlt : coord (x (lengthVertex o)) < coord (x (constantVertex o))
    · rw [show F = 1 from if_pos hlt]
      simp [hlt]
    · rw [if_neg hlt, List.prod_eq_zero_iff, List.mem_map]
      exact ⟨h₁, hmem true h₁ hd₁, by rw [if_pos hd₁]; exact if_neg hlt⟩
  · obtain ⟨h₂, hd₂⟩ := hback.2 hz
    rw [stepValue, if_neg hz, List.prod_eq_zero_iff, List.mem_map]
    by_cases hlt : coord (x (lengthVertex o)) < coord (x (constantVertex o))
    · refine ⟨h₂, hmem false h₂ hd₂, ?_⟩
      rw [if_neg (Bool.eq_false_iff.1 (directed_exclusive o z h₂ hd₂)), if_pos hd₂]
      exact if_neg hlt.le.not_gt
    · exact ⟨h₁, hmem true h₁ hd₁, by rw [if_pos hd₁]; exact if_neg hlt⟩

/-- The coefficient `dt` at its vertex. -/
def lengthFactor (o : Bool) (z : Fin 2 × Fin 2) (x : Fin 2 → space.M) :
    ConfigurationVector 0 2 (boundaryCount data ends) [⋀^Fin 1]→L[ℝ] ℝ :=
  (show EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin 1]→L[ℝ] ℝ from
    coefficient (some z) (x (lengthVertex o))).compContinuousLinearMap
      (bulkProjection 0 (lengthVertex o))

/-- The factors of degree zero: the boundary fields and the propagators. -/
def scalarFactor {τ : Fin 2 → interaction.Monomial} (x : Fin 2 → space.M) (y : Fin 2 → space.N) :
    Fin 2 ⊕ Insertion τ → ConfigurationVector 0 2 (boundaryCount data ends) [⋀^Fin 0]→L[ℝ] ℝ
  | Sum.inl b => (show EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ from
      if b = 0 then endFun 1 0 (y b) else endFun 0 1 (y b)).compContinuousLinearMap
        (boundaryProjection 0 (show Fin (boundaryCount data ends) from b))
  | Sum.inr h => (show (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1)))
        [⋀^Fin 0]→L[ℝ] ℝ from data.eta (h.point x y, (partner h).point x y)).compContinuousLinearMap
      ((h.pointDeriv y).prod ((partner h).pointDeriv y))

/-- The value of a propagator of degree zero. -/
theorem eta_apply (p q : space.M)
    (v : Fin 0 → TangentSpace ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) (p, q)) :
    data.eta (p, q) v = step p q := by
  show stepAffine 0 0 0 ((show unitInterval from p), (show unitInterval from q)) = step p q
  simp only [stepAffine, zero_mul, add_zero]
  exact if_congr Iff.rfl rfl rfl

/-- The factors of degree zero in a list: the boundary fields, then the propagators. -/
def scalarList (o : Bool) (z : Fin 2 × Fin 2) : List (Fin 2 ⊕ Insertion (choice o z)) :=
  Sum.inl 0 :: Sum.inl 1 :: ((insertionList interaction data (choice o z) ends).filter
    (HalfEdge.hasFactor (graph (choice o z)))).map Sum.inr

/-- The constant coefficient at its vertex. -/
def constantFactor (o : Bool) :
    ConfigurationVector 0 2 (boundaryCount data ends) [⋀^Fin 0]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (0 + 1))) (Fin 0)
    (1 : ℝ)).compContinuousLinearMap (bulkProjection 0 (constantVertex o))

/-- The factors of a graph in their order. -/
theorem valueList_eq (o : Bool) (z : Fin 2 × Fin 2) (x : Fin 2 → space.M) (y : Fin 2 → space.N) :
    valueList data (graphPointFactors (graph (choice o z))) x y =
      cond o
        ((⟨0, constantFactor o⟩ : HomForm (ConfigurationVector 0 2 (boundaryCount data ends))) ::
          ⟨1, lengthFactor o z x⟩ :: (scalarList o z).map fun j => ⟨0, scalarFactor x y j⟩)
        (⟨1, lengthFactor o z x⟩ :: ⟨0, constantFactor o⟩ ::
          (scalarList o z).map fun j => ⟨0, scalarFactor x y j⟩) := by
  have hlist : valueList data (graphPointFactors (graph (choice o z))) x y =
      (graphSlots interaction data (choice o z) ends (graph (choice o z))).map
        (slotHom (graph (choice o z)) x y) :=
    map_value_graphPointFactors (graph (choice o z)) x y
  have hslots : graphSlots interaction data (choice o z) ends (graph (choice o z)) =
      Sum.inl (Sum.inl 0) :: Sum.inl (Sum.inl 1) ::
        Sum.inl (Sum.inr ⟨0, Nat.two_pos⟩) :: Sum.inl (Sum.inr ⟨1, Nat.one_lt_two⟩) ::
          ((insertionList interaction data (choice o z) ends).filter
            (HalfEdge.hasFactor (graph (choice o z)))).map Sum.inr := rfl
  rw [hlist, hslots]
  cases o <;> simp only [scalarList, List.map_cons, List.map_map, cond_true, cond_false,
    List.cons.injEq] <;> exact ⟨rfl, rfl, rfl, rfl, List.map_congr_left fun h _ => rfl⟩

/-- **The integrand of a graph** is the product of the boundary fields, the propagators and the
coefficient `dt`. -/
theorem wedgeValue_valueList (o : Bool) (z : Fin 2 × Fin 2) (x : Fin 2 → space.M)
    (hx : ∀ v, 0 < coord (x v) ∧ coord (x v) < 1) (y : Fin 2 → space.N) {N : ℕ}
    (w : Fin N → ConfigurationVector 0 2 (boundaryCount data ends)) :
    wedgeValue (valueList data (graphPointFactors (graph (choice o z))) x y) w =
      endsValue y * stepValue o z x *
        wedgeValue [(⟨1, lengthFactor o z x⟩ :
          HomForm (ConfigurationVector 0 2 (boundaryCount data ends)))] w := by
  set L := (insertionList interaction data (choice o z) ends).filter
    (HalfEdge.hasFactor (graph (choice o z))) with hL
  have hone : constantFactor o ![] = 1 := rfl
  have hvalue : wedgeValue (valueList data (graphPointFactors (graph (choice o z))) x y) w =
      wedgeValue ((⟨1, lengthFactor o z x⟩ :
          HomForm (ConfigurationVector 0 2 (boundaryCount data ends))) ::
        (scalarList o z).map fun j => ⟨0, scalarFactor x y j⟩) w := by
    rw [valueList_eq]
    cases o
    · simp only [cond_false]
      rw [wedgeValue_swap, wedgeValue_cons_scalar, hone, Nat.mul_zero, pow_zero, one_mul, one_mul]
    · simp only [cond_true]
      rw [wedgeValue_cons_scalar, hone, one_mul]
  rw [hvalue, wedgeValue_cons_scalars]
  refine congrArg (· * _) ?_
  simp only [scalarList, ← hL, List.map_cons, List.map_map, List.prod_cons, Function.comp_def]
  by_cases hy : ∃ a b, y 0 = Sum.inl a ∧ y 1 = Sum.inr b
  · obtain ⟨a, b, hy0, hy1⟩ := hy
    have hedges : (L.map fun h => scalarFactor x y (Sum.inr h) ![]).prod = stepValue o z x := by
      rw [← prod_steps o z x hx y hy0 hy1]
      exact congrArg List.prod (List.map_congr_left fun h _ => eta_apply
        (h.point x (show Fin (boundaryCount data ends) → space.N from y))
        ((partner h).point x (show Fin (boundaryCount data ends) → space.N from y))
        (((h.pointDeriv (show Fin (boundaryCount data ends) → space.N from y)).prod
          ((partner h).pointDeriv (show Fin (boundaryCount data ends) → space.N from y))) ∘ ![]))
    rw [hedges, ← mul_assoc]
    rfl
  · have hzero : endsValue y = 0 := by
      rcases hy0 : y 0 with a | a
      · rcases hy1 : y 1 with b | b
        · simp [endsValue, hy1, endFun]
        · exact absurd ⟨a, b, hy0, hy1⟩ hy
      · simp [endsValue, hy0, endFun]
    rw [hzero, zero_mul, ← mul_assoc]
    exact mul_eq_zero_of_left hzero _

end QuantisationTheory.BVBFV.TwoVertexNeeded

end
