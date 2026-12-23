/-
Subdivisions of lifted simplices and their labels.
-/
import Canon.Lemmas.Triangulation.UniversalChains.Lifts

/-!
# Subdivided lifts as chains of tuples

A family of lifts of the simplices sends chains of lifted simplices to chains of tuples of points
of the convex set, by the vertices of an iterated subdivision. It is a chain map, and labelling
gives back every lifted simplex once the subdivision is fine: the labelled chain lies over the
simplex, and its boundary fixes the coefficient.

* `TriangulationB.liftSubdiv`: the subdivided lifts.
* `TriangulationB.liftSubdiv_universalBoundary`: it is a chain map.
* `TriangulationB.exists_forall_labelChain_liftSubdiv_single`: labelling inverts it.
-/

open Finsupp TupleComplex SingularSubdivision

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {x₀ : X}
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
  (L : ∀ n, T.Simplex n → FundamentalGroup X x₀ → C(Splx n, C))

/-- The subdivided lifts as chains of tuples of points. -/
noncomputable def liftSubdiv (j n : ℕ) :
    (T.Simplex n → MonoidAlgebra ℤ (FundamentalGroup X x₀)) →ₗ[ℤ] Chain C (n + 1) :=
  ∑ s, (Finsupp.linearCombination ℤ fun g =>
    TupleComplex.map (L n s g) (n + 1) (vertexSubdiv j n)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap ∘ₗ LinearMap.proj s

omit [NormedSpace ℝ E] in
/-- The subdivided lift of a multiple of a lifted simplex. -/
theorem liftSubdiv_single (j n : ℕ) [DecidableEq (T.Simplex n)] (s : T.Simplex n)
    (g : FundamentalGroup X x₀) (a : ℤ) :
    T.liftSubdiv L j n (Pi.single s (MonoidAlgebra.single g a)) =
      a • TupleComplex.map (L n s g) (n + 1) (vertexSubdiv j n) := by
  simp only [liftSubdiv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single s (fun q _ hq => by rw [Pi.single_eq_of_ne hq]; simp)
    (fun h => absurd (Finset.mem_univ s) h), Pi.single_eq_same]
  exact linearCombination_single ℤ a g

variable {L}

omit [NormedSpace ℝ E] in
/-- The subdivided lifts commute with the boundaries. -/
theorem liftSubdiv_universalBoundary
    (hL : ∀ n (s : T.Simplex (n + 1)) g (k : Fin (n + 2)), (L (n + 1) s g).comp (face n k) =
      L n (s.face k) (T.edgeLoop γ (s.vertex 0) ((s.face k).vertex 0) * g))
    (j n : ℕ) (x : T.Simplex (n + 1) → MonoidAlgebra ℤ (FundamentalGroup X x₀)) :
    T.liftSubdiv L j n ((T.universalBoundary γ n).mulVec x) =
      bdry C (n + 1) (T.liftSubdiv L j (n + 1) x) := by
  classical
  rw [T.eq_sum_smul_single x]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun g _ => ?_
  congr 1
  rw [universalBoundary_mulVec_single, liftSubdiv_single, one_smul, ← map_bdry,
    bdry_vertexSubdiv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, liftSubdiv_single, one_smul]
  congr 1
  rw [← hL n s g i, TupleComplex.map, TupleComplex.map, TupleComplex.map,
    Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    ← Finsupp.mapDomain_comp]
  rfl

omit [NormedSpace ℝ E] in
/-- A subdivided lift of chains of degree zero keeps the augmentation. -/
theorem bdry_liftSubdiv_zero (j : ℕ)
    (x : T.Simplex 0 → MonoidAlgebra ℤ (FundamentalGroup X x₀)) :
    bdry C 0 (T.liftSubdiv L j 0 x) = single Fin.elim0 (∑ s, augmentation x₀ (x s)) := by
  classical
  conv_lhs => rw [T.eq_sum_smul_single x]
  simp only [map_sum, map_smul, liftSubdiv_single, one_smul, vertexSubdiv_zero_right, map_single,
    bdry_single, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero]
  rw [Finsupp.single_finsetSum]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single (x s), Finsupp.sum, map_sum,
    Finsupp.single_finsetSum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [augmentation_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact congrArg (single · _) (Subsingleton.elim _ _)

variable {f : C(C, X)} {hC : Convex ℝ C} {c₀ : C} {hf : f c₀ = x₀}

variable (hrange : ∀ n s g t, f (L n s g t) = Simplex.toSingular s t)
  (hface : ∀ n (s : T.Simplex (n + 1)) g (k : Fin (n + 2)), (L (n + 1) s g).comp (face n k) =
      L n (s.face k) (T.edgeLoop γ (s.vertex 0) ((s.face k).vertex 0) * g))
  (hzero : ∀ (s : T.Simplex 0) g,
    T.pointLabel f hC c₀ hf γ (L 0 s g (stdSimplex.vertex 0)) = (s.vertex 0, g))

include hrange hface hzero in
/-- **Labelling inverts fine subdivided lifts.** -/
theorem exists_forall_labelChain_liftSubdiv_single (n : ℕ) [DecidableEq (T.Simplex n)]
    (s : T.Simplex n) (g : FundamentalGroup X x₀) :
    ∃ j₀, ∀ j ≥ j₀, T.labelChain f hC c₀ hf γ n
      (T.liftSubdiv L j n (Pi.single s (MonoidAlgebra.single g (1 : ℤ)))) =
        Pi.single s (MonoidAlgebra.single g (1 : ℤ)) := by
  have := simplyConnectedSpace_of_convex hC c₀
  have hlab : T.coverLabel f c₀ hf γ = T.pointLabel f hC c₀ hf γ :=
    funext (T.coverLabel_eq_pointLabel γ f hC c₀ hf)
  obtain ⟨j₀, hj₀⟩ := T.exists_forall_subdivLabel_single f c₀ hf γ hrange hface
    (fun s g => by rw [hlab]; exact hzero s g) n s g
  refine ⟨j₀, fun j hj => Eq.trans ?_ (hj₀ j hj)⟩
  rw [subdivLabel_single, liftSubdiv_single, one_smul, hlab, labelChain, LinearMap.comp_apply,
    TupleComplex.map, TupleComplex.map, TupleComplex.map, Finsupp.lmapDomain_apply,
    Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  rfl

end TriangulationB
