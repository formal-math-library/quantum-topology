import Canon.Other.Proofs.FiniteType.DrinfeldKohno
import Canon.Other.Proofs.FiniteType.FreeSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Truncations of graded completions as algebras of operators

A completion whose pieces are finitely generated acts on itself modulo degree `n`, so the series
modulo degree `n` form an algebra of operators on a finite-dimensional normed space. There the
series without constant term become nilpotent, the exponential becomes that of analysis and
substitution into a non-commutative series becomes a finite sum.
-/

noncomputable section

namespace Canon

open Finset GradedCompletion

/-- The pieces of the algebra of horizontal chord diagrams are finitely generated. -/
instance HorizontalChordAlgebra.finite_degree {R : Type*} [CommRing R] {m : ℕ} (n : ℕ) :
    Module.Finite R (HorizontalChordAlgebra.degree R m n) :=
  Module.Finite.iff_fg.2 (Submodule.FG.pow (Submodule.fg_span (Set.finite_range _)) n)

namespace GradedCompletion

section Truncated

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜] {B : Type*} [Ring B] [Algebra R B] {n : ℕ}
  {π : gradedCompletion 𝒜 →ₐ[R] B} (hπ : ∀ z, z ∈ degreeGE n → π z = 0)

include hπ

/-- A map that kills degree `n` sees only the components of degree below `n`. -/
theorem map_eq_map_of_component_eq {x y : gradedCompletion 𝒜}
    (h : ∀ j < n, component j x = component j y) : π x = π y :=
  sub_eq_zero.1 (by rw [← map_sub]; exact hπ _ fun j hj => by rw [map_sub, h j hj, sub_self])

/-- The series without constant term have nilpotent image. -/
theorem map_degreeGE_one_pow_eq_bot :
    ((degreeGE 1 : Submodule R (gradedCompletion 𝒜)).map π.toLinearMap) ^ n = ⊥ := by
  have h : ∀ k, (degreeGE 1 : Submodule R (gradedCompletion 𝒜)) ^ k ≤ degreeGE k := by
    intro k
    induction k with
    | zero => exact fun x _ j hj => absurd hj j.not_lt_zero
    | succ k ih =>
      rw [pow_succ, Submodule.mul_le]
      exact fun x hx y hy => mul_mem_degreeGE (ih hx) hy
  rw [← Submodule.map_pow, eq_bot_iff, Submodule.map_le_iff_le_comap]
  exact fun x hx => hπ x (h n hx)

theorem map_pow_eq_zero {x : gradedCompletion 𝒜} (hx : component 0 x = 0) : π x ^ n = 0 := by
  rw [← map_pow]
  exact hπ _ (pow_mem_degreeGE hx n)

/-- Evaluation of a power series becomes a finite sum. -/
theorem map_evalSeries_eq_sum {x : gradedCompletion 𝒜} (hx : component 0 x = 0)
    (f : PowerSeries R) :
    π (evalSeries x hx f) = ∑ k ∈ range n, PowerSeries.coeff k f • π x ^ k := by
  simp only [← map_pow, ← map_smul, ← map_sum]
  refine map_eq_map_of_component_eq hπ fun j hj => ?_
  rw [component_evalSeries, map_sum]
  simp only [map_smul]
  refine sum_subset (range_subset_range.2 hj) fun k _ hk => ?_
  rw [pow_mem_degreeGE hx k j (by simp only [mem_range] at hk; omega), smul_zero]

/-- Substitution into a series in non-commuting variables becomes a finite sum over words. -/
theorem map_subst_eq_sum {X : Type*} [Fintype X] (v : X → gradedCompletion 𝒜)
    (hv : ∀ i, component 0 (v i) = 0) (Φ : FreeSeries R X) :
    π (FreeSeries.subst v hv Φ) = ∑ k ∈ range n, ∑ f : Fin k → X,
      FreeSeries.coeff (List.ofFn f) Φ • (List.ofFn fun i => π (v (f i))).prod := by
  have hl : ∀ l : List X, FreeAlgebra.lift R v (FreeSeries.wordProd l) = (l.map v).prod ∧
      (l.map v).prod ∈ degreeGE l.length := fun l => by
    constructor
    · simp [FreeSeries.wordProd, map_list_prod, Function.comp_def]
    · induction l with
      | nil => exact fun j hj => absurd hj j.not_lt_zero
      | cons a l ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
        exact mul_mem_degreeGE (mem_degreeGE_one.2 (hv a)) ih
  have key : ∀ k, FreeAlgebra.lift R v (component k Φ) = ∑ f : Fin k → X,
      FreeSeries.coeff (List.ofFn f) Φ • (List.ofFn fun i => v (f i)).prod := fun k => by
    rw [FreeSeries.component_eq_sum, map_sum]
    simp [(hl _).1, List.map_ofFn, Function.comp_def]
  calc π (FreeSeries.subst v hv Φ)
      = π (∑ k ∈ range n, FreeAlgebra.lift R v (component k Φ)) := by
        refine map_eq_map_of_component_eq hπ fun j hj => ?_
        rw [FreeSeries.subst, component_extend, map_sum]
        refine sum_subset (range_subset_range.2 hj) fun k _ hk => ?_
        rw [key, map_sum]
        refine sum_eq_zero fun f _ => ?_
        rw [map_smul, show (List.ofFn fun i => v (f i)) = (List.ofFn f).map v by
            simp [List.map_ofFn, Function.comp_def],
          (hl (List.ofFn f)).2 j (by simp only [mem_range] at hk; simp; omega), smul_zero]
    _ = _ := by simp [key, map_list_prod, List.map_ofFn, Function.comp_def]

end Truncated

section Operators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {A : Type*} [Ring A]
  [Algebra 𝕜 A] {𝒜 : ℕ → Submodule 𝕜 A} [SetLike.GradedMonoid 𝒜]
  [∀ i, Module.Finite 𝕜 (𝒜 i)]

variable (𝒜) in
/-- The series modulo degree `n` act faithfully on a finite-dimensional normed space. -/
theorem exists_truncation (n : ℕ) :
    ∃ (N : ℕ) (π : gradedCompletion 𝒜 →ₐ[𝕜] ((Fin N → 𝕜) →L[𝕜] (Fin N → 𝕜))),
      ∀ x y, π x = π y ↔ ∀ j < n, component j x = component j y := by
  let D : Submodule 𝕜 (gradedCompletion 𝒜) := degreeGE n
  let F : gradedCompletion 𝒜 →ₗ[𝕜] (i : Fin n) → 𝒜 i :=
    LinearMap.pi fun i => (component (i : ℕ)).codRestrict _ (component_mem _)
  have hF : LinearMap.ker F = D := by
    ext x
    constructor
    · exact fun hx j hj => congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 hx) ⟨j, hj⟩)
    · exact fun hx => LinearMap.mem_ker.2 (funext fun i => Subtype.ext (hx i i.2))
  have : FiniteDimensional 𝕜 (gradedCompletion 𝒜 ⧸ D) :=
    FiniteDimensional.of_injective (D.liftQ F hF.ge)
      (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hF.le))
  have hD : ∀ x, D ≤ D.comap (LinearMap.mulLeft 𝕜 x) := fun x y hy => by
    have hx : x ∈ degreeGE (R := 𝕜) (𝒜 := 𝒜) 0 := fun j hj => absurd hj j.not_lt_zero
    simpa [D] using mul_mem_degreeGE hx hy
  let act : gradedCompletion 𝒜 →ₐ[𝕜] Module.End 𝕜 (gradedCompletion 𝒜 ⧸ D) :=
    AlgHom.ofLinearMap
      { toFun := fun x => D.mapQ D (LinearMap.mulLeft 𝕜 x) (hD x)
        map_add' := fun x y => Submodule.linearMap_qext _ (LinearMap.ext fun z => by simp [add_mul])
        map_smul' := fun r x => Submodule.linearMap_qext _ (LinearMap.ext fun z => by simp) }
      (Submodule.linearMap_qext _ (LinearMap.ext fun z => by simp))
      (fun x y => Submodule.linearMap_qext _ (LinearMap.ext fun z => by simp))
  let e := (Module.finBasis 𝕜 (gradedCompletion 𝒜 ⧸ D)).equivFun
  refine ⟨_, ((Module.End.toContinuousLinearMap _).toAlgHom).comp
    ((e.conjAlgEquiv 𝕜).toAlgHom.comp act), fun x y => ?_⟩
  show Module.End.toContinuousLinearMap _ (e.conjAlgEquiv 𝕜 (act x)) =
    Module.End.toContinuousLinearMap _ (e.conjAlgEquiv 𝕜 (act y)) ↔ _
  rw [(Module.End.toContinuousLinearMap _).injective.eq_iff,
    (e.conjAlgEquiv 𝕜).injective.eq_iff]
  constructor
  · intro h j hj
    have h1 := LinearMap.congr_fun h (Submodule.Quotient.mk 1)
    simp only [act, AlgHom.ofLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.mapQ_apply, LinearMap.mulLeft_apply, mul_one] at h1
    exact sub_eq_zero.1 (by rw [← map_sub]; exact (Submodule.Quotient.eq D).1 h1 j hj)
  · intro h
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    simp only [act, AlgHom.ofLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.mulLeft_apply]
    refine (Submodule.Quotient.eq D).2 ?_
    rw [← sub_mul]
    have hz : z ∈ degreeGE (R := 𝕜) (𝒜 := 𝒜) 0 := fun j hj => absurd hj j.not_lt_zero
    exact mul_mem_degreeGE (i := n) (fun j hj => by rw [map_sub, h j hj, sub_self]) hz

end Operators

section Exponential

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] {n : ℕ}

/-- The exponential of a series becomes the exponential of the normed algebra. -/
theorem map_exp {π : gradedCompletion 𝒜 →ₐ[ℂ] B} (hπ : ∀ z, z ∈ degreeGE n → π z = 0)
    {x : gradedCompletion 𝒜} (hx : component 0 x = 0) :
    π (GradedCompletion.exp x hx) = NormedSpace.exp (π x) := by
  rw [GradedCompletion.exp, map_evalSeries_eq_sum hπ hx, NormedSpace.exp_eq_tsum ℂ]
  beta_reduce
  rw [tsum_eq_sum (s := range n) fun k hk => ?_]
  · refine sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_exp]
    simp
  · simp only [mem_range, not_lt] at hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, map_pow_eq_zero hπ hx, zero_mul, smul_zero]

end Exponential

end GradedCompletion

end Canon

end
