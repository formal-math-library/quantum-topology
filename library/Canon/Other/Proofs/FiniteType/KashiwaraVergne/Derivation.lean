import Canon.Other.Proofs.FiniteType.KashiwaraVergne.FreeLie
import Mathlib.Algebra.DualNumber

/-!
# Tangential derivations of free Lie series

A tangential derivation sends each variable `xᵢ` to a bracket `[xᵢ, aᵢ]`. We define its action on
non-commutative series, the tangential automorphism obtained by exponentiating it, its behaviour
under doubling, omitting and permuting variables, its divergence and the Jacobian cocycle.
-/

namespace Canon

noncomputable section

open GradedCompletion FreeSeries

/-- A tangential derivation of the completed free Lie algebra in `n` variables, given by the
tuple `a` of Lie series with `xᵢ ↦ [xᵢ, aᵢ]`, normalised so that `aᵢ` has no multiple of `xᵢ` in
its linear part, which makes the tuple unique.

-/
@[ext]
structure TangentialDerivation (R : Type*) [CommRing R] (n : ℕ) where
  /-- The Lie series `aᵢ` attached to the variable `xᵢ`. -/
  coord : Fin n → FreeSeries R (Fin n)
  coord_mem : ∀ i, coord i ∈ lieSeries R (Fin n)
  coeff_self : ∀ i, coeff [i] (coord i) = 0

/-- Evaluation of a non-commutative series at linear operators which raise the degree: the word
`i₁ … iₖ` becomes the composite of the operators `T i₁, …, T iₖ`, applied right to left. The
degree-`n` component of the result only sees the words of length at most `n`. -/
def evalOperators {R : Type*} [CommRing R] {Y X : Type*}
    (T : Y → Module.End R (FreeSeries R X)) (φ : FreeSeries R Y) :
    Module.End R (FreeSeries R X) where
  toFun s := seriesSum fun k => FreeAlgebra.lift R T (component k φ) s
  map_add' s t := GradedCompletion.ext fun n => by simp [seriesSum, Finset.sum_add_distrib]
  map_smul' r s := GradedCompletion.ext fun n => by simp [seriesSum, Finset.smul_sum]

/-- Evaluation of a power series in one variable at a linear operator which raises the degree. -/
def evalOperator {R : Type*} [CommRing R] {X : Type*} (D : Module.End R (FreeSeries R X))
    (f : PowerSeries R) : Module.End R (FreeSeries R X) where
  toFun s := seriesSum fun k => PowerSeries.coeff k f • (D ^ k) s
  map_add' s t := GradedCompletion.ext fun n => by simp [seriesSum, Finset.sum_add_distrib]
  map_smul' r s := GradedCompletion.ext fun n => by
    simp [seriesSum, Finset.smul_sum, smul_comm r]

namespace TangentialDerivation

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- The map of the free algebra into dual numbers of series given by
`xᵢ ↦ xᵢ + ε (xᵢ aᵢ - aᵢ xᵢ)`; its `ε`-part is the derivation. -/
def dualLift (u : TangentialDerivation R n) :
    FreeAlgebra R (Fin n) →ₐ[R] DualNumber (FreeSeries R (Fin n)) :=
  FreeAlgebra.lift R fun i =>
    TrivSqZeroExt.inl (var i) + TrivSqZeroExt.inr (var i * u.coord i - u.coord i * var i)

/-- The derivation of series determined by `xᵢ ↦ [xᵢ, aᵢ]`, extended by linearity, the Leibniz
rule and completion.

-/
def toEnd (u : TangentialDerivation R n) : Module.End R (FreeSeries R (Fin n)) where
  toFun s := seriesSum fun k => (u.dualLift (component k s)).snd
  map_add' s t := GradedCompletion.ext fun k => by simp [seriesSum, Finset.sum_add_distrib]
  map_smul' r s := GradedCompletion.ext fun k => by simp [seriesSum, Finset.smul_sum]

/-- The zero derivation. -/
instance : Zero (TangentialDerivation R n) :=
  ⟨⟨0, fun _ => zero_mem _, fun _ => map_zero _⟩⟩

/-- The derivation `t = (y, x)` in two variables.

-/
def exchange : TangentialDerivation R 2 where
  coord := ![var 1, var 0]
  coord_mem i := by fin_cases i <;> simp [var_mem_lieSeries]
  coeff_self i := by fin_cases i <;> simp [coeff_var]

/-- The substitution `xⱼ ↦ ∑ xₗ`, over the variables `l` with `f l = j`. -/
def mergeHom (f : Fin m → Option (Fin n)) : FreeAlgebra R (Fin n) →ₐ[R] FreeAlgebra R (Fin m) :=
  FreeAlgebra.lift R fun j => ∑ l with f l = some j, FreeAlgebra.ι R l

theorem mergeHom_mem (f : Fin m → Option (Fin n)) (k : ℕ) (a : FreeAlgebra R (Fin n))
    (ha : a ∈ freeGrading R (Fin n) k) : mergeHom f a ∈ freeGrading R (Fin m) k := by
  have h : (freeGrading R (Fin n) k).map (mergeHom f).toLinearMap ≤ freeGrading R (Fin m) k := by
    rw [freeGrading, freeGrading, Submodule.map_pow]
    gcongr
    rw [Submodule.map_span_le]
    rintro _ ⟨j, rfl⟩
    simp only [AlgHom.toLinearMap_apply, mergeHom, FreeAlgebra.lift_ι_apply]
    exact Submodule.sum_mem _ fun l _ => Submodule.subset_span ⟨l, rfl⟩
  exact h ⟨a, ha, rfl⟩

/-- The substitution of sums of variables for variables, on series. -/
def mergeSeries (f : Fin m → Option (Fin n)) :
    FreeSeries R (Fin n) →ₐ[R] FreeSeries R (Fin m) :=
  GradedCompletion.map (mergeHom f) (mergeHom_mem f)

attribute [local instance] LieRing.ofAssociativeRing in
theorem mergeSeries_mem (f : Fin m → Option (Fin n)) {a : FreeSeries R (Fin n)}
    (ha : a ∈ lieSeries R (Fin n)) : mergeSeries f a ∈ lieSeries R (Fin m) := by
  refine mem_lieSeries.mpr fun k => ?_
  rw [mergeSeries, component_map]
  have h := mem_lieSeries.mp ha k
  revert h
  generalize component k a = y
  intro h
  unfold lieWords at h ⊢
  induction h using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [mergeHom, FreeAlgebra.lift_ι_apply]
    exact sum_mem fun l _ => LieSubalgebra.subset_lieSpan ⟨l, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact LieSubalgebra.smul_mem _ r hx
  | lie x y _ _ hx hy =>
    rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]
    exact LieSubalgebra.lie_mem _ hx hy

theorem coeff_mergeSeries (f : Fin m → Option (Fin n)) (a : FreeSeries R (Fin n)) {i : Fin m}
    {j : Fin n} (h : f i = some j) : coeff [i] (mergeSeries f a) = coeff [j] a := by
  simp only [coeff, LinearMap.coe_mk, AddHom.coe_mk, mergeSeries, component_map,
    List.length_singleton]
  have h1 : component 1 a ∈ Submodule.span R (Set.range (FreeAlgebra.ι R (X := Fin n))) := by
    simpa [freeGrading] using component_mem 1 a
  revert h1
  generalize component 1 a = y
  intro h1
  simp only [FreeMonoid.ofList_singleton]
  induction h1 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [mergeHom, FreeAlgebra.lift_ι_apply, map_sum, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, coeff_ι, Finset.sum_congr rfl fun c _ => coeff_ι i c,
      Finset.sum_filter, Finset.sum_eq_single i (fun c _ hc => by simp [hc]) (by simp)]
    simp [h, eq_comm]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

/-- The simplicial and coproduct maps on tangential derivations. For a partial map `f` of the
variables, the variable `l` in `f ⁻¹ j` receives the series `aⱼ`, with each argument replaced by
the sum of the variables over it; variables where `f` is undefined receive zero. For example
`f = (1, 1, 2)` gives `u^{12,3}` and `f = (-, 1, 2)` gives `u^{2,3}`.

-/
def pullback (f : Fin m → Option (Fin n)) (u : TangentialDerivation R n) :
    TangentialDerivation R m where
  coord i := (f i).elim 0 fun j => mergeSeries f (u.coord j)
  coord_mem i := by
    cases f i with
    | none => exact zero_mem _
    | some j => exact mergeSeries_mem f (u.coord_mem j)
  coeff_self i := by
    cases h : f i with
    | none => exact map_zero _
    | some j => exact (coeff_mergeSeries f _ h).trans (u.coeff_self j)

/-- The series `∑ᵢ xᵢ ∂ᵢ aᵢ`, whose class of cyclic words is the divergence. -/
def divergenceSeries (u : TangentialDerivation R n) : FreeSeries R (Fin n) :=
  ∑ i, var i * rightDeriv i (u.coord i)

/-- The divergence `div u = ∑ᵢ tr (xᵢ (∂ᵢ aᵢ))` of a tangential derivation.

-/
def divergence (u : TangentialDerivation R n) : CyclicWords R (Fin n) :=
  CyclicWords.tr R (Fin n) u.divergenceSeries

variable [Algebra ℚ R]

/-- The power series `(exp X - 1) / X`. -/
def jacobianKernel (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.mk fun k => algebraMap ℚ R (1 / (Nat.factorial (k + 1) : ℚ))

/-- The tangential automorphism `exp u = ∑ uᵏ / k!` of the completed free algebra. It is given by
its values at the variables and extended as a continuous homomorphism of algebras.


-/
def exp (u : TangentialDerivation R n) : FreeSeries R (Fin n) →ₐ[R] FreeSeries R (Fin n) :=
  FreeSeries.subst (fun i => evalOperator u.toEnd (PowerSeries.exp R) (var i)) fun i => by
    simp [evalOperator, seriesSum, var]

/-- The value `j (exp u) = ((e^u - 1) / u) · div u` of the Jacobian cocycle on the tangential
automorphism `exp u`.

-/
def jacobian (u : TangentialDerivation R n) : CyclicWords R (Fin n) :=
  CyclicWords.tr R (Fin n)
    (evalOperator u.toEnd (jacobianKernel R) u.divergenceSeries)

end TangentialDerivation

end

end Canon
