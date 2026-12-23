/-
Cycles of a compact Riemann surface are homologous when they have the same period data.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.TopologicalRecursion.Proofs.PeriodClasses

/-!
# Homologous cycles and period data

The periods of the holomorphic forms on a compact Riemann surface determine the classes of cycles in
the first homology. So two symplectic bases of cycles are homologous exactly when they have the same
normalised forms and the same Riemann matrix.

## Main results

* `TopologicalRecursion.MarkingClasses.isPeriodData_iff_curveClass_eq`
-/

open AlgebraicTopology StableMappingClass.Moduli FurtherTheory
open StandardForms.Blanchfield (curveClass)
open scoped Manifold Real

noncomputable section

namespace TopologicalRecursion.MarkingClasses

/-- The numbers `m + τ n` determine the integral vectors `m` and `n`. -/
theorem eq_of_add_sum_eq {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : (τ.map Complex.im).PosDef)
    {m n p q : Fin g → ℤ}
    (h : ∀ j, (m j : ℂ) + ∑ k, τ j k * n k = p j + ∑ k, τ j k * q k) : m = p ∧ n = q := by
  have h1 : (τ.map Complex.im).mulVec (fun k => (n k : ℝ)) =
      (τ.map Complex.im).mulVec fun k => (q k : ℝ) := funext fun j => by
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (h j)
  have h2 : n = q := funext fun k => Int.cast_injective
    (congrFun (Matrix.mulVec_injective_of_isUnit hτ.isUnit h1) k)
  subst h2
  exact ⟨funext fun j => by exact_mod_cast add_right_cancel (h j), rfl⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [ConnectedSpace X]
  [CompactSpace X] {g : ℕ}

/-- The integral of a form over a cycle, through the classes of the cycles of a symplectic basis. -/
theorem exists_integralAlong_eq_sum {c : Fin g ⊕ Fin g → C(Circle, X)} {η : Fin g → X → ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsPeriodData (fun k t => c (.inl k) (Circle.exp (2 * π * t)))
      (fun k t => c (.inr k) (Circle.exp (2 * π * t))) η τ)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))} (hb : ∀ x, curveClass (c x) = b x)
    {a : C(Circle, X)} (ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun t => a (Circle.exp (2 * π * t)))
    (j : Fin g) :
    integralAlong (η j) (fun t => a (Circle.exp (2 * π * t))) =
      b.repr (curveClass a) (.inl j) + ∑ k, τ j k * b.repr (curveClass a) (.inr k) := by
  obtain ⟨P, hP⟩ := exists_periodHom (h.holomorphic j)
  have hA (k : Fin g) : P (b (.inl k)) = if j = k then 1 else 0 := by
    rw [← hb, hP _ (h.isMarking.contMDiff k).1, h.periodA]
  have hB (k : Fin g) : P (b (.inr k)) = τ j k := by
    rw [← hb, hP _ (h.isMarking.contMDiff k).2, h.periodB]
  rw [← hP _ ha]
  refine (congrArg P (b.sum_repr (curveClass a)).symm).trans ((_root_.map_sum P _ _).trans ?_)
  refine (Finset.sum_congr rfl fun x _ =>
    map_intCast_smul P ℤ ℂ (b.repr (curveClass a) x) (b x)).trans ?_
  rw [Fintype.sum_sum_type]
  simp [hA, hB, mul_comm]

/-- **Homologous cycles are those with the same period data**: let `c` be a symplectic basis of
cycles with the normalised forms `η` and the Riemann matrix `τ`.  Another one has these forms and
this matrix if and only if its cycles are homologous to those of `c`. -/
theorem isPeriodData_iff_curveClass_eq {c c' : Fin g ⊕ Fin g → C(Circle, X)} {η : Fin g → X → ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsPeriodData (fun k t => c (.inl k) (Circle.exp (2 * π * t)))
      (fun k t => c (.inr k) (Circle.exp (2 * π * t))) η τ)
    (h' : IsMarking (fun k t => c' (.inl k) (Circle.exp (2 * π * t)))
      (fun k t => c' (.inr k) (Circle.exp (2 * π * t)))) :
    IsPeriodData (fun k t => c' (.inl k) (Circle.exp (2 * π * t)))
        (fun k t => c' (.inr k) (Circle.exp (2 * π * t))) η τ ↔
      ∀ x, curveClass (c' x) = curveClass (c x) := by
  obtain ⟨o, ho⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation X
  obtain ⟨b, -, hb⟩ := exists_isSymplecticBasis_of_isMarking h.isMarking ho
  have hA (j k : Fin g) := exists_integralAlong_eq_sum h hb (h'.contMDiff k).1 j
  have hB (j k : Fin g) := exists_integralAlong_eq_sum h hb (h'.contMDiff k).2 j
  constructor
  · intro hp x
    have hτ := (Marking.isSymm_and_posDef h).2
    refine (b.ext_elem fun y => ?_ : curveClass (c' x) = b x).trans (hb x).symm
    obtain k | k := x
    · have key := eq_of_add_sum_eq hτ (p := Pi.single k 1) (q := 0) fun j => by
        rw [← hA j k, hp.periodA]
        simp [Pi.single_apply]
      obtain i | i := y
      · simpa [Finsupp.single_apply, Pi.single_apply, eq_comm] using congrFun key.1 i
      · simpa using congrFun key.2 i
    · have key := eq_of_add_sum_eq hτ (p := 0) (q := Pi.single k 1) fun j => by
        rw [← hB j k, hp.periodB]
        simp [Pi.single_apply]
      obtain i | i := y
      · simpa using congrFun key.1 i
      · simpa [Finsupp.single_apply, Pi.single_apply, eq_comm] using congrFun key.2 i
  · intro hx
    refine ⟨h', h.holomorphic, fun j k => (hA j k).trans ?_, fun j k => (hB j k).trans ?_⟩
    · rw [hx, hb, Module.Basis.repr_self]
      simp [Finsupp.single_apply, eq_comm]
    · rw [hx, hb, Module.Basis.repr_self]
      simp [Finsupp.single_apply]

end TopologicalRecursion.MarkingClasses
