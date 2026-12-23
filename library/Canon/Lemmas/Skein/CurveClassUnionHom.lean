/-
Homomorphisms of skein algebras on the class of a system of disjoint simple closed curves.
-/
import Canon.Lemmas.Skein.CurveClassProduct
import Canon.Lemmas.Skein.ChebyshevFrobenius.Curve

/-!
# Homomorphisms of skein algebras on systems of curves

The class of a system of pairwise disjoint simple closed curves of a surface is the product of
the classes of the curves.  Hence a homomorphism between skein algebras of the surface which
multiplies the class of each curve of the system by a scalar multiplies the class of the system
by the product of the scalars.

## Main results

* `Skein.curveClass_iUnion_range_circle`: the class of a system of curves given on the circle.
* `Skein.SkeinAlgebra.map_curveClass_iUnion`: the value of a homomorphism on such a class.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

/-- In an algebra, the ordered product of the multiples `c i • x i` is the product of the
scalars times the ordered product of the `x i`. -/
theorem list_prod_ofFn_smul {R : Type*} {V : Type*} [CommSemiring R] [Semiring V] [Algebra R V] :
    ∀ {k : ℕ} (c : Fin k → R) (x : Fin k → V),
      (List.ofFn fun i => c i • x i).prod = (∏ i, c i) • (List.ofFn x).prod
  | 0, c, x => by simp
  | k + 1, c, x => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      list_prod_ofFn_smul, smul_mul_smul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R]

/-- The class of a system of pairwise disjoint simple closed curves in the interior of a
surface, each given on the circle, smooth and regular as a function of the angle, is the product
of the classes of the curves, in the order of their numbering. -/
theorem curveClass_iUnion_range_circle (A : Rˣ) {k : ℕ} (γ : Fin k → C(Circle, F))
    (hinj : ∀ i, Function.Injective (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ i (Circle.exp t))
    (hreg : ∀ i (t : ℝ), mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ i (Circle.exp t)) t ≠ 0)
    (hint : ∀ i z, I.IsInteriorPoint (γ i z)) :
    curveClass o R A (⋃ i, range (γ i)) =
      (List.ofFn fun i => curveClass o R A (range (γ i))).prod := by
  have h := fun i => circle_comp_exp_two_pi_mul (γ i) (hinj i) (hsm i) (hreg i)
  have hr : ∀ i, (range fun t : ℝ => γ i (Circle.exp (2 * Real.pi * t))) = range (γ i) :=
    fun i => (h i).2.2.2.2
  have key := curveClass_iUnion_range o R A (γ := fun i t => γ i (Circle.exp (2 * Real.pi * t)))
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1)
    (fun i j t t' e => by
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.1 (hd hne) ⟨_, rfl⟩ ⟨_, e.symm⟩
      subst hij
      exact ⟨rfl, (h i).2.2.2.1 t t' e⟩)
    (fun i t => hint i _)
  simp only [hr] at key
  exact key

/-- A homomorphism between two skein algebras of a surface which multiplies the class of each
curve of a system of pairwise disjoint simple closed curves by a scalar multiplies the class of
the system by the product of the scalars. -/
theorem SkeinAlgebra.map_curveClass_iUnion {A A' : Rˣ}
    (B : SkeinModule (thickenedOrientation o) R A →ₐ[R]
      SkeinModule (thickenedOrientation o) R A') {k : ℕ} (γ : Fin k → C(Circle, F))
    (hinj : ∀ i, Function.Injective (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ i (Circle.exp t))
    (hreg : ∀ i (t : ℝ), mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ i (Circle.exp t)) t ≠ 0)
    (hint : ∀ i z, I.IsInteriorPoint (γ i z)) (c : Fin k → R)
    (hc : ∀ i, B (curveClass o R A (range (γ i))) = c i • curveClass o R A' (range (γ i))) :
    B (curveClass o R A (⋃ i, range (γ i))) =
      (∏ i, c i) • curveClass o R A' (⋃ i, range (γ i)) := by
  rw [curveClass_iUnion_range_circle o R A γ hinj hd hsm hreg hint,
    curveClass_iUnion_range_circle o R A' γ hinj hd hsm hreg hint, map_list_prod, List.map_ofFn,
    ← list_prod_ofFn_smul]
  exact congrArg List.prod (congrArg List.ofFn (funext hc))

end Skein
