/-
Derivations of functions on superdomains are given by their values on the coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.HedgehogFibration.Derivatives
import Canon.Lemmas.Supergeometry.DomainMaps

/-!
# Derivations on superdomains

An even or odd derivation of the functions on a superdomain, along a homomorphism to the functions
on a supermanifold, is zero if it is zero on the coordinates.

## Main results

* `QuantisationTheory.BVBFV.derivation_eq_zero`
-/

open TopologicalSpace Supermanifold

noncomputable section

namespace QuantisationTheory.BVBFV

variable {p q m : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}

/-- The case of values in an exterior algebra. -/
theorem derivation_eq_zero_of_exterior
    {α τ : domainAlgebra p q V →ₐ[ℝ] ExteriorAlgebra ℝ (Fin m → ℝ)}
    {D : domainAlgebra p q V →ₗ[ℝ] ExteriorAlgebra ℝ (Fin m → ℝ)} (c : V)
    (hc : ∀ i, ExteriorAlgebra.algebraMapInv (α (smoothHom q (coordinate i))) = c.1 i)
    (hτ : ∀ f, τ (smoothHom q f) = α (smoothHom q f))
    (hD : ∀ a b, D (a * b) = D a * α b + τ a * D b)
    (hx : ∀ i, D (smoothHom q (coordinate i)) = 0)
    (hθ : ∀ j, D (grassmannHom V (ExteriorAlgebra.ι ℝ (Pi.single j 1))) = 0) : D = 0 := by
  have h1 (r : ℝ) : D (algebraMap ℝ _ r) = 0 := by
    have h := hD 1 1
    rw [mul_one, map_one α, map_one τ, mul_one, one_mul, left_eq_add] at h
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]
  have hw (w : ExteriorAlgebra ℝ (Fin q → ℝ)) : D (grassmannHom V w) = 0 := by
    induction w using ExteriorAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, h1]
    | ι v =>
      refine LinearMap.congr_fun (f := D ∘ₗ (grassmannHom V).toLinearMap ∘ₗ ExteriorAlgebra.ι ℝ)
        (g := 0) (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_) v
      exact hθ j
    | mul a b ha hb => rw [map_mul, hD, ha, hb, zero_mul, mul_zero, add_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  have hf (f : smoothFunctions V) : D (smoothHom q f) = 0 := by
    suffices key : ∀ (k : ℕ) (f : smoothFunctions V), D (smoothHom q f) ∈
        LinearMap.ker (ExteriorAlgebra.algebraMapInv (R := ℝ) (M := Fin m → ℝ)).toLinearMap ^ k *
          ⊤ by
      have := key (Module.finrank ℝ (Fin m → ℝ) + 1) f
      rwa [ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot, Submodule.bot_mul, Submodule.mem_bot]
        at this
    intro k
    induction k with
    | zero => exact fun f => by rw [pow_zero, one_mul]; trivial
    | succ k ih =>
      intro f
      obtain ⟨g, hg⟩ := exists_eq_add_sum f c
      have e : D (smoothHom q f) = ∑ i,
          (α (smoothHom q (coordinate i)) - algebraMap ℝ _ (c.1 i)) * D (smoothHom q (g i)) := by
        conv_lhs => rw [hg]
        simp only [map_add, map_sum, map_mul, map_sub, AlgHom.commutes, hD, h1, hx, hτ, zero_add,
          sub_zero, zero_mul]
      rw [e, pow_succ', mul_assoc]
      exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (by simp [hc]) (ih (g i))
  refine LinearMap.ext fun a => ?_
  induction a using domain_induction with
  | h f w => rw [hD, hf, hw, zero_mul, mul_zero, add_zero]; rfl
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]

variable {T : Supermanifold.{0}} {W : Opens (EuclideanSpace ℝ (Fin p))}

/-- **A derivation of the functions on a superdomain is zero if it is zero on the coordinates.** It
may be even or odd, and goes along a homomorphism to the functions on a supermanifold. -/
theorem derivation_eq_zero {U : Opens T.space} {V : Opens (superDomain p q W).space}
    {α τ : (superDomain p q W).functions V →ₐ[ℝ] T.functions U}
    {D : (superDomain p q W).functions V →ₗ[ℝ] T.functions U} {b : T.space → W}
    (hb : ∀ x ∈ U, b x ∈ V) (hα : ∀ i, ∀ x : U, T.evalAt x (α (evenCoordinate i)) = (b x).1 i)
    (hτ : τ = α ∨ τ = α.comp ((superDomain p q W).functions V).parity.toAlgHom)
    (hD : ∀ a b, D (a * b) = D a * α b + τ a * D b) (hx : ∀ i, D (evenCoordinate i) = 0)
    (hθ : ∀ j, D (oddCoordinate j) = 0) : D = 0 := by
  refine LinearMap.ext fun a => T.ext_chartEval fun x₀ x hx₀ hxU => ?_
  let e := T.chartEval x₀ hx₀ hxU
  have := derivation_eq_zero_of_exterior (V := openImage V) (α := e.comp α) (τ := e.comp τ)
    (D := e.toLinearMap ∘ₗ D) ⟨(b x).1, b x, hb x hxU, rfl⟩
    (fun i => (T.algebraMapInv_chartEval _ x₀ hx₀ hxU).trans (hα i ⟨x, hxU⟩))
    (fun f => congrArg e ?_) (fun a b => (congrArg e (hD a b)).trans ?_)
    (fun i => (congrArg e (hx i)).trans (map_zero e))
    fun j => (congrArg e (hθ j)).trans (map_zero e)
  · exact (LinearMap.congr_fun this a).trans (map_zero e).symm
  · obtain rfl | rfl := hτ
    · rfl
    · exact congrArg α (parity_smoothHom f)
  · exact (map_add e _ _).trans (congrArg₂ (· + ·) (map_mul e _ _) (map_mul e _ _))

end QuantisationTheory.BVBFV
