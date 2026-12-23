import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.GysinTheory
import Mathlib.Algebra.DirectSum.Module

/-!
# The polynomials in the classes of the coordinates

The sum of the cohomology groups of the classifying stack of a torus is a module over the
polynomials in the classes of the coordinates. It is free with the unit as a basis.

## Main results

* `StatementNotions.WebsterWilliamson.HasValues.bijective_apply`: the algebra behind the theorem.
* `WebsterWilliamson.QuotientStack.GysinTheory.bijective_apply`: the cohomology is free.
-/

open MvPolynomial DirectSum

universe w

namespace StatementNotions.WebsterWilliamson

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {κ : Type*} {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)] {v : ∀ n, (κ → ℤ) → E n →ₗ[R] R} {u : E 0}
  {m : κ → ∀ n, E n →ₗ[R] E (n + 1)}

/-- If the elements of a graded module are given by their values, and these are those of the
homogeneous polynomials, then the module is free over the polynomials, and the unit is a basis. -/
theorem HasValues.bijective_apply (hv : ∀ n, HasValues (v n) 1 (homogeneousSubmodule κ R n))
    (hu : ∀ ψ, v 0 ψ u = 1) (hm : ∀ ψ t n y, v (n + 1) ψ (m t n y) = ψ t * v n ψ y)
    {φ : MvPolynomial κ R →ₐ[R] Module.End R (⨁ n, E n)}
    (hφ : ∀ t n y, φ (X t) (lof R ℕ E n y) = lof R ℕ E (n + 1) (m t n y)) :
    Function.Bijective fun p ↦ φ p (lof R ℕ E 0 u) := by
  let e (ψ : κ → ℤ) : (⨁ n, E n) →ₗ[R] R := toModule R ℕ R fun n ↦ v n ψ
  have he (ψ n y) : e ψ (lof R ℕ E n y) = v n ψ y := toModule_lof ..
  have hX (ψ t z) : e ψ (φ (X t) z) = ψ t * e ψ z := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | of n y => exact (congrArg _ (hφ t n y)).trans ((he ..).trans ((hm ..).trans
        (congrArg _ (he ..).symm)))
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
  have key (ψ p) : e ψ (φ p (lof R ℕ E 0 u)) = eval (fun t ↦ (ψ t : R)) p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [← MvPolynomial.algebraMap_eq, he, hu]
    | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq, map_add]
    | mul_X p t hp => rw [mul_comm, map_mul, Module.End.mul_apply, hX, hp, map_mul, eval_X]
  refine ⟨fun p q hpq ↦ eq_of_eval_eq fun ψ ↦ ?_, fun z ↦ ?_⟩
  · rw [← key, ← key]
    exact congrArg (e ψ) hpq
  · let D : Submodule R (⨁ n, E n) :=
      LinearMap.range ((LinearMap.applyₗ (lof R ℕ E 0 u)).comp φ.toLinearMap)
    have hD (n y) : lof R ℕ E n y ∈ D := by
      obtain ⟨p, hp, hp'⟩ := (hv n).exists_eval y
      obtain ⟨y', hy'⟩ := exists_eq_eval (E := fun n ↦ D.comap (lof R ℕ E n)) (Ψ := Set.univ)
        (v := fun n ψ ↦ v n ψ ∘ₗ Submodule.subtype _) (u := ⟨u, 1, by simp⟩)
        (m := fun t n ↦ (m t n).restrict fun y ⟨p, hp⟩ ↦ ⟨X t * p, by
          simpa [← hφ] using congrArg (φ (X t)) hp⟩)
        (fun ψ _ ↦ hu ψ) (fun ψ _ t n y ↦ hm ψ t n _) hp
      obtain rfl : y = y' := sub_eq_zero.1 ((hv n).eq_zero _ fun ψ ↦ by
        rw [map_sub, hp', one_mul, sub_eq_zero]
        exact (hy' ψ trivial).symm)
      exact y'.2
    suffices z ∈ D from this
    induction z using DirectSum.induction_on with
    | zero => exact D.zero_mem
    | of n y => exact hD n y
    | add x y hx hy => exact D.add_mem hx hy

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.QuotientStack

open StatementNotions.WebsterWilliamson

/-- The cohomology of the classifying stack of a torus is free over the polynomials in the classes
of the coordinates, and the unit is a basis. -/
theorem GysinTheory.bijective_apply {k R : Type} [CommRing k] [CommRing R] [IsDomain R] [CharZero R]
    (G : GysinTheory.{w} k R) {S : QuotientStack k} {κ : Type} [Finite κ] {χ : κ → Character S}
    (h : IsFrame χ ∅) (x₀ : S.Points k) {b : ℤ} {E : ℕ → Type*} [∀ n, AddCommGroup (E n)]
    [∀ n, Module R (E n)] (e : ∀ n, G.Even S b n ≃ₗ[R] E n) {m : κ → ∀ n, E n →ₗ[R] E (n + 1)}
    (he : ∀ t n y, e (n + 1) (G.evenMul (χ t) n y) = m t n (e n y))
    {φ : MvPolynomial κ R →ₐ[R] Module.End R (⨁ n, E n)}
    (hφ : ∀ t n y, φ (X t) (lof R ℕ E n y) = lof R ℕ E (n + 1) (m t n y)) :
    Function.Bijective fun p ↦ φ p (lof R ℕ E 0 (e 0 (G.evenUnit S b))) := by
  have := Fintype.ofFinite κ
  refine HasValues.bijective_apply
    (v := fun n ψ ↦ G.value (b := b) h x₀ n ψ ∘ₗ (e n).symm.toLinearMap)
    (fun n ↦ (G.hasValues x₀ h n).comp_equiv _) (fun ψ ↦ ?_) (fun ψ t n y ↦ ?_) hφ
  · refine (congrArg (G.value (b := b) h x₀ 0 ψ) ((e 0).symm_apply_apply _)).trans ?_
    exact G.value_evenUnit h x₀ (by simp)
  · obtain ⟨y, rfl⟩ := (e n).surjective y
    rw [← he]
    refine (congrArg (G.value (b := b) h x₀ (n + 1) ψ) ((e _).symm_apply_apply _)).trans ?_
    refine (G.value_evenMul_coordinate h x₀ (by simp) t y).trans ?_
    exact congrArg (_ * G.value (b := b) h x₀ n ψ ·) ((e n).symm_apply_apply y).symm

end WebsterWilliamson.QuotientStack
