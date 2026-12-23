import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The trivial colour acts trivially

The functions on the complement of a point `x` of a curve are the sections over it of the trivial
bundle.  Let `Λ` be a complement, over an algebra `R`, of a coordinate subspace `L` of the Laurent
series at `x`, and let it be closed under products and under the functions.  Then `Λ` contains `1`:
by the resolution of the derivative the element `s` of `Λ` congruent to `1` modulo `L` is orthogonal
to all `b df`, and so is `1`, so `s - 1` is a function with a principal part it cannot have.

## Main results

* `SatakeTheory.CoarseFunctor.one_mem_of_mul_mem`: the complement contains `1`.
-/

open Matrix LaurentSeries Function

namespace SatakeTheory.CoarseFunctor

variable {R : Type*} [CommRing R]

/-- The derivative of a Laurent series with mapped coefficients. -/
theorem derivative_map {k : Type*} [CommRing k] (φ : k →+* R) (f : k⸨X⸩) :
    derivative R (f.map φ) = (derivative k f).map φ := by
  ext m
  have h := derivative_iterate_coeff (R := R) 1 (f.map φ) m
  have h' := derivative_iterate_coeff (R := k) 1 f m
  rw [iterate_one] at h h'
  rw [HahnSeries.map_coeff, h, h', HahnSeries.map_coeff, map_zsmul]

/-- The pairing of mapped series with series over an algebra. -/
theorem coeff_map_mul_map {k : Type*} [CommRing k] [Algebra k R] (φ : R →ₗ[k] k) (x : R⸨X⸩)
    (y : k⸨X⸩) (c : ℤ) :
    (x.map φ * y).coeff c = φ ((x * y.map (algebraMap k R)).coeff c) := by
  rw [coeff_mul_eq_finsum, coeff_mul_eq_finsum]
  refine Eq.trans (finsum_congr fun b => ?_)
    (φ.toAddMonoidHom.map_finsum (hasFiniteSupport_coeff_mul x _ c)).symm
  rw [HahnSeries.map_coeff, HahnSeries.map_coeff, LinearMap.toAddMonoidHom_coe,
    mul_comm (x.coeff _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- **The trivial colour acts trivially.**  `A` are the expansions of the functions on the punctured
curve, `L` the series with exponents in `J`.  A complement `Λ` of `L` over an algebra `R` that is
closed under products with itself and with `A` contains one. -/
theorem one_mem_of_mul_mem {k : Type*} [Field k] [Algebra k R] {A : Set k⸨X⸩}
    {J : Set ℤ} {M : ℤ} (hJ : ∀ m, M ≤ m → m ∈ J) (hJ' : ∀ m ∈ J, -M ≤ m)
    (hres : ∀ b ∈ A, ∀ f ∈ A, (b * derivative k f).coeff (-1) = 0)
    (hdual : ∀ l : k⸨X⸩, (∀ m ∉ J, l.coeff m = 0) →
      (∀ b ∈ A, ∀ f ∈ A, (l * (b * derivative k f)).coeff (-1) = 0) → l = 0)
    {Λ : Submodule R R⸨X⸩} (hΛ : ∀ w : R⸨X⸩, ∃ v ∈ Λ, ∀ m ∉ J, v.coeff m = w.coeff m)
    (hΛ₀ : ∀ v ∈ Λ, (∀ m ∉ J, v.coeff m = 0) → v = 0) (hmul : ∀ v ∈ Λ, ∀ w ∈ Λ, v * w ∈ Λ)
    (hA : ∀ f ∈ A, ∀ v ∈ Λ, f.map (algebraMap k R) * v ∈ Λ) : (1 : R⸨X⸩) ∈ Λ := by
  obtain ⟨s, hs, hs1⟩ := hΛ 1
  -- the complement as a space of vectors with one entry
  let Λ₁ : Submodule R (Unit → R⸨X⸩) := Λ.comap (LinearMap.proj ())
  let Λ' : Submodule R (Unit → R⸨X⸩) :=
    { carrier := {ψ | ∀ v ∈ Λ₁, (v ⬝ᵥ ψ).coeff (-1) = 0}
      add_mem' := fun {ψ ψ'} h h' v hv => by
        rw [dotProduct_add, HahnSeries.coeff_add, h v hv, h' v hv, add_zero]
      zero_mem' := fun v _ => by simp
      smul_mem' := fun r ψ h v hv => by
        have := h (r • v) (Λ₁.smul_mem r hv)
        rw [← this]
        simp only [dotProduct, Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, mul_left_comm,
          mul_assoc] }
  have key : ∀ b ∈ A, ∀ f ∈ A,
      (s * (b * derivative k f).map (algebraMap k R)).coeff (-1) = 0 := fun b hb f hf => by
    obtain ⟨m, v, ψ, hv, hψ, e⟩ := exists_sum_vecMulVec_eq_derivative (n := Unit) (J := fun _ => J)
      (Λ := Λ₁) (Λ' := Λ') (fun _ => hJ) (fun _ => hJ')
      (fun w => by
        obtain ⟨v, hv, h⟩ := hΛ (w ())
        exact ⟨fun _ => v, hv, fun _ => h⟩)
      (fun w => exists_orthogonal_of_complement (Λ := Λ₁) (fun _ => hJ) (fun w => by
        obtain ⟨v, hv, h⟩ := hΛ (w ())
        exact ⟨fun _ => v, hv, fun _ => h⟩)
        (fun v hv h => funext fun _ => hΛ₀ _ hv (h ())) w)
      (fun v hv ψ hψ => hψ v hv) (fun v hv => hA f hf _ hv)
    have e' := congrFun (congrFun e ()) ()
    rw [derivative_map, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.sum_apply] at e'
    have hb' : (b * derivative k f).map (algebraMap k R) =
        b.map (algebraMap k R) * (derivative k f).map (algebraMap k R) :=
      HahnSeries.map_mul (algebraMap k R : k →ₙ+* R)
    rw [hb', ← e', Finset.mul_sum, Finset.mul_sum, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h := hψ a (fun _ => b.map (algebraMap k R) * (s * v a ())) (hA b hb _ (hmul s hs _ (hv a)))
    simpa [dotProduct, vecMulVec_apply, mul_assoc, mul_left_comm] using h
  have hsub : ∀ l : R⸨X⸩, (∀ m ∉ J, l.coeff m = 0) →
      (∀ b ∈ A, ∀ f ∈ A, (l * (b * derivative k f).map (algebraMap k R)).coeff (-1) = 0) →
      l = 0 := fun l hl h => by
    ext m
    rw [HahnSeries.coeff_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro φ
    have h0 := hdual (l.map φ) (fun m hm => by rw [HahnSeries.map_coeff, hl m hm, map_zero])
      fun b hb f hf => by rw [coeff_map_mul_map, h b hb f hf, map_zero]
    simpa using congrArg (fun z : k⸨X⸩ => z.coeff m) h0
  have h1 : s - 1 = 0 := hsub _ (fun m hm => by
    rw [HahnSeries.coeff_sub, hs1 m hm, sub_self]) fun b hb f hf => by
      rw [sub_mul, HahnSeries.coeff_sub, key b hb f hf, one_mul, HahnSeries.map_coeff,
        hres b hb f hf, map_zero, sub_self]
  rwa [sub_eq_zero.1 h1] at hs

end SatakeTheory.CoarseFunctor
