/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.OblomkovRozansky.Space
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Coordinates on the configuration spaces

The regular functions on `𝒳_ℓ = 𝔤 × (G × 𝔫)^ℓ` are the polynomial ring in the entries of `X`, of
the `g_k` and of the `Y_k` above the diagonal, localised at the product of the determinants of the
`g_k`.

## Main results

* `OblomkovRozansky.coordinateHom_injective`: the coordinates are independent.
* `OblomkovRozansky.isLocalization_configRing`: the localisation.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-- The coordinates of `𝒳_ℓ`: the entries of `X`, of the `g_k` and of the strict upper part of the
`Y_k`. -/
abbrev ConfigVar (n ℓ : ℕ) : Type :=
  (Fin n × Fin n) ⊕ (Fin ℓ × Fin n × Fin n) ⊕ {p : Fin ℓ × Fin n × Fin n // p.2.1 < p.2.2}

/-- The value of a coordinate at a point. -/
def coordValue : ConfigVar n ℓ → ConfigPoint n ℓ → ℂ
  | .inl p, z => z.X p.1 p.2
  | .inr (.inl p), z => (z.g p.1).val p.2.1 p.2.2
  | .inr (.inr p), z => z.Y p.1.1 p.1.2.1 p.1.2.2

theorem coordValue_mem (v : ConfigVar n ℓ) : coordValue v ∈ configRing n ℓ := by
  rcases v with p | p | p
  · exact X_mem_configRing p.1 p.2
  · exact g_mem_configRing p.1 p.2.1 p.2.2
  · exact Y_mem_configRing p.1.1 p.1.2.1 p.1.2.2

/-- The evaluation of polynomials in the coordinates. -/
def coordinateHom (n ℓ : ℕ) : MvPolynomial (ConfigVar n ℓ) ℂ →ₐ[ℂ] configRing n ℓ :=
  aeval fun v => ⟨coordValue v, coordValue_mem v⟩

theorem coordinateHom_apply (p : MvPolynomial (ConfigVar n ℓ) ℂ) (z : ConfigPoint n ℓ) :
    (coordinateHom n ℓ p).1 z = eval (fun v => coordValue v z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [coordinateHom, Pi.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, eval_mul, ← hp, eval_X]
    simp [coordinateHom]

theorem det_g_ne_zero (z : ConfigPoint n ℓ) (k : Fin ℓ) : (z.g k).val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (z.g k).isUnit).ne_zero

/-- The matrix of coordinates of `g_k`. -/
def gMatrix (k : Fin ℓ) : Matrix (Fin n) (Fin n) (MvPolynomial (ConfigVar n ℓ) ℂ) :=
  .of fun i j => MvPolynomial.X (.inr (.inl (k, i, j)))

/-- The product of the determinants of the `g_k`. -/
def detProduct (n ℓ : ℕ) : MvPolynomial (ConfigVar n ℓ) ℂ :=
  ∏ k, (gMatrix k).det

theorem eval_gMatrix_det (x : ConfigVar n ℓ → ℂ) (k : Fin ℓ) :
    eval x (gMatrix k).det = (Matrix.of fun i j => x (.inr (.inl (k, i, j)))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [gMatrix]

theorem coordinateHom_detProduct (z : ConfigPoint n ℓ) :
    (coordinateHom n ℓ (detProduct n ℓ)).1 z = ∏ k, (z.g k).val.det := by
  rw [coordinateHom_apply, detProduct, map_prod]
  exact Finset.prod_congr rfl fun k _ => eval_gMatrix_det _ k

theorem detProduct_ne_zero (n ℓ : ℕ) : detProduct n ℓ ≠ 0 := fun h => by
  have := coordinateHom_detProduct (n := n) (ℓ := ℓ) ⟨0, 1, 0, fun _ _ _ _ => rfl⟩
  rw [h, map_zero] at this
  simp at this

/-- Values of the coordinates with invertible determinants are those of a point. -/
theorem exists_point_of_eval_ne_zero {x : ConfigVar n ℓ → ℂ}
    (h : eval x (detProduct n ℓ) ≠ 0) : ∃ z : ConfigPoint n ℓ, (fun v => coordValue v z) = x := by
  have hk : ∀ k, (Matrix.of fun i j => x (.inr (.inl (k, i, j)))).det ≠ 0 := fun k hk0 => by
    refine h ?_
    rw [detProduct, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) ((eval_gMatrix_det x k).trans hk0)
  refine ⟨{ X := .of fun i j => x (.inl (i, j))
            g := fun k => GeneralLinearGroup.mkOfDetNeZero _ (hk k)
            Y := fun k => .of fun i j => if h : i < j then x (.inr (.inr ⟨(k, i, j), h⟩)) else 0
            Y_strict := fun k i j h => by simp [h.not_gt] }, funext fun v => ?_⟩
  rcases v with p | p | ⟨p, hp⟩
  · rfl
  · rfl
  · simp [coordValue, hp]

/-- The coordinates are algebraically independent on `𝒳_ℓ`. -/
theorem coordinateHom_injective (n ℓ : ℕ) : Function.Injective (coordinateHom n ℓ) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h : detProduct n ℓ * p = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, map_zero]
    by_cases hD : eval x (detProduct n ℓ) = 0
    · rw [hD, zero_mul]
    · obtain ⟨z, hx⟩ := exists_point_of_eval_ne_zero hD
      have := coordinateHom_apply p z
      rw [hp, hx] at this
      rw [← this]
      exact mul_zero _
  exact (mul_eq_zero.1 h).resolve_left (detProduct_ne_zero n ℓ)

/-- Every regular function is a polynomial in the coordinates divided by a power of the product of
the determinants. -/
theorem exists_mul_detProduct_pow (a : configRing n ℓ) : ∃ (k : ℕ) (p : MvPolynomial _ ℂ),
    a * coordinateHom n ℓ (detProduct n ℓ) ^ k = coordinateHom n ℓ p := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
    · exact ⟨0, .X (.inl q), by simp [coordinateHom]; rfl⟩
    · exact ⟨0, .X (.inr (.inl q)), by simp [coordinateHom]; rfl⟩
    · refine ⟨1, ∏ j ∈ Finset.univ.erase k, (gMatrix j).det, Subtype.ext (funext fun z => ?_)⟩
      rw [pow_one, coordinateHom_apply, map_prod]
      show ((z.g k).val.det)⁻¹ * (coordinateHom n ℓ (detProduct n ℓ)).1 z = _
      rw [coordinateHom_detProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← mul_assoc,
        inv_mul_cancel₀ (det_g_ne_zero z k), one_mul]
      exact Finset.prod_congr rfl fun j _ => (eval_gMatrix_det (fun v => coordValue v z) j).symm
    · by_cases h : q.2.1 < q.2.2
      · exact ⟨0, .X (.inr (.inr ⟨q, h⟩)), by simp [coordinateHom]; rfl⟩
      · refine ⟨0, 0, Subtype.ext (funext fun z => ?_)⟩
        simp [z.Y_strict q.1 q.2.1 q.2.2 (not_lt.1 h)]
  | algebraMap c => exact ⟨0, C c, Subtype.ext (funext fun z => by simp)⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨k, p, hp⟩ := ihx
    obtain ⟨l, q, hq⟩ := ihy
    refine ⟨k + l, p * detProduct n ℓ ^ l + q * detProduct n ℓ ^ k, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hq]
    ext z
    simp [pow_add]
    ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨k, p, hp⟩ := ihx
    obtain ⟨l, q, hq⟩ := ihy
    refine ⟨k + l, p * q, ?_⟩
    rw [map_mul, ← hp, ← hq]
    ext z
    simp [pow_add]
    ring

/-- The coordinate polynomials act on the regular functions through evaluation. -/
abbrev coordinateAlgebra (n ℓ : ℕ) : Algebra (MvPolynomial (ConfigVar n ℓ) ℂ) (configRing n ℓ) :=
  (coordinateHom n ℓ).toRingHom.toAlgebra

attribute [local instance] coordinateAlgebra

/-- The regular functions on `𝒳_ℓ` are the localisation of the polynomial ring at the product of
the determinants. -/
theorem isLocalization_configRing (n ℓ : ℕ) :
    IsLocalization.Away (detProduct n ℓ) (configRing n ℓ) := by
  have hunit : IsUnit (coordinateHom n ℓ (detProduct n ℓ)) := by
    refine IsUnit.of_mul_eq_one (⟨fun z => ∏ k, ((z.g k).val.det)⁻¹, ?_⟩ : configRing n ℓ)
      (Subtype.ext (funext fun z => ?_))
    · convert Subalgebra.prod_mem (configRing n ℓ) (t := Finset.univ)
        fun k _ => detInv_mem_configRing k using 1
      funext z
      rw [Finset.prod_apply]
    · show (coordinateHom n ℓ (detProduct n ℓ)).1 z * ∏ k, ((z.g k).val.det)⁻¹ = 1
      rw [coordinateHom_detProduct, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k _ => mul_inv_cancel₀ (det_g_ne_zero z k)
  refine ⟨fun ⟨y, k, hk⟩ => ?_, fun a => ?_, fun {x y} h => ⟨1, by
    rw [Submonoid.coe_one, one_mul, one_mul]
    exact coordinateHom_injective n ℓ h⟩⟩
  · subst hk
    exact (map_pow (coordinateHom n ℓ) _ k).symm ▸ hunit.pow k
  · obtain ⟨k, p, hp⟩ := exists_mul_detProduct_pow a
    exact ⟨⟨p, ⟨detProduct n ℓ ^ k, k, rfl⟩⟩, by
      rw [RingHom.algebraMap_toAlgebra]
      simpa using hp⟩

end OblomkovRozansky
