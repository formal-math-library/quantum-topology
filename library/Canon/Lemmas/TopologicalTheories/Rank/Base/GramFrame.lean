/-
Two classes in the frame of the base form.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Closed.Symmetry
import Canon.Lemmas.TopologicalFour.InfiniteRank.Base.CircleSignature
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Adjoint
import Mathlib.Analysis.Real.Sqrt

/-!
# The frame of the base form

Two twisted classes over `ℤ` with the intersection numbers `m κ (g + g⁻¹ - 2)`, `-2 κ` and `± κ`,
for a real `κ ≠ 0`, have real combinations whose matrix, on the chain times the sign of `κ`, is
the form of the base knot with parameter `m`.

## Main results

* `FarTopology.Rank.Base.exists_gramFrame`, `FarTopology.Rank.Base.exists_gramFrame_rat`.
-/

open AlgebraicTopology GroupRing TopologicalFour.InfiniteRank
open TopManifold.IsEquivariantL2Signature

noncomputable section

namespace FarTopology.Rank.Base

variable {W : Type} [TopologicalSpace W] {a : singularCochain W (Multiplicative ℤ) 1}

/-- **The frame.** -/
theorem exists_gramFrame (ha : IsGroupCocycle a) {z : singularChain W 4} {S : Set W}
    (hz : singularChainBoundary W 4 z ∈ singularChainsIn W S 3)
    {x y : singularCochain W (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hx : x ∈ equivariantCocycles a S) (hy : y ∈ equivariantCocycles a S) {κ : ℝ} (hκ : κ ≠ 0)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {m : ℕ} (hm : 1 ≤ m)
    (hyy : equivariantPairing a z y y = (κ : ℂ) • ((m : MonoidAlgebra ℂ (Multiplicative ℤ)) *
      (.single (Multiplicative.ofAdd 1) 1 + .single (Multiplicative.ofAdd 1)⁻¹ 1 - 2)))
    (hxx : equivariantPairing a z x x = (κ : ℂ) • (-2))
    (hxy : equivariantPairing a z x y = (κ : ℂ) • (σ : MonoidAlgebra ℂ (Multiplicative ℤ))) :
    ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      ∃ φ : Fin 2 → singularCochain W (MonoidAlgebra ℂ (Multiplicative ℤ)) 2,
        (∀ k, φ k ∈ equivariantCocycles a S) ∧
          Matrix.of (fun k l => equivariantPairing a (t • z) (φ k) (φ l)) =
            baseForm m (Multiplicative.ofAdd (1 : ℤ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hκm : (0 : ℝ) < |κ| * m := mul_pos (abs_pos.2 hκ) hm0
  obtain ⟨t, ht, htκ⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ (t : ℝ) * κ = |κ| := by
    rcases abs_choice κ with h | h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  set c : ℝ := (Real.sqrt (|κ| * m))⁻¹ with hc
  have hc2 : c ^ 2 * (|κ| * m) = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hκm.le, inv_mul_cancel₀ hκm.ne']
  have hcne : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hκm).ne'
  set e : ℝ := (c * |κ|)⁻¹ with he
  have hce : c * e * |κ| = 1 := by
    rw [mul_right_comm]
    exact mul_inv_cancel₀ (mul_ne_zero hcne (abs_pos.2 hκ).ne')
  -- the scalars as elements of the group algebra
  let C : ℂ →+* MonoidAlgebra ℂ (Multiplicative ℤ) := algebraMap ℂ _
  have hadj : ∀ r : ℝ, adjointElement (C r) = C r := fun r => by
    simp [C, MonoidAlgebra.coe_algebraMap]
  let V := Rho.twistedCocycles a S
  let Φ : ℝ → ℝ → V := fun u v =>
    MulOpposite.op (C u) • ⟨x, hx⟩ + MulOpposite.op (C v) • ⟨y, hy⟩
  have hΦ : ∀ u v u' v', equivariantPairing a (t • z) (Φ u v).1 (Φ u' v').1 =
      C (((t : ℝ) * κ * (u * u') : ℝ) : ℂ) * (-2) +
      C (((t : ℝ) * κ * ((u * v' + v * u') * σ) : ℝ) : ℂ) +
      C (((t : ℝ) * κ * (v * v' * m) : ℝ) : ℂ) *
        (.single (Multiplicative.ofAdd 1) 1 + .single (Multiplicative.ofAdd 1)⁻¹ 1 - 2) := by
    intro u v u' v'
    have hsmul : ∀ p q, equivariantPairing a (t • z) p q = t • equivariantPairing a z p q :=
      fun p q => map_zsmul (Finsupp.linearCombination ℤ _) t z
    have hyx : equivariantPairing a z y x =
        (κ : ℂ) • (σ : MonoidAlgebra ℂ (Multiplicative ℤ)) := by
      rw [Rho.equivariantPairing_symm ha hz hy hx, hxy, Algebra.smul_def,
        ← map_intCast C σ, ← map_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]
      exact hadj _
    rw [hsmul, zsmul_eq_mul]
    simp only [Φ, Submodule.coe_add, Submodule.coe_smul, equivariantPairing_eq_cupValue,
      cupValue_add_left, cupValue_smul_left, map_add, map_smul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, hadj]
    simp only [← equivariantPairing_eq_cupValue, hxx, hxy, hyx, hyy, Algebra.smul_def,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast,
      Complex.ofReal_natCast, map_mul, map_add, map_intCast, map_natCast, C]
    ring
  refine ⟨t, ht, fun k => (if k = 0 then Φ 0 c else Φ ((σ : ℝ) * e) e : V).1,
    fun k => Subtype.coe_prop _, ?_⟩
  have hσ2 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hee : e * e * |κ| = m := by
    have : e * e * |κ| * (c ^ 2 * (|κ| * m)) = m := by
      linear_combination (m : ℝ) * (c * e * |κ| + 1) * hce
    rwa [hc2, mul_one] at this
  have h00 : (t : ℝ) * κ * (c * c * m) = 1 := by rw [htκ, ← hc2]; ring
  have h01 : (t : ℝ) * κ * (c * ((σ : ℝ) * e) * σ) = 1 := by
    rw [htκ]
    linear_combination hce + c * e * |κ| * hσ2
  have h01' : (t : ℝ) * κ * (c * e * m) = m := by
    rw [htκ]
    linear_combination (m : ℝ) * hce
  have hu : (t : ℝ) * κ * ((σ : ℝ) * e * ((σ : ℝ) * e)) = m := by
    rw [htκ]
    linear_combination hee + e * e * |κ| * hσ2
  have hv : (t : ℝ) * κ * (((σ : ℝ) * e * e + e * ((σ : ℝ) * e)) * σ) = m + m := by
    rw [htκ]
    linear_combination 2 * hee + 2 * (e * e * |κ|) * hσ2
  have hw : (t : ℝ) * κ * (e * e * m) = (m * m : ℝ) := by
    rw [htκ]
    linear_combination (m : ℝ) * hee
  ext k l : 1
  fin_cases k <;> fin_cases l
  · show equivariantPairing a (t • z) (Φ 0 c).1 (Φ 0 c).1 = _
    rw [hΦ, h00]
    simp [baseForm]
  · show equivariantPairing a (t • z) (Φ 0 c).1 (Φ ((σ : ℝ) * e) e).1 = _
    rw [hΦ, show (t : ℝ) * κ * ((0 * e + c * ((σ : ℝ) * e)) * σ) = 1 by
      linear_combination h01, h01']
    simp [baseForm]
  · show equivariantPairing a (t • z) (Φ ((σ : ℝ) * e) e).1 (Φ 0 c).1 = _
    rw [hΦ, show (t : ℝ) * κ * (((σ : ℝ) * e * c + e * 0) * σ) = 1 by
      linear_combination h01, show (t : ℝ) * κ * (e * c * m) = m by linear_combination h01']
    simp [baseForm]
  · show equivariantPairing a (t • z) (Φ ((σ : ℝ) * e) e).1 (Φ ((σ : ℝ) * e) e).1 = _
    rw [hΦ, hu, hv, hw]
    simp [baseForm]
    ring

/-- The frame for a rational `κ`. -/
theorem exists_gramFrame_rat (ha : IsGroupCocycle a) {z : singularChain W 4} {S : Set W}
    (hz : singularChainBoundary W 4 z ∈ singularChainsIn W S 3)
    {x y : singularCochain W (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hx : x ∈ equivariantCocycles a S) (hy : y ∈ equivariantCocycles a S) {κ : ℚ} (hκ : κ ≠ 0)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {m : ℕ} (hm : 1 ≤ m)
    (hyy : equivariantPairing a z y y = (κ : ℂ) • ((m : MonoidAlgebra ℂ (Multiplicative ℤ)) *
      (.single (Multiplicative.ofAdd 1) 1 + .single (Multiplicative.ofAdd 1)⁻¹ 1 - 2)))
    (hxx : equivariantPairing a z x x = (κ : ℂ) • (-2))
    (hxy : equivariantPairing a z x y = (κ : ℂ) • (σ : MonoidAlgebra ℂ (Multiplicative ℤ))) :
    ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      ∃ φ : Fin 2 → singularCochain W (MonoidAlgebra ℂ (Multiplicative ℤ)) 2,
        (∀ k, φ k ∈ equivariantCocycles a S) ∧
          Matrix.of (fun k l => equivariantPairing a (t • z) (φ k) (φ l)) =
            baseForm m (Multiplicative.ofAdd (1 : ℤ)) :=
  exists_gramFrame ha hz hx hy (κ := (κ : ℝ)) (by exact_mod_cast hκ) hσ hm
    (by rw [hyy, Complex.ofReal_ratCast]) (by rw [hxx, Complex.ofReal_ratCast])
    (by rw [hxy, Complex.ofReal_ratCast])

end FarTopology.Rank.Base

end
