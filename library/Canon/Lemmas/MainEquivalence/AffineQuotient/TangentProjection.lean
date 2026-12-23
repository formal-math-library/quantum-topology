import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# The tangent space of a point in coordinates

Functions `x` on an affine scheme over a field take the tangent space of a point to a space of
vectors. The points near the given one, over an algebra with an ideal of square zero, have
coordinates in this space, and every vector in it with entries in the ideal occurs.

## Main results

* `MainEquivalence.exists_tangentProjection`: a projection to this space of vectors.
-/

open scoped Matrix

namespace MainEquivalence

variable {k H N : Type*} [Field k] [CommRing H] [Algebra k H] [Fintype N]

/-- **The tangent space of a point** in coordinates `x`: a projection of vectors whose image are the
differences of the point and the points near it. -/
theorem exists_tangentProjection.{w} (ε : H →ₐ[k] k) (x : N → H) :
    ∃ P : Matrix N N k, ∀ {B : Type w} [CommRing B] [Algebra k B] {I : Ideal B}, I ^ 2 = ⊥ →
      (∀ c : H →ₐ[k] B, (∀ h, c h - algebraMap k B (ε h) ∈ I) →
        P.map (algebraMap k B) *ᵥ (fun p => c (x p) - algebraMap k B (ε (x p))) =
          fun p => c (x p) - algebraMap k B (ε (x p))) ∧
      ∀ z : N → B, (∀ p, z p ∈ I) → ∃ c : H →ₐ[k] B, (∀ h, c h - algebraMap k B (ε h) ∈ I) ∧
        (fun p => c (x p) - algebraMap k B (ε (x p))) = P.map (algebraMap k B) *ᵥ z := by
  let m : Ideal H := RingHom.ker ε
  let y (h : H) : H := h - algebraMap k H (ε h)
  have hy (h) : y h ∈ m := by simp [m, y, RingHom.mem_ker]
  let u : H →ₐ[k] H ⧸ m ^ 2 := Ideal.Quotient.mkₐ k _
  let q : (N → k) →ₗ[k] H ⧸ m ^ 2 := Fintype.linearCombination k fun p => u (y (x p))
  obtain ⟨s, hs⟩ : ∃ s : (H ⧸ m ^ 2) →ₗ[k] (N → k), ∀ a, q (s (q a)) = q a := by
    obtain ⟨r, hr⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
    obtain ⟨s, hs⟩ := r.exists_extend
    refine ⟨s, fun a => ?_⟩
    have h₁ := LinearMap.congr_fun hs (q.rangeRestrict a)
    have h₂ := congrArg Subtype.val (LinearMap.congr_fun hr (q.rangeRestrict a))
    exact (congrArg q h₁).trans h₂
  classical
  have hs' (p) : q (s (u (y (x p)))) = u (y (x p)) := by
    have h := hs (Pi.single p 1)
    simpa [q, Fintype.linearCombination_apply_single] using h
  refine ⟨.of fun p r => s (u (y (x p))) r, fun {B _ _ I} hI => ?_⟩
  have hI' {a b : B} (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
    rw [pow_two] at hI
    exact Ideal.mem_bot.1 (hI ▸ Ideal.mul_mem_mul ha hb)
  refine ⟨fun c hc => funext fun p => ?_, fun z hz => ?_⟩
  · have hc' (h : H) (hh : h ∈ m ^ 2) : c h = 0 := by
      have : m ^ 2 ≤ RingHom.ker c := pow_two m ▸ Ideal.mul_le.2 fun a ha b hb => by
        have ha' : ε a = 0 := ha
        have hb' : ε b = 0 := hb
        simpa [RingHom.mem_ker] using hI' (by simpa [ha'] using hc a) (by simpa [hb'] using hc b)
      exact this hh
    let c' : H ⧸ m ^ 2 →ₐ[k] B := Ideal.Quotient.liftₐ _ c hc'
    have hu (h : H) : c' (u (y h)) = c h - algebraMap k B (ε h) := by
      refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
      simp [y]
    refine Eq.trans ?_ ((congrArg c' (hs' p)).trans (hu _))
    simp [q, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, hu, Algebra.smul_def]
  · let D : H ⧸ m ^ 2 →ₗ[k] B := Fintype.linearCombination k z ∘ₗ s
    have hD (w) : D w ∈ I := by
      simp only [D, LinearMap.comp_apply, Fintype.linearCombination_apply]
      exact sum_mem fun p _ => Algebra.smul_def (s w p) (z p) ▸ I.mul_mem_left _ (hz p)
    let y' : H →ₗ[k] H := LinearMap.id - (Algebra.linearMap k H ∘ₗ ε.toLinearMap)
    let f : H →ₗ[k] B := Algebra.linearMap k B ∘ₗ ε.toLinearMap + D ∘ₗ u.toLinearMap ∘ₗ y'
    have hf (h) : f h = algebraMap k B (ε h) + D (u (y h)) := rfl
    let c : H →ₐ[k] B := .ofLinearMap f (by simp [hf, y]) fun a b => by
      have h₁ : u (y (a * b)) = ε a • u (y b) + ε b • u (y a) := by
        have h₂ : u (y a * y b) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (pow_two m ▸ Ideal.mul_mem_mul (hy a) (hy b))
        have h₃ : y (a * b) = y a * y b + ε a • y b + ε b • y a := by
          simp only [y, map_mul, Algebra.smul_def]
          ring
        rw [h₃, map_add, map_add, h₂, zero_add, map_smul, map_smul]
      have h₄ := hI' (hD (u (y a))) (hD (u (y b)))
      rw [hf, hf, hf, h₁, map_add, map_smul, map_smul, map_mul, map_mul, Algebra.smul_def,
        Algebra.smul_def]
      linear_combination -h₄
    have hc (h) : c h - algebraMap k B (ε h) = D (u (y h)) := add_sub_cancel_left _ _
    refine ⟨c, fun h => (hc h).symm ▸ hD _, funext fun p => (hc _).trans ?_⟩
    simp [D, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, Algebra.smul_def]

end MainEquivalence
