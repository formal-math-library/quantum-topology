/-
A constant spinor that is never in the line bundle given by a field along curves.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Phase
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A constant spinor outside of one-parameter families of planes

For unit vectors `a` and `b` the quaternions `p` with `a p = p b` are a plane. If `a` and `b` move
along curves, these planes sweep out a set of dimension at most three.

## Main result

* `SeibergWitten.exists_forall_imQ_mul_ne`
-/

open Module Set SeibergWitten.LargeField
open scoped Matrix Quaternion

noncomputable section

namespace SeibergWitten

/-- The plane `a p = p b` is a complex line through the projection of a vector of a basis. -/
private theorem exists_eq_mul_sub {ι : Type*} [Nonempty ι] (e : Basis ι ℝ ℍ[ℝ]) {a b : Fin 3 → ℝ}
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) {p : ℍ[ℝ]} (h : imQ a * p = p * imQ b) :
    ∃ (i : ι) (x y : ℝ), p = ((x : ℍ[ℝ]) + y • imQ a) * (e i - imQ a * e i * imQ b) := by
  have ha2 := imQ_mul_self_of_dotProduct_self ha
  have hb2 := imQ_mul_self_of_dotProduct_self hb
  by_cases h0 : ∀ i, e i - imQ a * e i * imQ b = 0
  · have h1 : p = imQ a * p * imQ b := LinearMap.congr_fun (f := LinearMap.id)
      (g := LinearMap.mulRight ℝ (imQ b) ∘ₗ LinearMap.mulLeft ℝ (imQ a))
      (e.ext fun i => sub_eq_zero.1 (h0 i)) p
    have h2 : p = 0 := by
      rw [h, mul_assoc, hb2, mul_neg, mul_one] at h1
      exact (smul_eq_zero.1 ((two_smul ℝ p).trans (eq_neg_iff_add_eq_zero.1 h1))).resolve_left
        two_ne_zero
    exact ⟨Classical.arbitrary ι, 0, 0, by simp [h2]⟩
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    set q := e i - imQ a * e i * imQ b with hq
    have h1 : imQ a * q = q * imQ b := by
      have h2 : imQ a * (imQ a * e i * imQ b) = -(e i * imQ b) := by
        rw [← mul_assoc, ← mul_assoc, ha2, neg_one_mul, neg_mul]
      have h3 : imQ a * e i * imQ b * imQ b = -(imQ a * e i) := by
        rw [mul_assoc, hb2, mul_neg_one]
      rw [hq, mul_sub, sub_mul, h2, h3]
      abel
    have h2 : imQ a * (p * q⁻¹) = p * q⁻¹ * imQ a := by
      rw [← mul_assoc, h, mul_assoc, mul_assoc]
      refine congrArg (p * ·) ((eq_inv_mul_iff_mul_eq₀ hi).2 ?_)
      rw [← mul_assoc, ← h1, mul_inv_cancel_right₀ hi]
    exact ⟨i, (p * q⁻¹).re, inner ℝ (imQ a) (p * q⁻¹), by
      rw [← eq_of_mul_imQ_comm ha h2, inv_mul_cancel_right₀ hi]⟩

/-- **A constant spinor** that lies in none of the planes `a p = p b`. -/
theorem exists_forall_imQ_mul_ne {J : Type*} [Finite J] {a b : J → ℝ → Fin 3 → ℝ}
    (ha : ∀ j, ContDiffOn ℝ 1 (a j) (Icc 0 1)) (hb : ∀ j, ContDiffOn ℝ 1 (b j) (Icc 0 1))
    (ha1 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j t ⬝ᵥ a j t = 1)
    (hb1 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, b j t ⬝ᵥ b j t = 1) :
    ∃ p : ℍ[ℝ], ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, imQ (a j t) * p ≠ p * imQ (b j t) := by
  let e : Basis (Fin 4) ℝ ℍ[ℝ] := QuaternionAlgebra.basisOneIJK _ _ _
  let f (k : J × Fin 4) (q : ℝ × ℝ × ℝ) : ℍ[ℝ] := ((q.2.1 : ℍ[ℝ]) + q.2.2 • imQ (a k.1 q.1)) *
    (e k.2 - imQ (a k.1 q.1) * e k.2 * imQ (b k.1 q.1))
  let S : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ univ
  have h1 : dimH (⋃ k, f k '' S) < finrank ℝ ℍ[ℝ] := by
    rw [dimH_iUnion, Quaternion.finrank_eq_four]
    refine (iSup_le fun k => ?_ : _ ≤ (3 : ENNReal)).trans_lt (by norm_num)
    have h2 (v : ℝ → Fin 3 → ℝ) (hv : ContDiffOn ℝ 1 v (Icc 0 1)) :
        ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => imQ (v q.1)) S :=
      imQCLM.contDiff.comp_contDiffOn (hv.comp contDiffOn_fst fun q hq => hq.1)
    have h3 : ContDiffOn ℝ 1 (f k) S := by
      have ha' := h2 _ (ha k.1)
      have hb' := h2 _ (hb k.1)
      have hc : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => (q.2.1 : ℍ[ℝ]) :=
        (algebraMapCLM ℝ ℍ[ℝ]).contDiff.comp contDiff_snd.fst
      exact (hc.contDiffOn.add (contDiff_snd.snd.contDiffOn.smul ha')).mul
        (contDiffOn_const.sub ((ha'.mul contDiffOn_const).mul hb'))
    refine (h3.dimH_image_le ((convex_Icc 0 1).prod convex_univ) subset_rfl).trans
      ((dimH_mono (subset_univ _)).trans_eq ?_)
    rw [Real.dimH_univ_eq_finrank]
    simp
  obtain ⟨p, hp⟩ := (dense_compl_of_dimH_lt_finrank h1).nonempty
  refine ⟨p, fun j t ht h => hp ?_⟩
  obtain ⟨i, x, y, hxy⟩ := exists_eq_mul_sub e (ha1 j t ht) (hb1 j t ht) h
  exact mem_iUnion.2 ⟨(j, i), (t, x, y), ⟨ht, trivial⟩, hxy.symm⟩

end SeibergWitten
