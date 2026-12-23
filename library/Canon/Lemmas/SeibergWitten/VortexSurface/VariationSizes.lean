/-
The sizes of the terms in the linearised equations on the variation of a vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.VariationAlgebra
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexError

/-!
# The sizes of the terms in the variation of a vortex

The terms of the linearised Seiberg-Witten equations on the variation of a vortex that are small
near the centre. Here `s` is the distance from the centre, `k` the size of the normal field with its
first derivatives, and `μ` the decay of the vortex.

## Main results

* `SeibergWitten.VortexSurface.exists_isBigO_variation_form`: the equation for the curvature.
* `SeibergWitten.VortexSurface.isBigO_variation_spinor`: the Dirac equation.
* `SeibergWitten.VortexSurface.isBigO_variation_function`: the gauge condition.
-/

open Asymptotics SeibergWitten.LargeField
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Quaternions

variable {ι : Type*} {l : Filter ι} {f g : ι → ℍ[ℝ]} {a b : ι → ℝ}

theorem isBigO_star (h : f =O[l] a) : (fun i => star (f i)) =O[l] a :=
  (isBigO_of_le l fun i => (norm_star (f i)).le).trans h

theorem isBigO_im (h : f =O[l] a) : (fun i => (f i).im) =O[l] a :=
  (isBigO_of_le l fun i => norm_im_le (f i)).trans h

theorem isBigO_re (h : f =O[l] a) : (fun i => (f i).re) =O[l] a :=
  (isBigO_of_le l fun i => (abs_imPart_le (f i) 0).2).trans h

theorem isBigO_inner (hf : f =O[l] a) (hg : g =O[l] b) :
    (fun i => ⟪f i, g i⟫) =O[l] fun i => a i * b i :=
  (isBigO_of_le l fun i => (norm_inner_le_norm (f i) (g i)).trans_eq (by
    rw [norm_mul, norm_norm, norm_norm])).trans (hf.norm_left.mul hg.norm_left)

end Quaternions

/-- The one-form of the variation of a vortex, up to small terms. -/
theorem exists_isBigO_variation_form {ι : Type*} {l : Filter ι} {v n : ι → Fin 3 → ℝ}
    {S b G D T W A C A' C' w : ι → ℍ[ℝ]} {N L E E' R F f r p q s μ k : ι → ℝ}
    (hv : ∀ i, v i ⬝ᵥ v i = 1) (hn : ∀ i, n i ⬝ᵥ n i = 1)
    (hS : ∀ i, imQ (v i) * S i = S i * imQ (n i)) (hb : ∀ i, imQ (v i) * b i = -(b i * imQ (n i)))
    (hs : ∀ i, ‖S i‖ = s i) (hs0 : ∀ i, s i ≠ 0) (hN : ∀ i, s i ^ 2 = N i)
    (hW : ∀ i, W i = D i * imQ (n i) * star (S i)) (hT : ∀ i, T i = G i * imQ (v i) - W i)
    (hE : ∀ i, E i * E' i = 1) (hF : ∀ i, F i = E i * (1 + N i * L i))
    (hf : ∀ i, f i * r i * E i = L i * R i) (hA : ∀ i, A' i = A i - (p i • G i + q i • T i))
    (hC : ∀ i, C' i = C i + (p i • T i - q i • G i))
    (hw : ∀ i, w i = (N i)⁻¹ • (A' i * S i + C' i * (S i * imQ (n i))) -
      (p i • G i + q i • T i) * b i)
    (os : s =O[l] fun _ => (1 : ℝ)) (oG : G =O[l] s) (oD : D =O[l] s)
    (oe : (fun i => D i - G i * b i) =O[l] fun i => s i ^ 2)
    (oN : (fun i => ‖G i‖ ^ 2 - N i) =O[l] fun i => s i ^ 3) (ob : b =O[l] fun _ => (1 : ℝ))
    (oA : A' =O[l] fun i => s i * k i) (oC : C' =O[l] fun i => s i * k i)
    (op : p =O[l] fun i => k i / s i) (oq : q =O[l] fun i => k i / s i) (oR : R =O[l] μ)
    (o1 : (fun i => 2 * r i * E i * F i * N i) =O[l] μ)
    (o2 : (fun i => (f i + 2 * F i) * R i * E' i) =O[l] μ) :
    ∃ (β : ι → ℝ) (V : ι → ℍ[ℝ]),
      (∀ i, R i • ((star (C i) * G i).im - (star (A i) * T i).im) +
          (2 * r i * E i * F i * N i * p i) • (star (G i) * T i).im -
        N i • ((F i • (p i • S i + q i • (S i * imQ (n i))) -
            (1 / 2 * (f i + 2 * F i) * (p i * N i)) • b i +
          (1 / 2 * f i * (q i * N i)) • (b i * imQ (n i))) * imQ (n i) *
            ((2 * r i * E i) • star (S i) + (R i * E' i) • star (b i))).im -
        (1 / 2 * R i) • (star (G i) * w i * imQ (n i) * star (S i) +
          star (T i) * w i * star (S i)).im = β i • imQ (v i) + V i) ∧
      β =O[l] (fun i => s i ^ 2 * μ i * k i) ∧ V =O[l] fun i => s i ^ 3 * μ i * k i := by
  have oS : S =O[l] s := isBigO_of_le l fun i => by rw [hs, ← hs, norm_norm]
  have ov : (fun i => imQ (v i)) =O[l] fun _ => (1 : ℝ) :=
    isBigO_of_le l fun i => by rw [norm_imQ (hv i), norm_one]
  have on : (fun i => imQ (n i)) =O[l] fun _ => (1 : ℝ) :=
    isBigO_of_le l fun i => by rw [norm_imQ (hn i), norm_one]
  have oW : W =O[l] fun i => s i ^ 2 :=
    (((oD.mul on).mul (isBigO_star oS)).congr_left fun i => (hW i).symm).congr_right
      fun i => by ring
  have o3 : (fun i => s i ^ 4) =O[l] fun i => s i ^ 3 :=
    (((isBigO_refl (fun i => s i ^ 3) l).mul os).congr_left fun i => by ring).congr_right
      fun i => by ring
  refine ⟨_, _, fun i => variation_form (hv i) (hn i) (hS i) (hb i) (by rw [hs, hN])
    (by rw [← hN]; exact pow_ne_zero 2 (hs0 i)) (hW i) (hT i) (hE i) (hF i) (hf i) (hA i) (hC i)
    (hw i), ?_, ?_⟩
  · have b1 := (oR.mul (isBigO_re ((isBigO_star oG).mul oA))).congr_right
      (g₂ := fun i => s i ^ 2 * μ i * k i) fun i => by ring
    have b2 := (oR.mul (isBigO_inner ov ((isBigO_star oG).mul oC))).congr_right
      (g₂ := fun i => s i ^ 2 * μ i * k i) fun i => by ring
    have b3 := (op.mul (o1.mul oN)).congr_right (g₂ := fun i => s i ^ 2 * μ i * k i) fun i => by
      field_simp [hs0 i]
    have b4 := (op.mul ((o2.mul o3).mul (ob.norm_left.pow 2))).congr_right
      (g₂ := fun i => s i ^ 2 * μ i * k i) fun i => by field_simp [hs0 i]
    refine ((b1.neg_left.sub b2).add (b3.sub (b4.const_mul_left (1 / 2)))).congr_left fun i => ?_
    rw [← hN]
    ring
  · have v1 := ((oR.const_mul_left (1 / 2)).smul ((isBigO_im ((isBigO_star oA).mul oW)).add
      ((isBigO_im (((isBigO_star oW).mul oC).mul ov)).congr_right fun i => by ring))).congr_right
        (g₂ := fun i => s i ^ 3 * μ i * k i) fun i => by rw [smul_eq_mul]; ring
    have oST : (fun i => star (S i)) =O[l] s := isBigO_star oS
    have oT' : (fun i => ‖T i‖ ^ 2 - ‖G i‖ ^ 2) =O[l] fun i => s i ^ 3 := by
      have h1 : (fun i => s i ^ 2) =O[l] s :=
        (((isBigO_refl s l).mul os).congr_left fun i => (sq (s i)).symm).congr_right
          fun i => mul_one _
      have oG' := (oG.mul ov).congr_right fun i => mul_one (s i)
      have oT : T =O[l] s := (oG'.sub (oW.trans h1)).congr_left fun i => (hT i).symm
      have h2 : (fun i => ‖T i‖ - ‖G i * imQ (v i)‖) =O[l] fun i => s i ^ 2 :=
        (isBigO_of_le l fun i => (abs_norm_sub_norm_le (T i) (G i * imQ (v i))).trans_eq (by
          rw [hT, sub_sub_cancel_left, norm_neg])).trans oW
      refine ((h2.mul (oT.norm_left.add oG'.norm_left)).congr_left fun i => ?_).congr_right
        fun i => (pow_succ _ _).symm
      rw [norm_mul, norm_imQ (hv i)]
      ring
    have t1 := ((oR.sub o1).mul oN).smul ((ob.mul on).mul oST)
    have t2 := (o1.smul (isBigO_im ((isBigO_star oG).mul ((oe.mul on).mul oST)))).congr_right
      (g₂ := fun i => (μ i * s i ^ 3) • (1 * 1 * s i)) fun i => by simp only [smul_eq_mul]; ring
    have t3 := ((oR.const_mul_left (1 / 2)).smul (isBigO_im (((isBigO_star oW).mul oG).mul
      (ob.mul oST)))).congr_right
        (g₂ := fun i => (μ i * s i ^ 3) • (1 * 1 * s i)) fun i => by simp only [smul_eq_mul]; ring
    have t4 := (((oR.mul oN).add ((oR.const_mul_left (1 / 2)).mul oT')).smul
      (ob.mul oST)).congr_right (g₂ := fun i => μ i * s i ^ 4) fun i => by
        simp only [smul_eq_mul]; ring
    have t5 := ((oR.const_mul_left (1 / 2)).smul (isBigO_im (((isBigO_star oG).mul oW).mul
      ((ob.mul on).mul oST)))).congr_right (g₂ := fun i => μ i * s i ^ 4) fun i => by
        simp only [smul_eq_mul]; ring
    have v2 := (op.smul ((t1.sub t2).sub t3)).congr_right (g₂ := fun i => s i ^ 3 * μ i * k i)
      fun i => by simp only [smul_eq_mul]; field_simp [hs0 i]
    have v3 := (oq.smul (t4.sub t5)).congr_right (g₂ := fun i => s i ^ 3 * μ i * k i)
      fun i => by simp only [smul_eq_mul]; field_simp [hs0 i]
    exact (v1.add v2).add v3

section Sizes

variable {ι : Type*} {l : Filter ι} {n : ι → Fin 3 → ℝ} {S b d G D A C : ι → ℍ[ℝ]}
  {N L E E' R F f r p q s μ k κ : ι → ℝ} (hn : ∀ i, n i ⬝ᵥ n i = 1) (hs : ∀ i, ‖S i‖ = s i)
  (hs0 : ∀ i, s i ≠ 0) (hN : ∀ i, s i ^ 2 = N i)
  (oe : (fun i => D i - G i * b i) =O[l] fun i => s i ^ 2) (ob : b =O[l] fun _ => (1 : ℝ))
  (op : p =O[l] fun i => k i / s i) (oq : q =O[l] fun i => k i / s i)
include hn hs hs0 hN oe ob op oq

/-- The spinor of the variation of a vortex, up to small terms. -/
theorem isBigO_variation_spinor (oD : D =O[l] s) (od : d =O[l] fun _ => (1 : ℝ))
    (oA : A =O[l] fun i => s i * k i) (oC : C =O[l] fun i => s i * k i)
    (of : f =O[l] μ) (oF : F =O[l] μ) (o1 : (fun i => F i * N i * L i) =O[l] μ)
    (o2 : (fun i => f i * N i * L i) =O[l] μ) (o3 : (fun i => κ i * r i * R i * E i * N i) =O[l] μ)
    (o4 : (fun i => κ i * R i ^ 2 * E' i) =O[l] μ) :
    (fun i => p i • ((F i * N i * L i - κ i * r i * R i * E i * N i) • (D i - G i * b i) -
          (1 / 2 * (f i + 2 * F i) * N i) • d i +
        (1 / 2 * (f i + N i * L i * (f i + 2 * F i) + κ i * R i ^ 2 * E' i)) •
          (D i * imQ (n i) * star (S i) * b i * imQ (n i))) +
      q i • ((F i * N i * L i) • ((D i - G i * b i) * imQ (n i)) +
          (1 / 2 * f i * N i) • (d i * imQ (n i)) +
        (1 / 2 * f i * (1 + N i * L i)) • (D i * imQ (n i) * star (S i) * b i)) -
      (1 / 2 * (f i + 2 * F i)) • (A i * b i) + (1 / 2 * f i) • (C i * b i * imQ (n i))) =O[l]
        fun i => s i * μ i * k i := by
  have oS : (fun i => star (S i)) =O[l] s := isBigO_of_le l fun i => by
    rw [norm_star, hs, ← hs, norm_norm]
  have on : (fun i => imQ (n i)) =O[l] fun _ => (1 : ℝ) :=
    isBigO_of_le l fun i => by rw [norm_imQ (hn i), norm_one]
  have oN : N =O[l] fun i => s i ^ 2 := (isBigO_refl _ l).congr_left hN
  have o5 := of.add (oF.const_mul_left 2)
  have oD' := (((oD.mul on).mul oS).mul ob)
  have t1 := ((o1.sub o3).smul oe)
  have t2 := (((o5.const_mul_left (1 / 2)).mul oN).smul od).congr_right
    (g₂ := fun i => μ i • s i ^ 2) fun i => by simp only [smul_eq_mul]; ring
  have t3 := ((((of.add (o2.add (o1.const_mul_left 2))).add o4).const_mul_left (1 / 2)).smul
    (oD'.mul on)).congr_right (g₂ := fun i => μ i • s i ^ 2) fun i => by
      simp only [smul_eq_mul]; ring
  have t4 := (o1.smul (oe.mul on)).congr_right (g₂ := fun i => μ i • s i ^ 2)
    fun i => by simp only [smul_eq_mul]; ring
  have t5 := (((of.const_mul_left (1 / 2)).mul oN).smul (od.mul on)).congr_right
    (g₂ := fun i => μ i • s i ^ 2) fun i => by simp only [smul_eq_mul]; ring
  have t6 := (((of.add o2).const_mul_left (1 / 2)).smul oD').congr_right
    (g₂ := fun i => μ i • s i ^ 2) fun i => by simp only [smul_eq_mul]; ring
  have v1 := (op.smul ((t1.sub t2).add t3)).congr_right (g₂ := fun i => s i * μ i * k i)
    fun i => by simp only [smul_eq_mul]; field_simp [hs0 i]
  have v2 := (oq.smul ((t4.add t5).add t6)).congr_right (g₂ := fun i => s i * μ i * k i)
    fun i => by simp only [smul_eq_mul]; field_simp [hs0 i]
  have v3 := ((o5.const_mul_left (1 / 2)).smul (oA.mul ob)).congr_right
    (g₂ := fun i => s i * μ i * k i) fun i => by simp only [smul_eq_mul]; ring
  have v4 := ((of.const_mul_left (1 / 2)).smul ((oC.mul ob).mul on)).congr_right
    (g₂ := fun i => s i * μ i * k i) fun i => by simp only [smul_eq_mul]; ring
  refine (((v1.add v2).sub v3).add v4).congr_left fun i => ?_
  congr 6 <;> ring

/-- The gauge condition on the variation of a vortex, up to small terms. -/
theorem isBigO_variation_function (os : s =O[l] fun _ => (1 : ℝ)) (oG : G =O[l] s)
    (oN : (fun i => ‖G i‖ ^ 2 - N i) =O[l] fun i => s i ^ 3)
    (o1 : (fun i => 2 * r i * E i * F i * N i) =O[l] μ) (o2 : (fun i => f i * R i * E' i) =O[l] μ) :
    (fun i => -(2 * r i * E i * F i * (p i * (star (G i) * ((D i - G i * b i) * imQ (n i) *
        star (S i))).re + q i * (‖G i‖ ^ 2 - N i))) +
      1 / 2 * f i * (q i * N i) * R i * E' i * ‖b i‖ ^ 2) =O[l] fun i => μ i * k i := by
  have oS : (fun i => star (S i)) =O[l] fun _ => (1 : ℝ) := (isBigO_of_le l fun i => by
    rw [norm_star, hs, ← hs, norm_norm]).trans os
  have on : (fun i => imQ (n i)) =O[l] fun _ => (1 : ℝ) :=
    isBigO_of_le l fun i => by rw [norm_imQ (hn i), norm_one]
  have oN' : N =O[l] s := (((isBigO_refl s l).mul os).congr_left fun i => by
    rw [← hN, sq]).congr_right fun i => mul_one _
  have t1 := (op.mul (isBigO_re ((isBigO_star oG).mul ((oe.mul on).mul oS)))).congr_right
    (g₂ := fun i => k i * s i ^ 2) fun i => by field_simp [hs0 i]
  have t2 := (oq.mul oN).congr_right (g₂ := fun i => k i * s i ^ 2) fun i => by field_simp [hs0 i]
  have v1 := ((o1.mul (t1.add t2)).mul (isBigO_refl (fun i => (s i ^ 2)⁻¹) l)).congr_right
    (g₂ := fun i => μ i * k i) fun i => by field_simp [hs0 i]
  have v2 := (((o2.const_mul_left (1 / 2)).mul (oq.mul oN')).mul (ob.norm_left.pow 2)).congr_right
    (g₂ := fun i => μ i * k i) fun i => by field_simp [hs0 i]
  refine (v1.neg_left.add v2).congr_left fun i => ?_
  have h1 := hs0 i
  rw [← hN]
  field_simp

end Sizes

end SeibergWitten.VortexSurface
