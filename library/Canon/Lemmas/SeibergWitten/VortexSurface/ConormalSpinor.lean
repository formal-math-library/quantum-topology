/-
The first entries of the modes of the second type near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscFunction
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeEntries
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionSizes

/-!
# Conormal spinors near a holomorphic curve

A conormal spinor `w` at a point of the curve solves three linear equations with the one-form of its
mode and the normal vectors. On the normal disc over the point they hold up to terms of the second
order in the distance from the curve.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.comodeForm_conormal`: the equations at the curve.
* `SeibergWitten.VortexSurface.exists_isNearlyConormal`: the equations near the curve.
-/

open Asymptotics Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)

include hn hn1 hv hv1 hσ

/-- A conormal spinor, the one-form of its mode and the normal vectors, at a unit spinor. -/
private theorem comodeForm_conormal_of_norm_eq_one {p : ℝ × Y} (h0 : σ p.1 p.2 = 0) (hp : p ∈ Ω)
    {a w : ℍ[ℝ]} (ha : imQ (v p.1 p.2) * a = a * imQ (direction he u p.2)) (ha1 : ‖a‖ = 1)
    (hw : ∀ b : ℍ[ℝ], imQ (v p.1 p.2) * b = b * imQ (direction he u p.2) →
      ⟪w, star (normalVector e σ p.1 p.2 a) * b⟫ = 0) :
    imQ (v p.1 p.2) * (normalVector e σ p.1 p.2 a * w) =
        -(normalVector e σ p.1 p.2 a * w * imQ (direction he u p.2)) ∧
      comodeForm e (direction he u p.2) σ p.1 p.2 w =
        -(normalVector e σ p.1 p.2 a * w * imQ (direction he u p.2) * star a) := by
  have h1 := hσ.pathDeriv_eq_sub hn hn1 hv hv1 h0 hp ha ha1
  have hvv := hv1 p.1 p.2
  have hnn := hn1 p.2
  generalize normalVector e σ p.1 p.2 a = ν at *
  generalize v p.1 p.2 = m at *
  generalize direction he u p.2 = n at *
  have hN : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hnn
  have h2 : imQ m * (ν * w) = -(ν * w * imQ n) := by
    have h3 := hw _ (imQ_mul_alphaPart (φ := ν * w) hvv hnn)
    have h4 : alphaPart m n (ν * w) = 0 := by
      have h5 (b : ℍ[ℝ]) : ⟪w, star ν * b⟫ = ⟪ν * w, b⟫ := by
        simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star, star_mul, star_star]
        ring
      rw [h5] at h3
      nth_rw 1 [← alphaPart_add_betaPart m n (ν * w)] at h3
      rwa [inner_add_left, real_inner_comm _ (betaPart m n (ν * w)),
        inner_alphaPart_betaPart hvv hnn, add_zero, inner_self_eq_zero] at h3
    rw [← alphaPart_add_betaPart m n (ν * w), h4, zero_add, imQ_mul_betaPart hvv hnn]
  refine ⟨h2, ?_⟩
  have h3 : ∑ k, unit k * w * imQ n * star (pathDeriv e σ p.1 p.2 (unit k)) =
      (2 : ℝ) • (ν * w * imQ n * star a) := by
    have h4 (k : Fin 4) : unit k * w * imQ n * star (pathDeriv e σ p.1 p.2 (unit k)) =
        ⟪unit k, ν⟫ • unit k * (w * imQ n * star a) -
          ⟪unit k, imQ m * ν⟫ • unit k * (w * star a) := by
      rw [h1 (unit k), star_sub, Quaternion.star_smul, Quaternion.star_smul, star_mul, star_imQ,
        real_inner_comm ν, real_inner_comm (imQ m * ν)]
      have h5 : w * imQ n * (-imQ n * star a) = w * star a := by
        rw [neg_mul, mul_neg, mul_assoc, ← mul_assoc (imQ n), hN, neg_mul, one_mul, mul_neg,
          neg_neg]
      simp only [mul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc (unit k) w,
        mul_assoc (unit k) (w * imQ n), h5]
    simp only [h4, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_inner_unit_smul]
    rw [← mul_assoc (imQ m * ν), mul_assoc (imQ m) ν, h2, neg_mul, sub_neg_eq_add, two_smul]
    simp only [mul_assoc]
  have h4 : (ν * w * imQ n * star a).re = 0 := by
    refine re_mul_star_eq_zero hvv ha ?_
    rw [← mul_assoc, h2, neg_mul]
  rw [comodeForm, h3, Quaternion.im_smul, smul_smul, ← Quaternion.sub_re_self, h4,
    Quaternion.coe_zero, sub_zero]
  norm_num

/-- **Conormal spinors**: at the curve the one-form of the mode of a conormal spinor, the spinor and
the normal vectors solve linear equations. -/
theorem IsNormalSection.comodeForm_conormal {p : ℝ × Y} (h0 : σ p.1 p.2 = 0) (hp : p ∈ Ω)
    {a w : ℍ[ℝ]} (ha : imQ (v p.1 p.2) * a = a * imQ (direction he u p.2))
    (hw : ∀ a b : ℍ[ℝ], imQ (v p.1 p.2) * a = a * imQ (direction he u p.2) →
      imQ (v p.1 p.2) * b = b * imQ (direction he u p.2) →
        ⟪w, star (normalVector e σ p.1 p.2 a) * b⟫ = 0) :
    star (normalVector e σ p.1 p.2 a) * comodeForm e (direction he u p.2) σ p.1 p.2 w =
        -(w * imQ (direction he u p.2) * star a) ∧
      imQ (v p.1 p.2) * (normalVector e σ p.1 p.2 a * w) * imQ (direction he u p.2) =
        normalVector e σ p.1 p.2 a * w ∧
      comodeForm e (direction he u p.2) σ p.1 p.2 w * a * imQ (direction he u p.2) =
        normalVector e σ p.1 p.2 a * w := by
  have hN : imQ (direction he u p.2) * imQ (direction he u p.2) = -1 :=
    imQ_mul_self_of_dotProduct_self (hn1 p.2)
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [normalVector]
  obtain ⟨τ, c, hτ, rfl⟩ : ∃ (τ : ℍ[ℝ]) (c : ℝ), ‖τ‖ = 1 ∧ a = c • τ :=
    ⟨‖a‖⁻¹ • a, ‖a‖, by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha0)],
      (smul_inv_smul₀ (norm_ne_zero_iff.2 ha0) a).symm⟩
  have hc : c ≠ 0 := left_ne_zero_of_smul ha0
  have hτv : imQ (v p.1 p.2) * τ = τ * imQ (direction he u p.2) := by
    rw [mul_smul_comm, smul_mul_assoc] at ha
    exact smul_right_injective _ hc ha
  obtain ⟨h1, h2⟩ := comodeForm_conormal_of_norm_eq_one hn hn1 hv hv1 hσ h0 hp hτv hτ
    fun b => hw τ b hτv
  have h3 : normalVector e σ p.1 p.2 (c • τ) = c • normalVector e σ p.1 p.2 τ := by
    simp only [normalVector, real_inner_smul_right, mul_smul, ← Finset.smul_sum]
  have h4 := (hσ.norm_normalVector h0 hp hτv).trans hτ
  have h5 {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : star x * x = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hx, mul_one,
      Quaternion.coe_one]
  rw [h2, h3]
  generalize normalVector e σ p.1 p.2 τ = ν at *
  generalize imQ (v p.1 p.2) = m at *
  generalize imQ (direction he u p.2) = n at *
  refine ⟨?_, ?_, ?_⟩
  · rw [Quaternion.star_smul, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, mul_neg,
      ← smul_neg]
    simp only [← mul_assoc, h5 h4, one_mul]
  · rw [smul_mul_assoc, mul_smul_comm, h1, smul_mul_assoc, neg_mul, mul_assoc, hN, mul_neg_one,
      neg_neg]
  · rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, neg_mul, mul_assoc _ (star τ), h5 hτ,
      mul_one, neg_mul, mul_assoc _ n, hN, mul_neg_one, neg_neg]

omit hn hn1 hv hv1 hσ in
/-- The spinor `w` solves the equations of conormal spinors, up to terms of the second order in the
distance from the curve. -/
structure IsNearlyConormal (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (K t : ℝ)
    (y : Y) (w : ℍ[ℝ]) : Prop where
  star_normalVector_mul_le : ‖star (normalVector e σ t y (σ t y)) *
    comodeForm e (direction he u y) σ t y w + w * imQ (direction he u y) * star (σ t y)‖ ≤
      K * (‖σ t y‖ ^ 2 * ‖w‖)
  imQ_mul_le : ‖imQ (v t y) * (normalVector e σ t y (σ t y) * w) * imQ (direction he u y) -
    normalVector e σ t y (σ t y) * w‖ ≤ K * (‖σ t y‖ ^ 2 * ‖w‖)
  comodeForm_mul_le : ‖normalVector e σ t y (σ t y) * w -
    comodeForm e (direction he u y) σ t y w * σ t y * imQ (direction he u y)‖ ≤
      K * (‖σ t y‖ ^ 2 * ‖w‖)

variable [T2Space Y] [CompactSpace Y] {d : ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hvl hd hc

/-- **Conormal spinors on normal discs** solve the equations of conormal spinors, up to terms of the
second order. -/
theorem exists_isNearlyConormal : ∃ K, 0 ≤ K ∧ ∀ w : ℝ → Y → ℍ[ℝ],
    IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w → ∀ t y,
      IsNearlyConormal he u v σ K t y (spread σ d foot w t y) := by
  let ι := {x : (ℝ × Y) × ℍ[ℝ] // ‖σ x.1.1 x.1.2‖ < d ∧ foot x.1 ∈ Ω ∧
    ∀ a b : ℍ[ℝ], imQ (v (foot x.1).1 (foot x.1).2) * a =
      a * imQ (direction he u (foot x.1).2) → imQ (v (foot x.1).1 (foot x.1).2) * b =
        b * imQ (direction he u (foot x.1).2) →
          ⟪x.2, star (normalVector e σ (foot x.1).1 (foot x.1).2 a) * b⟫ = 0}
  let p (i : ι) : ℝ × Y := i.1.1
  let f (i : ι) : ℝ × Y := foot (p i)
  let w (i : ι) : ℍ[ℝ] := i.1.2
  let S (i : ι) : ℍ[ℝ] := σ (p i).1 (p i).2
  let r (i : ι) : ℝ := ‖S i‖
  let n (i : ι) : ℍ[ℝ] := imQ (direction he u (p i).2)
  let n' (i : ι) : ℍ[ℝ] := imQ (direction he u (f i).2)
  let m (i : ι) : ℍ[ℝ] := imQ (v (p i).1 (p i).2)
  let m' (i : ι) : ℍ[ℝ] := imQ (v (f i).1 (f i).2)
  let D (k : Fin 4) (i : ι) : ℍ[ℝ] := pathDeriv e σ (p i).1 (p i).2 (unit k)
  let D' (k : Fin 4) (i : ι) : ℍ[ℝ] := pathDeriv e σ (f i).1 (f i).2 (unit k)
  let a (i : ι) : ℍ[ℝ] := alphaPart (v (f i).1 (f i).2) (direction he u (f i).2) (S i)
  let N (i : ι) : ℍ[ℝ] := normalVector e σ (p i).1 (p i).2 (S i)
  let N' (i : ι) : ℍ[ℝ] := normalVector e σ (f i).1 (f i).2 (a i)
  let q (i : ι) : ℍ[ℝ] := comodeForm e (direction he u (p i).2) σ (p i).1 (p i).2 (w i)
  let q' (i : ι) : ℍ[ℝ] := comodeForm e (direction he u (f i).2) σ (f i).1 (f i).2 (w i)
  have hf (i : ι) : σ (f i).1 (f i).2 = 0 := hd.eq_zero _ i.2.1
  -- the fields near the curve and at the curve
  have near {X : ℝ → Y → ℍ[ℝ]} (hX : HasBoundedDerivs e X) :
      (fun i => X (p i).1 (p i).2 - X (f i).1 (f i).2) =O[⊤] r := by
    choose K hK using fun k => (hX.pathDeriv he k).exists_norm_le []
    obtain ⟨C, -, h⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc (∑ k, |K k|)
    refine isBigO_of_le' ⊤ (c := C) fun i => (h X hX.contMDiff (fun t y k => ?_) _ i.2.1
      i.2.2.1).trans_eq (by rw [Real.norm_of_nonneg (norm_nonneg _)])
    exact (hK k t y).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |K k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))
  have hv' : HasBoundedDerivs e v := ⟨hv, hvl⟩
  obtain ⟨hσb, -, -⟩ := hσ.hasBoundedDerivs
  have oS : S =O[⊤] r := isBigO_of_le _ fun i => (norm_norm _).ge
  have ow : w =O[⊤] fun i => ‖w i‖ := isBigO_of_le _ fun i => (norm_norm _).ge
  have on : n =O[⊤] fun _ => (1 : ℝ) := isBigO_of_le _ fun i => by
    rw [norm_imQ (hn1 _), norm_one]
  have on' : n' =O[⊤] fun _ => (1 : ℝ) := isBigO_of_le _ fun i => by
    rw [norm_imQ (hn1 _), norm_one]
  have om' : m' =O[⊤] fun _ => (1 : ℝ) := isBigO_of_le _ fun i => by
    rw [norm_imQ (hv1 _ _), norm_one]
  have dn : (fun i => n i - n' i) =O[⊤] r :=
    near (hasBoundedDerivs_const he (imQCLM.contMDiff.comp hn))
  have dm : (fun i => m i - m' i) =O[⊤] r := near (hv'.comp he imQCLM.contDiff)
  have oD (k : Fin 4) : D k =O[⊤] fun _ => (1 : ℝ) := (hσb.pathDeriv he k).isBigO ⊤ _ _
  have oD' (k : Fin 4) : D' k =O[⊤] fun _ => (1 : ℝ) := (hσb.pathDeriv he k).isBigO ⊤ _ _
  have dD (k : Fin 4) : (fun i => D k i - D' k i) =O[⊤] r := near (hσb.pathDeriv he k)
  have oe (k : Fin 4) : (fun _ : ι => unit k) =O[⊤] fun _ => (1 : ℝ) :=
    isBigO_of_le _ fun i => by rw [norm_unit, norm_one]
  have da : (fun i => S i - a i) =O[⊤] fun i => r i ^ 2 := by
    refine (isBigO_of_le ⊤ fun i => ?_).trans (((dm.norm_left.add dn.norm_left).mul
      oS.norm_left).congr_right fun i => (sq _).symm)
    rw [sub_eq_of_eq_add' (alphaPart_add_betaPart (v (f i).1 (f i).2) (direction he u (f i).2)
      (S i)).symm]
    refine (norm_betaPart_le_of_mul_eq (hv1 _ _) (hn1 _) (hσ.imQ_mul (p i).1 (p i).2)).trans_eq ?_
    rw [norm_mul, Real.norm_of_nonneg (by positivity), norm_norm, norm_sub_rev,
      norm_sub_rev (imQ (direction he u _))]
  have oa : a =O[⊤] r := (isBigO_of_le _ fun i => le_of_sq_le_sq (by
    rw [norm_sq_eq (φ := S i) (hv1 (f i).1 (f i).2) (hn1 (f i).2)]
    exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)).trans oS
  have oN' : N' =O[⊤] r := (isBigO_normalVector oD' oa).congr_right fun i => one_mul _
  have dN : (fun i => N i - N' i) =O[⊤] fun i => r i ^ 2 := by
    have h1 : (∑ k : Fin 4, fun i => (⟪D k i - D' k i, S i⟫ + ⟪D' k i, S i - a i⟫) • unit k) =O[⊤]
        fun i => r i ^ 2 :=
      IsBigO.sum fun k _ => ((((isBigO_inner (dD k) oS).congr_right fun i => (sq _).symm).add
        ((isBigO_inner (oD' k) da).congr_right fun i => one_mul _)).smul (oe k)).congr_right
          fun i => by rw [smul_eq_mul, mul_one]
    refine h1.congr_left fun i => ?_
    rw [Finset.sum_apply]
    simp only [N, N', normalVector, ← Finset.sum_sub_distrib, ← sub_smul]
    refine Finset.sum_congr rfl fun k _ => congrArg (· • unit k) ?_
    rw [inner_sub_left, inner_sub_right]
    ring
  have oq : q =O[⊤] fun i => ‖w i‖ := by
    have h1 : (∑ k : Fin 4, fun i => unit k * w i * n i * star (D k i)) =O[⊤] fun i => ‖w i‖ :=
      IsBigO.sum fun k _ => ((((oe k).mul ow).mul on).mul (isBigO_star (oD k))).congr_right
        fun i => by ring
    refine ((isBigO_im h1).const_smul_left (-(1 / 2 : ℝ))).congr_left fun i => ?_
    rw [Pi.smul_apply, Finset.sum_apply]
    rfl
  have dq : (fun i => q i - q' i) =O[⊤] fun i => r i * ‖w i‖ := by
    have h1 : (∑ k : Fin 4, fun i => unit k * w i * (n i - n' i) * star (D k i) +
        unit k * w i * n' i * star (D k i - D' k i)) =O[⊤] fun i => r i * ‖w i‖ :=
      IsBigO.sum fun k _ => (((((oe k).mul ow).mul dn).mul (isBigO_star (oD k))).congr_right
        fun i => by ring).add (((((oe k).mul ow).mul on').mul (isBigO_star (dD k))).congr_right
          fun i => by ring)
    refine ((isBigO_im h1).const_smul_left (-(1 / 2 : ℝ))).congr_left fun i => ?_
    rw [Pi.smul_apply, Finset.sum_apply]
    simp only [q, q', comodeForm, ← smul_sub, ← Quaternion.im_sub, ← Finset.sum_sub_distrib]
    refine congrArg (fun x : ℍ[ℝ] => -(1 / 2 : ℝ) • x.im) (Finset.sum_congr rfl fun k _ => ?_)
    simp only [n, n', D, D', star_sub]
    noncomm_ring
  have h0 (i : ι) := hσ.comodeForm_conormal hn hn1 hv hv1 (hf i) i.2.2.1
    (imQ_mul_alphaPart (φ := S i) (hv1 (f i).1 (f i).2) (hn1 (f i).2)) i.2.2.2
  -- the three equations
  have e1 : (fun i => star (N i) * q i + w i * n i * star (S i)) =O[⊤]
      fun i => r i ^ 2 * ‖w i‖ := by
    refine ((((isBigO_star dN).mul oq).add (((isBigO_star oN').mul dq).congr_right
      fun i => by ring)).add ((((ow.mul dn).mul (isBigO_star oS)).congr_right
        fun i => by ring).add (((ow.mul on').mul (isBigO_star da)).congr_right
          fun i => by ring))).congr_left fun i => ?_
    have h1 : star (N' i) * q' i = -(w i * n' i * star (a i)) := (h0 i).1
    simp only [star_sub, sub_mul, mul_sub, h1]
    noncomm_ring
  have oN : N =O[⊤] r := (isBigO_normalVector oD oS).congr_right fun i => one_mul _
  have oq' : q' =O[⊤] fun i => ‖w i‖ := by
    have h1 : (∑ k : Fin 4, fun i => unit k * w i * n' i * star (D' k i)) =O[⊤] fun i => ‖w i‖ :=
      IsBigO.sum fun k _ => ((((oe k).mul ow).mul on').mul (isBigO_star (oD' k))).congr_right
        fun i => by ring
    refine ((isBigO_im h1).const_smul_left (-(1 / 2 : ℝ))).congr_left fun i => ?_
    rw [Pi.smul_apply, Finset.sum_apply]
    rfl
  have e2 : (fun i => m i * (N i * w i) * n i - N i * w i) =O[⊤] fun i => r i ^ 2 * ‖w i‖ := by
    refine (((((dm.mul (oN.mul ow)).mul on).congr_right fun i => by ring).add
      (((om'.mul (dN.mul ow)).mul on).congr_right fun i => by ring)).add
        ((((om'.mul (oN'.mul ow)).mul dn).congr_right fun i => by ring).sub
          (dN.mul ow))).congr_left fun i => ?_
    have h1 : m' i * (N' i * w i) * n' i = N' i * w i := (h0 i).2.1
    simp only [sub_mul, mul_sub, h1]
    noncomm_ring
  have e3 : (fun i => N i * w i - q i * S i * n i) =O[⊤] fun i => r i ^ 2 * ‖w i‖ := by
    refine ((dN.mul ow).sub ((((dq.mul oS).mul on).congr_right fun i => by ring).add
      ((((oq'.mul da).mul on).congr_right fun i => by ring).add
        (((oq'.mul oa).mul dn).congr_right fun i => by ring)))).congr_left fun i => ?_
    have h1 : q' i * a i * n' i = N' i * w i := (h0 i).2.2
    simp only [sub_mul, mul_sub, h1]
    noncomm_ring
  obtain ⟨K₁, hK₁, e1⟩ := e1.exists_nonneg
  obtain ⟨K₂, hK₂, e2⟩ := e2.exists_nonneg
  obtain ⟨K₃, hK₃, e3⟩ := e3.exists_nonneg
  rw [isBigOWith_top] at e1 e2 e3
  refine ⟨K₁ + K₂ + K₃, by positivity, fun x hx hxc t y => ?_⟩
  rcases eq_or_ne (spread σ d foot x t y) 0 with h1 | h1
  · constructor <;> simp [h1, comodeForm]
  obtain ⟨-, h2, h3, h4⟩ := hx.foot_mem hd (p := (t, y)) h1
  let i : ι := ⟨((t, y), spread σ d foot x t y), h2, h4, fun a b ha hb => by
    rw [spread, real_inner_smul_left]
    exact mul_eq_zero_of_right _ (hxc _ _ h3 a b ha hb)⟩
  have h5 : ‖r i ^ 2 * ‖w i‖‖ = ‖σ t y‖ ^ 2 * ‖spread σ d foot x t y‖ :=
    Real.norm_of_nonneg (by positivity)
  have h6 {K : ℝ} (hK : K ≤ K₁ + K₂ + K₃) : K * ‖r i ^ 2 * ‖w i‖‖ ≤
      (K₁ + K₂ + K₃) * (‖σ t y‖ ^ 2 * ‖spread σ d foot x t y‖) := by
    rw [h5]
    gcongr
  exact ⟨(e1 i).trans (h6 (by linarith)), (e2 i).trans (h6 (by linarith)),
    (e3 i).trans (h6 (by linarith))⟩

end SeibergWitten.VortexSurface
