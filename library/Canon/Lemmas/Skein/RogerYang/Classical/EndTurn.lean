/-
The half turn of the frame at a puncture and the opposite direction.
-/
import Canon.Lemmas.Skein.FrameSign.StripFrame
import Canon.Lemmas.Skein.RogerYang.Classical.ArcModel

/-!
# Reversing an end

An arc run backwards has its frames turned by a half turn about their second vector.  At a
puncture with a positive coordinate this half turn lowers the angle of the velocity by `π`, so
the sign at the opposite direction and slope is minus the sign of the half turn times the sign at
the direction.

## Main statements

* `Skein.FrameSign.halfTurnSign_flagFrame`: the half turn of the frame of a positive triple.
* `Skein.RogerYang.Classical.punctureSign_add_pi`: the sign at the opposite direction.
-/

open scoped Manifold
open Matrix Set FundamentalGroup

noncomputable section

namespace Skein.FrameSign

/-- The pair of the first and second vectors of the frame of `(u, v)` turned in the plane of the
first and third vectors has as its frame the turned frame. -/
theorem flagFrame_rot_zero_two {u v : Fin 3 → ℝ} (h : u ⨯₃ v ≠ 0) (x : ℝ) :
    flagFrame (Real.cos x • unit u + Real.sin x • unit (u ⨯₃ v))
        (unit (u ⨯₃ v) ⨯₃ unit u) =
      rot (flagFrame u v) 0 2 (by decide) x := by
  have hu := ne_zero_of_cross_ne_zero h
  set a := unit u with ha
  set c := unit (u ⨯₃ v) with hc
  have haa : a ⬝ᵥ a = 1 := unit_dotProduct_unit hu
  have hcc : c ⬝ᵥ c = 1 := unit_dotProduct_unit h
  have hca : c ⬝ᵥ a = 0 := by
    rw [ha, hc, unit, unit, smul_dotProduct, dotProduct_smul, dotProduct_comm (u ⨯₃ v) u,
      dot_self_cross, smul_zero, smul_zero]
  have hab : a ⨯₃ (c ⨯₃ a) = c := by
    rw [cross_cross_eq_smul_sub_smul', haa, hca, one_smul, zero_smul, sub_zero]
  have hcb : c ⨯₃ (c ⨯₃ a) = -a := by
    rw [cross_cross_eq_smul_sub_smul', hca, hcc, one_smul, zero_smul, zero_sub]
  set A := Real.cos x • a + Real.sin x • c with hA
  set C := -Real.sin x • a + Real.cos x • c with hC
  have hcross : A ⨯₃ (c ⨯₃ a) = C := by
    rw [hA, hC, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hab, hcb, smul_neg, neg_smul, add_comm]
  have hcs := Real.cos_sq_add_sin_sq x
  have hAA : A ⬝ᵥ A = 1 := by
    simp only [hA, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, haa, hcc, hca,
      dotProduct_comm a c, smul_eq_mul]
    linear_combination hcs
  have hCC : C ⬝ᵥ C = 1 := by
    simp only [hC, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, haa, hcc, hca,
      dotProduct_comm a c, smul_eq_mul]
    linear_combination hcs
  have hne : A ⨯₃ (c ⨯₃ a) ≠ 0 := by
    rw [hcross]
    intro e
    simp [e] at hCC
  have hCA : C ⨯₃ A = c ⨯₃ a := by
    simp only [hA, hC, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
      smul_zero, zero_add, add_zero]
    rw [← cross_anticomm c a]
    simp only [smul_neg, smul_smul, neg_smul, neg_neg, ← add_smul]
    rw [show Real.cos x * Real.cos x + Real.sin x * Real.sin x = 1 by nlinarith, one_smul]
  apply Subtype.ext
  ext l k
  rw [coe_flagFrame hne, coe_rot, coe_flagFrame h, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [planeRotation_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, flagMatrix_apply_zero, flagMatrix_apply_one, flagMatrix_apply_two]
  fin_cases k
  · simp [flagMatrix_apply_zero, unit_eq_self hAA]
    simp [hA, ← ha, ← hc]
    ring
  · simp [flagMatrix_apply_one, hcross, unit_eq_self hAA, unit_eq_self hCC, hCA, ← ha, ← hc]
  · simp [flagMatrix_apply_two, hcross, unit_eq_self hCC]
    simp [hC, ← ha, ← hc]
    ring

/-- **The half turn of a positive triple.**  For a positively oriented triple `(u, w, n)` the half
turn of the frame of `(u, n)` has the sign of the half turn of `u` towards `-w` beside `n`. -/
theorem halfTurnSign_flagFrame {u w n : Fin 3 → ℝ} (hd : 0 < u ⬝ᵥ w ⨯₃ n) :
    halfTurnSign (flagFrame u n) =
      seg (fun x => flagFrame (Real.cos x • u + Real.sin x • (-w)) n) 0 Real.pi := by
  set z := u ⨯₃ n with hz
  have hzw : w ⬝ᵥ z = -(u ⬝ᵥ w ⨯₃ n) := by
    rw [hz, triple_product_permutation w u n, ← cross_anticomm w n, dotProduct_neg]
  have hzne : z ≠ 0 := fun e => by simp [e] at hzw; linarith
  have hu := ne_zero_of_cross_ne_zero hzne
  set a := unit u with ha
  set c := unit z with hc
  set ra := (Real.sqrt (u ⬝ᵥ u))⁻¹ with hra
  set rc := (Real.sqrt (z ⬝ᵥ z))⁻¹ with hrc
  have hapos : 0 < ra := inv_pos.2 (Real.sqrt_pos.2 (dotProduct_self_pos hu))
  have hcpos : 0 < rc := inv_pos.2 (Real.sqrt_pos.2 (dotProduct_self_pos hzne))
  have hau : a = ra • u := rfl
  have hcz : c = rc • z := rfl
  have huu := dotProduct_self_pos hu
  have hzu : z ⬝ᵥ u = 0 := by rw [dotProduct_comm, hz, dot_self_cross]
  have hb : c ⨯₃ a = (rc * ra * (u ⬝ᵥ u)) • n + (-(rc * ra * (n ⬝ᵥ u))) • u := by
    rw [hau, hcz, LinearMap.map_smul₂, map_smul, hz, cross_cross_eq_smul_sub_smul, smul_sub,
      smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, neg_smul, ← sub_eq_add_neg]
  let U : ℝ → Fin 3 → ℝ := fun s => (1 - s) • u + s • a
  let W : ℝ → Fin 3 → ℝ := fun s => (1 - s) • (-w) + s • c
  let P : ℝ → Fin 3 → ℝ := fun s => (1 - s) • n + s • c ⨯₃ a
  have hlin : ∀ {k : ℝ}, 0 < k → ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 - s) + s * k := by
    intro k hk s hs
    rcases hs.1.eq_or_lt with rfl | h0
    · norm_num
    · nlinarith [mul_pos h0 hk, hs.2]
  have hUe : ∀ s, U s = ((1 - s) + s * ra) • u := fun s => by
    simp only [U, hau, smul_smul, add_smul]
  have hPe : ∀ s, P s = (-(s * (rc * ra * (n ⬝ᵥ u)))) • u +
      ((1 - s) + s * (rc * ra * (u ⬝ᵥ u))) • n := fun s => by
    simp only [P, hb, smul_add, smul_smul, add_smul, neg_smul, smul_neg]
    abel
  have hk : 0 < rc * ra * (u ⬝ᵥ u) := mul_pos (mul_pos hcpos hapos) huu
  -- the triples stay negatively oriented
  have hneg : ∀ s ∈ Icc (0 : ℝ) 1, W s ⬝ᵥ P s ⨯₃ U s < 0 := by
    intro s hs
    have e1 : P s ⨯₃ U s =
        (-(((1 - s) + s * (rc * ra * (u ⬝ᵥ u))) * ((1 - s) + s * ra))) • z := by
      rw [hPe, hUe]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
        smul_zero, zero_add]
      rw [← cross_anticomm u n, ← hz, smul_neg, smul_neg, smul_smul, neg_smul, mul_comm]
    have e2 : 0 < W s ⬝ᵥ z := by
      simp only [W, add_dotProduct, smul_dotProduct, neg_dotProduct, hzw, neg_neg, hcz,
        smul_eq_mul]
      rcases hs.1.eq_or_lt with rfl | h0
      · simpa using hd
      · nlinarith [mul_pos h0 (mul_pos hcpos (dotProduct_self_pos hzne)),
          mul_nonneg (sub_nonneg.2 hs.2) hd.le]
    rw [e1, dotProduct_smul, smul_eq_mul]
    exact mul_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos (hlin hk s hs) (hlin hapos s hs))) e2
  have hne : ∀ p ∈ uIcc (0 : ℝ) Real.pi ×ˢ uIcc (0 : ℝ) 1,
      (Real.cos p.1 • U p.2 + Real.sin p.1 • W p.2) ⨯₃ P p.2 ≠ 0 := by
    intro p hp e
    rw [uIcc_of_le zero_le_one] at hp
    have h := hneg p.2 hp.2
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at e
    have e1 := congrArg (W p.2 ⬝ᵥ ·) e
    have e2 := congrArg (U p.2 ⬝ᵥ ·) e
    simp only [dotProduct_add, dotProduct_smul, dot_self_cross, dotProduct_zero, smul_eq_mul]
      at e1 e2
    have hUW : U p.2 ⬝ᵥ W p.2 ⨯₃ P p.2 = W p.2 ⬝ᵥ P p.2 ⨯₃ U p.2 :=
      triple_product_permutation _ _ _
    have hWU : W p.2 ⬝ᵥ U p.2 ⨯₃ P p.2 = -(W p.2 ⬝ᵥ P p.2 ⨯₃ U p.2) := by
      rw [← cross_anticomm (P p.2) (U p.2), dotProduct_neg]
    rw [hWU] at e1
    rw [hUW] at e2
    have hcs := Real.cos_sq_add_sin_sq p.1
    have hc0 : Real.cos p.1 = 0 :=
      (mul_eq_zero.1 (show Real.cos p.1 * (W p.2 ⬝ᵥ P p.2 ⨯₃ U p.2) = 0 by linarith)).resolve_right
        h.ne
    have hs0 : Real.sin p.1 = 0 :=
      (mul_eq_zero.1 (show Real.sin p.1 * (W p.2 ⬝ᵥ P p.2 ⨯₃ U p.2) = 0 by linarith)).resolve_right
        h.ne
    rw [hc0, hs0] at hcs
    norm_num at hcs
  let G : ℝ × ℝ → Frame := fun p =>
    flagFrame (Real.cos p.1 • U p.2 + Real.sin p.1 • W p.2) (P p.2)
  have hUc : Continuous U := by fun_prop
  have hWc : Continuous W := by fun_prop
  have hPc : Continuous P := by fun_prop
  have hG : ContinuousOn G (uIcc (0 : ℝ) Real.pi ×ˢ uIcc (0 : ℝ) 1) :=
    continuousOn_flagFrame_comp
      (((Real.continuous_cos.comp continuous_fst).smul (hUc.comp continuous_snd)).add
        ((Real.continuous_sin.comp continuous_fst).smul (hWc.comp continuous_snd))).continuousOn
      (hPc.comp continuous_snd).continuousOn hne
  have hend : ∀ s ∈ uIcc (0 : ℝ) 1, flagFrame (U s) (P s) = flagFrame u n ∧
      flagFrame (-U s) (P s) = flagFrame (-u) n := fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    refine ⟨by rw [hUe, hPe]; exact flagFrame_smul_add u n (hlin hapos s hs) _ (hlin hk s hs), ?_⟩
    have h := flagFrame_smul_add (-u) n (hlin hapos s hs) (s * (rc * ra * (n ⬝ᵥ u))) (hlin hk s hs)
    rwa [smul_neg, smul_neg, ← neg_smul (s * (rc * ra * (n ⬝ᵥ u))) u, ← hUe, ← hPe] at h
  have hhom := segValue_eq_of_homotopy (φ := spin) (η := spider) hG
    (fun s hs => by simp [G, (hend s hs).1, (hend 0 left_mem_uIcc).1])
    (fun s hs => by simp [G, (hend s hs).2, (hend 0 left_mem_uIcc).2])
  have h0 : (fun x => G (x, 0)) = fun x => flagFrame (Real.cos x • u + Real.sin x • (-w)) n := by
    funext x
    simp [G, U, W, P]
  have h1 : (fun x => G (x, 1)) = rot (flagFrame u n) 0 2 (by decide) := by
    funext x
    simp only [G, U, W, P, sub_self, zero_smul, one_smul, zero_add]
    exact flagFrame_rot_zero_two hzne x
  rw [h0, h1] at hhom
  exact hhom.symm

end Skein.FrameSign

namespace Skein.RogerYang.Classical

open Skein.FrameSign

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {v : Sbar} {κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- **The sign at the opposite direction.**  In a positive coordinate the sign at the opposite
direction and slope is minus the sign of the half turn times the sign at the direction. -/
theorem punctureSign_add_pi
    (hj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v))
    (hN : N v ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v))
    (hpos : 0 < immersionDeriv (𝓡 2) j v (κ 1) ⬝ᵥ
      crossProduct (immersionDeriv (𝓡 2) j v (κ Complex.I)) (WithLp.ofLp (N v))) (θ a : ℝ) :
    punctureSign j N v κ (θ + Real.pi) a =
      -(halfTurnSign (punctureFrame j N v κ θ (-a)) * punctureSign j N v κ θ (-a)) := by
  let A : ℂ →ₗ[ℝ] Fin 3 → ℝ :=
    (immersionDeriv (𝓡 2) j v : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Fin 3 → ℝ).comp
      κ.toLinearIsometry.toLinearMap
  set n := WithLp.ofLp (N v)
  have hA : ∀ x, immersionDeriv (𝓡 2) j v (planeDir κ x) =
      Real.cos x • A 1 + Real.sin x • A Complex.I := fun x => by
    rw [← map_smul, ← map_smul, ← map_add]
    show A (Circle.exp x : ℂ) = _
    congr 1
    rw [Circle.coe_exp, Complex.exp_mul_I, Complex.real_smul, Complex.real_smul]
    simp
  set u := Real.cos θ • A 1 + Real.sin θ • A Complex.I with hu
  set w := -Real.sin θ • A 1 + Real.cos θ • A Complex.I with hw
  have hd : 0 < u ⬝ᵥ w ⨯₃ n := by
    have hpos' : 0 < A 1 ⬝ᵥ A Complex.I ⨯₃ n := hpos
    rw [triple_product_permutation, triple_product_permutation w, hu, hw, cross_turn,
      ← triple_product_permutation (A Complex.I), ← triple_product_permutation (A 1)]
    exact hpos'
  have hC := continuous_punctureFrame hj hN (κ := κ)
  have hF : ∀ b x, punctureFrame j N v κ x b =
      flagFrame (immersionDeriv (𝓡 2) j v (planeDir κ x) + b • n) n := fun _ _ => rfl
  have hc : Continuous fun x => punctureFrame j N v κ x 0 :=
    hC.comp (f := fun x : ℝ => (x, (0 : ℝ))) (by fun_prop)
  -- the flat half turn
  have hflat : halfTurnSign (punctureFrame j N v κ θ 0) =
      seg (fun x => punctureFrame j N v κ x 0) θ (θ - Real.pi) := by
    have h1 : punctureFrame j N v κ θ 0 = flagFrame u n := by rw [hF, hA, zero_smul, add_zero]
    have h2 : (fun x => flagFrame (Real.cos x • u + Real.sin x • (-w)) n) =
        (fun x => punctureFrame j N v κ x 0) ∘ fun x => θ - x := by
      funext x
      simp only [Function.comp_apply, hF, hA, zero_smul, add_zero, Real.cos_sub, Real.sin_sub]
      congr 1
      rw [hu, hw]
      module
    rw [h1, halfTurnSign_flagFrame hd, h2, seg, segValue_comp (θ := fun x => θ - x)
      ordConnected_univ hc.continuousOn (by fun_prop) (mapsTo_univ _ _), sub_zero]
  have hturn : punctureSign j N v κ (θ + Real.pi) 0 =
      -(halfTurnSign (punctureFrame j N v κ θ 0) * punctureSign j N v κ θ 0) := by
    have h1 := punctureSign_mul_seg hj hN (κ := κ) (c := fun t => (θ + t * Real.pi, 0))
      (by fun_prop)
    have h1' := segValue_comp (φ := spin) (η := spider) (a := 0) (b := 1) ordConnected_univ
      hc.continuousOn (θ := fun t => θ + t * Real.pi) (by fun_prop) (mapsTo_univ _ _)
    simp only [zero_mul, add_zero, one_mul, Function.comp_def] at h1 h1'
    rw [seg, h1', ← seg] at h1
    have h2 := seg_punctureFrame_turn hj hN (κ := κ) (θ - Real.pi)
    rw [show θ - Real.pi + 2 * Real.pi = θ + Real.pi by ring, seg,
      ← segValue_mul_segValue ordConnected_univ hc.continuousOn (mem_univ _) (mem_univ θ)
        (mem_univ _), ← seg, ← seg, ← seg_symm (fun x => punctureFrame j N v κ x 0), ← hflat]
      at h2
    rw [← h1]
    set b := halfTurnSign (punctureFrame j N v κ θ 0)
    set d := seg (fun x => punctureFrame j N v κ x 0) θ (θ + Real.pi)
    have hd' : d = -b := by
      rw [← one_mul d, ← Int.units_mul_self b, mul_assoc, h2, mul_neg, mul_one]
    rw [hd', mul_neg, mul_comm]
  -- slide the slope
  set L := seg (fun s => punctureFrame j N v κ θ (s * -a)) 0 1
  set R := seg (fun s => punctureFrame j N v κ (θ + Real.pi) (s * a)) 0 1
  have hL : punctureSign j N v κ θ (-a) = punctureSign j N v κ θ 0 * L := by
    have h := punctureSign_mul_seg hj hN (κ := κ) (c := fun t => (θ, t * -a)) (by fun_prop)
    simp only [zero_mul, one_mul] at h
    exact h.symm
  have hR : punctureSign j N v κ (θ + Real.pi) a = punctureSign j N v κ (θ + Real.pi) 0 * R := by
    have h := punctureSign_mul_seg hj hN (κ := κ) (c := fun t => (θ + Real.pi, t * a))
      (by fun_prop)
    simp only [zero_mul, one_mul] at h
    exact h.symm
  have hsq : halfTurnSign (punctureFrame j N v κ θ 0) * R =
      L * halfTurnSign (punctureFrame j N v κ θ (-a)) := by
    let G : ℝ × ℝ → Frame := fun q => rot (punctureFrame j N v κ θ (q.2 * -a)) 0 2 (by decide) q.1
    have hG : ContinuousOn G (uIcc (0 : ℝ) Real.pi ×ˢ uIcc (0 : ℝ) 1) :=
      ((hC.comp (continuous_const.prodMk (continuous_snd.mul continuous_const))).mul
        ((Matrix.rotationLoop (0 : Fin 3) 2 (by decide)).continuous.comp
          (Circle.exp.continuous.comp continuous_fst))).continuousOn
    have h := segValue_square (φ := spin) (η := spider) hG
    have e1 : (fun q => G (Real.pi, q)) = fun s => punctureFrame j N v κ (θ + Real.pi) (s * a) := by
      funext s
      simp only [G, hF]
      rw [← flagFrame_neg_left (punctureFrame_cross_ne_zero hj hN θ _)]
      congr 1
      rw [hA, hA, Real.cos_add_pi, Real.sin_add_pi]
      module
    have e2 : (fun q => G (0, q)) = fun s => punctureFrame j N v κ θ (s * -a) := by
      funext s
      simp [G]
    have e3 : ∀ c, (fun x => G (x, c)) =
        rot (punctureFrame j N v κ θ (c * -a)) 0 2 (by decide) := fun c => rfl
    change seg (fun x => G (x, 0)) 0 Real.pi * seg (fun q => G (Real.pi, q)) 0 1 =
      seg (fun q => G (0, q)) 0 1 * seg (fun x => G (x, 1)) 0 Real.pi at h
    rw [e1, e2, e3, e3, zero_mul, one_mul] at h
    exact h
  rw [hR, hturn, hL, neg_mul]
  congr 1
  rw [mul_right_comm, hsq]
  ac_rfl

end Skein.RogerYang.Classical
