/-
Periodic lifts to the unit quaternions of maps of the thickened torus to the sphere.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Canon.Lemmas.Lasagna.CoreFilling.FramingPath
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Coordinates
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Trivialise
import Canon.Lemmas.Topology.CircleLog
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Periodic lifts on a slab

Let `n` be a unit map of three-space with the periods `e 0` and `e 1`.  Contracting the other two
coordinates gives near the slab a lift `g` to the unit quaternions with the period `e 0`, so that
`n = star g * i * g`.  Along `e 1` the lift moves by a rotation about `i`; faded out over a period
it gives a lift with the period `e 1` which along `e 0` turns `w` times in each period of the
second coordinate.  Its potential shows that the area pulled back by `n` over the unit square is
`-4 π w`, so the lift is periodic when this area is zero.

## Main results

* `SeibergWitten.Cylinder.exists_conjugator_periodic_fst`: lifts with one period.
* `SeibergWitten.Cylinder.exists_periodic_lift`: **lifts with both periods**, from zero area.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Function Quaternion MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

/-- **Lifts with one period**: a unit map with the period `e 0` is conjugate to the first unit
where the other coordinates are bounded by `R`, by a map with this period. -/
theorem exists_conjugator_periodic_fst {n : (Fin 3 → ℝ) → Fin 3 → ℝ} (hn : ContDiff ℝ ∞ n)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (h0 : Periodic n (Pi.single 0 1)) {R : ℝ} (hR : 0 < R) :
    ∃ g : (Fin 3 → ℝ) → ℍ[ℝ], ContDiff ℝ ∞ g ∧ Periodic g (Pi.single 0 1) ∧
      ∀ y, normSq (g y) = 1 ∧ (|y 1| ≤ R → |y 2| ≤ R →
        imQ (n y) = star (g y) * imQ (Pi.single 0 1) * g y) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, lt_add_one R⟩
  set c : ℝ → ℝ := fun t => t * χ t with hcdef
  have hc : ContDiff ℝ ∞ c := contDiff_id.mul χ.contDiff
  have hcid : ∀ t, |t| ≤ R → c t = t := fun t ht => by
    simp [hcdef, χ.one_of_mem_closedBall (show t ∈ Metric.closedBall (0 : ℝ) R by simpa using ht)]
  have hcb : ∀ t, |c t| ≤ R + 1 := fun t => by
    simp only [hcdef]
    by_cases ht : |t| ≤ R + 1
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg _) χ.le_one).trans ht
    · rw [χ.zero_of_le_dist (show R + 1 ≤ dist t 0 by simpa using (not_le.1 ht).le), mul_zero,
        abs_zero]
      linarith
  -- near values are not antipodal
  set K : Set (Fin 3 → ℝ) := univ.pi ![Icc 0 1, Icc (-(R + 1)) (R + 1), Icc (-(R + 1)) (R + 1)]
  have hK : IsCompact K := isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  have hev : ∀ᶠ h in 𝓝 (0 : Fin 3 → ℝ), ∀ z ∈ K, 0 < 1 + n z ⬝ᵥ n (z + h) :=
    hK.eventually_forall_of_forall_eventually fun z _ => by
      have hF : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => 1 + n p.2 ⬝ᵥ n (p.2 + p.1) :=
        continuous_const.add ((hn.continuous.comp continuous_snd).dotProduct
          (hn.continuous.comp (continuous_snd.add continuous_fst)))
      refine hF.continuousAt.eventually (isOpen_Ioi.mem_nhds ?_)
      simp [hn1]
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨m, hm⟩ := exists_nat_gt ((R + 1) / δ)
  have hm0 : 0 < (m : ℝ) := lt_trans (by positivity) hm
  set G : ℕ → (Fin 3 → ℝ) → Fin 3 → ℝ :=
      fun k y => n ![y 0, (k / m : ℝ) * c (y 1), (k / m : ℝ) * c (y 2)]
  have hG : ∀ k, ContDiff ℝ ∞ (G k) := fun k => hn.comp (contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact contDiff_const.mul (hc.comp (contDiff_apply ℝ ℝ 1))
    · exact contDiff_const.mul (hc.comp (contDiff_apply ℝ ℝ 2)))
  have hGp : ∀ k, Periodic (G k) (Pi.single 0 1) := fun k y => by
    simp only [G]
    refine (congrArg n (funext fun i => ?_)).trans
      (h0 ![y 0, (k / m : ℝ) * c (y 1), (k / m : ℝ) * c (y 2)])
    fin_cases i <;> simp
  have hstep : ∀ k < m, ∀ y, 0 < 1 + G k y ⬝ᵥ G (k + 1) y := fun k hk y => by
    set z : (Fin 3 → ℝ) := ![y 0, (k / m : ℝ) * c (y 1), (k / m : ℝ) * c (y 2)]
    set s : (Fin 3 → ℝ) := ![0, c (y 1) / m, c (y 2) / m]
    have hz1 : G k y = n z := rfl
    have hz2 : G (k + 1) y = n (z + s) := congrArg n (funext fun i => by
      fin_cases i <;> simp [z, s] <;> ring)
    have hper : ∀ x : (Fin 3 → ℝ), n (x - (⌊y 0⌋ : ℝ) • Pi.single 0 1) = n x := fun x => by
      rw [Int.cast_smul_eq_zsmul]
      exact h0.sub_zsmul_eq _
    rw [hz1, hz2, ← hper z, ← hper (z + s), add_sub_right_comm]
    refine hsmall ?_ _ (fun i _ => ?_)
    · rw [dist_zero_right, pi_norm_lt_iff hδ]
      intro i
      have hb : ∀ t, |c t / m| < δ := fun t => by
        rw [abs_div, abs_of_pos hm0, div_lt_iff₀ hm0]
        rw [div_lt_iff₀ hδ] at hm
        linarith [hcb t]
      fin_cases i <;> simp [s, hδ, Real.norm_eq_abs] <;>
        first | exact (abs_div _ _).symm ▸ hb _ | simpa [abs_div, abs_of_pos hm0] using hb _
    · have hk1 : (k : ℝ) / m ≤ 1 := by
        rw [div_le_one hm0]
        exact_mod_cast hk.le
      have hb : ∀ t, (k / m : ℝ) * c t ∈ Icc (-(R + 1)) (R + 1) := fun t => abs_le.1 (by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ k / m by positivity)]
        exact (mul_le_of_le_one_left (abs_nonneg _) hk1).trans (hcb t))
      fin_cases i
      · simp only [z]
        simp
        exact (Int.fract_lt_one _).le
      · simpa [z] using hb (y 1)
      · simpa [z] using hb (y 2)
  have hchain : ∀ k ≤ m, ∃ g : (Fin 3 → ℝ) → ℍ[ℝ], ContDiff ℝ ∞ g ∧ Periodic g (Pi.single 0 1) ∧
      ∀ y, normSq (g y) = 1 ∧ imQ (G k y) = star (g y) * imQ (G 0 y) * g y := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => 1, contDiff_const, fun _ => rfl, fun y => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨g, hg, hgp, hgc⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨q, hq, hqp, hqc⟩ := SolidTorus.exists_conjugator_of_not_antipodal (hG k) (hG (k + 1))
        (fun y => hn1 _) (fun y => hn1 _) (fun y e => absurd (hstep k hk y) (by
          rw [e, neg_dotProduct, show G (k + 1) y ⬝ᵥ G (k + 1) y = 1 from hn1 _]
          norm_num)) (hGp k) (hGp (k + 1))
      refine ⟨fun y => g y * q y, hg.mul hq, fun y => by simp only [hgp y, hqp y],
        fun y => ⟨by rw [map_mul, (hgc y).1, (hqc y).1, one_mul], ?_⟩⟩
      rw [(hqc y).2, (hgc y).2, star_mul]
      noncomm_ring
  obtain ⟨g, hg, hgp, hgc⟩ := hchain m le_rfl
  -- the loop misses a direction
  obtain ⟨x, hx⟩ := (dense_compl_of_dimH_lt_finrank (E := (Fin 3 → ℝ))
    (s := range fun p : ℝ × ℝ => p.2 • n ![p.1, 0, 0]) (by
      refine (ContDiff.dimH_range_le (contDiff_snd.smul
        ((hn.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_pi.2 fun i => by
          fin_cases i <;> [exact contDiff_fst; exact contDiff_const; exact contDiff_const])) :
          ContDiff ℝ 1 fun p : ℝ × ℝ => p.2 • n ![p.1, 0, 0])).trans_lt ?_
      simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
      norm_num)).nonempty
  simp only [mem_compl_iff, mem_range, not_exists] at hx
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (fun h => hx (0, 0) (by simp [h]) : x ≠ 0)
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, Finset.mem_univ _, mul_self_pos.2 hj⟩
  set p : (Fin 3 → ℝ) := (Real.sqrt (x ⬝ᵥ x))⁻¹ • x with hp
  have hp1 : -p ⬝ᵥ -p = 1 := by
    rw [neg_dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hxx.le, inv_mul_cancel₀ hxx.ne']
  have hG0 : ∀ y, G 0 y = n ![y 0, 0, 0] := fun y => by simp [G]
  obtain ⟨T, hT, hTp, hTc⟩ := SolidTorus.exists_conjugator_of_not_antipodal (a := fun _ => -p)
    (b := G 0) contDiff_const (hG 0) (fun _ => hp1) (fun y => hn1 _)
    (fun y e => hx (y 0, Real.sqrt (x ⬝ᵥ x)) (by
      rw [show n ![y 0, 0, 0] = p by rw [← hG0, neg_inj.1 e], hp, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.2 hxx).ne', one_smul])) (fun _ => rfl) (hGp 0)
  obtain ⟨q, hq1, hqc⟩ := exists_normSq_eq_one_conjugating
    (a := (Pi.single 0 1 : Fin 3 → ℝ)) (by simp) hp1
  refine ⟨fun y => q * T y * g y, (contDiff_const.mul hT).mul hg,
    fun y => by simp only [hTp y, hgp y], fun y => ⟨?_, fun h1 h2 => ?_⟩⟩
  · rw [map_mul, map_mul, hq1, (hTc y).1, (hgc y).1, one_mul, one_mul]
  · have h : G m y = n y := congrArg n (funext fun i => by
      fin_cases i <;> simp [hcid _ h1, hcid _ h2, hm0.ne'])
    rw [← h, (hgc y).2, (hTc y).2, hqc]
    simp only [star_mul]
    noncomm_ring

/-- The rotation about the first unit by the angle `t`. -/
private def turnQ (t : ℝ) : ℍ[ℝ] := Real.cos t • 1 + Real.sin t • imQ (Pi.single 0 1)

@[simp] private theorem turnQ_re (t : ℝ) : (turnQ t).re = Real.cos t := by
  simp [turnQ, imQ_re]

@[simp] private theorem turnQ_imI (t : ℝ) : (turnQ t).imI = Real.sin t := by
  simp [turnQ, imQ_imI]

@[simp] private theorem turnQ_imJ (t : ℝ) : (turnQ t).imJ = 0 := by
  simp [turnQ, imQ_imJ]

@[simp] private theorem turnQ_imK (t : ℝ) : (turnQ t).imK = 0 := by
  simp [turnQ, imQ_imK]

private theorem normSq_turnQ (t : ℝ) : normSq (turnQ t) = 1 := by
  simp [normSq_def']

private theorem turnQ_add (a b : ℝ) : turnQ (a + b) = turnQ a * turnQ b := by
  ext <;> simp [Real.cos_add, Real.sin_add]
  ring

private theorem turnQ_add_int (a : ℝ) (k : ℤ) : turnQ (a + k * (2 * Real.pi)) = turnQ a := by
  ext <;> simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem star_turnQ_mul (t : ℝ) :
    star (turnQ t) * imQ (Pi.single 0 1) * turnQ t = imQ (Pi.single 0 1) := by
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · ring
  · linear_combination Real.cos_sq_add_sin_sq t

private theorem contDiff_turnQ {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun y => turnQ (f y) :=
  (hf.cos.smul contDiff_const).add (hf.sin.smul contDiff_const)

private theorem contDiff_coords {g : (Fin 3 → ℝ) → ℍ[ℝ]} (hg : ContDiff ℝ ∞ g) :
    (ContDiff ℝ ∞ fun y => -(g y).re) ∧ (ContDiff ℝ ∞ fun y => (g y).imI) ∧
      (ContDiff ℝ ∞ fun y => (g y).imJ) ∧ ContDiff ℝ ∞ fun y => (g y).imK := by
  have h := contDiff_pi.1 (imVecCLM.contDiff.comp hg)
  exact ⟨(LinearMap.toContinuousLinearMap
    (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) : ℍ[ℝ] →L[ℝ] ℝ).contDiff.comp hg |>.neg,
    h 0, h 1, h 2⟩

/-- The potential of the spinor with the real coordinates `a`, `b`, `c`, `d`. -/
private def potential (a b c d : (Fin 3 → ℝ) → ℝ) (v y : Fin 3 → ℝ) : ℝ :=
  a y * fderiv ℝ b y v - b y * fderiv ℝ a y v + (c y * fderiv ℝ d y v - d y * fderiv ℝ c y v)

private theorem contDiff_potential {a b c d : (Fin 3 → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (v : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (potential a b c d v) := by
  have h : ∀ {f : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun y => fderiv ℝ f y v :=
      fun hf =>
    (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  exact ((ha.mul (h hb)).sub (hb.mul (h ha))).add ((hc.mul (h hd)).sub (hd.mul (h hc)))

/-- **The area pulled back by the direction of a spinor is twice the derivative of its
potential.** -/
private theorem dotProduct_cross_fderiv_eq {a b c d : (Fin 3 → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (h1 : ∀ z, a z * a z + b z * b z + (c z * c z + d z * d z) = 1) {n : (Fin 3 → ℝ) → Fin 3 → ℝ}
        {y : Fin 3 → ℝ}
    (hn : n =ᶠ[𝓝 y] fun z => ![a z * a z + b z * b z - (c z * c z + d z * d z),
      2 * (a z * c z + b z * d z), 2 * (a z * d z - b z * c z)]) (u v : Fin 3 → ℝ) :
    n y ⬝ᵥ (fderiv ℝ n y u ⨯₃ fderiv ℝ n y v) =
      2 * (fderiv ℝ (potential a b c d v) y u - fderiv ℝ (potential a b c d u) y v) := by
  have A := ((ha.differentiable (by simp)) y).hasFDerivAt
  have B := ((hb.differentiable (by simp)) y).hasFDerivAt
  have C := ((hc.differentiable (by simp)) y).hasFDerivAt
  have D := ((hd.differentiable (by simp)) y).hasFDerivAt
  have e0 := ((A.mul A).add (B.mul B)).sub ((C.mul C).add (D.mul D))
  have e1 := ((A.mul C).add (B.mul D)).const_mul (2 : ℝ)
  have e2 := ((A.mul D).sub (B.mul C)).const_mul (2 : ℝ)
  set N : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z => ![a z * a z + b z * b z - (c z * c z + d z * d z),
      2 * (a z * c z + b z * d z), 2 * (a z * d z - b z * c z)]
  have hN : ∀ j, DifferentiableAt ℝ (fun z => N z j) y := fun j => by
    fin_cases j <;> [exact e0.differentiableAt; exact e1.differentiableAt;
      exact e2.differentiableAt]
  have hdN : ∀ w, fderiv ℝ n y w = ![2 * (a y * fderiv ℝ a y w + b y * fderiv ℝ b y w
        - (c y * fderiv ℝ c y w + d y * fderiv ℝ d y w)),
      2 * (a y * fderiv ℝ c y w + fderiv ℝ a y w * c y
        + (b y * fderiv ℝ d y w + fderiv ℝ b y w * d y)),
      2 * (a y * fderiv ℝ d y w + fderiv ℝ a y w * d y
        - (b y * fderiv ℝ c y w + fderiv ℝ b y w * c y))] := fun w => by
    rw [hn.fderiv_eq, fderiv_pi hN]
    funext j
    fin_cases j
    · exact (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L w) e0.fderiv).trans (by simp; ring)
    · exact (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L w) e1.fderiv).trans (by simp; ring)
    · exact (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L w) e2.fderiv).trans (by simp; ring)
  have hsecond : ∀ {f : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ ∞ f → ∀ w,
      HasFDerivAt (fun z => fderiv ℝ f z w)
      ((fderiv ℝ (fderiv ℝ f) y).flip w) y := fun {f} hf w => by
    have h := (((hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp)) y).hasFDerivAt.clm_apply
      (hasFDerivAt_const w y)
    simpa using h
  have hsymm : ∀ {f : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ ∞ f → ∀ w w',
      fderiv ℝ (fderiv ℝ f) y w w' = fderiv ℝ (fderiv ℝ f) y w' w := fun hf w w' =>
    (hf.contDiffAt.isSymmSndFDerivAt
      (by simpa using (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))))
      w w'
  have hpot : ∀ w w', fderiv ℝ (potential a b c d w) y w' =
      fderiv ℝ a y w' * fderiv ℝ b y w + a y * fderiv ℝ (fderiv ℝ b) y w' w
        - (fderiv ℝ b y w' * fderiv ℝ a y w + b y * fderiv ℝ (fderiv ℝ a) y w' w)
        + (fderiv ℝ c y w' * fderiv ℝ d y w + c y * fderiv ℝ (fderiv ℝ d) y w' w
        - (fderiv ℝ d y w' * fderiv ℝ c y w + d y * fderiv ℝ (fderiv ℝ c) y w' w)) := fun w w' =>
    (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L w') (((A.mul (hsecond hb w)).sub
      (B.mul (hsecond ha w))).add ((C.mul (hsecond hd w)).sub (D.mul (hsecond hc w)))).fderiv).trans
      (by simp; ring)
  have hlen : ∀ w, a y * fderiv ℝ a y w + b y * fderiv ℝ b y w
      + (c y * fderiv ℝ c y w + d y * fderiv ℝ d y w) = 0 := fun w => by
    have h := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L w)
      (((A.mul A).add (B.mul B)).add ((C.mul C).add (D.mul D))).fderiv
    rw [show a * a + b * b + (c * c + d * d) = fun _ => (1 : ℝ) from funext h1,
      fderiv_fun_const] at h
    simp at h
    linarith
  rw [hpot, hpot, hsymm ha v u, hsymm hb v u, hsymm hc v u, hsymm hd v u, hdN, hdN,
    hn.self_of_nhds]
  simp only [N, dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    (4 * (a y * a y + b y * b y + (c y * c y + d y * d y) + 1)
      * (fderiv ℝ a y u * fderiv ℝ b y v - fderiv ℝ b y u * fderiv ℝ a y v
        + (fderiv ℝ c y u * fderiv ℝ d y v - fderiv ℝ d y u * fderiv ℝ c y v))) * h1 y
      - 4 * (a y * a y + b y * b y + (c y * c y + d y * d y))
        * (a y * fderiv ℝ b y v - b y * fderiv ℝ a y v
          + (c y * fderiv ℝ d y v - d y * fderiv ℝ c y v)) * hlen u
      + 4 * (a y * a y + b y * b y + (c y * c y + d y * d y))
        * (a y * fderiv ℝ b y u - b y * fderiv ℝ a y u
          + (c y * fderiv ℝ d y u - d y * fderiv ℝ c y u)) * hlen v

/-- The potential of a turned spinor. -/
private theorem potential_turn {a b c d φ : (Fin 3 → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (hφ : ContDiff ℝ ∞ φ)
    (v y : Fin 3 → ℝ) (h1 : a y * a y + b y * b y + (c y * c y + d y * d y) = 1) :
    potential (fun z => Real.cos (φ z) * a z - Real.sin (φ z) * b z)
        (fun z => Real.cos (φ z) * b z + Real.sin (φ z) * a z)
        (fun z => Real.cos (φ z) * c z - Real.sin (φ z) * d z)
        (fun z => Real.cos (φ z) * d z + Real.sin (φ z) * c z) v y =
      potential a b c d v y + fderiv ℝ φ y v := by
  have F := ((hφ.differentiable (by simp)) y).hasFDerivAt
  have hsub : ∀ {p q : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ ∞ p → ContDiff ℝ ∞ q →
      fderiv ℝ (fun z => Real.cos (φ z) * p z - Real.sin (φ z) * q z) y v =
        Real.cos (φ y) * fderiv ℝ p y v - Real.sin (φ y) * fderiv ℝ q y v
          - (Real.sin (φ y) * p y + Real.cos (φ y) * q y) * fderiv ℝ φ y v := fun hp hq =>
    (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L v)
      ((F.cos.mul ((hp.differentiable (by simp)) y).hasFDerivAt).sub
        (F.sin.mul ((hq.differentiable (by simp)) y).hasFDerivAt)).fderiv).trans (by simp; ring)
  have hadd : ∀ {p q : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ ∞ p → ContDiff ℝ ∞ q →
      fderiv ℝ (fun z => Real.cos (φ z) * p z + Real.sin (φ z) * q z) y v =
        Real.cos (φ y) * fderiv ℝ p y v + Real.sin (φ y) * fderiv ℝ q y v
          + (Real.cos (φ y) * q y - Real.sin (φ y) * p y) * fderiv ℝ φ y v := fun hp hq =>
    (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L v)
      ((F.cos.mul ((hp.differentiable (by simp)) y).hasFDerivAt).add
        (F.sin.mul ((hq.differentiable (by simp)) y).hasFDerivAt)).fderiv).trans (by simp; ring)
  simp only [potential, hsub ha hb, hadd hb ha, hsub hc hd, hadd hd hc]
  linear_combination ((a y * fderiv ℝ b y v - b y * fderiv ℝ a y v)
      + (c y * fderiv ℝ d y v - d y * fderiv ℝ c y v)
      + (a y * a y + b y * b y + (c y * c y + d y * d y)) * fderiv ℝ φ y v)
        * Real.cos_sq_add_sin_sq (φ y) + fderiv ℝ φ y v * h1

/-- **Lifts with both periods**: a unit map of three-space with the periods `e 0` and `e 1` whose
area over the unit square, weighted along the last coordinate with non-zero mass, is zero is
conjugate to the first unit near the slab by a map with both periods. -/
theorem exists_periodic_lift {n : (Fin 3 → ℝ) → Fin 3 → ℝ} (hn : ContDiff ℝ ∞ n)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (h0 : Periodic n (Pi.single 0 1)) (h1 : Periodic n (Pi.single 1 1)) {v : ℝ → ℝ}
    (hv : Continuous v) (hv1 : ∫ t in (0)..1, v t ≠ 0)
    (hflux : ∫ x in cube 3, n x ⬝ᵥ (fderiv ℝ n x (Pi.single 0 1) ⨯₃ fderiv ℝ n x (Pi.single 1 1))
      * v (x 2) = 0) :
    ∃ g : (Fin 3 → ℝ) → ℍ[ℝ], ContDiff ℝ ∞ g ∧ Periodic g (Pi.single 0 1) ∧
      Periodic g (Pi.single 1 1) ∧ ∀ y, normSq (g y) = 1 ∧
        (|y 2| ≤ 2 → imQ (n y) = star (g y) * imQ (Pi.single 0 1) * g y) := by
  obtain ⟨g₁, hg₁, hg₁p, hg₁c⟩ := exists_conjugator_periodic_fst hn hn1 h0 (R := 4) (by norm_num)
  let χ : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let χ' : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hclamp : ∀ (ψ : ContDiffBump (0 : ℝ)) (t : ℝ),
      |t * ψ t| ≤ ψ.rOut ∧ (|t| ≤ ψ.rIn → t * ψ t = t) := fun ψ t => by
    refine ⟨?_, fun ht => by
      simp [ψ.one_of_mem_closedBall (show t ∈ Metric.closedBall (0 : ℝ) ψ.rIn by simpa using ht)]⟩
    by_cases ht : |t| ≤ ψ.rOut
    · rw [abs_mul, abs_of_nonneg ψ.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg _) ψ.le_one).trans ht
    · rw [ψ.zero_of_le_dist (show ψ.rOut ≤ dist t 0 by simpa using (not_le.1 ht).le), mul_zero,
        abs_zero]
      exact ψ.rOut_pos.le
  set clamp : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => ![y 0, y 1, y 2 * χ (y 2)] with hclampdef
  have hcl : ContDiff ℝ ∞ clamp := contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact contDiff_apply ℝ ℝ 1
    · exact (contDiff_apply ℝ ℝ 2).mul (χ.contDiff.comp (contDiff_apply ℝ ℝ 2))
  have hclp : ∀ y (i : Fin 3), i ≠ 2 →
      clamp (y + Pi.single i 1) = clamp y + Pi.single i 1 := fun y i hi => by
    funext j
    fin_cases i <;> fin_cases j <;> simp [hclampdef] at hi ⊢
  set g₀ : (Fin 3 → ℝ) → ℍ[ℝ] := fun y => g₁ (clamp y)
  have hg₀ : ContDiff ℝ ∞ g₀ := hg₁.comp hcl
  have hg₀p : Periodic g₀ (Pi.single 0 1) := fun y => by
    show g₁ _ = g₁ _
    rw [hclp y 0 (by decide)]
    exact hg₁p _
  have hg₀n : ∀ y, normSq (g₀ y) = 1 := fun y => (hg₁c _).1
  have hg₀c : ∀ y, |y 1| ≤ 4 →
      imQ (n (clamp y)) = star (g₀ y) * imQ (Pi.single 0 1) * g₀ y := fun y hy =>
    (hg₁c _).2 (by simpa [hclampdef] using hy)
      (by simpa [hclampdef] using ((hclamp χ (y 2)).1.trans (by norm_num : χ.rOut ≤ 4)))
  -- the rotation along the second period
  set shift : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => ![y 0, y 1 * χ' (y 1), y 2] with hshiftdef
  have hsh : ContDiff ℝ ∞ shift := contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact (contDiff_apply ℝ ℝ 1).mul (χ'.contDiff.comp (contDiff_apply ℝ ℝ 1))
    · exact contDiff_apply ℝ ℝ 2
  set h : (Fin 3 → ℝ) → ℍ[ℝ] :=
      fun y => g₀ (shift y + Pi.single 1 1) * star (g₀ (shift y)) with hhdef
  have hh : ContDiff ℝ ∞ h := (hg₀.comp (hsh.add contDiff_const)).mul
    ((contMDiff_star_quaternion (hg₀.comp hsh).contMDiff).contDiff)
  have hunit : ∀ y, g₀ y * star (g₀ y) = 1 := fun y => by
    rw [Quaternion.self_mul_star, hg₀n, Quaternion.coe_one]
  have hh2 : ∀ y, (h y).imJ = 0 ∧ (h y).imK = 0 := fun y => by
    have hs1 : |shift y 1| ≤ 2 := by simpa [hshiftdef] using (hclamp χ' (y 1)).1
    have e1 := hg₀c (shift y) (by linarith)
    have e2 := hg₀c (shift y + Pi.single 1 1) (by
      rw [Pi.add_apply, Pi.single_eq_same]
      linarith [abs_add_le (shift y 1) 1, abs_one (α := ℝ)])
    rw [hclp _ 1 (by decide), h1] at e2
    have hcomm : imQ (Pi.single 0 1) * h y = h y * imQ (Pi.single 0 1) := by
      have e3 := congrArg (fun q => g₀ (shift y + Pi.single 1 1) * q * star (g₀ (shift y)))
        (e2.symm.trans e1)
      simp only [← mul_assoc, hunit, one_mul] at e3
      rw [hhdef]
      simp only [mul_assoc, hunit, mul_one] at e3 ⊢
      exact e3
    have hJ := congrArg QuaternionAlgebra.imJ hcomm
    have hK := congrArg QuaternionAlgebra.imK hcomm
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at hJ hK
    constructor <;> linarith
  have hh1 : ∀ y, (h y).re ^ 2 + (h y).imI ^ 2 = 1 := fun y => by
    have e : normSq (h y) = 1 := by simp [hhdef, map_mul, normSq_star, hg₀n]
    simpa [normSq_def', (hh2 y).1, (hh2 y).2] using e
  obtain ⟨hre, him, -, -⟩ := contDiff_coords hh
  set z : (Fin 3 → ℝ) → ℂ := fun y => ⟨(h y).re, (h y).imI⟩ with hzdef
  have hz : ContDiff ℝ ∞ z := by
    have e : z = fun y => Complex.equivRealProdCLM.symm (-(-(h y).re), (h y).imI) :=
      funext fun y => by simp [hzdef, Complex.equivRealProdCLM_symm_apply, Complex.ext_iff]
    rw [e]
    exact Complex.equivRealProdCLM.symm.contDiff.comp (hre.neg.prodMk him)
  have hz0 : ∀ y, z y ≠ 0 := fun y e => by
    have := hh1 y
    simp [hzdef, Complex.ext_iff] at e
    simp [e] at this
  obtain ⟨l, hl, hle⟩ := CircleLog.exists_continuous_log z hz.continuous hz0
  have hls : ContDiff ℝ ∞ l := contDiff_iff_contDiffAt.2 fun y =>
    Lasagna.contDiffAt_of_exp_eq hl.continuousAt hz.contDiffAt (Eventually.of_forall hle)
  set θ : (Fin 3 → ℝ) → ℝ := fun y => (l y).im
  have hθ : ContDiff ℝ ∞ θ := Complex.imCLM.contDiff.comp hls
  have hθh : ∀ y, h y = turnQ (θ y) := fun y => by
    have e := hle y
    have hn : ‖z y‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hh1 y, Real.sqrt_one]
    have hl0 : (l y).re = 0 := by
      rw [← e, Complex.norm_exp, Real.exp_eq_one_iff] at hn
      exact hn
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp [hzdef, Complex.exp_re, Complex.exp_im, hl0] at e1 e2
    ext <;> simp [θ, ← e1, ← e2, (hh2 y).1, (hh2 y).2]
  have hzp : ∀ y, z (y + Pi.single 0 1) = z y := fun y => by
    have e : shift (y + Pi.single 0 1) = shift y + Pi.single 0 1 := by
      funext j
      fin_cases j <;> simp [hshiftdef]
    simp only [hzdef, hhdef, e, add_right_comm _ (Pi.single 0 1) (Pi.single 1 1 : Fin 3 → ℝ),
        hg₀p _]
  obtain ⟨w, hw⟩ : ∃ w : ℤ, ∀ y, θ (y + Pi.single 0 1) = θ y + w * (2 * Real.pi) := by
    have he : ∀ y, Complex.exp (l (y + Pi.single 0 1) - l y) = 1 := fun y => by
      rw [Complex.exp_sub, hle, hle, hzp, div_self (hz0 y)]
    obtain ⟨w, hw⟩ := Complex.exp_eq_one_iff.1 (he 0)
    refine ⟨w, fun y => ?_⟩
    have hc := congrFun (Complex.eq_of_forall_exp_eq_exp
      ((hl.comp (continuous_add_const _)).sub hl) (continuous_const (y := (w : ℂ) *
        (2 * Real.pi * Complex.I)))
            (fun y => (he y).trans (Complex.exp_int_mul_two_pi_mul_I w).symm)
      (x₀ := 0) hw) y
    have := congrArg Complex.im hc
    simp at this
    simp only [θ]
    linarith
  have hrel : ∀ y, |y 1| ≤ 1 → g₀ (y + Pi.single 1 1) = turnQ (θ y) * g₀ y := fun y hy => by
    have e : shift y = y := by
      funext j
      fin_cases j <;> simp [hshiftdef]
      exact (hclamp χ' (y 1)).2 hy
    rw [← hθh, hhdef]
    simp only [e, mul_assoc, Quaternion.star_mul_self, hg₀n, Quaternion.coe_one, mul_one]
  -- the rotation faded out
  set σ : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 2) with hσdef
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hσ0 : ∀ t ≤ 1 / 2, σ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hσ1 : ∀ t, 3 / 4 ≤ t → σ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  set S : ℝ → ℝ := fun t => σ (t - ⌊t⌋) + ⌊t⌋ with hSdef
  have hfl : ∀ (t : ℝ) (k : ℤ), t ∈ Ioo ((k : ℝ) - 1 / 4) (k + 1) →
      (⌊t⌋ = k) ∨ (⌊t⌋ = k - 1 ∧ t < k) := fun t k ht => by
    by_cases htk : t < k
    · exact Or.inr ⟨Int.floor_eq_iff.2 ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩, htk⟩
    · exact Or.inl (Int.floor_eq_iff.2 ⟨le_of_not_gt htk, ht.2⟩)
  have hSk : ∀ (t : ℝ) (k : ℤ), t ∈ Ioo ((k : ℝ) - 1 / 4) (k + 1) → S t = σ (t - k) + k :=
    fun t k ht => by
      rcases hfl t k ht with e | ⟨e, htk⟩ <;> simp only [hSdef, e]
      push_cast
      rw [hσ0 (t - k) (by linarith), hσ1 _ (by linarith [ht.1])]
      ring
  have hS : ContDiff ℝ ∞ S := contDiff_iff_contDiffAt.2 fun t =>
    ((hσ.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds (by linarith [Int.floor_le t] : (⌊t⌋ : ℝ) - 1 / 4 < t)
        (Int.lt_floor_add_one t)) fun s hs => hSk s _ hs)
  set back : ℤ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun k y => y - (k : ℝ) • Pi.single 1 1 with hbdef
  set G : (Fin 3 → ℝ) → ℍ[ℝ] := fun y =>
    turnQ (-(σ (y 1 - ⌊y 1⌋) * θ (back (⌊y 1⌋ + 1) y))) * g₀ (back ⌊y 1⌋ y) with hGdef
  have hback : ∀ k y, back k y 1 = y 1 - k := fun k y => by simp [hbdef]
  have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun y => by
    set k := ⌊y 1⌋
    have hb : ∀ j, ContDiff ℝ ∞ (back j) := fun j => contDiff_id.sub contDiff_const
    refine ((contDiff_turnQ ((((hσ.comp ((contDiff_apply ℝ ℝ 1).sub
      (contDiff_const (c := (k : ℝ))))).mul (hθ.comp (hb (k + 1))))).neg)).mul
      (hg₀.comp (hb k))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [((continuous_apply (1 : Fin 3)).tendsto y).eventually (Ioo_mem_nhds
      (by linarith [Int.floor_le (y 1)] : (k : ℝ) - 1 / 4 < y 1) (Int.lt_floor_add_one (y 1)))]
      with x hx
    rcases hfl _ _ hx with e | ⟨e, hxk⟩ <;> simp only [hGdef, e]
    · rfl
    · have hadd : back (k - 1) x = back k x + Pi.single 1 1 := by
        simp only [hbdef]
        push_cast
        rw [sub_smul, one_smul]
        abel
      rw [sub_add_cancel, hadd, hrel _ (by rw [hback, abs_le]; constructor <;>
        linarith [hx.1, hx.2]), ← mul_assoc, ← turnQ_add]
      simp only [Function.comp_apply]
      push_cast
      rw [hσ1 _ (by linarith [hx.1]), hσ0 (x 1 - k) (by linarith)]
      simp [turnQ]
  have hGn : ∀ y, normSq (G y) = 1 := fun y => by
    rw [hGdef]
    simp only [map_mul, normSq_turnQ, hg₀n, one_mul]
  have hG1 : Periodic G (Pi.single 1 1) := fun y => by
    have e : ∀ j : ℤ, back (j + 1) (y + Pi.single 1 1) = back j y := fun j => by
      simp only [hbdef]
      push_cast
      rw [add_smul, one_smul]
      abel
    simp only [hGdef, Pi.add_apply, Pi.single_eq_same, Int.floor_add_one, e]
    push_cast
    rw [show y 1 + 1 - ((⌊y 1⌋ : ℝ) + 1) = y 1 - ⌊y 1⌋ by ring]
  have hG0 : ∀ y, G (y + Pi.single 0 1) =
      turnQ (-(w * (2 * Real.pi) * S (y 1))) * G y := fun y => by
    have hb : ∀ k, back k (y + Pi.single 0 1) = back k y + Pi.single 0 1 := fun k => by
      simp only [hbdef]
      abel
    simp only [hGdef, hb, hg₀p _, hw, Pi.add_apply, ne_eq, show (1 : Fin 3) ≠ 0 by decide,
      not_false_eq_true, Pi.single_eq_of_ne, add_zero, ← mul_assoc, ← turnQ_add, hSdef]
    congr 1
    refine (turnQ_add_int _ (-(w * ⌊y 1⌋))).symm.trans (congrArg turnQ ?_)
    push_cast
    ring
  have hGc : ∀ y, imQ (n (clamp y)) = star (G y) * imQ (Pi.single 0 1) * G y := fun y => by
    have hn' : n (clamp y) = n (clamp (back ⌊y 1⌋ y)) := by
      have e : clamp (back ⌊y 1⌋ y) = clamp y - ⌊y 1⌋ • (Pi.single 1 1 : Fin 3 → ℝ) := by
        funext j
        fin_cases j <;> simp [hclampdef, hbdef]
      rw [e]
      exact (h1.sub_zsmul_eq _).symm
    rw [hn', hg₀c _ (by rw [hback, abs_le]; constructor <;>
      linarith [Int.floor_le (y 1), Int.lt_floor_add_one (y 1)]), hGdef]
    simp only [star_mul]
    conv_lhs => rw [← star_turnQ_mul (-(σ (y 1 - ⌊y 1⌋) * θ (back (⌊y 1⌋ + 1) y)))]
    noncomm_ring
  have hid : ∀ y, |y 2| ≤ 2 → clamp y = y := fun y hy => by
    funext j
    fin_cases j <;> simp [hclampdef]
    exact (hclamp χ (y 2)).2 hy
  -- the potential
  obtain ⟨cb, ca, cc, cd⟩ := contDiff_coords hG
  set a : (Fin 3 → ℝ) → ℝ := fun y => (G y).imI
  set b : (Fin 3 → ℝ) → ℝ := fun y => -(G y).re
  set c : (Fin 3 → ℝ) → ℝ := fun y => (G y).imJ
  set d : (Fin 3 → ℝ) → ℝ := fun y => (G y).imK
  have hone : ∀ y, a y * a y + b y * b y + (c y * c y + d y * d y) = 1 := fun y => by
    have := hGn y
    rw [normSq_def'] at this
    simp only [a, b, c, d]
    linarith
  set P : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i => potential a b c d (Pi.single i 1) with hPdef
  have hP : ∀ i, ContDiff ℝ ∞ (P i) := fun i => contDiff_potential ca cb cc cd _
  set k : ℝ := w * (2 * Real.pi) with hkdef
  set φ : (Fin 3 → ℝ) → ℝ := fun y => -(k * S (y 1))
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.mul (hS.comp (contDiff_apply ℝ ℝ 1))).neg
  have hap : ∀ (i : Fin 3) (y : Fin 3 → ℝ), HasFDerivAt (fun f : (Fin 3 → ℝ) => f i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) y := fun i y =>
    hasFDerivAt_apply i y
  have hφd : ∀ (y u : Fin 3 → ℝ), fderiv ℝ φ y u = -(k * deriv S (y 1) * u 1) := fun y u => by
    have h := ((((hS.differentiable (by simp)) (y 1)).hasDerivAt.comp_hasFDerivAt y
      (hap 1 y)).const_mul k).neg
    exact (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L u) h.fderiv).trans (by simp; ring)
  have hP0 : ∀ (i : Fin 3) y, P i (y + Pi.single 0 1) = P i y + fderiv ℝ φ y (Pi.single i 1) :=
    fun i y => by
      have ha' : (fun z => a (z + Pi.single 0 1)) =
          fun z => Real.cos (φ z) * a z - Real.sin (φ z) * b z := funext fun z => by
        simp [a, b, φ, hkdef, hG0]
        ring
      have hb' : (fun z => b (z + Pi.single 0 1)) =
          fun z => Real.cos (φ z) * b z + Real.sin (φ z) * a z := funext fun z => by
        simp [a, b, φ, hkdef, hG0]
        ring
      have hc' : (fun z => c (z + Pi.single 0 1)) =
          fun z => Real.cos (φ z) * c z - Real.sin (φ z) * d z := funext fun z => by
        simp [c, d, φ, hkdef, hG0]
      have hd' : (fun z => d (z + Pi.single 0 1)) =
          fun z => Real.cos (φ z) * d z + Real.sin (φ z) * c z := funext fun z => by
        simp [c, d, φ, hkdef, hG0]
      have e : P i (y + Pi.single 0 1) = potential (fun z => a (z + Pi.single 0 1))
          (fun z => b (z + Pi.single 0 1)) (fun z => c (z + Pi.single 0 1))
          (fun z => d (z + Pi.single 0 1)) (Pi.single i 1) y := by
        simp [hPdef, potential, fderiv_comp_add_right]
      rw [e, ha', hb', hc', hd', potential_turn ca cb cc cd hφ _ _ (hone y)]
  have hS' : ContDiff ℝ ∞ (deriv S) := (contDiff_infty_iff_deriv.1 hS).2
  set F : (Fin 3 → ℝ) → ℝ := fun y => P 1 y + k * deriv S (y 1) * y 0 with hFdef
  have hF : ContDiff ℝ ∞ F :=
    (hP 1).add ((contDiff_const.mul (hS'.comp (contDiff_apply ℝ ℝ 1))).mul (contDiff_apply ℝ ℝ 0))
  have hFp : ∀ x, F (x + Pi.single 0 1) = F x + 0 := fun x => by
    simp [hFdef, hP0, hφd]
    ring
  have hP1 : ∀ x, P 0 (x + Pi.single 1 1) = P 0 x + 0 := fun x => by
    have e : ∀ (p : ℍ[ℝ] → ℝ), (fun z => p (G (z + Pi.single 1 1))) = fun z => p (G z) := fun p =>
      funext fun z => by rw [hG1 z]
    rw [add_zero]
    simp only [hPdef, potential]
    rw [← fderiv_comp_add_right (f := b), ← fderiv_comp_add_right (f := a),
      ← fderiv_comp_add_right (f := c), ← fderiv_comp_add_right (f := d)]
    simp only [a, b, c, d, e (fun q => q.imI), e (fun q => -q.re), e (fun q => q.imJ),
      e (fun q => q.imK), hG1 x]
  have hSp : ∀ x : (Fin 3 → ℝ), S ((x + Pi.single 1 1 : Fin 3 → ℝ) 1) = S (x 1) + 1 := fun x => by
    simp only [hSdef, Pi.add_apply, Pi.single_eq_same, Int.floor_add_one]
    push_cast
    ring_nf
  -- the area
  have hpt : ∀ x ∈ cube 3,
      n x ⬝ᵥ (fderiv ℝ n x (Pi.single 0 1) ⨯₃ fderiv ℝ n x (Pi.single 1 1)) * v (x 2) =
        2 * (fderiv ℝ F x (Pi.single 0 1) * v (x 2)) - 2 * k *
            (fderiv ℝ (fun y : (Fin 3 → ℝ) => S (y 1)) x
          (Pi.single 1 1) * v (x 2)) - 2 * (fderiv ℝ (P 0) x (Pi.single 1 1) * v (x 2)) := by
    intro x hx
    have hx2 : |x 2| < 2 := by
      have := hx 2 (mem_univ _)
      rw [abs_lt]
      constructor <;> linarith [this.1, this.2]
    have hev : n =ᶠ[𝓝 x] fun z => ![a z * a z + b z * b z - (c z * c z + d z * d z),
        2 * (a z * c z + b z * d z), 2 * (a z * d z - b z * c z)] := by
      filter_upwards [((continuous_apply (2 : Fin 3)).abs.tendsto x).eventually
        (gt_mem_nhds hx2)] with z hz
      have e := hGc z
      rw [hid z hz.le] at e
      funext j
      fin_cases j
      · have := congrArg QuaternionAlgebra.imI e
        simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at this
        simp [a, b, c, d]
        linarith
      · have := congrArg QuaternionAlgebra.imJ e
        simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at this
        simp [a, b, c, d]
        linarith
      · have := congrArg QuaternionAlgebra.imK e
        simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at this
        simp [a, b, c, d]
        linarith
    have hFd : fderiv ℝ F x (Pi.single 0 1) =
        fderiv ℝ (P 1) x (Pi.single 0 1) + k * deriv S (x 1) := by
      have h := (((hP 1).differentiable (by simp)) x).hasFDerivAt.add
        (((((hS'.differentiable (by simp)) (x 1)).hasDerivAt.comp_hasFDerivAt x
          (hap 1 x)).const_mul k).mul (hap 0 x))
      exact (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single 0 1)) h.fderiv).trans (by simp)
    have hSd : fderiv ℝ (fun y : (Fin 3 → ℝ) => S (y 1)) x (Pi.single 1 1) = deriv S (x 1) :=
      (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single 1 1))
        (((hS.differentiable (by simp)) (x 1)).hasDerivAt.comp_hasFDerivAt (f :=
            fun f : (Fin 3 → ℝ) => f 1)
          x (hap 1 x)).fderiv).trans (by simp)
    rw [dotProduct_cross_fderiv_eq ca cb cc cd hone hev, hFd, hSd]
    ring
  have hint : ∀ {f : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ ∞ f → ∀ (i : Fin 3) (C : ℝ),
      IntegrableOn (fun x => C * (fderiv ℝ f x (Pi.single i 1) * v (x 2))) (cube 3) := fun hf i C =>
    ((continuous_const.mul (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      (hv.comp (continuous_apply 2)))).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set
      (pi_mono fun _ _ => Ico_subset_Icc_self)
  have hS1 : ContDiff ℝ ∞ fun y : (Fin 3 → ℝ) => S (y 1) := hS.comp (contDiff_apply ℝ ℝ 1)
  have hzero : (w : ℝ) = 0 := by
    rw [setIntegral_congr_fun (measurableSet_cube 3) hpt, integral_sub
        (by exact (hint hF 0 2).sub (hint hS1 1 (2 * k))) (hint (hP 0) 1 2),
      integral_sub (hint hF 0 2) (hint hS1 1 (2 * k)), integral_const_mul, integral_const_mul,
      integral_const_mul, setIntegral_cube_fderiv_mul hF hv (by decide) hFp,
      setIntegral_cube_fderiv_mul hS1 hv (by decide) hSp,
      setIntegral_cube_fderiv_mul (hP 0) hv (by decide) hP1, hkdef] at hflux
    simpa [hv1, Real.pi_ne_zero] using hflux
  refine ⟨G, hG, fun y => ?_, hG1, fun y => ⟨hGn y, fun hy => ?_⟩⟩
  · rw [hG0]
    simp [turnQ, hkdef, hzero]
  · have e := hGc y
    rwa [hid y hy] at e

end SeibergWitten.Cylinder

end
