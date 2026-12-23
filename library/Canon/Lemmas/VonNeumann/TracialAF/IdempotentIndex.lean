import Canon.Lemmas.VonNeumann.TracialAF.Density
import Canon.Lemmas.VonNeumann.TracialGNS
import Canon.Lemmas.VonNeumann.SimpleFactor

/-!
# The index from an idempotent

Let `B_N ≤ B_M` be `*`-subalgebras of an algebra with a tracial state and `p` an idempotent of
`B_M` with `B_M p = B_N p` whose trace against `B_N` is `r⁻¹` times that of an element `p'` of
`B_N` with `p' p = p`. Then every operator of the larger factor times `p` is `r` times an
expectation times `p`, and the simplicity of the factor makes this a dual basis: the index of the
two von Neumann algebras is `r`.

## Main results

* `TracialData.mul_rep_eq_of_idempotent`: the reproduction formula.
* `TracialData.jonesIndex_subAlg_eq_of_idempotent`: the index.
-/

open scoped InnerProductSpace

namespace TracialData

universe u

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  {D : TracialData H₀} {B_N B_M : StarSubalgebra ℂ D.alg} {p p' : D.alg} {r : ℝ}

/-- An operator of the larger algebra times the idempotent is `r` times the expectation of this
product times the idempotent. -/
theorem mul_rep_eq_of_idempotent (hr : r ≠ 0) (hp' : p' ∈ B_N) (hpp' : p' * p = p)
    (habs : ∀ x ∈ B_M, ∃ y ∈ B_N, x * p = y * p)
    (htr : ∀ y ∈ B_N, D.tr (y * p) = (r : ℂ)⁻¹ * D.tr (y * p'))
    {w : D.Space →L[ℂ] D.Space} (hw : w ∈ D.subAlg B_M) :
    w * D.rep p = (r : ℂ) • (VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
      (fun v => ⟪D.Ω, v D.Ω⟫_ℂ) (w * D.rep p) * D.rep p) := by
  set τ := fun v : D.Space →L[ℂ] D.Space => ⟪D.Ω, v D.Ω⟫_ℂ
  set EP := VonNeumannAlgebra.traceExpectation (D.subAlg B_N) τ with hEP
  have hτ := D.isTrace_vnAlg
  have hPV : D.subAlg B_N ≤ D.vnAlg := subAlg_le_vnAlg _
  have hexp := hτ.isExpectation_traceExpectation hPV
  set e := D.rep p with he
  have heV : e ∈ D.vnAlg := D.rep_mem_vnAlg _
  have hV : ∀ {v}, v ∈ D.subAlg B_M → v ∈ D.vnAlg := fun hv => subAlg_le_vnAlg _ hv
  have hEV : ∀ {v}, v ∈ D.vnAlg → EP v ∈ D.vnAlg :=
    fun hv => hPV (hτ.traceExpectation_mem hPV hv)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have hcalg : ∀ a ∈ B_M, D.rep a * e = (r : ℂ) • (EP (D.rep a * e) * e) := by
    intro a ha
    obtain ⟨y, hy, hye⟩ := habs a ha
    have h : EP (D.rep a * e) = D.rep ((r : ℂ)⁻¹ • (y * p')) := by
      refine traceExpectation_eq_of_forall_mem (mul_mem (D.rep_mem_vnAlg a) heV)
        (rep_mem_subAlg (B_N.smul_mem (mul_mem hy hp') _)) fun b hb => ?_
      rw [he, ← D.rep_mul, ← D.rep_mul, ← D.rep_mul, D.inner_Ω_rep, D.inner_Ω_rep, hye,
        smul_mul_assoc, map_smul, smul_eq_mul, D.tr_mul_comm (y * p), ← mul_assoc,
        htr _ (mul_mem hb hy), D.tr_mul_comm (y * p'), ← mul_assoc]
    rw [h, D.rep_smul, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hrC, one_smul, he, ← D.rep_mul,
      ← D.rep_mul, hye, mul_assoc, hpp']
  refine D.eq_of_apply_Ω_eq (mul_mem (hV hw) heV)
    (D.vnAlg.toStarSubalgebra.smul_mem (mul_mem (hEV (mul_mem (hV hw) heV)) heV) _) ?_
  have hbound : ∀ v v', v ∈ D.subAlg B_M → v' ∈ D.subAlg B_M →
      ‖(v * e) D.Ω - (v' * e) D.Ω‖ ≤ ‖e‖ * ‖(v - v') D.Ω‖ := by
    intro v v' hv hv'
    rw [← sub_apply, ← sub_mul]
    exact D.norm_mul_apply_Ω_le (sub_mem (hV hv) (hV hv')) heV
  refine eq_of_forall_rep_eq (fun v => (v * e) D.Ω)
    (fun v => ((r : ℂ) • (EP (v * e) * e)) D.Ω) (max ‖e‖ (‖(r : ℂ)‖ * (‖e‖ * ‖e‖)))
    (fun v hv v' hv' => (hbound v v' hv hv').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) ?_
    (fun a ha => congrArg (fun f : D.Space →L[ℂ] D.Space => f D.Ω) (hcalg a ha)) hw
  intro v hv v' hv'
  have h1 := mul_mem (hV hv) heV
  have h2 := mul_mem (hV hv') heV
  rw [← sub_apply, ← smul_sub, ← sub_mul, ← hexp.map_sub h1 h2, ← sub_mul, smul_apply, norm_smul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have h3 := mul_mem (sub_mem (hV hv) (hV hv')) heV
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (D.norm_mul_apply_Ω_le (hEV h3) heV).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_traceExpectation_apply_Ω_le _ h3).trans
    (D.norm_mul_apply_Ω_le (sub_mem (hV hv) (hV hv')) heV)

/-- **The index from an idempotent.** The Jones index of the two factors is `r`. -/
theorem jonesIndex_subAlg_eq_of_idempotent (hr : r ≠ 0) (hle : B_N ≤ B_M)
    (hN : (D.subAlg B_N).IsFactorB) (hM : (D.subAlg B_M).IsFactorB)
    (hp : p ∈ B_M) (hpp : p * p = p) (hp0 : D.tr p ≠ 0) (hp' : p' ∈ B_N) (hpp' : p' * p = p)
    (habs : ∀ x ∈ B_M, ∃ y ∈ B_N, x * p = y * p)
    (htr : ∀ y ∈ B_N, D.tr (y * p) = (r : ℂ)⁻¹ * D.tr (y * p')) :
    VonNeumannAlgebra.jonesIndex (D.subAlg B_N) (D.subAlg B_M) = ENNReal.ofReal r := by
  set M := D.subAlg B_M
  set P := D.subAlg B_N
  set τ := fun w : D.Space →L[ℂ] D.Space => ⟪D.Ω, w D.Ω⟫_ℂ with hτdef
  set EP := VonNeumannAlgebra.traceExpectation P τ with hEP
  set e := D.rep p with he
  have hPM : P ≤ M := subAlg_mono hle
  have hτV := D.isTrace_vnAlg
  have hτP := isTrace_subAlg (D := D) B_N
  have hPV : P ≤ D.vnAlg := subAlg_le_vnAlg _
  have hMV : M ≤ D.vnAlg := subAlg_le_vnAlg _
  have hexp := hτV.isExpectation_traceExpectation hPV
  have heM : e ∈ M := rep_mem_subAlg hp
  have hee : e * e = e := by rw [he, ← D.rep_mul, hpp]
  -- `1` is a finite sum `∑ a j * e * b j`, as the factor is simple
  let I : Set (D.Space →L[ℂ] D.Space) := {w | ∃ (n : ℕ) (a b : Fin n → D.Space →L[ℂ] D.Space),
    (∀ j, a j ∈ M) ∧ (∀ j, b j ∈ M) ∧ w = ∑ j, a j * e * b j}
  have hone : (1 : D.Space →L[ℂ] D.Space) ∈ I := by
    refine hM.one_mem_of_isTrace (isTrace_subAlg _) I ?_ ?_ ?_
      ⟨e, ⟨1, fun _ => 1, fun _ => 1, fun _ => one_mem _, fun _ => one_mem _, by simp⟩, heM, ?_⟩
    · rintro _ ⟨n, a, b, ha, hb, rfl⟩ _ ⟨n', a', b', ha', hb', rfl⟩
      refine ⟨n + n', Fin.append a a', Fin.append b b', fun j => ?_, fun j => ?_, ?_⟩
      · induction j using Fin.addCases <;> simp [ha, ha']
      · induction j using Fin.addCases <;> simp [hb, hb']
      · simp [Fin.sum_univ_add]
    · rintro m hm _ ⟨n, a, b, ha, hb, rfl⟩
      exact ⟨n, fun j => m * a j, b, fun j => mul_mem hm (ha j), hb,
        by simp only [Finset.mul_sum, mul_assoc]⟩
    · rintro m hm _ ⟨n, a, b, ha, hb, rfl⟩
      exact ⟨n, a, fun j => b j * m, ha, fun j => mul_mem (hb j) hm,
        by simp only [Finset.sum_mul, mul_assoc]⟩
    · intro h
      refine hp0 ?_
      rw [← D.inner_Ω_rep, ← he, h]
      simp
  obtain ⟨n, a, b, ha, hb, hab⟩ := hone
  let f : Fin n → (D.Space →L[ℂ] D.Space) → (D.Space →L[ℂ] D.Space) :=
    fun j w => (r : ℂ) • EP (w * a j * e)
  have hmem : ∀ (j : Fin n) {w}, w ∈ M → w * a j * e ∈ D.vnAlg := fun j _ hw =>
    hMV (mul_mem (mul_mem hw (ha j)) heM)
  have hdual : VonNeumannAlgebra.IsDualBasis P M (fun j => e * b j) f := by
    refine ⟨fun j => mul_mem heM (hb j), fun j w hw =>
      P.toStarSubalgebra.smul_mem (hτV.traceExpectation_mem hPV (hmem j hw)) _, ?_, ?_, ?_⟩
    · intro j w hw w' hw'
      simp only [f, hEP, hτdef]
      rw [add_mul, add_mul, hexp.map_add (hmem j hw) (hmem j hw'), smul_add]
    · intro j y hy w hw
      simp only [f, hEP, hτdef]
      rw [mul_assoc y, mul_assoc y, hexp.map_mul_left hy (hmem j hw), mul_smul_comm]
    · intro w hw
      calc ∑ j, f j w * (e * b j) = ∑ j, w * a j * e * b j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [f]
            rw [smul_mul_assoc, ← mul_assoc, ← smul_mul_assoc,
              ← mul_rep_eq_of_idempotent hr hp' hpp' habs htr (mul_mem hw (ha j))]
        _ = w := by
            simp only [mul_assoc]
            rw [← Finset.mul_sum]
            simp only [← mul_assoc]
            rw [← hab, mul_one]
  refine VonNeumannAlgebra.jonesIndex_eq_of_isDualBasis hPM ⟨_, hτP⟩ hdual r fun τ' hτ' => ?_
  have hterm : ∀ j, τ' (f j (e * b j)) = (r : ℂ) * τ (a j * e * b j) := by
    intro j
    have hbM : e * b j ∈ M := mul_mem heM (hb j)
    have hmemP : f j (e * b j) ∈ P :=
      P.toStarSubalgebra.smul_mem (hτV.traceExpectation_mem hPV (hmem j hbM)) _
    rw [hτP.eq_of_isFactor hN hτ' hmemP]
    simp only [f, hEP, hτdef, smul_apply, inner_smul_right]
    congr 1
    refine (hτV.traceExpectation_trace hPV (hmem j hbM)).trans ?_
    have hc : ⟪D.Ω, (e * b j * a j * e) D.Ω⟫_ℂ = ⟪D.Ω, (e * (e * b j * a j)) D.Ω⟫_ℂ :=
      hτV.mul_comm (hMV (mul_mem hbM (ha j))) (hMV heM)
    show ⟪D.Ω, (e * b j * a j * e) D.Ω⟫_ℂ = _
    rw [hc, ← mul_assoc, ← mul_assoc, hee, mul_assoc (a j),
      ← hτV.mul_comm (hMV hbM) (hMV (ha j))]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum]
  have hsum : ∑ j, τ (a j * e * b j) = 1 := by
    simp only [τ]
    rw [← inner_sum, ← sum_apply, ← hab, one_apply_eq_self, inner_self_eq_norm_sq_to_K, D.norm_Ω]
    simp
  rw [hsum]
  simp

end TracialData
