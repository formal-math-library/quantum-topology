import Canon.Other.Proofs.Lemmas.FiniteType.KZ.EndpointTransport
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.HexagonPath
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Phi

/-!
# The hexagon relation for the associator of the KZ equation

With `a + b + c = 0`, the tangential solutions of `(a / z + b / (z - 1)) dz` at the end point of
`hexagonPath` and of the same form pulled back by `z ↦ 1 - z⁻¹`, at the end point of
`hexagonImage`, solve one equation along the path. Comparing them at the two ends of the path gives
`Canon.NilpotentODE.phi_hexagon`, and with it `Canon.NilpotentODE.phi_hexagon_of_commute`, in the
form of the axiom for an associator.
-/

noncomputable section

open Set Filter Topology NormedSpace Canon.KZ
open Complex (I)

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {V : Submodule ℂ 𝔸} {n : ℕ} {a b c : 𝔸}

/-- On the segment from `0` to `1 / 2` the tangential solution is the base solution. -/
theorem isTangentialSolution_half (h : IsNilpotentSpace V n) (ha : a ∈ V) (hb : b ∈ V) :
    IsTangentialSolution a (segmentRegular (kzField b) (1 / 2))
      (fun t => kzBase a b (t / 2) * logExp (-a) (1 / 2)) 2 := by
  refine (isTangentialSolution_kzBase h ha hb).comp (φ := fun t => t / 2) (φ' := fun _ => 1 / 2)
    (by norm_num) two_pos (fun t ht => ⟨half_pos ht.1, by linarith [ht.2]⟩)
    (fun t _ => (hasDerivAt_id' t).div_const 2) ?_ fun t ht => ?_
  · refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
    field_simp [(mem_Ioi.1 ht).ne']
  · have h0 : (t : ℂ) ≠ 0 := by simpa using ht.1.ne'
    have h1 : (t : ℂ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ht.2.ne)
    simp only [poleCoeff, kzRegular, segmentRegular, kzField, ← Complex.coe_smul, smul_add,
      smul_smul]
    push_cast
    congr 2 <;> field_simp

/-- On the segment from `0` to `-1` the tangential solution is the base solution of the exchanged
arguments composed with `t ↦ t / (1 + t)`. -/
theorem isTangentialSolution_neg_one (h : IsNilpotentSpace V n) (ha : a ∈ V) (hb : b ∈ V)
    (habc : a + b + c = 0) :
    IsTangentialSolution b (segmentRegular (kzField c) (-1)) 
      (fun t => kzBase b a (t / (1 + t))) 2 := by
  have hφ : MapsTo (fun t : ℝ => t / (1 + t)) (Ioo 0 2) (Ioo 0 1) := fun t ht =>
    ⟨div_pos ht.1 (by linarith [ht.1]),
      (div_lt_one (by linarith [ht.1])).2 (by linarith [ht.1])⟩
  have := (isTangentialSolution_kzBase h hb ha).comp (R' := segmentRegular (kzField c) (-1))
    (μ := 1)
    (φ' := fun t => 1 / (1 + t) ^ 2) one_pos two_pos hφ (fun t ht => ?_) ?_ fun t ht => ?_
  · simpa [logExp_one] using this
  · have h1 : (1 + t) ≠ 0 := by linarith [ht.1]
    refine ((hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).const_add 1) h1).congr_deriv ?_
    ring
  · have hlim : Tendsto (fun t : ℝ => (1 + t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have := ((tendsto_id (x := 𝓝 (0 : ℝ))).const_add 1).inv₀ (by norm_num)
      simpa using this.mono_left nhdsWithin_le_nhds
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
    have := mem_Ioi.1 ht
    field_simp
  · have h0 : (t : ℂ) ≠ 0 := by simpa using ht.1.ne'
    have h1 : (1 : ℂ) + t ≠ 0 := by exact_mod_cast (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne'
    obtain rfl : c = -a - b := by rw [← sub_eq_zero, ← habc]; abel
    simp only [poleCoeff, kzRegular, segmentRegular, kzField, ← Complex.coe_smul, smul_add,
      smul_smul,
      smul_sub, smul_neg]
    push_cast
    rw [show (t : ℂ) / (1 + t) - 1 = -(1 + t : ℂ)⁻¹ by field_simp; ring,
      show (t : ℂ) * -1 - 1 = -(1 + t) by ring]
    match_scalars <;> field_simp
    ring

/-- The end values along the fixed point of `z ↦ 1 - z⁻¹` for the arguments `(a, b)` and `(b, c)`
differ by the associator and a half turn. -/
theorem endpoint_eq_mul_phi (h : IsNilpotentSpace V n) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (habc : a + b + c = 0) {g g' : ℝ → 𝔸}
    (hg : IsTangentialSolution a (segmentRegular (kzField b) (hexagonPath 1)) g 2)
    (hg' : IsTangentialSolution b (segmentRegular (kzField c) (hexagonPath 1)) g' 2) :
    g 1 * exp (Complex.log (hexagonPath 1) • a) =
      g' 1 * exp (Complex.log (hexagonPath 1) • b) *
        (exp (-(Real.pi * I) • b) * phi a b) := by
  have hseg : ∀ σ ∈ Ioo (-1 : ℝ) 2, ∀ t ∈ Ico (0 : ℝ) 2, (t : ℂ) * hexagonPath σ ∈
      ({1}ᶜ : Set ℂ) := fun σ _ t ht => sub_ne_zero.1 (hexagonPath_segment σ ht.2)
  have hseg' : ∀ σ ∈ Ioo (-1 : ℝ) 2, ∀ t ∈ Ico (0 : ℝ) 2, (t : ℂ) * hexagonImage σ ∈
      ({1}ᶜ : Set ℂ) := fun σ _ t ht => sub_ne_zero.1 (hexagonImage_segment σ ht.1)
  have hex : ∀ σ ∈ Ioo (-1 : ℝ) 2,
      ∃ G, IsTangentialSolution a (segmentRegular (kzField b) (hexagonPath σ)) G 2 := fun σ hσ =>
    exists_isTangentialSolution h two_pos ha
      (continuousOn_segmentRegular (differentiableOn_kzField b).continuousOn (hseg σ hσ))
      fun t _ => segmentRegular_mem (kzField_mem hb) _ t
  have hex' : ∀ σ ∈ Ioo (-1 : ℝ) 2,
      ∃ G, IsTangentialSolution b (segmentRegular (kzField c) (hexagonImage σ)) G 2 := fun σ hσ =>
    exists_isTangentialSolution h two_pos hb
      (continuousOn_segmentRegular (differentiableOn_kzField c).continuousOn (hseg' σ hσ))
      fun t _ => segmentRegular_mem (kzField_mem hc) _ t
  choose! G hG using hex
  choose! G' hG' using hex'
  have hq' : Differentiable ℝ fun σ => Real.sqrt 3 / 2 * I / hexagonPath σ ^ 2 := fun σ =>
    (((hasDerivAt_const σ _).div ((hasDerivAt_hexagonPath σ).pow 2)
      (pow_ne_zero 2 (hexagonPath_ne_zero σ)))).differentiableAt
  have hP := isSolutionOn_endpoint h ha (kzField_mem hb) isOpen_compl_singleton
    (differentiableOn_kzField b) (q := hexagonPath)
    (q' := fun _ => Real.sqrt 3 / 2 * I) (L := fun σ => Complex.log (hexagonPath σ))
    (fun σ _ => hasDerivAt_hexagonPath σ) (differentiableOn_const _)
    (fun σ _ => (hasDerivAt_hexagonPath σ).clog_real (hexagonPath_mem_slitPlane σ))
    one_lt_two hseg (fun σ _ => hexagonPath_ne_zero σ) hG
  have hP' := isSolutionOn_endpoint h hb (kzField_mem hc) isOpen_compl_singleton
    (differentiableOn_kzField c) (q := hexagonImage)
    (q' := fun σ => Real.sqrt 3 / 2 * I / hexagonPath σ ^ 2) (L := hexagonImageLog)
    (fun σ _ => hasDerivAt_hexagonImage σ) hq'.differentiableOn
    (fun σ _ => hasDerivAt_hexagonImageLog σ) one_lt_two hseg'
    (fun σ _ => hexagonImage_ne_zero σ) hG'
  have hω : ∀ σ, radialCoeff b (kzField c) (hexagonImage σ)
      (Real.sqrt 3 / 2 * I / hexagonPath σ ^ 2) 1 =
      radialCoeff a (kzField b) (hexagonPath σ) (Real.sqrt 3 / 2 * I) 1 := by
    intro σ
    have h0 := hexagonPath_ne_zero σ
    have h1 := hexagonPath_sub_one_ne_zero σ
    obtain rfl : c = -a - b := by rw [← sub_eq_zero, ← habc]; abel
    simp only [radialCoeff, kzField, hexagonImage]
    push_cast
    match_scalars <;> field_simp <;> ring
  set K := exp (-(Real.pi * I) • b) * phi a b
  have hsol : IsSolutionOn
      (fun σ => radialCoeff a (kzField b) (hexagonPath σ) (Real.sqrt 3 / 2 * I) 1)
      (fun σ => G' σ 1 * exp (hexagonImageLog σ • b) * K) (Ioo (-1) 2) := fun σ hσ =>
    ((hP'.mul_const K) σ hσ).congr_deriv (by simp only [hω])
  have hmem₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hmem₁ : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have h12 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hG₀ : G 0 1 = kzBase a b (1 / 2) * logExp (-a) (1 / 2) := by
    have := (hG 0 hmem₀).eqOn h ha (fun t _ => segmentRegular_mem (kzField_mem hb) _ t)
      (by rw [hexagonPath_zero]; exact isTangentialSolution_half h ha hb) h12
    simpa using this
  have hG'₀ : G' 0 1 = kzBase b a (1 / 2) := by
    have := (hG' 0 hmem₀).eqOn h hb (fun t _ => segmentRegular_mem (kzField_mem hc) _ t)
      (by rw [hexagonImage_zero]; exact isTangentialSolution_neg_one h ha hb habc) h12
    norm_num at this ⊢
    exact this
  have hlog : Complex.log (1 / 2) = ((Real.log (1 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hstart : G 0 1 * exp (Complex.log (hexagonPath 0) • a) =
      G' 0 1 * exp (hexagonImageLog 0 • b) * K := by
    rw [hG₀, hG'₀, hexagonPath_zero, hlog, hexagonImageLog_zero, mul_assoc, mul_assoc,
      ← mul_assoc (exp _) (exp _) (phi a b), exp_smul_mul_neg, one_mul]
    change kzBase a b (1 / 2) * (logExp (-a) (1 / 2) * logExp a (1 / 2)) = _
    rw [logExp_neg_mul, mul_one, kzBase_eq_reflect_mul_phi h ha hb hm]
    norm_num
  have key := hP.eqOn h.pow_eq_bot hsol
    (fun σ _ => V.add_mem (V.smul_mem _ ha) (V.smul_mem _ (kzField_mem hb _))) isOpen_Ioo
    isPreconnected_Ioo
    (l := pure 0) (mem_pure.2 hmem₀) (tendsto_pure_nhds _ 0)
    (by
      have := tendsto_pure_nhds (fun σ => G' σ 1 * exp (hexagonImageLog σ • b) * K) (0 : ℝ)
      rwa [← hstart] at this) hmem₁
  have h₁ := (hG 1 hmem₁).eqOn h ha (fun t _ => segmentRegular_mem (kzField_mem hb) _ t) hg h12
  have h₁' := (hG' 1 hmem₁).eqOn h hb (fun t _ => segmentRegular_mem (kzField_mem hc) _ t)
    (by rw [hexagonImage_one]; exact hg') h12
  simpa only [h₁, h₁', hexagonImageLog_one] using key

/-- **Hexagon relation**, in cyclic form: for `a + b + c = 0` in a nilpotent space. -/
theorem phi_hexagon (h : IsNilpotentSpace V n) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (habc : a + b + c = 0) :
    exp (-(Real.pi * I) • a) * phi c a * exp (-(Real.pi * I) • c) * phi b c *
      exp (-(Real.pi * I) • b) * phi a b = 1 := by
  have hseg : ∀ t ∈ Ico (0 : ℝ) 2, (t : ℂ) * hexagonPath 1 ∈ ({1}ᶜ : Set ℂ) :=
    fun t ht => sub_ne_zero.1 (hexagonPath_segment 1 ht.2)
  have hex : ∀ {x y : 𝔸}, x ∈ V → y ∈ V →
      ∃ G, IsTangentialSolution x (segmentRegular (kzField y) (hexagonPath 1)) G 2 :=
    fun {x y} hx hy =>
    exists_isTangentialSolution h two_pos hx
      (continuousOn_segmentRegular (differentiableOn_kzField y).continuousOn hseg)
      fun t _ => segmentRegular_mem (kzField_mem hy) _ t
  obtain ⟨f, hf⟩ := hex ha hb
  obtain ⟨f', hf'⟩ := hex hb hc
  obtain ⟨f'', hf''⟩ := hex hc ha
  have e₁ := endpoint_eq_mul_phi h ha hb hc habc hf hf'
  have e₂ := endpoint_eq_mul_phi h hb hc ha (by rw [← habc]; abel) hf' hf''
  have e₃ := endpoint_eq_mul_phi h hc ha hb (by rw [← habc]; abel) hf'' hf
  have hu : IsUnit (f 1 * exp (Complex.log (hexagonPath 1) • a)) :=
    (hf.isUnit h ha (continuousOn_segmentRegular (differentiableOn_kzField b).continuousOn hseg)
      (fun t _ => segmentRegular_mem (kzField_mem hb) _ t)
      (by norm_num)).mul (isUnit_exp_smul a _)
  rw [e₂, e₃] at e₁
  refine hu.mul_left_cancel ?_
  rw [mul_one]
  simpa only [mul_assoc] using e₁.symm

/-- **Hexagon relation** for three arguments whose sum commutes with each of them. -/
theorem phi_hexagon_of_commute (h : IsNilpotentSpace V n) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hTa : Commute (a + b + c) a) (hTb : Commute (a + b + c) b) :
    phi b c * exp ((Real.pi * I : ℂ) • (a + c)) * phi a b =
      exp ((Real.pi * I : ℂ) • c) * phi a c * exp ((Real.pi * I : ℂ) • a) := by
  set T := a + b + c with hTdef
  have hT : T ∈ V := V.add_mem (V.add_mem ha hb) hc
  set c' := -a - b with hc'def
  have hc' : c' ∈ V := V.sub_mem (V.neg_mem ha) hb
  have hTc' : Commute T c' := hTa.neg_right.sub_right hTb
  have hcc : c = c' + T := by rw [hc'def, hTdef]; abel
  let := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have e₁ : exp ((Real.pi * I : ℂ) • (a + c)) =
      exp ((Real.pi * I : ℂ) • T) * exp (-(Real.pi * I : ℂ) • b) := by
    rw [← exp_add_of_commute ((hTb.smul_left _).smul_right _), neg_smul, ← sub_eq_add_neg,
      ← smul_sub, hTdef, add_right_comm, add_sub_cancel_right]
  have e₂ : exp ((Real.pi * I : ℂ) • c) =
      exp ((Real.pi * I : ℂ) • T) * exp ((Real.pi * I : ℂ) • c') := by
    rw [← exp_add_of_commute ((hTc'.smul_left _).smul_right _), ← smul_add, add_comm, ← hcc]
  have hphi : ∀ {x : 𝔸}, x ∈ V → Commute T x → phi x c = phi x c' := fun {x} hx hTx => by
    simpa [← hcc] using phi_add_central h hx hc' V.zero_mem hT (Commute.zero_left x)
      (Commute.zero_left c') hTx hTc' (Commute.zero_left T)
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hcomm : Commute T (phi b c') := by
    obtain ⟨u, hu⟩ := isUnit_kzBase h hc' hb hm
    have hTu : Commute T (↑u : 𝔸) := hu ▸ commute_kzBase h hc' hb hTc' hTb hm
    rw [phi, ← hu, Ring.inverse_unit]
    exact hTu.units_inv_right.mul_right (commute_kzBase h hb hc' hTb hTc' hm)
  have hinv : exp (-(Real.pi * I : ℂ) • a) * phi c' a * exp (-(Real.pi * I : ℂ) • c') *
      (phi b c' * exp (-(Real.pi * I : ℂ) • b) * phi a b) = 1 := by
    simpa only [mul_assoc] using phi_hexagon h ha hb hc' (by rw [hc'def]; abel)
  have hleft : exp ((Real.pi * I : ℂ) • c') * phi a c' * exp ((Real.pi * I : ℂ) • a) *
      (exp (-(Real.pi * I : ℂ) • a) * phi c' a * exp (-(Real.pi * I : ℂ) • c')) = 1 := by
    simp only [← mul_assoc]
    rw [mul_assoc (_ * _) (exp _) (exp _), exp_smul_mul_neg, mul_one,
      mul_assoc (exp _) (phi a c'), phi_swap_mul_phi h hc' ha, mul_one, exp_smul_mul_neg]
  have key := left_inv_eq_right_inv hleft hinv
  simp only [mul_assoc] at key
  rw [hphi hb hTb, hphi ha hTa, e₁, e₂, ← mul_assoc (phi b c'),
    ((hcomm.smul_left (Real.pi * I : ℂ)).exp_left).symm.eq]
  simp only [mul_assoc, key]

end Canon.NilpotentODE
