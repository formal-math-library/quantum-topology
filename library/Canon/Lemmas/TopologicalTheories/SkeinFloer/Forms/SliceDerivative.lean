/-
The derivative of the slice of the last pair.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.PrefixDerivative
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.TwistedSlice

/-!
# The derivative of the slice

Where the slice is defined its derivative carries a variation `G C` of the product `C` to a pair
of traceless variations of the last pair, whose commutator varies as `-C⁻¹` does.  The slice is
transversal to conjugation.

## Main results

* `FarTopology.SkeinFloer.blockCocycle_sliceDeriv`: the derivative of the commutator of the slice.
* `FarTopology.SkeinFloer.eq_zero_of_sliceDeriv_eq_conj`: transversality to conjugation.
-/

open Matrix Filter Topology
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {C : Matrix (Fin 2) (Fin 2) ℂ}

/-- The slice is defined near a product where it is. -/
theorem eventually_mem_sliceDomain (hC : C ∈ sliceDomain) : ∀ᶠ C' in 𝓝 C, C' ∈ sliceDomain := by
  have hT : Continuous fun C : Matrix (Fin 2) (Fin 2) ℂ => torusTarget C :=
    continuous_id.matrix_adjugate.neg
  have hden : Continuous fun C : Matrix (Fin 2) (Fin 2) ℂ => 2 - (torusTarget C).trace :=
    continuous_const.sub hT.matrix_trace
  have hr : ContinuousAt sliceSlope C :=
    ((hT.matrix_elem 1 0).sub (hT.matrix_elem 0 1)).continuousAt.div hden.continuousAt hC.1
  have hr2 : ContinuousAt (fun C => 1 + sliceSlope C ^ 2) C := continuousAt_const.add (hr.pow 2)
  have hf : ContinuousAt sliceFactor C := hr2.cpow continuousAt_const (Or.inl hC.2.1)
  have hB : ContinuousAt sliceSnd C :=
    hf.smul ((hr.smul continuousAt_const).add continuousAt_const)
  have hM : ContinuousAt sliceIntertwiner C :=
    (((hT.continuousAt.mul hB).sub ((hf.mul hr).smul continuousAt_const)).mul
      continuousAt_const).add (continuousAt_const.mul (hf.smul continuousAt_const))
  filter_upwards [hden.continuousAt.eventually_ne hC.1,
    (Complex.continuous_re.continuousAt.comp hr2).eventually_const_lt hC.2.1,
    (Complex.continuous_re.continuousAt.comp
      (continuous_id.matrix_det.continuousAt.comp hM)).eventually_const_lt hC.2.2]
    with C' h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The entries of the slice are differentiable where it is defined. -/
theorem differentiableAt_slice_entry (hC : C ∈ sliceDomain) (r c : Fin 2) :
    DifferentiableAt ℂ (fun M : Fin 2 → Fin 2 → ℂ => sliceFst (Matrix.of M) r c)
        (Matrix.of.symm C) ∧
      DifferentiableAt ℂ (fun M : Fin 2 → Fin 2 → ℂ => sliceSnd (Matrix.of M) r c)
        (Matrix.of.symm C) := by
  have h := analyticAt_slice (f := fun M : Fin 2 → Fin 2 → ℂ => Matrix.of M)
    (x := Matrix.of.symm C) (fun i j => ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin 2 => ℂ) j).comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)).analyticAt _) (by simpa using hC) r c
  exact ⟨h.1.differentiableAt, h.2.differentiableAt⟩

/-- The variation of the first matrix of the last pair along a variation `G * C` of the product. -/
abbrev sliceFstDeriv (C : Matrix (Fin 2) (Fin 2) ℂ) :=
  entryLogDeriv sliceFst C

/-- The variation of the second matrix of the last pair along a variation `G * C` of the product. -/
abbrev sliceSndDeriv (C : Matrix (Fin 2) (Fin 2) ℂ) :=
  entryLogDeriv sliceSnd C

variable (hdet : C.det = 1) (hC : C ∈ sliceDomain)

/-- The last pair in `SL₂(ℂ)`. -/
def sliceSpecial : SL(2, ℂ) × SL(2, ℂ) :=
  (⟨sliceFst C, det_sliceFst hC⟩, ⟨sliceSnd C, det_sliceSnd hC⟩)

include hdet hC in
/-- The slice along a line `(1 + t G) C` of the product. -/
theorem hasLogDerivAt_slice_line (G : Matrix (Fin 2) (Fin 2) ℂ) :
    HasLogDerivAt (fun t : ℂ => (1 + t • G) * C) (fun t => t • G) 0 ∧
      HasLogDerivAt (fun t : ℂ => sliceFst ((1 + t • G) * C))
          (fun t => sliceFstDeriv C (t • G)) 0 ∧
        HasLogDerivAt (fun t : ℂ => sliceSnd ((1 + t • G) * C))
          (fun t => sliceSndDeriv C (t • G)) 0 := by
  have hF : HasLogDerivAt (fun t : ℂ => (1 + t • G) * C) (fun t => t • G) 0 := by
    refine ⟨by simp [hdet], fun r c => ⟨ContinuousLinearMap.toSpanSingleton ℂ ((G * C) r c),
      ?_, fun t => by simp⟩⟩
    have h := ((hasDerivAt_id (0 : ℂ)).mul_const ((G * C) r c)).const_add (C r c)
    simpa [add_mul, smul_mul] using h.hasFDerivAt
  have h0 : (fun t : ℂ => (1 + t • G) * C) 0 = C := by simp
  refine ⟨hF, ?_, ?_⟩
  · have h := hF.comp (S := sliceFst) (by simp only [h0]; exact det_sliceFst hC)
      (fun r c => by simp only [h0]; exact (differentiableAt_slice_entry hC r c).1)
    simpa using h
  · have h := hF.comp (S := sliceSnd) (by simp only [h0]; exact det_sliceSnd hC)
      (fun r c => by simp only [h0]; exact (differentiableAt_slice_entry hC r c).2)
    simpa using h

/-- A right logarithmic derivative of a curve of determinant one is traceless. -/
theorem trace_eq_zero_of_hasLogDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Matrix (Fin 2) (Fin 2) ℂ} {D : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hF : HasLogDerivAt F D x) (h1 : ∀ᶠ y in 𝓝 x, (F y).det = 1) (v : E) : (D v).trace = 0 := by
  choose L hL hL' using hF.2
  have h := ((hL 0 0).mul (hL 1 1)).sub ((hL 0 1).mul (hL 1 0))
  have he : (fun y => F y 0 0 * F y 1 1 - F y 0 1 * F y 1 0) =ᶠ[𝓝 x] fun _ => (1 : ℂ) :=
    h1.mono fun y hy => (Matrix.det_fin_two (F y)).symm.trans hy
  have h0 := congrArg (fun T : E →L[ℂ] ℂ => T v)
    ((h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (1 : ℂ) x))
  have hd := hF.1
  rw [Matrix.det_fin_two] at hd
  simp [hL', Matrix.mul_apply, Fin.sum_univ_two] at h0
  rw [Matrix.trace_fin_two]
  linear_combination h0 - (D v 0 0 + D v 1 1) * hd

/-- Functions equal near a point have the same right logarithmic derivative. -/
theorem HasLogDerivAt.unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F F' : E → Matrix (Fin 2) (Fin 2) ℂ} {D D' : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hF : HasLogDerivAt F D x) (hF' : HasLogDerivAt F' D' x) (he : F =ᶠ[𝓝 x] F') (v : E) :
    D v = D' v := by
  choose L hL hL' using hF.2
  choose L' hL'' hL''' using hF'.2
  have h : D v * F x = D' v * F x := by
    ext r c
    have hu := ((hL r c).congr_of_eventuallyEq
      (he.symm.mono fun y hy => congrFun (congrFun hy r) c)).unique (hL'' r c)
    conv_rhs => rw [he.self_of_nhds]
    rw [← hL' r c v, hu, hL''' r c v]
  calc D v = D v * F x * (F x).adjugate := by
        rw [Matrix.mul_assoc, mul_adjugate, hF.1, one_smul, Matrix.mul_one]
    _ = D' v := by rw [h, Matrix.mul_assoc, mul_adjugate, hF.1, one_smul, Matrix.mul_one]

/-- The negative has the same right logarithmic derivative. -/
theorem HasLogDerivAt.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Matrix (Fin 2) (Fin 2) ℂ} {D : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hF : HasLogDerivAt F D x) : HasLogDerivAt (fun y => -F y) D x := by
  refine ⟨by simp [Matrix.det_neg, hF.1], fun r c => ?_⟩
  obtain ⟨L, hL, hL'⟩ := hF.2 r c
  exact ⟨-L, hL.fun_neg, fun v => by simp [hL' v]⟩

include hdet hC in
/-- The variations of the slice are traceless. -/
theorem trace_sliceDeriv (G : Matrix (Fin 2) (Fin 2) ℂ) :
    (sliceFstDeriv C G).trace = 0 ∧ (sliceSndDeriv C G).trace = 0 := by
  obtain ⟨-, hA, hB⟩ := hasLogDerivAt_slice_line hdet hC G
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), (1 + t • G) * C ∈ sliceDomain := by
    have hc : Continuous fun t : ℂ => (1 + t • G) * C := by fun_prop
    exact hc.continuousAt.eventually (by simpa using eventually_mem_sliceDomain hC)
  exact ⟨by simpa using trace_eq_zero_of_hasLogDerivAt hA (hev.mono fun t ht => det_sliceFst ht) 1,
    by simpa using trace_eq_zero_of_hasLogDerivAt hB (hev.mono fun t ht => det_sliceSnd ht) 1⟩

include hdet in
/-- The derivative of the commutator of the slice along a nilpotent variation. -/
theorem blockCocycle_sliceDeriv_of_det {N : Matrix (Fin 2) (Fin 2) ℂ} (htr : N.trace = 0)
    (hN : N.det = 0) :
    blockCocycle conjAction (sliceSpecial hC).1 (sliceSpecial hC).2 (sliceFstDeriv C N)
      (sliceSndDeriv C N) 4 = -(C.adjugate * N * C) := by
  obtain ⟨hF, hA, hB⟩ := hasLogDerivAt_slice_line hdet hC N
  obtain ⟨R, hR, -, hR'⟩ := exists_hasLogDerivAt_commutatorLetters hA hB (m := 4) le_rfl
  have hdet' : ∀ t : ℂ, ((1 + t • N) * C).det = 1 := fun t => by
    rw [Matrix.trace_fin_two] at htr
    rw [Matrix.det_fin_two] at hN
    rw [Matrix.det_mul, hdet, mul_one, Matrix.det_fin_two]
    simp
    linear_combination t * htr + t ^ 2 * hN
  have hc : Continuous fun t : ℂ => (1 + t • N) * C := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), (1 + t • N) * C ∈ sliceDomain :=
    hc.continuousAt.eventually (by simpa using eventually_mem_sliceDomain hC)
  have h := hR.unique hF.adjugate.neg (hev.mono fun t ht => by
    show (List.take 4 _).prod = -_
    rw [List.take_of_length_le (by simp [commutatorLetters]),
      prod_commutatorLetters_slice (hdet' t) ht]
    rfl) 1
  rw [hR' 1 (trace_sliceDeriv hdet hC _).1 (trace_sliceDeriv hdet hC _).2] at h
  simp only [sliceSpecial]
  simpa [adjugate_eq_neg_of_trace_eq_zero htr] using h

include hdet in
/-- **The derivative of the commutator of the slice.** -/
theorem blockCocycle_sliceDeriv {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.trace = 0) :
    blockCocycle conjAction (sliceSpecial hC).1 (sliceSpecial hC).2 (sliceFstDeriv C G)
      (sliceSndDeriv C G) 4 = -(C.adjugate * G * C) := by
  let T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    sliceFstDeriv C + conjAction (sliceSpecial hC).1 ∘ₗ sliceSndDeriv C -
        conjAction ((sliceSpecial hC).1 * (sliceSpecial hC).2 * (sliceSpecial hC).1⁻¹) ∘ₗ
          sliceFstDeriv C -
      conjAction ((sliceSpecial hC).1 * (sliceSpecial hC).2 * (sliceSpecial hC).1⁻¹ *
          (sliceSpecial hC).2⁻¹) ∘ₗ sliceSndDeriv C +
      LinearMap.mulRight ℂ C ∘ₗ LinearMap.mulLeft ℂ C.adjugate
  have hT : ∀ N, N.trace = 0 → N.det = 0 → T N = 0 := fun N h1 h2 => by
    have h := eq_neg_iff_add_eq_zero.1 (blockCocycle_sliceDeriv_of_det hdet hC h1 h2)
    simpa [T, blockCocycle] using h
  have h1 := hT !![1, 1; -1, -1] (by simp [Matrix.trace_fin_two]) (by simp [Matrix.det_fin_two])
  have h2 := hT !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two]) (by simp [Matrix.det_fin_two])
  have h3 := hT !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two]) (by simp [Matrix.det_fin_two])
  have hdec : G = G 0 0 • !![1, 1; -1, -1] + (G 0 1 - G 0 0) • !![0, 1; 0, 0] +
      (G 1 0 + G 0 0) • !![0, 0; 1, 0] := by
    rw [Matrix.trace_fin_two] at hG
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination hG
  refine eq_neg_iff_add_eq_zero.2 ?_
  have h : T G = 0 := by
    rw [hdec, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
    simp
  simpa [T, blockCocycle] using h

/-- The derivatives of the entries of a curve from its right logarithmic derivative. -/
theorem HasLogDerivAt.hasDerivAt_entry {F D : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (hF : HasLogDerivAt F D t) (r c : Fin 2) :
    HasDerivAt (fun y => F y r c) ((D 1 * F t) r c) t := by
  obtain ⟨L, hL, hL'⟩ := hF.2 r c
  have h := hL.hasDerivAt
  rwa [hL'] at h

include hdet hC in
/-- The product, conjugated infinitesimally, moves the slice along its own entries: an
infinitesimal conjugation tangent to the slice lies in the span of `pairSnd`. -/
theorem eq_smul_pairSnd_of_sliceSndDeriv {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.trace = 0)
    (hb : sliceSndDeriv C (Y - C * Y * C.adjugate) =
      Y - conjAction (sliceSpecial hC).2 Y) :
    Y = Y 0 1 • pairSnd := by
  obtain ⟨-, -, hB⟩ := hasLogDerivAt_slice_line hdet hC (Y - C * Y * C.adjugate)
  have hd : ∀ r c, HasDerivAt
      (fun t : ℂ => sliceSnd ((1 + t • (Y - C * Y * C.adjugate)) * C) r c)
      ((Y * sliceSnd C - sliceSnd C * Y) r c) 0 := fun r c => by
    have h := hB.hasDerivAt_entry r c
    rw [one_smul, hb, conjAction_apply, zero_smul, add_zero, one_mul] at h
    simpa [sliceSpecial, sub_mul, Matrix.mul_assoc, adjugate_mul,
      det_sliceSnd hC] using h
  have h1 := (hd 0 0).unique (((hd 1 1).congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp [sliceSnd, pairSnd])))
  have h2 := (hd 0 1).unique (((hd 1 0).fun_neg.congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [sliceSnd, pairSnd])))
  have hf : sliceFactor C ≠ 0 := fun h => by simpa [h] using sliceFactor_sq hC
  simp [sliceSnd, pairSnd, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  rw [Matrix.trace_fin_two] at hY
  have e1 : Y 0 1 + Y 1 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : sliceFactor C * (Y 0 1 + Y 1 0) = 0)).resolve_left hf
    linear_combination (-1 / 2 : ℂ) * h1
  have e2 : Y 0 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : sliceFactor C * Y 0 0 = 0)).resolve_left hf
    linear_combination (1 / 4 : ℂ) * h2 + (1 / 2 : ℂ) * sliceFactor C * hY
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairSnd]
  · exact e2
  · linear_combination e1
  · linear_combination hY - e2

/-- Conjugating an intertwiner of the slice by a multiple of `pairSnd`. -/
theorem conj_intertwiner (D : Matrix (Fin 2) (Fin 2) ℂ) (θ b₀ b₁ : ℂ) :
    (θ • pairSnd) * ((D * (b₀ • 1 + b₁ • pairSnd) - b₀ • 1) * -(pairFst * pairSnd) +
        -(pairFst * pairSnd) * (b₁ • pairSnd)) -
      ((D * (b₀ • 1 + b₁ • pairSnd) - b₀ • 1) * -(pairFst * pairSnd) +
        -(pairFst * pairSnd) * (b₁ • pairSnd)) * (θ • pairSnd) -
      ((θ • pairSnd) * D - D * (θ • pairSnd)) * (b₀ • 1 + b₁ • pairSnd) *
        -(pairFst * pairSnd) =
    (-(2 * θ)) • (((D * (b₀ • 1 + b₁ • pairSnd) - b₀ • 1) * -(pairFst * pairSnd) +
        -(pairFst * pairSnd) * (b₁ • pairSnd)) * pairSnd) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
    Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [pairFst, pairSnd] <;> ring

include hdet hC in
/-- **The slice is transversal to conjugation.** -/
theorem eq_zero_of_sliceDeriv_eq_conj {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.trace = 0)
    (ha : sliceFstDeriv C (Y - C * Y * C.adjugate) =
      Y - conjAction (sliceSpecial hC).1 Y)
    (hb : sliceSndDeriv C (Y - C * Y * C.adjugate) =
      Y - conjAction (sliceSpecial hC).2 Y) : Y = 0 := by
  set θ := Y 0 1 with hθ
  have hYJ : Y = θ • pairSnd := eq_smul_pairSnd_of_sliceSndDeriv hdet hC hY hb
  set K := -(pairFst * pairSnd) with hK
  set A := sliceFst C with hAdef
  set B := sliceSnd C with hBdef
  set M := sliceIntertwiner C with hMdef
  set D := torusTarget C with hDdef
  have hB0 : B = B 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B 0 1 • pairSnd := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hBdef, sliceSnd, pairSnd]
  have hYB : Y * B = B * Y := by
    rw [hB0, hYJ]
    simp [mul_add, add_mul, smul_smul, mul_comm]
  have hAdet : A.det = 1 := det_sliceFst hC
  have hBdet : B.det = 1 := det_sliceSnd hC
  obtain ⟨-, hA', hB'⟩ := hasLogDerivAt_slice_line hdet hC (Y - C * Y * C.adjugate)
  set ℓ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => (1 + t • (Y - C * Y * C.adjugate)) * C
    with hℓ
  have hℓ0 : ℓ 0 = C := by simp [hℓ]
  have hBd : ∀ r c, HasDerivAt (fun t => sliceSnd (ℓ t) r c) 0 0 := fun r c => by
    have h := hB'.hasDerivAt_entry r c
    rw [one_smul, hb, conjAction_apply, zero_smul, add_zero, one_mul] at h
    simpa [hℓ, sliceSpecial, sub_mul, Matrix.mul_assoc, adjugate_mul,
      ← hBdef, hBdet, hYB] using h
  have hAd : ∀ r c, HasDerivAt (fun t => sliceFst (ℓ t) r c) ((Y * A - A * Y) r c) 0 :=
    fun r c => by
    have h := hA'.hasDerivAt_entry r c
    rw [one_smul, ha, conjAction_apply, zero_smul, add_zero, one_mul] at h
    simpa [hℓ, sliceSpecial, sub_mul, Matrix.mul_assoc, adjugate_mul,
      ← hAdef, hAdet] using h
  have hDd : ∀ r c, HasDerivAt (fun t => torusTarget (ℓ t) r c) ((Y * D - D * Y) r c) 0 := by
    intro r c
    have he : Y * D - D * Y = -((Y - C * Y * C.adjugate) * C).adjugate := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (C * Y), adjugate_mul, hdet, one_smul, Matrix.mul_one,
        hDdef, torusTarget, hYJ]
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.adjugate_fin_two, Matrix.smul_apply,
        Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
      fin_cases i <;> fin_cases j <;>
        simp [pairSnd] <;> ring
    rw [he]
    have h := ((hasDerivAt_id (0 : ℂ)).mul_const
      ((-((Y - C * Y * C.adjugate) * C).adjugate) r c)).const_add (D r c)
    simp only [one_mul, id_eq] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [hℓ, hDdef, torusTarget, Matrix.adjugate_fin_two]
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hMd : ∀ r c, HasDerivAt (fun t => sliceIntertwiner (ℓ t) r c)
      (((Y * D - D * Y) * B * K) r c) 0 := fun r c => by
    have hDB : ∀ r c, HasDerivAt (fun t => (torusTarget (ℓ t) * sliceSnd (ℓ t)) r c)
        (((Y * D - D * Y) * B) r c) 0 := fun r c => by
      simp only [Matrix.mul_apply (M := torusTarget _), Matrix.mul_apply (N := B)]
      exact HasDerivAt.fun_sum fun l _ => by
        simpa [hℓ0, ← hBdef, ← hDdef] using (hDd r l).fun_mul (hBd l c)
    have h : HasDerivAt (fun t => ∑ l, ((torusTarget (ℓ t) * sliceSnd (ℓ t)) r l -
        sliceSnd (ℓ t) 0 0 * (1 : Matrix (Fin 2) (Fin 2) ℂ) r l) * K l c +
        ∑ l, K r l * (sliceSnd (ℓ t) 0 1 * pairSnd l c))
      (∑ l, ((Y * D - D * Y) * B) r l * K l c + ∑ l, K r l * 0) 0 := by
      refine (HasDerivAt.fun_sum fun l _ => ?_).fun_add (HasDerivAt.fun_sum fun l _ => ?_)
      · simpa using ((hDB r l).fun_sub ((hBd 0 0).mul_const _)).mul_const (K l c)
      · simpa using ((hBd 0 1).mul_const (pairSnd l c)).const_mul (K r l)
    rw [Matrix.mul_apply]
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [sliceIntertwiner, hK, sliceSnd, Matrix.mul_apply, pairSnd, Fin.sum_univ_two]
    fin_cases c <;> simp <;> ring
  have hdetd : DifferentiableAt ℂ (fun t => (sliceIntertwiner (ℓ t)).det) 0 := by
    simp only [Matrix.det_fin_two]
    exact (((hMd 0 0).fun_mul (hMd 1 1)).fun_sub
      ((hMd 0 1).fun_mul (hMd 1 0))).differentiableAt
  have hdet0 : (sliceIntertwiner (ℓ 0)).det ∈ Complex.slitPlane := by
    rw [hℓ0]
    exact Or.inl hC.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ, HasDerivAt
      (fun t => (sliceIntertwiner (ℓ t)).det ^ (-(1 / 2) : ℂ)) μ 0 :=
    ⟨_, (hdetd.cpow_const hdet0).hasDerivAt⟩
  set s := M.det ^ (-(1 / 2) : ℂ) with hs
  have hkey : μ • M + s • ((Y * D - D * Y) * B * K) = Y * A - A * Y := by
    ext r c
    have h := (hμ.fun_mul (hMd r c)).congr_of_eventuallyEq
      (f₁ := fun t => sliceFst (ℓ t) r c) (Eventually.of_forall fun t => rfl)
    have hu := h.unique (hAd r c)
    simpa [hℓ0, ← hMdef, hs] using hu
  have hM0 : M = (D * B - B 0 0 • 1) * K + K * (B 0 1 • pairSnd) := by
    rw [hMdef, sliceIntertwiner, hK]
    congr 3 <;> simp [hBdef, sliceSnd, pairSnd]
  have hid := conj_intertwiner D θ (B 0 0) (B 0 1)
  rw [← hB0, ← hK, ← hM0, ← hYJ] at hid
  have hAM : A = s • M := rfl
  rw [hAM, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← sub_add_cancel (Y * M - M * Y)
    ((Y * D - D * Y) * B * K), hid, smul_add, add_left_inj, smul_smul] at hkey
  have hdetM : M.det ≠ 0 := fun h => by
    have := hC.2.2
    simp [← hMdef, h] at this
  have hs0 : s ≠ 0 := by simp [hs, hdetM]
  have h := congrArg (fun X => (M.adjugate * X) 0 1) hkey
  simp [← Matrix.mul_assoc, adjugate_mul, pairSnd, hdetM, hs0] at h
  rw [hYJ, h, zero_smul]

end FarTopology.SkeinFloer
