import Canon.Lemmas.VonNeumann.SimpleFactor

/-!
# Ideals in a corner over a subfactor of finite index

Let `N` be a factor with a trace, mapped by a star-homomorphism `θ` into a corner `Q R Q` of a
von Neumann algebra `R` with a trace, and suppose the corner has an expectation onto `θ N` with a
Pimsner–Popa inequality, as for an inclusion of finite index. The main result,
`VonNeumannAlgebra.mem_of_trace_star_mul_self_lt`, says that a set of operators closed under
addition, right multiplication by `R` and left multiplication by `θ N` contains a projection `p`
of the relative commutant of `θ N` as soon as it contains an element `r = p * r * p` close to `p`
in the trace norm. This is the step from density in the trace norm to equality for sub-bimodules
of a bimodule of finite index.

## Main statements

* `VonNeumannAlgebra.exists_isStarProjection_le_mul_mul_le`,
  `VonNeumannAlgebra.exists_isStarProjection_mul_mul_le`: a spectral cut of a self-adjoint
  element below a level `η`, under a projection that commutes with it.
* `VonNeumannAlgebra.exists_sub_mul_eq_of_norm_lt_one`: inverses in a corner by the geometric
  series.
* `VonNeumannAlgebra.map_nonneg_of_forall_map_mul`: a multiplicative map that respects adjoints
  is positive.
* `VonNeumannAlgebra.exists_nonneg_map_eq`: a trace-preserving bimodular map of the corner into
  `θ N` is positive.
* `VonNeumannAlgebra.exists_finset_minimal_projections`,
  `VonNeumannAlgebra.exists_smul_eq_of_minimal`: finite decompositions into minimal projections,
  whose corners are the scalars.
* `VonNeumannAlgebra.trace_le_mul_trace_of_commute`,
  `VonNeumannAlgebra.exists_minimal_decomposition`: the projections of the relative commutant of
  `θ N` in the corner have trace at least `t Q / C`, and `Q` is a finite sum of minimal ones.
* `VonNeumannAlgebra.mem_of_trace_star_mul_self_lt`: the main result.
* `VonNeumannAlgebra.nonneg_of_map_nonneg`, `VonNeumannAlgebra.norm_map_eq_of_nonneg`: the
  star-homomorphism `θ` reflects positivity and is isometric on positive elements.
* `VonNeumannAlgebra.expectation_star`, `VonNeumannAlgebra.star_expectation_mul_le`: a
  trace-preserving bimodular map of the corner onto `θ N` that fixes `Q` respects adjoints and
  satisfies the Schwarz inequality.
* `VonNeumannAlgebra.exists_norm_star_mul_self_le_of_quasiBasis`: a finite quasi-basis of the
  corner over `θ N` gives the Pimsner–Popa inequality in norm form.
* `VonNeumannAlgebra.exists_norm_star_mul_self_le_comp`: the hypotheses on `θ` and the
  expectation pass to the composition with a star-homomorphism of `R` that has a quasi-basis.
-/

open ContinuousLinearMap
open scoped ComplexOrder

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Spectral cut under a projection.** Let `a` be a self-adjoint element of a von Neumann
algebra `M` and `p` a projection of `M` that commutes with `a`. For a real number `η`, either
`η • p ≤ p * a * p`, or some nonzero projection `q` of `M` under `p` has `q * a * q ≤ η • q`: a
spectral projection of `a` for a part of the half-line below `η`. -/
theorem exists_isStarProjection_le_mul_mul_le (M : VonNeumannAlgebra H) {a p : H →L[ℂ] H}
    (ha : a ∈ M) (hsa : IsSelfAdjoint a) (hp : IsStarProjection p) (hpM : p ∈ M)
    (hpa : p * a = a * p) (η : ℝ) :
    η • p ≤ p * a * p ∨
      ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ p * q = q ∧ q * a * q ≤ η • q := by
  set f : ℝ → ℝ := fun t => max (η - t) 0 with hf
  set g : ℝ → ℝ := fun t => max (t - η) 0 with hg
  have hfc : Continuous f := by fun_prop
  have hgc : Continuous g := by fun_prop
  set b := cfc f a with hb
  set b' := cfc g a with hb'
  have hbM : b ∈ M := cfc_mem M ha f
  have hb0 : 0 ≤ b := cfc_nonneg (fun t _ => le_max_right _ _)
  have hb'0 : 0 ≤ b' := cfc_nonneg (fun t _ => le_max_right _ _)
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hpstar : star p = p := hp.isSelfAdjoint.star_eq
  have hpb : p * b = b * p := ((show Commute a p from hpa.symm).cfc_real f).eq.symm
  have hdecomp : a = algebraMap ℝ (H →L[ℂ] H) η - b + b' := by
    have h1 : cfc (fun t : ℝ => η - f t + g t) a = a := by
      have : (fun t : ℝ => η - f t + g t) = id := by
        funext t
        simp only [hf, hg, id]
        rcases le_total t η with h | h
        · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
        · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
      rw [this, cfc_id ℝ a]
    rw [cfc_add a (fun t : ℝ => η - f t) g, cfc_sub (fun _ : ℝ => η) f a,
      cfc_const η a] at h1
    exact h1.symm
  have hprod : b' * b = 0 := by
    rw [hb, hb', ← cfc_mul g f a]
    have : (fun t : ℝ => g t * f t) = fun _ => 0 := by
      funext t
      simp only [hf, hg]
      rcases le_total t η with h | h
      · rw [max_eq_right (sub_nonpos.2 h), zero_mul]
      · rw [max_eq_right (sub_nonpos.2 h), mul_zero]
    rw [this]
    exact cfc_zero ℝ a
  have hconj : ∀ e : H →L[ℂ] H, star e = e → e * e = e →
      e * a * e = η • e - e * b * e + e * b' * e := by
    intro e _ hee
    conv_lhs => rw [hdecomp]
    rw [mul_add, add_mul, mul_sub, sub_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      mul_one, smul_mul_assoc, hee]
  have hpbp0 : 0 ≤ p * b * p := by
    have := star_left_conjugate_nonneg hb0 p
    rwa [hpstar] at this
  by_cases hb00 : p * b * p = 0
  · left
    rw [hconj p hpstar hpp, hb00, sub_zero]
    have := star_left_conjugate_nonneg hb'0 p
    rw [hpstar] at this
    exact le_add_of_nonneg_right this
  · right
    have hpbpM : p * b * p ∈ M := mul_mem (mul_mem hpM hbM) hpM
    obtain ⟨e, k, heM, hkM, he, hene, hk, hcomm, hfix⟩ :=
      exists_gap_projection M hpbpM hpbp0 hb00
    have hee : e * e = e := he.isIdempotentElem.eq
    have hestar : star e = e := he.isSelfAdjoint.star_eq
    have hfix' : e = p * b * p * (k * k * e) := by
      conv_lhs => rw [← hfix]
      rw [hcomm.eq]
      simp only [mul_assoc]
    have hpe : p * e = e := by
      rw [hfix']
      simp only [← mul_assoc]
      rw [hpp]
    have hb'e : b' * e = 0 := by
      rw [hfix']
      have : b' * (p * b * p * (k * k * e)) = b' * b * (p * p * (k * k * e)) := by
        rw [hpb]; simp only [mul_assoc]
      rw [this, hprod, zero_mul]
    refine ⟨e, heM, he, hene, hpe, ?_⟩
    rw [hconj e hestar hee, mul_assoc e b' e, hb'e, mul_zero, add_zero, sub_le_self_iff]
    have := star_left_conjugate_nonneg hb0 e
    rwa [hestar] at this

/-- **Spectral cut.** For a self-adjoint element `a` of a von Neumann algebra `M` and a real
number `η`, either `η ≤ a`, or some nonzero projection `q` of `M` has `q * a * q ≤ η • q`. -/
theorem exists_isStarProjection_mul_mul_le (M : VonNeumannAlgebra H) {a : H →L[ℂ] H}
    (ha : a ∈ M) (hsa : IsSelfAdjoint a) (η : ℝ) :
    algebraMap ℝ (H →L[ℂ] H) η ≤ a ∨
      ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ q * a * q ≤ η • q := by
  rcases exists_isStarProjection_le_mul_mul_le M ha hsa (IsStarProjection.one _) (one_mem M)
    (by rw [one_mul, mul_one]) η with h | ⟨q, hq, hq1, hq2, -, hq3⟩
  · left
    rwa [one_mul, mul_one, ← Algebra.algebraMap_eq_smul_one] at h
  · exact Or.inr ⟨q, hq, hq1, hq2, hq3⟩

/-- **Inverse in a corner.** If `u * d = d` and `‖d‖ < 1` for an element `d` of a von Neumann
algebra `R`, then `(u - d) * w = u` for some `w` in `R`: the inverse of `1 - d`, which is the sum
of the geometric series of `d`. -/
theorem exists_sub_mul_eq_of_norm_lt_one (R : VonNeumannAlgebra K) {u d : K →L[ℂ] K}
    (hd : d ∈ R) (hud : u * d = d) (hnorm : ‖d‖ < 1) : ∃ w ∈ R, (u - d) * w = u := by
  set v : (K →L[ℂ] K)ˣ := Units.oneSub d hnorm with hv
  have hval : (v : K →L[ℂ] K) = 1 - d := rfl
  refine ⟨((v⁻¹ : (K →L[ℂ] K)ˣ) : K →L[ℂ] K), ?_, ?_⟩
  · rw [mem_iff_forall_commutant]
    intro y hy
    have h1 : y * d = d * y := (mem_iff_forall_commutant R).1 hd y hy
    have h2 : y * (v : K →L[ℂ] K) = (v : K →L[ℂ] K) * y := by
      rw [hval, mul_sub, sub_mul, mul_one, one_mul, h1]
    calc y * ((v⁻¹ : (K →L[ℂ] K)ˣ) : K →L[ℂ] K)
        = ((v⁻¹ : (K →L[ℂ] K)ˣ) : K →L[ℂ] K) * ((v : K →L[ℂ] K) * y) *
            ((v⁻¹ : (K →L[ℂ] K)ˣ) : K →L[ℂ] K) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((v⁻¹ : (K →L[ℂ] K)ˣ) : K →L[ℂ] K) * y := by
          rw [← h2, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  · have h3 : u - d = u * (v : K →L[ℂ] K) := by
      rw [hval, mul_sub, mul_one, hud]
    rw [h3, mul_assoc, Units.mul_inv, mul_one]

/-- A positive element of a von Neumann algebra is the square of a self-adjoint element of the
algebra. -/
theorem exists_mem_isSelfAdjoint_mul_self_eq (M : VonNeumannAlgebra H) {a : H →L[ℂ] H}
    (ha : a ∈ M) (h0 : 0 ≤ a) : ∃ s ∈ M, IsSelfAdjoint s ∧ s * s = a := by
  refine ⟨cfc Real.sqrt a, cfc_mem M ha _, IsSelfAdjoint.cfc, ?_⟩
  rw [← cfc_mul Real.sqrt Real.sqrt a]
  have h1 : cfc (fun t : ℝ => Real.sqrt t * Real.sqrt t) a = cfc (fun t : ℝ => t) a := by
    apply cfc_congr
    intro t ht
    exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg h0 ht)
  rw [h1, cfc_id' ℝ a]

section Hom

variable {N : VonNeumannAlgebra H} {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}

/-- A multiplicative map that respects adjoints on a von Neumann algebra sends its positive
elements to positive operators. -/
theorem map_nonneg_of_forall_map_mul (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) {a : H →L[ℂ] H} (ha : a ∈ N) (h0 : 0 ≤ a) :
    0 ≤ θ a := by
  obtain ⟨s, hs, hsa, rfl⟩ := exists_mem_isSelfAdjoint_mul_self_eq N ha h0
  rw [hθmul s hs s hs]
  have h1 : star (θ s) = θ s := by rw [← hθstar s hs, hsa.star_eq]
  have h2 := star_mul_self_nonneg (θ s)
  rwa [h1] at h2

end Hom

section Positive

variable {N : VonNeumannAlgebra H} {R : VonNeumannAlgebra K} {t : (K →L[ℂ] K) → ℂ}
  {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}

/-- A self-adjoint element `z` of `N` whose compressions `star b * z * b` all have a trace with
nonnegative real part under `θ` has the same image under `θ` as a positive element of `N`: its
negative part is killed by `θ`, because the trace is faithful. -/
theorem exists_nonneg_map_eq_of_isSelfAdjoint (ht : R.IsTrace t) (hθR : ∀ a ∈ N, θ a ∈ R)
    (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) {z : H →L[ℂ] H} (hz : z ∈ N)
    (hsa : IsSelfAdjoint z) (hpos : ∀ b ∈ N, 0 ≤ (t (θ (star b * z * b))).re) :
    ∃ a ∈ N, 0 ≤ a ∧ θ z = θ a := by
  set f : ℝ → ℝ := fun s => max s 0 with hf
  set g : ℝ → ℝ := fun s => max (-s) 0 with hg
  set k : ℝ → ℝ := fun s => Real.sqrt (max (-s) 0) with hk
  have hfc : Continuous f := by fun_prop
  have hgc : Continuous g := by fun_prop
  have hkc : Continuous k := by fun_prop
  set zp := cfc f z with hzp
  set zm := cfc g z with hzm
  set b := cfc k z with hb
  have hzpN : zp ∈ N := cfc_mem N hz f
  have hzmN : zm ∈ N := cfc_mem N hz g
  have hbN : b ∈ N := cfc_mem N hz k
  have hbsa : star b = b := (IsSelfAdjoint.cfc : IsSelfAdjoint (cfc k z)).star_eq
  have hzmsa : star zm = zm := (IsSelfAdjoint.cfc : IsSelfAdjoint (cfc g z)).star_eq
  have hdecomp : z = zp + (-1 : ℂ) • zm := by
    have h1 : cfc (fun s : ℝ => f s - g s) z = z := by
      have : (fun s : ℝ => f s - g s) = id := by
        funext s
        simp only [hf, hg, id]
        rcases le_total s 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
      rw [this, cfc_id ℝ z]
    rw [cfc_sub f g z] at h1
    rw [neg_one_smul, ← sub_eq_add_neg]
    exact h1.symm
  have hbzb : b * z * b = (-1 : ℂ) • (zm * zm) := by
    have h1 : b * z * b = cfc (fun s : ℝ => k s * s * k s) z := by
      rw [cfc_mul (fun s : ℝ => k s * s) k z, cfc_mul k (fun s : ℝ => s) z, cfc_id' ℝ z]
    have h2 : zm * zm = cfc (fun s : ℝ => g s * g s) z := by
      rw [cfc_mul g g z]
    have h3 : (fun s : ℝ => k s * s * k s) = fun s : ℝ => -(g s * g s) := by
      funext s
      simp only [hk, hg]
      rcases le_total s 0 with h | h
      · rw [max_eq_left (neg_nonneg.2 h)]
        have := Real.mul_self_sqrt (neg_nonneg.2 h)
        nlinarith
      · rw [max_eq_right (neg_nonpos.2 h)]; simp
    rw [h1, h2, h3, cfc_neg, neg_one_smul]
  have hθzm : θ zm = 0 := by
    apply ht.eq_zero_of_star_mul_self (hθR zm hzmN)
    have h1 := hpos b hbN
    rw [hbsa, hbzb, hθsmul _ _ (mul_mem hzmN hzmN), hθmul zm hzmN zm hzmN,
      ht.map_smul _ (mul_mem (hθR zm hzmN) (hθR zm hzmN))] at h1
    have h2 : 0 ≤ t (star (θ zm) * θ zm) := ht.star_mul_self_nonneg (hθR zm hzmN)
    rw [← hθstar zm hzmN, hzmsa] at h2 ⊢
    obtain ⟨h3, h4⟩ := Complex.le_def.1 h2
    simp only [Complex.zero_re, Complex.zero_im] at h3 h4
    apply Complex.ext
    · simp only [neg_mul, one_mul, Complex.neg_re] at h1
      simp only [Complex.zero_re]
      linarith
    · rw [← h4, Complex.zero_im]
  refine ⟨zp, hzpN, cfc_nonneg (fun s _ => le_max_right _ _), ?_⟩
  conv_lhs => rw [hdecomp]
  rw [hθadd _ hzpN _ (N.smul_mem _ hzmN), hθsmul _ _ hzmN, hθzm, smul_zero, add_zero]

/-- An element `c` of `N` whose compressions `star b * c * b` all have a nonnegative trace under
`θ` has the same image under `θ` as a positive element of `N`. -/
theorem exists_nonneg_map_eq_of_forall_trace_nonneg (ht : R.IsTrace t)
    (hθR : ∀ a ∈ N, θ a ∈ R) (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) {c : H →L[ℂ] H} (hc : c ∈ N)
    (hpos : ∀ b ∈ N, 0 ≤ t (θ (star b * c * b))) :
    ∃ a ∈ N, 0 ≤ a ∧ θ c = θ a := by
  set h : H →L[ℂ] H := (1 / 2 : ℂ) • (c + star c) with hh
  set k : H →L[ℂ] H := (Complex.I / 2) • (star c - c) with hk
  have hhN : h ∈ N := N.smul_mem _ (add_mem hc (star_mem hc))
  have hkN : k ∈ N := N.smul_mem _ (sub_mem (star_mem hc) hc)
  have hhsa : IsSelfAdjoint h := by
    rw [IsSelfAdjoint, hh, star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hksa : IsSelfAdjoint k := by
    rw [IsSelfAdjoint, hk, star_smul, star_sub, star_star]
    have : star (Complex.I / 2) = -(Complex.I / 2) := by simp [neg_div]
    rw [this, neg_smul, ← smul_neg, neg_sub]
  have hc_eq : c = h + Complex.I • k := by
    rw [hh, hk, smul_smul]
    have : Complex.I * (Complex.I / 2) = -(1 / 2) := by
      rw [← mul_div_assoc, Complex.I_mul_I]; ring
    rw [this, neg_smul, ← smul_neg, neg_sub, ← smul_add]
    have h2 : c + star c + (c - star c) = (2 : ℂ) • c := by rw [two_smul]; abel
    rw [h2, smul_smul]
    norm_num
  -- traces of self-adjoint elements are real
  have hreal : ∀ w ∈ N, IsSelfAdjoint w → (t (θ w)).im = 0 := by
    intro w hw hwsa
    have h1 := ht.map_star (hθR w hw)
    rw [← hθstar w hw, hwsa.star_eq] at h1
    have h2 := congrArg Complex.im h1
    rw [Complex.conj_im] at h2
    linarith
  have hsplit : ∀ b ∈ N, t (θ (star b * c * b)) =
      t (θ (star b * h * b)) + Complex.I * t (θ (star b * k * b)) := by
    intro b hb
    have h1 : star b * c * b = star b * h * b + Complex.I • (star b * k * b) := by
      calc star b * c * b = star b * (h + Complex.I • k) * b := by rw [← hc_eq]
        _ = star b * h * b + Complex.I • (star b * k * b) := by
          rw [mul_add, add_mul, mul_smul_comm Complex.I (star b) k,
            smul_mul_assoc Complex.I (star b * k) b]
    have hm1 : star b * h * b ∈ N := mul_mem (mul_mem (star_mem hb) hhN) hb
    have hm2 : star b * k * b ∈ N := mul_mem (mul_mem (star_mem hb) hkN) hb
    rw [h1, hθadd _ hm1 _ (N.smul_mem _ hm2), hθsmul _ _ hm2,
      ht.map_add (hθR _ hm1) (R.smul_mem _ (hθR _ hm2)), ht.map_smul _ (hθR _ hm2)]
  have hconj : ∀ w : H →L[ℂ] H, IsSelfAdjoint w → ∀ b : H →L[ℂ] H,
      IsSelfAdjoint (star b * w * b) := by
    intro w hw b
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, hw.star_eq, mul_assoc]
  have hparts : ∀ b ∈ N, 0 ≤ (t (θ (star b * h * b))).re ∧ (t (θ (star b * k * b))).re = 0 := by
    intro b hb
    have h1 := hpos b hb
    rw [hsplit b hb] at h1
    obtain ⟨h2, h3⟩ := Complex.le_def.1 h1
    have hm1 : star b * h * b ∈ N := mul_mem (mul_mem (star_mem hb) hhN) hb
    have hm2 : star b * k * b ∈ N := mul_mem (mul_mem (star_mem hb) hkN) hb
    have h4 := hreal _ hm1 (hconj h hhsa b)
    have h5 := hreal _ hm2 (hconj k hksa b)
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h2 h3
    constructor
    · linarith
    · linarith
  obtain ⟨a, haN, ha0, hθh⟩ := exists_nonneg_map_eq_of_isSelfAdjoint ht hθR hθadd hθsmul hθmul
    hθstar hhN hhsa (fun b hb => (hparts b hb).1)
  obtain ⟨a₁, ha₁N, ha₁0, hθk⟩ := exists_nonneg_map_eq_of_isSelfAdjoint ht hθR hθadd hθsmul
    hθmul hθstar hkN hksa (fun b hb => (hparts b hb).2.ge)
  have hneg : ∀ w ∈ N, θ (-w) = -θ w := by
    intro w hw
    have := hθsmul (-1) w hw
    rwa [neg_one_smul, neg_one_smul] at this
  obtain ⟨a₂, ha₂N, ha₂0, hθk'⟩ := exists_nonneg_map_eq_of_isSelfAdjoint ht hθR hθadd hθsmul
    hθmul hθstar (neg_mem hkN) hksa.neg (fun b hb => by
      have hm2 : star b * k * b ∈ N := mul_mem (mul_mem (star_mem hb) hkN) hb
      rw [mul_neg, neg_mul, hneg _ hm2, ht.map_neg (hθR _ hm2), Complex.neg_re, (hparts b hb).2,
        neg_zero])
  have hθk0 : θ k = 0 := by
    have h1 : 0 ≤ θ a₁ := map_nonneg_of_forall_map_mul hθmul hθstar ha₁N ha₁0
    have h2 : 0 ≤ θ a₂ := map_nonneg_of_forall_map_mul hθmul hθstar ha₂N ha₂0
    rw [← hθk] at h1
    rw [← hθk', hneg k hkN] at h2
    exact le_antisymm (neg_nonneg.1 h2) h1
  refine ⟨a, haN, ha0, ?_⟩
  conv_lhs => rw [hc_eq]
  rw [hθadd _ hhN _ (N.smul_mem _ hkN), hθsmul _ _ hkN, hθk0, smul_zero, add_zero, hθh]

/-- **Positivity of a trace-preserving expectation.** Let `θ` be a star-homomorphism of `N` into
the corner `Q R Q` of a von Neumann algebra `R` with a trace `t`, with `θ 1 = Q`, and `E` a map
of the corner into `θ N` that is bimodular over `θ N` and preserves `t`. Then `E (star y * y)` is
the image under `θ` of a positive element of `N`, for every `y` in the corner. -/
theorem exists_nonneg_map_eq (ht : R.IsTrace t) {Q : K →L[ℂ] K} (hθR : ∀ a ∈ N, θ a ∈ R)
    (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    {E : (K →L[ℂ] K) → (K →L[ℂ] K)} (hE : ∀ y ∈ R, Q * y * Q = y → ∃ a ∈ N, E y = θ a)
    (hEbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R, Q * y * Q = y → E (θ a * y * θ b) = θ a * E y * θ b)
    (hEt : ∀ y ∈ R, Q * y * Q = y → t (E y) = t y) {y : K →L[ℂ] K} (hy : y ∈ R)
    (hyQ : Q * y * Q = y) : ∃ a ∈ N, 0 ≤ a ∧ E (star y * y) = θ a := by
  have hQQ : Q * Q = Q := by rw [← hθone, ← hθmul 1 (one_mem N) 1 (one_mem N), one_mul]
  have hQstar : star Q = Q := by rw [← hθone, ← hθstar 1 (one_mem N), star_one]
  have hQθ : ∀ a ∈ N, Q * θ a = θ a := by
    intro a ha
    rw [← hθone, ← hθmul 1 (one_mem N) a ha, one_mul]
  have hθQ : ∀ a ∈ N, θ a * Q = θ a := by
    intro a ha
    rw [← hθone, ← hθmul a ha 1 (one_mem N), mul_one]
  have hyQ' : y * Q = y := by
    calc y * Q = Q * y * Q * Q := by rw [hyQ]
      _ = Q * y * Q := by rw [mul_assoc (Q * y), hQQ]
      _ = y := hyQ
  have hQy : Q * y = y := by
    calc Q * y = Q * (Q * y * Q) := by rw [hyQ]
      _ = Q * y * Q := by rw [← mul_assoc, ← mul_assoc, hQQ]
      _ = y := hyQ
  have hQy' : Q * star y = star y := by
    have := congrArg star hyQ'
    rwa [star_mul, hQstar] at this
  have hyyR : star y * y ∈ R := mul_mem (star_mem hy) hy
  have hyycorner : Q * (star y * y) * Q = star y * y := by
    rw [← mul_assoc, hQy', mul_assoc, hyQ']
  obtain ⟨c, hcN, hEc⟩ := hE _ hyyR hyycorner
  obtain ⟨a, haN, ha0, hθa⟩ := exists_nonneg_map_eq_of_forall_trace_nonneg ht hθR hθadd hθsmul
    hθmul hθstar hcN (fun b hb => by
      have hbR : θ b ∈ R := hθR b hb
      have hsbR : θ (star b) ∈ R := hθR _ (star_mem hb)
      have hmem : θ (star b) * (star y * y) * θ b ∈ R := mul_mem (mul_mem hsbR hyyR) hbR
      have hcorner : Q * (θ (star b) * (star y * y) * θ b) * Q =
          θ (star b) * (star y * y) * θ b := by
        rw [← mul_assoc, ← mul_assoc, hQθ _ (star_mem hb), mul_assoc, hθQ b hb]
      rw [hθmul _ (mul_mem (star_mem hb) hcN) b hb, hθmul _ (star_mem hb) c hcN, ← hEc,
        ← hEbim _ (star_mem hb) b hb _ hyyR hyycorner, hEt _ hmem hcorner, hθstar b hb]
      have h1 := ht.star_mul_self_nonneg (mul_mem hy hbR)
      rw [star_mul] at h1
      convert h1 using 2
      simp only [mul_assoc])
  exact ⟨a, haN, ha0, by rw [hEc, hθa]⟩

end Positive

section Minimal

/-- **Finite decomposition into minimal projections.** Let `Q` be a projection of a von Neumann
algebra `A`, and `τ` a real function that is additive on orthogonal projections of `A` and at
least `δ > 0` on the nonzero projections of `A` under `Q`. Then `Q` is the sum of a finite set of
pairwise orthogonal nonzero projections of `A` that are minimal: they dominate no projection of
`A` besides zero and themselves. -/
theorem exists_finset_minimal_projections (A : VonNeumannAlgebra K) (τ : (K →L[ℂ] K) → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hadd : ∀ e ∈ A, ∀ f ∈ A, IsStarProjection e → IsStarProjection f → e * f = 0 →
      τ (e + f) = τ e + τ f)
    {Q : K →L[ℂ] K} (hQA : Q ∈ A) (hQ : IsStarProjection Q)
    (hbound : ∀ e ∈ A, IsStarProjection e → Q * e = e → e ≠ 0 → δ ≤ τ e) :
    ∃ S : Finset (K →L[ℂ] K),
      (∀ p ∈ S, p ∈ A ∧ IsStarProjection p ∧ p ≠ 0 ∧
        ∀ f ∈ A, IsStarProjection f → p * f = f → f = 0 ∨ f = p) ∧
      (∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → p * p' = 0) ∧ ∑ p ∈ S, p = Q := by
  classical
  have key : ∀ n : ℕ, ∀ P ∈ A, IsStarProjection P → Q * P = P → τ P < n * δ →
      ∃ S : Finset (K →L[ℂ] K),
        (∀ p ∈ S, p ∈ A ∧ IsStarProjection p ∧ p ≠ 0 ∧
          ∀ f ∈ A, IsStarProjection f → p * f = f → f = 0 ∨ f = p) ∧
        (∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → p * p' = 0) ∧ ∑ p ∈ S, p = P := by
    intro n
    induction n with
    | zero =>
      intro P hPA hP hQP hτ
      by_cases hP0 : P = 0
      · exact ⟨∅, by simp, by simp, by simp [hP0]⟩
      · have := hbound P hPA hP hQP hP0
        simp only [Nat.cast_zero, zero_mul] at hτ
        linarith
    | succ n ih =>
      intro P hPA hP hQP hτ
      by_cases hP0 : P = 0
      · exact ⟨∅, by simp, by simp, by simp [hP0]⟩
      by_cases hmin : ∀ f ∈ A, IsStarProjection f → P * f = f → f = 0 ∨ f = P
      · refine ⟨{P}, ?_, ?_, by simp⟩
        · intro p hp
          rw [Finset.mem_singleton] at hp
          subst hp
          exact ⟨hPA, hP, hP0, hmin⟩
        · intro p hp p' hp' hne
          rw [Finset.mem_singleton] at hp hp'
          exact absurd (hp.trans hp'.symm) hne
      · push Not at hmin
        obtain ⟨f, hfA, hf, hPf, hf0, hfP⟩ := hmin
        have hfP' : f * P = f := by
          have := congrArg star hPf
          rwa [star_mul, hf.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq] at this
        have hg : IsStarProjection (P - f) := hf.sub_of_mul_eq_right hP hPf
        have hgA : P - f ∈ A := sub_mem hPA hfA
        have hg0 : P - f ≠ 0 := fun h => hfP (sub_eq_zero.1 h).symm
        have hfg : f * (P - f) = 0 := by
          rw [mul_sub, hfP', hf.isIdempotentElem.eq, sub_self]
        have hsum : τ P = τ f + τ (P - f) := by
          rw [← hadd f hfA (P - f) hgA hf hg hfg, add_sub_cancel]
        have hQf : Q * f = f := by rw [← hPf, ← mul_assoc, hQP]
        have hQg : Q * (P - f) = P - f := by rw [mul_sub, hQP, hQf]
        have h1 := hbound f hfA hf hQf hf0
        have h2 := hbound (P - f) hgA hg hQg hg0
        rw [Nat.cast_succ, add_mul, one_mul] at hτ
        obtain ⟨S₁, hS₁, ho₁, hs₁⟩ := ih f hfA hf hQf (by linarith)
        obtain ⟨S₂, hS₂, ho₂, hs₂⟩ := ih (P - f) hgA hg hQg (by linarith)
        -- members of `S₁` are under `f`, members of `S₂` under `P - f`
        have hunder : ∀ (S : Finset (K →L[ℂ] K)) (e : K →L[ℂ] K),
            (∀ p ∈ S, IsStarProjection p) → (∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → p * p' = 0) →
            ∑ p ∈ S, p = e → ∀ p ∈ S, p * e = p := by
          intro S e hproj ho hs p hp
          rw [← hs, Finset.mul_sum, Finset.sum_eq_single p]
          · exact (hproj p hp).isIdempotentElem.eq
          · intro p' hp' hne
            exact ho p hp p' hp' (Ne.symm hne)
          · intro h
            exact absurd hp h
        have hu₁ := hunder S₁ f (fun p hp => (hS₁ p hp).2.1) ho₁ hs₁
        have hu₂ := hunder S₂ (P - f) (fun p hp => (hS₂ p hp).2.1) ho₂ hs₂
        have hcross : ∀ p ∈ S₁, ∀ p' ∈ S₂, p * p' = 0 := by
          intro p hp p' hp'
          have h3 : (P - f) * p' = p' := by
            have := congrArg star (hu₂ p' hp')
            rwa [star_mul, (hS₂ p' hp').2.1.isSelfAdjoint.star_eq, hg.isSelfAdjoint.star_eq]
              at this
          rw [← hu₁ p hp, ← h3, mul_assoc, ← mul_assoc f, hfg, zero_mul, mul_zero]
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro p hp hp'
          have h3 := hcross p hp p hp'
          rw [(hS₁ p hp).2.1.isIdempotentElem.eq] at h3
          exact (hS₁ p hp).2.2.1 h3
        refine ⟨S₁ ∪ S₂, ?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_union.1 hp with h | h
          · exact hS₁ p h
          · exact hS₂ p h
        · intro p hp p' hp' hne
          rcases Finset.mem_union.1 hp with h | h <;> rcases Finset.mem_union.1 hp' with h' | h'
          · exact ho₁ p h p' h' hne
          · exact hcross p h p' h'
          · have := congrArg star (hcross p' h' p h)
            rwa [star_mul, (hS₁ p' h').2.1.isSelfAdjoint.star_eq,
              (hS₂ p h).2.1.isSelfAdjoint.star_eq, star_zero] at this
          · exact ho₂ p h p' h' hne
        · rw [Finset.sum_union hdisj, hs₁, hs₂, add_sub_cancel]
  obtain ⟨n, hn⟩ := exists_nat_gt (τ Q / δ)
  exact key n Q hQA hQ hQ.isIdempotentElem.eq ((div_lt_iff₀ hδ).1 hn)

/-- Two comparable elements of a von Neumann algebra with the same trace are equal. -/
theorem eq_of_le_of_trace_eq {R : VonNeumannAlgebra K} {t : (K →L[ℂ] K) → ℂ} (ht : R.IsTrace t)
    {x y : K →L[ℂ] K} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≤ y) (htr : t x = t y) : x = y := by
  obtain ⟨s, hs, hsa, hss⟩ :=
    exists_mem_isSelfAdjoint_mul_self_eq R (sub_mem hy hx) (sub_nonneg.2 hxy)
  have h0 : s = 0 := by
    apply ht.eq_zero_of_star_mul_self hs
    rw [hsa.star_eq, hss, ht.map_sub hy hx, htr, sub_self]
  rw [h0, mul_zero] at hss
  exact (sub_eq_zero.1 hss.symm).symm

/-- **The corner of a minimal projection is the scalars.** Let `A` be a von Neumann subalgebra
of a von Neumann algebra `R` with a trace, and `p` a nonzero projection of `A` that dominates no
projection of `A` besides zero and itself. Then `p * c * p` is a multiple of `p` for every `c`
in `A`. -/
theorem exists_smul_eq_of_minimal {A R : VonNeumannAlgebra K} (hAR : A ≤ R)
    {t : (K →L[ℂ] K) → ℂ} (ht : R.IsTrace t) {p : K →L[ℂ] K} (hpA : p ∈ A)
    (hp : IsStarProjection p) (hp0 : p ≠ 0)
    (hmin : ∀ f ∈ A, IsStarProjection f → p * f = f → f = 0 ∨ f = p) {c : K →L[ℂ] K}
    (hc : c ∈ A) : ∃ z : ℂ, p * c * p = z • p := by
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hpstar : star p = p := hp.isSelfAdjoint.star_eq
  have hpR : p ∈ R := hAR hpA
  have htp : 0 < (t p).re := ht.re_pos_of_isStarProjection hpR hp hp0
  have hreal : ∀ w ∈ R, IsSelfAdjoint w → t w = ((t w).re : ℂ) := by
    intro w hw hwsa
    have h1 := ht.map_star hw
    rw [hwsa.star_eq] at h1
    exact (Complex.conj_eq_iff_re.1 h1.symm).symm
  -- the self-adjoint case
  have hsa : ∀ w ∈ A, IsSelfAdjoint w → p * w = w * p → ∃ l : ℝ, p * w * p = (l : ℂ) • p := by
    intro w hw hwsa hpw
    set l : ℝ := (t (p * w * p)).re / (t p).re with hl
    have hpwp : p * w * p ∈ R := mul_mem (mul_mem hpR (hAR hw)) hpR
    have hpwpsa : IsSelfAdjoint (p * w * p) := by
      rw [IsSelfAdjoint, star_mul, star_mul, hpstar, hwsa.star_eq, mul_assoc]
    have hlp : (l : ℂ) • p ∈ R := R.smul_mem _ hpR
    have htr : t (p * w * p) = t ((l : ℂ) • p) := by
      rw [ht.map_smul _ hpR, hreal _ hpwp hpwpsa, hreal _ hpR hp.isSelfAdjoint, hl]
      push_cast
      rw [div_mul_cancel₀]
      exact_mod_cast htp.ne'
    have hsmul : l • p = (l : ℂ) • p := (Complex.coe_smul l p).symm
    refine ⟨l, ?_⟩
    rcases exists_isStarProjection_le_mul_mul_le A hw hwsa hp hpA hpw l with
      h | ⟨q, hq, hq1, hq0, hpq, hqw⟩
    · rw [hsmul] at h
      exact (eq_of_le_of_trace_eq ht hlp hpwp h htr.symm).symm
    · rcases hmin q hq hq1 hpq with h0 | h1
      · exact absurd h0 hq0
      · rw [h1, hsmul] at hqw
        exact eq_of_le_of_trace_eq ht hpwp hlp hqw htr
  -- real and imaginary parts
  set c' : K →L[ℂ] K := p * c * p with hc'
  have hc'A : c' ∈ A := mul_mem (mul_mem hpA hc) hpA
  have hpc' : p * c' = c' := by rw [hc', ← mul_assoc, ← mul_assoc, hpp]
  have hc'p : c' * p = c' := by rw [hc', mul_assoc, hpp]
  have hpsc' : p * star c' = star c' := by
    have := congrArg star hc'p
    rwa [star_mul, hpstar] at this
  have hsc'p : star c' * p = star c' := by
    have := congrArg star hpc'
    rwa [star_mul, hpstar] at this
  set h : K →L[ℂ] K := (1 / 2 : ℂ) • (c' + star c') with hh
  set k : K →L[ℂ] K := (Complex.I / 2) • (star c' - c') with hk
  have hhA : h ∈ A := A.smul_mem _ (add_mem hc'A (star_mem hc'A))
  have hkA : k ∈ A := A.smul_mem _ (sub_mem (star_mem hc'A) hc'A)
  have hhsa : IsSelfAdjoint h := by
    rw [IsSelfAdjoint, hh, star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hksa : IsSelfAdjoint k := by
    rw [IsSelfAdjoint, hk, star_smul, star_sub, star_star]
    have : star (Complex.I / 2) = -(Complex.I / 2) := by simp [neg_div]
    rw [this, neg_smul, ← smul_neg, neg_sub]
  have hc_eq : c' = h + Complex.I • k := by
    rw [hh, hk, smul_smul]
    have : Complex.I * (Complex.I / 2) = -(1 / 2) := by
      rw [← mul_div_assoc, Complex.I_mul_I]; ring
    rw [this, neg_smul, ← smul_neg, neg_sub, ← smul_add]
    have h2 : c' + star c' + (c' - star c') = (2 : ℂ) • c' := by rw [two_smul]; abel
    rw [h2, smul_smul]
    norm_num
  have hph : p * h = h := by rw [hh, mul_smul_comm, mul_add, hpc', hpsc']
  have hhp : h * p = h := by rw [hh, smul_mul_assoc, add_mul, hc'p, hsc'p]
  have hpk : p * k = k := by rw [hk, mul_smul_comm, mul_sub, hpc', hpsc']
  have hkp : k * p = k := by rw [hk, smul_mul_assoc, sub_mul, hc'p, hsc'p]
  obtain ⟨l₁, hl₁⟩ := hsa h hhA hhsa (by rw [hph, hhp])
  obtain ⟨l₂, hl₂⟩ := hsa k hkA hksa (by rw [hpk, hkp])
  rw [hph, hhp] at hl₁
  rw [hpk, hkp] at hl₂
  refine ⟨(l₁ : ℂ) + Complex.I * l₂, ?_⟩
  rw [hc_eq, hl₁, hl₂, add_smul, mul_smul]

end Minimal

section RelativeCommutant

variable {N : VonNeumannAlgebra H} {tN : (H →L[ℂ] H) → ℂ} {R : VonNeumannAlgebra K}
  {t : (K →L[ℂ] K) → ℂ} {Q : K →L[ℂ] K} {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}
  {E : (K →L[ℂ] K) → (K →L[ℂ] K)} {C : ℝ}

/-- A nonzero projection has norm one. -/
theorem norm_eq_one_of_isStarProjection {e : K →L[ℂ] K} (he : IsStarProjection e)
    (he0 : e ≠ 0) : ‖e‖ = 1 := by
  have h1 : ‖star e * e‖ = ‖e‖ * ‖e‖ := CStarRing.norm_star_mul_self
  rw [he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq] at h1
  have h2 : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he0
  have h3 : ‖e‖ * (‖e‖ - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h h2
  · linarith

omit [CompleteSpace K] in
/-- A multiplicative additive map on a factor with a trace that does not kill the identity is
injective. -/
theorem eq_zero_of_map_eq_zero (hN : N.IsFactorB) (htN : N.IsTrace tN)
    (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b) (hθone : θ 1 ≠ 0)
    {c : H →L[ℂ] H} (hc : c ∈ N) (hθc : θ c = 0) : c = 0 := by
  by_contra hc0
  have h1 : (1 : H →L[ℂ] H) ∈ {b : H →L[ℂ] H | b ∈ N ∧ θ b = 0} := by
    refine hN.one_mem_of_isTrace htN _ ?_ ?_ ?_ ⟨c, ⟨hc, hθc⟩, hc, hc0⟩
    · rintro a ⟨ha, ha0⟩ b ⟨hb, hb0⟩
      exact ⟨add_mem ha hb, by rw [hθadd a ha b hb, ha0, hb0, add_zero]⟩
    · rintro m hm a ⟨ha, ha0⟩
      exact ⟨mul_mem hm ha, by rw [hθmul m hm a ha, ha0, mul_zero]⟩
    · rintro m hm a ⟨ha, ha0⟩
      exact ⟨mul_mem ha hm, by rw [hθmul a ha m hm, ha0, zero_mul]⟩
  exact hθone h1.2

/-- **Projections of the relative commutant have large trace.** In the corner `Q R Q` of a von
Neumann algebra `R` with a trace `t`, let `E` be a trace-preserving map onto the image `θ N` of a
factor with a trace that is bimodular over `θ N` and satisfies the Pimsner–Popa inequality with
constant `C`. Then every nonzero projection `e` of the corner that commutes with `θ N` has
`t Q ≤ C * t e`. -/
theorem trace_le_mul_trace_of_commute (hN : N.IsFactorB) (htN : N.IsTrace tN) (ht : R.IsTrace t)
    (hQR : Q ∈ R) (hQ0 : Q ≠ 0) (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    (hE : ∀ y ∈ R, Q * y * Q = y → ∃ a ∈ N, E y = θ a)
    (hEbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R, Q * y * Q = y → E (θ a * y * θ b) = θ a * E y * θ b)
    (hEt : ∀ y ∈ R, Q * y * Q = y → t (E y) = t y)
    (hEpp : ∀ y ∈ R, Q * y * Q = y → ‖star y * y‖ ≤ C * ‖E (star y * y)‖)
    {e : K →L[ℂ] K} (he : IsStarProjection e) (heR : e ∈ R) (hQe : Q * e = e) (he0 : e ≠ 0)
    (heθ : ∀ a ∈ N, e * θ a = θ a * e) : (t Q).re ≤ C * (t e).re := by
  have hQQ : Q * Q = Q := by rw [← hθone, ← hθmul 1 (one_mem N) 1 (one_mem N), one_mul]
  have hQstar : star Q = Q := by rw [← hθone, ← hθstar 1 (one_mem N), star_one]
  have hQproj : IsStarProjection Q := ⟨hQQ, hQstar⟩
  have hestar : star e = e := he.isSelfAdjoint.star_eq
  have hee : e * e = e := he.isIdempotentElem.eq
  have heQ : e * Q = e := by
    have := congrArg star hQe
    rwa [star_mul, hestar, hQstar] at this
  have hcorner : Q * e * Q = e := by rw [hQe, heQ]
  obtain ⟨a, haN, hEa⟩ := hE e heR hcorner
  -- `a` is central
  have hcomm : ∀ b ∈ N, b * a = a * b := by
    intro b hb
    have h1 := hEbim b hb 1 (one_mem N) e heR hcorner
    have h2 := hEbim 1 (one_mem N) b hb e heR hcorner
    have h3 : θ b * e * θ 1 = θ 1 * e * θ b := by
      rw [hθone, mul_assoc, heQ, hQe, heθ b hb]
    rw [h3, h2, hEa, ← hθmul 1 (one_mem N) a haN, ← hθmul _ (mul_mem (one_mem N) haN) b hb,
      ← hθmul b hb a haN, ← hθmul _ (mul_mem hb haN) 1 (one_mem N), one_mul, mul_one] at h1
    have hmem : a * b + (-1 : ℂ) • (b * a) ∈ N :=
      add_mem (mul_mem haN hb) (N.smul_mem _ (mul_mem hb haN))
    have h4 : θ (a * b + (-1 : ℂ) • (b * a)) = 0 := by
      rw [hθadd _ (mul_mem haN hb) _ (N.smul_mem _ (mul_mem hb haN)),
        hθsmul _ _ (mul_mem hb haN), h1, neg_one_smul, add_neg_cancel]
    have h5 := eq_zero_of_map_eq_zero hN htN hθadd hθmul (by rw [hθone]; exact hQ0) hmem h4
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h5
    exact h5.symm
  obtain ⟨c₀, hc₀⟩ := hN a haN (mem_commutant_iff.2 hcomm)
  have hEe : E e = c₀ • Q := by rw [hEa, hc₀, hθsmul _ 1 (one_mem N), hθone]
  have hte : t e = c₀ * t Q := by rw [← hEt e heR hcorner, hEe, ht.map_smul _ hQR]
  -- the traces are positive reals
  have htQ : 0 < (t Q).re := ht.re_pos_of_isStarProjection hQR hQproj hQ0
  have hte' : 0 < (t e).re := ht.re_pos_of_isStarProjection heR he he0
  have hreal : ∀ w ∈ R, IsSelfAdjoint w → t w = ((t w).re : ℂ) := by
    intro w hw hwsa
    have h1 := ht.map_star hw
    rw [hwsa.star_eq] at h1
    exact (Complex.conj_eq_iff_re.1 h1.symm).symm
  have hc₀' : c₀ = (((t e).re / (t Q).re : ℝ) : ℂ) := by
    rw [hreal Q hQR hQproj.isSelfAdjoint, hreal e heR he.isSelfAdjoint] at hte
    push_cast
    rw [hte, mul_div_assoc, div_self (by exact_mod_cast htQ.ne'), mul_one]
  -- the Pimsner–Popa inequality
  have hpp := hEpp e heR hcorner
  rw [hestar, hee, hEe, norm_smul, norm_eq_one_of_isStarProjection he he0,
    norm_eq_one_of_isStarProjection hQproj hQ0, mul_one, hc₀', Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hte'.le htQ.le), ← mul_div_assoc,
    le_div_iff₀ htQ, one_mul] at hpp
  exact hpp

/-- The relative commutant of `θ N` in `R`, as a von Neumann algebra: the operators of `R` that
commute with the image of `N` under a map `θ` that respects adjoints. -/
theorem mem_ofCommutant_image_union_commutant (hθstar : ∀ a ∈ N, θ (star a) = star (θ a))
    {z : K →L[ℂ] K} :
    z ∈ ofCommutant (θ '' (N : Set (H →L[ℂ] H)) ∪ (R.commutant : Set (K →L[ℂ] K))) ↔
      z ∈ R ∧ ∀ a ∈ N, z * θ a = θ a * z := by
  rw [mem_ofCommutant_of_star_mem]
  · constructor
    · intro h
      refine ⟨(mem_iff_forall_commutant R).2 fun y hy => h y (Or.inr hy), fun a ha => ?_⟩
      exact (h (θ a) (Or.inl ⟨a, ha, rfl⟩)).symm
    · rintro ⟨hzR, hz⟩ g (⟨a, ha, rfl⟩ | hg)
      · exact (hz a ha).symm
      · exact (mem_iff_forall_commutant R).1 hzR g hg
  · rintro g (⟨a, ha, rfl⟩ | hg)
    · exact Or.inl ⟨star a, star_mem ha, hθstar a ha⟩
    · exact Or.inr (star_mem hg)

/-- **Decomposition of the corner into minimal projections of the relative commutant.** In the
corner `Q R Q` of a von Neumann algebra `R` with a trace `t`, let `E` be a trace-preserving map
onto the image `θ N` of a factor with a trace that is bimodular over `θ N` and satisfies the
Pimsner–Popa inequality. Then `Q` is a finite sum of pairwise orthogonal nonzero projections
`p i` of `R` that commute with `θ N`, and each `p i` is minimal: every operator `c` of `R` that
commutes with `θ N` has `p i * c * p i` in the multiples of `p i`. -/
theorem exists_minimal_decomposition (hN : N.IsFactorB) (htN : N.IsTrace tN) (ht : R.IsTrace t)
    (hQR : Q ∈ R) (hQ0 : Q ≠ 0) (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    (hE : ∀ y ∈ R, Q * y * Q = y → ∃ a ∈ N, E y = θ a)
    (hEbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R, Q * y * Q = y → E (θ a * y * θ b) = θ a * E y * θ b)
    (hEt : ∀ y ∈ R, Q * y * Q = y → t (E y) = t y)
    (hEpp : ∀ y ∈ R, Q * y * Q = y → ‖star y * y‖ ≤ C * ‖E (star y * y)‖) :
    ∃ (s : ℕ) (p : Fin s → K →L[ℂ] K),
      (∀ i, IsStarProjection (p i) ∧ p i ∈ R ∧ p i ≠ 0 ∧ ∀ a ∈ N, p i * θ a = θ a * p i) ∧
      (∀ i j, i ≠ j → p i * p j = 0) ∧ ∑ i, p i = Q ∧
      ∀ i, ∀ c ∈ R, (∀ a ∈ N, c * θ a = θ a * c) → ∃ z : ℂ, p i * c * p i = z • p i := by
  classical
  have hQQ : Q * Q = Q := by rw [← hθone, ← hθmul 1 (one_mem N) 1 (one_mem N), one_mul]
  have hQstar : star Q = Q := by rw [← hθone, ← hθstar 1 (one_mem N), star_one]
  have hQproj : IsStarProjection Q := ⟨hQQ, hQstar⟩
  have htQ : 0 < (t Q).re := ht.re_pos_of_isStarProjection hQR hQproj hQ0
  have hQθ : ∀ a ∈ N, Q * θ a = θ a * Q := by
    intro a ha
    rw [← hθone, ← hθmul 1 (one_mem N) a ha, ← hθmul a ha 1 (one_mem N), one_mul, mul_one]
  have hbound : ∀ e : K →L[ℂ] K, IsStarProjection e → e ∈ R → Q * e = e → e ≠ 0 →
      (∀ a ∈ N, e * θ a = θ a * e) → (t Q).re ≤ C * (t e).re :=
    fun e he heR hQe he0 heθ => trace_le_mul_trace_of_commute hN htN ht hQR hQ0 hθadd hθsmul
      hθmul hθstar hθone hE hEbim hEt hEpp he heR hQe he0 heθ
  have hC : 0 < C := by
    have := hbound Q hQproj hQR hQQ hQ0 hQθ
    by_contra hC
    push Not at hC
    nlinarith
  set A : VonNeumannAlgebra K :=
    ofCommutant (θ '' (N : Set (H →L[ℂ] H)) ∪ (R.commutant : Set (K →L[ℂ] K))) with hA
  have hmem : ∀ z : K →L[ℂ] K, z ∈ A ↔ z ∈ R ∧ ∀ a ∈ N, z * θ a = θ a * z :=
    fun z => mem_ofCommutant_image_union_commutant hθstar
  have hAR : A ≤ R := fun z hz => ((hmem z).1 hz).1
  obtain ⟨S, hS, horth, hsum⟩ := exists_finset_minimal_projections A (fun e => (t e).re)
    (div_pos htQ hC) (fun e he f hf _ _ _ => by
      rw [ht.map_add (hAR he) (hAR hf), Complex.add_re])
    ((hmem Q).2 ⟨hQR, hQθ⟩) hQproj (fun e he hproj hQe he0 => by
      rw [div_le_iff₀ hC, mul_comm]
      exact hbound e hproj (hAR he) hQe he0 ((hmem e).1 he).2)
  refine ⟨S.card, fun i => (S.equivFin.symm i : K →L[ℂ] K), fun i => ?_, fun i j hij => ?_, ?_,
    fun i c hcR hc => ?_⟩
  · obtain ⟨hpA, hp, hp0, -⟩ := hS _ (S.equivFin.symm i).2
    exact ⟨hp, hAR hpA, hp0, ((hmem _).1 hpA).2⟩
  · refine horth _ (S.equivFin.symm i).2 _ (S.equivFin.symm j).2 fun h => hij ?_
    exact S.equivFin.symm.injective (Subtype.ext h)
  · rw [← hsum, ← Finset.sum_coe_sort S]
    exact Equiv.sum_comp S.equivFin.symm (fun x : S => (x : K →L[ℂ] K))
  · obtain ⟨hpA, hp, hp0, hmin⟩ := hS _ (S.equivFin.symm i).2
    exact exists_smul_eq_of_minimal hAR ht hpA hp hp0 hmin ((hmem c).2 ⟨hcR, hc⟩)

end RelativeCommutant

/-- **Generation of a projection of the relative commutant.** Let `N` be a factor with a trace,
`R` a von Neumann algebra with a trace `t`, `Q` a projection of `R`, `θ` a star-homomorphism of `N`
into the corner `Q R Q` with `θ 1 = Q`, and `E` a map of the corner onto `θ N` that is bimodular
over `θ N`, preserves `t`, is positive on the elements `star y * y`, and satisfies the
Pimsner–Popa inequality `‖star y * y‖ ≤ C * ‖E (star y * y)‖`. Let `p` be a projection of the
corner that commutes with `θ N`, and `I` a set of operators that is closed under addition, under
right multiplication by `R` and under left multiplication by `θ N`. If `I` holds an element
`r = p * r * p` of `R` that is close to `p` in the trace norm, `4 C t ((p - r)⋆ (p - r)) < t Q`,
then `p` lies in `I`.

The spectral cut gives a nonzero projection `q` of `N` with `‖(p - r) * θ q‖ ≤ 1 / 2`; then
`θ q * r * θ q` is invertible in the corner of the projection `θ q * p`, which therefore lies in
`I`; the elements `b` of `N` with `θ b * p` in `I` form a two-sided ideal, which holds `q` and so
is all of `N`. -/
theorem mem_of_trace_star_mul_self_lt
    {N : VonNeumannAlgebra H} (hN : N.IsFactorB) {tN : (H →L[ℂ] H) → ℂ} (htN : N.IsTrace tN)
    {R : VonNeumannAlgebra K} {t : (K →L[ℂ] K) → ℂ} (ht : R.IsTrace t)
    {Q : K →L[ℂ] K} (hQ : IsStarProjection Q) (hQR : Q ∈ R)
    {θ : (H →L[ℂ] H) → (K →L[ℂ] K)} (hθR : ∀ a ∈ N, θ a ∈ R)
    (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    {E : (K →L[ℂ] K) → (K →L[ℂ] K)}
    (hEpos : ∀ y ∈ R, Q * y * Q = y → ∃ a ∈ N, 0 ≤ a ∧ E (star y * y) = θ a)
    (hEbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R, Q * y * Q = y → E (θ a * y * θ b) = θ a * E y * θ b)
    (hEt : ∀ y ∈ R, Q * y * Q = y → t (E y) = t y)
    {C : ℝ} (hC : 0 < C)
    (hEpp : ∀ y ∈ R, Q * y * Q = y → ‖star y * y‖ ≤ C * ‖E (star y * y)‖)
    {p : K →L[ℂ] K} (hp : IsStarProjection p) (hpR : p ∈ R) (hpQ : Q * p = p)
    (hpθ : ∀ a ∈ N, p * θ a = θ a * p)
    (I : Set (K →L[ℂ] K)) (hIadd : ∀ y ∈ I, ∀ z ∈ I, y + z ∈ I)
    (hIr : ∀ y ∈ I, ∀ w ∈ R, y * w ∈ I) (hIl : ∀ a ∈ N, ∀ y ∈ I, θ a * y ∈ I)
    {r : K →L[ℂ] K} (hr : r ∈ I) (hrR : r ∈ R) (hpr : p * r = r) (hrp : r * p = r)
    (hclose : 4 * C * (t (star (p - r) * (p - r))).re < (t Q).re) :
    p ∈ I := by
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hpstar : star p = p := hp.isSelfAdjoint.star_eq
  have hQstar : star Q = Q := hQ.isSelfAdjoint.star_eq
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  have hpQ' : p * Q = p := by
    have := congrArg star hpQ
    rwa [star_mul, hpstar, hQstar] at this
  -- the corner
  have hθQ : ∀ a ∈ N, Q * θ a * Q = θ a := by
    intro a ha
    rw [← hθone, ← hθmul 1 (one_mem N) a ha, ← hθmul _ (mul_mem (one_mem N) ha) 1 (one_mem N),
      one_mul, mul_one]
  set x : K →L[ℂ] K := p - r with hx
  have hxR : x ∈ R := sub_mem hpR hrR
  have hpx : p * x = x := by rw [hx, mul_sub, hpp, hpr]
  have hxp : x * p = x := by rw [hx, sub_mul, hpp, hrp]
  have hQx : Q * x = x := by rw [← hpx, ← mul_assoc, hpQ]
  have hxQ : x * Q = x := by rw [← hxp, mul_assoc, hpQ']
  have hxcorner : Q * x * Q = x := by rw [hQx, hxQ]
  obtain ⟨a, haN, ha0, hEa⟩ := hEpos x hxR hxcorner
  have hxxR : star x * x ∈ R := mul_mem (star_mem hxR) hxR
  have hxxcorner : Q * (star x * x) * Q = star x * x := by
    have h1 : Q * star x = star x := by
      have := congrArg star hxQ
      rwa [star_mul, hQstar] at this
    rw [← mul_assoc, h1, mul_assoc, hxQ]
  have htθa : t (θ a) = t (star x * x) := by rw [← hEa, hEt _ hxxR hxxcorner]
  -- the spectral cut
  set η : ℝ := 1 / (4 * C) with hη
  have hηpos : 0 < η := by positivity
  have hnot : ¬ algebraMap ℝ (H →L[ℂ] H) η ≤ a := by
    intro hle
    have hmem : a - algebraMap ℝ (H →L[ℂ] H) η ∈ N :=
      sub_mem haN (by rw [Algebra.algebraMap_eq_smul_one]; exact N.smul_mem _ (one_mem N))
    obtain ⟨s, hs, hsa, hss⟩ :=
      exists_mem_isSelfAdjoint_mul_self_eq N hmem (sub_nonneg.2 hle)
    have h1 : θ a = θ s * θ s + (η : ℂ) • Q := by
      have h2 : a = s * s + (η : ℂ) • (1 : H →L[ℂ] H) := by
        rw [hss, Algebra.algebraMap_eq_smul_one]
        simp
      conv_lhs => rw [h2]
      rw [hθadd _ (mul_mem hs hs) _ (N.smul_mem _ (one_mem N)), hθmul s hs s hs,
        hθsmul _ 1 (one_mem N), hθone]
    have h3 : star (θ s) = θ s := by rw [← hθstar s hs, hsa.star_eq]
    have h4 : 0 ≤ t (star (θ s) * θ s) := ht.star_mul_self_nonneg (hθR s hs)
    rw [h3] at h4
    have h5 : t (θ a) = t (θ s * θ s) + (η : ℂ) * t Q := by
      rw [h1, ht.map_add (mul_mem (hθR s hs) (hθR s hs)) (R.smul_mem _ hQR), ht.map_smul _ hQR]
    have h6 : η * (t Q).re ≤ (t (θ a)).re := by
      rw [h5, Complex.add_re, Complex.re_ofReal_mul]
      have := (Complex.le_def.1 h4).1
      simp only [Complex.zero_re] at this
      linarith
    rw [htθa] at h6
    have h7 : (t (star x * x)).re < η * (t Q).re := by
      rw [hη, one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨q, hqN, hq, hq0, hqa⟩ :=
    (exists_isStarProjection_mul_mul_le N haN ha0.isSelfAdjoint η).resolve_left hnot
  have hqq : q * q = q := hq.isIdempotentElem.eq
  have hqstar : star q = q := hq.isSelfAdjoint.star_eq
  have hθq_star : star (θ q) = θ q := by rw [← hθstar q hqN, hqstar]
  have hθqq : θ q * θ q = θ q := by rw [← hθmul q hqN q hqN, hqq]
  have hθqR : θ q ∈ R := hθR q hqN
  -- the norm of `x * θ q`
  have hθq_norm : ‖θ q‖ ≤ 1 := by
    apply norm_le_one_of_partialIsometry
    rw [hθq_star, hθqq, hθqq]
  have hqaq_mem : q * a * q ∈ N := mul_mem (mul_mem hqN haN) hqN
  have h1 : 0 ≤ θ (q * a * q) := by
    refine map_nonneg_of_forall_map_mul hθmul hθstar hqaq_mem ?_
    have := star_left_conjugate_nonneg ha0 q
    rwa [hqstar] at this
  have h2 : θ (q * a * q) ≤ (η : ℂ) • θ q := by
    have hmem : (η : ℂ) • q - q * a * q ∈ N := sub_mem (N.smul_mem _ hqN) hqaq_mem
    have h3 : 0 ≤ (η : ℂ) • q - q * a * q := by
      rw [sub_nonneg]
      convert hqa using 1
      ext v
      simp
    have h4 := map_nonneg_of_forall_map_mul hθmul hθstar hmem h3
    have h5 : θ ((η : ℂ) • q) = θ ((η : ℂ) • q - q * a * q) + θ (q * a * q) := by
      rw [← hθadd _ hmem _ hqaq_mem, sub_add_cancel]
    rw [hθsmul _ q hqN] at h5
    rw [h5]
    exact le_add_of_nonneg_left h4
  have h3 : ‖θ (q * a * q)‖ ≤ η := by
    calc ‖θ (q * a * q)‖ ≤ ‖(η : ℂ) • θ q‖ :=
          CStarAlgebra.norm_le_norm_of_nonneg_of_le h1 h2
      _ = η * ‖θ q‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hηpos.le]
      _ ≤ η := by nlinarith
  set y : K →L[ℂ] K := x * θ q with hy
  have hyR : y ∈ R := mul_mem hxR hθqR
  have hycorner : Q * y * Q = y := by
    have h4 : θ q * Q = θ q := by
      have := hθQ q hqN
      calc θ q * Q = Q * θ q * Q * Q := by rw [this]
        _ = Q * θ q * Q := by rw [mul_assoc (Q * θ q), hQQ]
        _ = θ q := this
    rw [hy, ← mul_assoc, hQx, mul_assoc, h4]
  have hyy : star y * y = θ q * (star x * x) * θ q := by
    rw [hy, star_mul, hθq_star]
    simp only [mul_assoc]
  have hEyy : E (star y * y) = θ (q * a * q) := by
    rw [hyy, hEbim q hqN q hqN _ hxxR hxxcorner, hEa, hθmul _ (mul_mem hqN haN) q hqN,
      hθmul q hqN a haN]
  have hynorm : ‖y‖ ≤ 1 / 2 := by
    have h4 := hEpp y hyR hycorner
    rw [hEyy, CStarRing.norm_star_mul_self] at h4
    have h5 : C * ‖θ (q * a * q)‖ ≤ 1 / 4 := by
      calc C * ‖θ (q * a * q)‖ ≤ C * η := mul_le_mul_of_nonneg_left h3 hC.le
        _ = 1 / 4 := by rw [hη]; field_simp
    have h6 : ‖y‖ * ‖y‖ ≤ 1 / 4 := h4.trans h5
    nlinarith [norm_nonneg y]
  -- the corner of `θ q * p`
  set u : K →L[ℂ] K := θ q * p with hu
  set d : K →L[ℂ] K := θ q * x * θ q with hd
  have hdR : d ∈ R := mul_mem (mul_mem hθqR hxR) hθqR
  have hdnorm : ‖d‖ < 1 := by
    have : ‖d‖ ≤ ‖θ q‖ * ‖y‖ := by
      rw [hd, mul_assoc]
      exact norm_mul_le _ _
    have h7 : ‖θ q‖ * ‖y‖ ≤ 1 * (1 / 2) :=
      mul_le_mul hθq_norm hynorm (norm_nonneg _) zero_le_one
    linarith
  have hud : u * d = d := by
    calc u * d = θ q * (p * θ q) * x * θ q := by rw [hu, hd]; simp only [mul_assoc]
      _ = θ q * θ q * (p * x) * θ q := by rw [hpθ q hqN]; simp only [mul_assoc]
      _ = d := by rw [hθqq, hpx]
  obtain ⟨w, hwR, hw⟩ := exists_sub_mul_eq_of_norm_lt_one R hdR hud hdnorm
  have hcut : θ q * r * θ q = u - d := by
    have hr' : r = p - x := by rw [hx]; abel
    rw [hr', hu, hd, mul_sub, sub_mul, ← hpθ q hqN, mul_assoc p, hθqq]
  have huI : u ∈ I := by
    rw [← hw, ← hcut, mul_assoc]
    exact hIr _ (hIl q hqN r hr) _ (mul_mem hθqR hwR)
  -- the two-sided ideal of `N`
  have h1J : (1 : H →L[ℂ] H) ∈ {b : H →L[ℂ] H | b ∈ N ∧ θ b * p ∈ I} := by
    refine hN.one_mem_of_isTrace htN _ ?_ ?_ ?_ ⟨q, ⟨hqN, huI⟩, hqN, hq0⟩
    · rintro b ⟨hb, hbI⟩ c ⟨hc, hcI⟩
      refine ⟨add_mem hb hc, ?_⟩
      rw [hθadd b hb c hc, add_mul]
      exact hIadd _ hbI _ hcI
    · rintro m hm b ⟨hb, hbI⟩
      refine ⟨mul_mem hm hb, ?_⟩
      rw [hθmul m hm b hb, mul_assoc]
      exact hIl m hm _ hbI
    · rintro m hm b ⟨hb, hbI⟩
      refine ⟨mul_mem hb hm, ?_⟩
      rw [hθmul b hb m hm, mul_assoc, ← hpθ m hm, ← mul_assoc]
      exact hIr _ hbI _ (hθR m hm)
  have := h1J.2
  rwa [hθone, hpQ] at this

section Isometry

variable {N : VonNeumannAlgebra H} {tN : (H →L[ℂ] H) → ℂ} {R : VonNeumannAlgebra K}
  {t : (K →L[ℂ] K) → ℂ} {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}

/-- A trace is nonnegative on the positive elements of the algebra. -/
theorem IsTrace.nonneg (ht : R.IsTrace t) {w : K →L[ℂ] K} (hw : w ∈ R) (h0 : 0 ≤ w) :
    0 ≤ t w := by
  obtain ⟨s, hs, hsa, rfl⟩ := exists_mem_isSelfAdjoint_mul_self_eq R hw h0
  have := ht.star_mul_self_nonneg hs
  rwa [hsa.star_eq] at this

/-- **A star-homomorphism of a factor with a trace reflects positivity.** If `θ` maps the factor
`N` into a von Neumann algebra with a trace, respects sums, products, scalars and adjoints, and
`θ 1 ≠ 0`, then `0 ≤ θ a` implies `0 ≤ a` for `a` in `N`. -/
theorem nonneg_of_map_nonneg (hN : N.IsFactorB) (htN : N.IsTrace tN) (ht : R.IsTrace t)
    (hθR : ∀ a ∈ N, θ a ∈ R) (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 ≠ 0) {a : H →L[ℂ] H} (ha : a ∈ N)
    (h0 : 0 ≤ θ a) : 0 ≤ a := by
  obtain ⟨a', ha'N, ha'0, hθa⟩ := exists_nonneg_map_eq_of_forall_trace_nonneg ht hθR hθadd hθsmul
    hθmul hθstar ha (fun b hb => by
      have hm : star b * a * b ∈ N := mul_mem (mul_mem (star_mem hb) ha) hb
      refine ht.nonneg (hθR _ hm) ?_
      rw [hθmul _ (mul_mem (star_mem hb) ha) b hb, hθmul _ (star_mem hb) a ha, hθstar b hb]
      exact star_left_conjugate_nonneg h0 (θ b))
  have hmem : a + (-1 : ℂ) • a' ∈ N := add_mem ha (N.smul_mem _ ha'N)
  have h1 : θ (a + (-1 : ℂ) • a') = 0 := by
    rw [hθadd a ha _ (N.smul_mem _ ha'N), hθsmul _ a' ha'N, hθa, neg_one_smul, add_neg_cancel]
  have h2 := eq_zero_of_map_eq_zero hN htN hθadd hθmul hθone hmem h1
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h2
  rwa [h2]

/-- **A star-homomorphism of a factor with a trace is isometric on positive elements.** -/
theorem norm_map_eq_of_nonneg (hN : N.IsFactorB) (htN : N.IsTrace tN) (ht : R.IsTrace t)
    (hθR : ∀ a ∈ N, θ a ∈ R) (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 ≠ 0) {a : H →L[ℂ] H} (ha : a ∈ N)
    (h0 : 0 ≤ a) : ‖θ a‖ = ‖a‖ := by
  set Q := θ 1 with hQdef
  have hQQ : Q * Q = Q := by rw [hQdef, ← hθmul 1 (one_mem N) 1 (one_mem N), one_mul]
  have hQstar : star Q = Q := by rw [hQdef, ← hθstar 1 (one_mem N), star_one]
  have hQnorm : ‖Q‖ ≤ 1 := by
    apply norm_le_one_of_partialIsometry
    rw [hQstar, hQQ, hQQ]
  have hθa0 : 0 ≤ θ a := map_nonneg_of_forall_map_mul hθmul hθstar ha h0
  have hscal : ∀ c : ℝ, θ ((c : ℂ) • (1 : H →L[ℂ] H) + (-1 : ℂ) • a) = (c : ℂ) • Q - θ a := by
    intro c
    rw [hθadd _ (N.smul_mem _ (one_mem N)) _ (N.smul_mem _ ha), hθsmul _ 1 (one_mem N),
      hθsmul _ a ha, neg_one_smul, ← sub_eq_add_neg]
  have hmemc : ∀ c : ℝ, (c : ℂ) • (1 : H →L[ℂ] H) + (-1 : ℂ) • a ∈ N :=
    fun c => add_mem (N.smul_mem _ (one_mem N)) (N.smul_mem _ ha)
  have halg : ∀ c : ℝ, (c : ℂ) • (1 : H →L[ℂ] H) + (-1 : ℂ) • a =
      algebraMap ℝ (H →L[ℂ] H) c - a := by
    intro c
    rw [neg_one_smul, ← sub_eq_add_neg, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  apply le_antisymm
  · -- `θ a ≤ ‖a‖ • Q`
    have h1 : 0 ≤ (‖a‖ : ℂ) • (1 : H →L[ℂ] H) + (-1 : ℂ) • a := by
      rw [halg, sub_nonneg]
      exact IsSelfAdjoint.le_algebraMap_norm_self h0.isSelfAdjoint
    have h2 := map_nonneg_of_forall_map_mul hθmul hθstar (hmemc ‖a‖) h1
    rw [hscal, sub_nonneg] at h2
    calc ‖θ a‖ ≤ ‖(‖a‖ : ℂ) • Q‖ := CStarAlgebra.norm_le_norm_of_nonneg_of_le hθa0 h2
      _ = ‖a‖ * ‖Q‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]
      _ ≤ ‖a‖ := by nlinarith [norm_nonneg a]
  · -- `a ≤ ‖θ a‖`
    have hQθ : Q * θ a * Q = θ a := by
      rw [hQdef, ← hθmul 1 (one_mem N) a ha, ← hθmul _ (mul_mem (one_mem N) ha) 1 (one_mem N),
        one_mul, mul_one]
    have h1 : θ a ≤ (‖θ a‖ : ℂ) • Q := by
      have h2 : θ a ≤ algebraMap ℝ (K →L[ℂ] K) ‖θ a‖ :=
        IsSelfAdjoint.le_algebraMap_norm_self hθa0.isSelfAdjoint
      have h3 := star_left_conjugate_le_conjugate h2 Q
      rw [hQstar, hQθ, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
        hQQ, ← Complex.coe_smul] at h3
      exact h3
    have h4 : 0 ≤ θ ((‖θ a‖ : ℂ) • (1 : H →L[ℂ] H) + (-1 : ℂ) • a) := by
      rw [hscal, sub_nonneg]
      exact h1
    have h5 := nonneg_of_map_nonneg hN htN ht hθR hθadd hθsmul hθmul hθstar hθone
      (hmemc ‖θ a‖) h4
    rw [halg, sub_nonneg] at h5
    exact (CStarAlgebra.norm_le_iff_le_algebraMap a (norm_nonneg _) h0).2 h5

end Isometry

/-- A positive element of a von Neumann algebra is the square of a self-adjoint element of the
algebra that commutes with everything that commutes with it. -/
theorem exists_mem_commute_mul_self_eq (M : VonNeumannAlgebra H) {a : H →L[ℂ] H}
    (ha : a ∈ M) (h0 : 0 ≤ a) :
    ∃ s ∈ M, IsSelfAdjoint s ∧ s * s = a ∧ ∀ q : H →L[ℂ] H, q * a = a * q → q * s = s * q := by
  refine ⟨cfc Real.sqrt a, cfc_mem M ha _, IsSelfAdjoint.cfc, ?_, fun q hq => ?_⟩
  · rw [← cfc_mul Real.sqrt Real.sqrt a]
    have h1 : cfc (fun t : ℝ => Real.sqrt t * Real.sqrt t) a = cfc (fun t : ℝ => t) a := by
      apply cfc_congr
      intro t ht
      exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg h0 ht)
    rw [h1, cfc_id' ℝ a]
  · exact ((show Commute a q from hq.symm).cfc_real Real.sqrt).eq.symm

section Expectation

variable {N : VonNeumannAlgebra H} {R : VonNeumannAlgebra K}
  {t : (K →L[ℂ] K) → ℂ} {Q : K →L[ℂ] K} {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}
  {E : (K →L[ℂ] K) → (K →L[ℂ] K)}

/-- **The expansion behind the Schwarz inequality.** For a trace-preserving additive map `E` of
the corner `Q R Q` onto `θ N` that is bimodular over `θ N` and fixes `Q`, and for `y` in the
corner and `b` in `N`, the operator
`E (star y * y) - E (star y) * θ b - star (θ b) * E y + star (θ b) * θ b` is positive: it is the
value of `E` at `star (y - θ b) * (y - θ b)`. -/
theorem nonneg_expectation_sub (ht : R.IsTrace t) (hθR : ∀ a ∈ N, θ a ∈ R)
    (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    (hE : ∀ y ∈ R, Q * y * Q = y → ∃ a ∈ N, E y = θ a)
    (hEbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R, Q * y * Q = y → E (θ a * y * θ b) = θ a * E y * θ b)
    (hEt : ∀ y ∈ R, Q * y * Q = y → t (E y) = t y)
    (hEadd : ∀ y ∈ R, ∀ z ∈ R, Q * y * Q = y → Q * z * Q = z → E (y + z) = E y + E z)
    (hEsmul : ∀ (c : ℂ), ∀ y ∈ R, Q * y * Q = y → E (c • y) = c • E y) (hEQ : E Q = Q)
    {y : K →L[ℂ] K} (hy : y ∈ R) (hyQ : Q * y * Q = y) {b : H →L[ℂ] H} (hb : b ∈ N) :
    0 ≤ E (star y * y) - E (star y) * θ b - star (θ b) * E y + star (θ b) * θ b := by
  have hQQ : Q * Q = Q := by rw [← hθone, ← hθmul 1 (one_mem N) 1 (one_mem N), one_mul]
  have hQstar : star Q = Q := by rw [← hθone, ← hθstar 1 (one_mem N), star_one]
  have hQR : Q ∈ R := by rw [← hθone]; exact hθR 1 (one_mem N)
  have hQθ : ∀ a ∈ N, Q * θ a = θ a := by
    intro a ha
    rw [← hθone, ← hθmul 1 (one_mem N) a ha, one_mul]
  have hθQ : ∀ a ∈ N, θ a * Q = θ a := by
    intro a ha
    rw [← hθone, ← hθmul a ha 1 (one_mem N), mul_one]
  have hyQ' : y * Q = y := by
    calc y * Q = Q * y * Q * Q := by rw [hyQ]
      _ = Q * y * Q := by rw [mul_assoc (Q * y), hQQ]
      _ = y := hyQ
  have hQy : Q * y = y := by
    calc Q * y = Q * (Q * y * Q) := by rw [hyQ]
      _ = Q * y * Q := by rw [← mul_assoc, ← mul_assoc, hQQ]
      _ = y := hyQ
  have hsyQ : star y * Q = star y := by
    have := congrArg star hQy
    rwa [star_mul, hQstar] at this
  have hQsy : Q * star y = star y := by
    have := congrArg star hyQ'
    rwa [star_mul, hQstar] at this
  have hsyR : star y ∈ R := star_mem hy
  have hsycorner : Q * star y * Q = star y := by rw [hQsy, hsyQ]
  have hbR : θ b ∈ R := hθR b hb
  have hsb : star (θ b) = θ (star b) := (hθstar b hb).symm
  have hsbN : star b ∈ N := star_mem hb
  -- module properties of `E`
  have hEright : ∀ w ∈ R, Q * w * Q = w → ∀ c ∈ N, E (w * θ c) = E w * θ c := by
    intro w hw hwQ c hc
    obtain ⟨a, haN, hEa⟩ := hE w hw hwQ
    have h1 := hEbim 1 (one_mem N) c hc w hw hwQ
    have hQw : Q * w = w := by
      calc Q * w = Q * (Q * w * Q) := by rw [hwQ]
        _ = Q * w * Q := by rw [← mul_assoc, ← mul_assoc, hQQ]
        _ = w := hwQ
    rwa [hθone, hQw, hEa, hQθ a haN, ← hEa] at h1
  have hEleft : ∀ w ∈ R, Q * w * Q = w → ∀ c ∈ N, E (θ c * w) = θ c * E w := by
    intro w hw hwQ c hc
    obtain ⟨a, haN, hEa⟩ := hE w hw hwQ
    have h1 := hEbim c hc 1 (one_mem N) w hw hwQ
    have hwQ' : w * Q = w := by
      calc w * Q = Q * w * Q * Q := by rw [hwQ]
        _ = Q * w * Q := by rw [mul_assoc (Q * w), hQQ]
        _ = w := hwQ
    rwa [hθone, mul_assoc, hwQ', hEa, mul_assoc, hθQ a haN, ← hEa] at h1
  have hEθ : ∀ c ∈ N, E (θ c) = θ c := by
    intro c hc
    have h1 := hEleft Q hQR (by rw [hQQ, hQQ]) c hc
    rwa [hθQ c hc, hEQ, hθQ c hc] at h1
  -- the element `y - θ b` of the corner
  set z : K →L[ℂ] K := y + (-1 : ℂ) • θ b with hz
  have hzR : z ∈ R := add_mem hy (R.smul_mem _ hbR)
  have hzQ : Q * z * Q = z := by
    rw [hz, mul_add, add_mul, hyQ, mul_smul_comm, smul_mul_assoc, hQθ b hb, hθQ b hb]
  obtain ⟨a₀, ha₀N, ha₀0, hEz⟩ := exists_nonneg_map_eq ht hθR hθadd hθsmul hθmul hθstar hθone hE
    hEbim hEt hzR hzQ
  have hpos : 0 ≤ E (star z * z) := by
    rw [hEz]
    exact map_nonneg_of_forall_map_mul hθmul hθstar ha₀N ha₀0
  -- expansion
  have h1 : star z * z = star y * y + ((-1 : ℂ) • (star y * θ b) +
      ((-1 : ℂ) • (θ (star b) * y) + θ (star b * b))) := by
    rw [hz, star_add, star_smul, hsb, hθmul _ hsbN b hb]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, star_neg, star_one]
    norm_num
    abel
  have hm1 : star y * y ∈ R := mul_mem hsyR hy
  have hc1 : Q * (star y * y) * Q = star y * y := by
    rw [← mul_assoc, hQsy, mul_assoc, hyQ']
  have hm2 : star y * θ b ∈ R := mul_mem hsyR hbR
  have hc2 : Q * (star y * θ b) * Q = star y * θ b := by
    rw [← mul_assoc, hQsy, mul_assoc, hθQ b hb]
  have hm3 : θ (star b) * y ∈ R := mul_mem (hθR _ hsbN) hy
  have hc3 : Q * (θ (star b) * y) * Q = θ (star b) * y := by
    rw [← mul_assoc, hQθ _ hsbN, mul_assoc, hyQ']
  have hm4 : θ (star b * b) ∈ R := hθR _ (mul_mem hsbN hb)
  have hc4 : Q * θ (star b * b) * Q = θ (star b * b) := by
    rw [hQθ _ (mul_mem hsbN hb), hθQ _ (mul_mem hsbN hb)]
  have hm34 : (-1 : ℂ) • (θ (star b) * y) + θ (star b * b) ∈ R :=
    add_mem (R.smul_mem _ hm3) hm4
  have hc3' : Q * ((-1 : ℂ) • (θ (star b) * y)) * Q = (-1 : ℂ) • (θ (star b) * y) := by
    rw [mul_smul_comm, smul_mul_assoc, hc3]
  have hc2' : Q * ((-1 : ℂ) • (star y * θ b)) * Q = (-1 : ℂ) • (star y * θ b) := by
    rw [mul_smul_comm, smul_mul_assoc, hc2]
  have hc34 : Q * ((-1 : ℂ) • (θ (star b) * y) + θ (star b * b)) * Q =
      (-1 : ℂ) • (θ (star b) * y) + θ (star b * b) := by
    rw [mul_add, add_mul, hc3', hc4]
  have hm234 : (-1 : ℂ) • (star y * θ b) + ((-1 : ℂ) • (θ (star b) * y) + θ (star b * b)) ∈ R :=
    add_mem (R.smul_mem _ hm2) hm34
  have hc234 : Q * ((-1 : ℂ) • (star y * θ b) +
      ((-1 : ℂ) • (θ (star b) * y) + θ (star b * b))) * Q =
      (-1 : ℂ) • (star y * θ b) + ((-1 : ℂ) • (θ (star b) * y) + θ (star b * b)) := by
    rw [mul_add, add_mul, hc2', hc34]
  have h2 : E (star z * z) =
      E (star y * y) - E (star y) * θ b - star (θ b) * E y + star (θ b) * θ b := by
    rw [h1, hEadd _ hm1 _ hm234 hc1 hc234, hEadd _ (R.smul_mem _ hm2) _ hm34 hc2' hc34,
      hEadd _ (R.smul_mem _ hm3) _ hm4 hc3' hc4, hEsmul _ _ hm2 hc2, hEsmul _ _ hm3 hc3,
      hEright _ hsyR hsycorner b hb, hEleft y hy hyQ _ hsbN, hEθ _ (mul_mem hsbN hb),
      hθmul _ hsbN b hb, hsb]
    simp only [neg_one_smul]
    abel
  rwa [h2] at hpos

/-- **The expectation respects adjoints.** A trace-preserving additive map `E` of the corner
`Q R Q` onto `θ N` that is bimodular over `θ N` and fixes `Q` satisfies
`E (star y) = star (E y)`. -/
theorem expectation_star (ht : R.IsTrace t) (hθR : ∀ a ∈ N, θ a ∈ R)
    (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    (hE : ∀ y ∈ R, Q * y * Q = y → ∃ a ∈ N, E y = θ a)
    (hEbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R, Q * y * Q = y → E (θ a * y * θ b) = θ a * E y * θ b)
    (hEt : ∀ y ∈ R, Q * y * Q = y → t (E y) = t y)
    (hEadd : ∀ y ∈ R, ∀ z ∈ R, Q * y * Q = y → Q * z * Q = z → E (y + z) = E y + E z)
    (hEsmul : ∀ (c : ℂ), ∀ y ∈ R, Q * y * Q = y → E (c • y) = c • E y) (hEQ : E Q = Q)
    {y : K →L[ℂ] K} (hy : y ∈ R) (hyQ : Q * y * Q = y) : E (star y) = star (E y) := by
  have hQQ : Q * Q = Q := by rw [← hθone, ← hθmul 1 (one_mem N) 1 (one_mem N), one_mul]
  have hQstar : star Q = Q := by rw [← hθone, ← hθstar 1 (one_mem N), star_one]
  have hQθ : ∀ a ∈ N, Q * θ a = θ a := by
    intro a ha
    rw [← hθone, ← hθmul 1 (one_mem N) a ha, one_mul]
  have hθQ : ∀ a ∈ N, θ a * Q = θ a := by
    intro a ha
    rw [← hθone, ← hθmul a ha 1 (one_mem N), mul_one]
  have hsy : Q * star y * Q = star y := by
    have := congrArg star hyQ
    rwa [star_mul, star_mul, hQstar, ← mul_assoc] at this
  obtain ⟨a, haN, hEa⟩ := hE y hy hyQ
  obtain ⟨a', ha'N, hEa'⟩ := hE (star y) (star_mem hy) hsy
  obtain ⟨a₀, ha₀N, ha₀0, hEyy⟩ := exists_nonneg_map_eq ht hθR hθadd hθsmul hθmul hθstar hθone hE
    hEbim hEt hy hyQ
  have hS : star (E (star y * y)) = E (star y * y) := by
    rw [hEyy, ← hθstar a₀ ha₀N, ha₀0.isSelfAdjoint.star_eq]
  -- the expansion at `b = 1` and at `b = I`
  have h1 := (nonneg_expectation_sub ht hθR hθadd hθsmul hθmul hθstar hθone hE hEbim hEt hEadd
    hEsmul hEQ hy hyQ (one_mem N)).isSelfAdjoint.star_eq
  have h2 := (nonneg_expectation_sub ht hθR hθadd hθsmul hθmul hθstar hθone hE hEbim hEt hEadd
    hEsmul hEQ hy hyQ (N.smul_mem Complex.I (one_mem N))).isSelfAdjoint.star_eq
  rw [hθone, hQstar, hQQ, hEa, hEa', hθQ a' ha'N, hQθ a haN] at h1
  rw [hθsmul _ 1 (one_mem N), hθone, hEa, hEa'] at h2
  simp only [star_add, star_sub, star_smul, star_neg, hS, hQstar, mul_smul_comm, smul_mul_assoc,
    hθQ a' ha'N, hQθ a haN, hQQ, Complex.star_def, Complex.conj_I, neg_smul, smul_neg,
    smul_smul, Complex.I_mul_I, neg_neg, one_smul, neg_mul] at h1 h2
  -- `star X + star Y = X + Y` and `star X - star Y = Y - X` for `X = θ a'`, `Y = θ a`
  have h3 : star (θ a') + star (θ a) = θ a' + θ a := by
    linear_combination (norm := module) (-1 : ℂ) • h1
  have h4 : Complex.I • (star (θ a') - star (θ a)) = Complex.I • (θ a - θ a') := by
    linear_combination (norm := module) h2
  have h5 : star (θ a') - star (θ a) = θ a - θ a' :=
    smul_right_injective _ Complex.I_ne_zero h4
  have h6 : (2 : ℂ) • star (θ a') = (2 : ℂ) • θ a := by
    linear_combination (norm := module) h3 + h5
  have h7 : star (θ a') = θ a := smul_right_injective _ (two_ne_zero) h6
  rw [hEa', hEa, ← h7, star_star]

/-- **The Schwarz inequality for an expectation.** A trace-preserving additive map `E` of the
corner `Q R Q` onto `θ N` that is bimodular over `θ N` and fixes `Q` satisfies
`star (E y) * E y ≤ E (star y * y)`. -/
theorem star_expectation_mul_le (ht : R.IsTrace t) (hθR : ∀ a ∈ N, θ a ∈ R)
    (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    (hE : ∀ y ∈ R, Q * y * Q = y → ∃ a ∈ N, E y = θ a)
    (hEbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R, Q * y * Q = y → E (θ a * y * θ b) = θ a * E y * θ b)
    (hEt : ∀ y ∈ R, Q * y * Q = y → t (E y) = t y)
    (hEadd : ∀ y ∈ R, ∀ z ∈ R, Q * y * Q = y → Q * z * Q = z → E (y + z) = E y + E z)
    (hEsmul : ∀ (c : ℂ), ∀ y ∈ R, Q * y * Q = y → E (c • y) = c • E y) (hEQ : E Q = Q)
    {y : K →L[ℂ] K} (hy : y ∈ R) (hyQ : Q * y * Q = y) :
    star (E y) * E y ≤ E (star y * y) := by
  obtain ⟨a, haN, hEa⟩ := hE y hy hyQ
  have h1 := nonneg_expectation_sub ht hθR hθadd hθsmul hθmul hθstar hθone hE hEbim hEt hEadd
    hEsmul hEQ hy hyQ haN
  rw [expectation_star ht hθR hθadd hθsmul hθmul hθstar hθone hE hEbim hEt hEadd hEsmul hEQ hy
    hyQ, hEa, sub_add_cancel, sub_nonneg] at h1
  rw [hEa]
  exact h1

/-- **Left multiplication is bounded for an expectation.** A trace-preserving additive map `E`
of the corner `Q R Q` onto `θ N` that is bimodular over `θ N` satisfies
`E (star (w * y) * (w * y)) ≤ ‖w‖ ^ 2 • E (star y * y)` for `w` and `y` in the corner. -/
theorem expectation_star_mul_mul_le (ht : R.IsTrace t) (hθR : ∀ a ∈ N, θ a ∈ R)
    (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    (hE : ∀ y ∈ R, Q * y * Q = y → ∃ a ∈ N, E y = θ a)
    (hEbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R, Q * y * Q = y → E (θ a * y * θ b) = θ a * E y * θ b)
    (hEt : ∀ y ∈ R, Q * y * Q = y → t (E y) = t y)
    (hEadd : ∀ y ∈ R, ∀ z ∈ R, Q * y * Q = y → Q * z * Q = z → E (y + z) = E y + E z)
    (hEsmul : ∀ (c : ℂ), ∀ y ∈ R, Q * y * Q = y → E (c • y) = c • E y)
    {w y : K →L[ℂ] K} (hw : w ∈ R) (hwQ : Q * w * Q = w) (hy : y ∈ R) (hyQ : Q * y * Q = y) :
    E (star (w * y) * (w * y)) ≤ ((‖w‖ ^ 2 : ℝ) : ℂ) • E (star y * y) := by
  have hQQ : Q * Q = Q := by rw [← hθone, ← hθmul 1 (one_mem N) 1 (one_mem N), one_mul]
  have hQstar : star Q = Q := by rw [← hθone, ← hθstar 1 (one_mem N), star_one]
  have hQR : Q ∈ R := by rw [← hθone]; exact hθR 1 (one_mem N)
  have hright : ∀ v : K →L[ℂ] K, Q * v * Q = v → v * Q = v := by
    intro v hv
    calc v * Q = Q * v * Q * Q := by rw [hv]
      _ = Q * v * Q := by rw [mul_assoc (Q * v), hQQ]
      _ = v := hv
  have hleft : ∀ v : K →L[ℂ] K, Q * v * Q = v → Q * v = v := by
    intro v hv
    calc Q * v = Q * (Q * v * Q) := by rw [hv]
      _ = Q * v * Q := by rw [← mul_assoc, ← mul_assoc, hQQ]
      _ = v := hv
  have hstar : ∀ v : K →L[ℂ] K, Q * v * Q = v → Q * star v * Q = star v := by
    intro v hv
    have := congrArg star hv
    rwa [star_mul, star_mul, hQstar, ← mul_assoc] at this
  have hwQ' := hright w hwQ
  have hyQ' := hright y hyQ
  have hQy := hleft y hyQ
  have hQsw := hleft _ (hstar w hwQ)
  have hQsy := hleft _ (hstar y hyQ)
  -- the positive element `‖w‖² Q - star w * w` of the corner
  set D : K →L[ℂ] K := ((‖w‖ ^ 2 : ℝ) : ℂ) • Q - star w * w with hD
  have hDR : D ∈ R := sub_mem (R.smul_mem _ hQR) (mul_mem (star_mem hw) hw)
  have hD0 : 0 ≤ D := by
    have h1 : star w * w ≤ algebraMap ℝ (K →L[ℂ] K) (‖w‖ ^ 2) :=
      CStarAlgebra.star_mul_le_algebraMap_norm_sq
    have h2 := star_left_conjugate_le_conjugate h1 Q
    rw [hQstar, ← mul_assoc, hQsw, mul_assoc, hwQ', Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one, smul_mul_assoc, hQQ, ← Complex.coe_smul] at h2
    rw [hD, sub_nonneg]
    exact h2
  have hQD : Q * D = D * Q := by
    rw [hD, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hQsw, mul_assoc, hwQ']
  obtain ⟨s, hsR, hsa, hss, hcomm⟩ := exists_mem_commute_mul_self_eq R hDR hD0
  have hQs : Q * s = s * Q := hcomm Q hQD
  set z : K →L[ℂ] K := s * y with hz
  have hzR : z ∈ R := mul_mem hsR hy
  have hzQ : Q * z * Q = z := by
    calc Q * z * Q = Q * s * (y * Q) := by rw [hz]; simp only [mul_assoc]
      _ = s * (Q * y) := by rw [hQs, hyQ', mul_assoc]
      _ = z := by rw [hQy]
  obtain ⟨a₀, ha₀N, ha₀0, hEz⟩ := exists_nonneg_map_eq ht hθR hθadd hθsmul hθmul hθstar hθone hE
    hEbim hEt hzR hzQ
  have hpos : 0 ≤ E (star z * z) := by
    rw [hEz]
    exact map_nonneg_of_forall_map_mul hθmul hθstar ha₀N ha₀0
  have hyyR : star y * y ∈ R := mul_mem (star_mem hy) hy
  have hyyQ : Q * (star y * y) * Q = star y * y := by
    rw [← mul_assoc, hQsy, mul_assoc, hyQ']
  have hwyR : star (w * y) * (w * y) ∈ R := mul_mem (star_mem (mul_mem hw hy)) (mul_mem hw hy)
  have hwyQ : Q * (star (w * y) * (w * y)) * Q = star (w * y) * (w * y) := by
    rw [star_mul]
    simp only [mul_assoc]
    rw [hyQ', ← mul_assoc Q, hQsy]
  have h1 : star z * z = ((‖w‖ ^ 2 : ℝ) : ℂ) • (star y * y) +
      (-1 : ℂ) • (star (w * y) * (w * y)) := by
    rw [hz, star_mul, hsa.star_eq]
    calc star y * s * (s * y) = star y * (s * s) * y := by simp only [mul_assoc]
      _ = star y * D * y := by rw [hss]
      _ = ((‖w‖ ^ 2 : ℝ) : ℂ) • (star y * y) + (-1 : ℂ) • (star (w * y) * (w * y)) := by
        rw [hD, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc (star y) Q y, hQy,
          star_mul, neg_one_smul, sub_eq_add_neg]
        simp only [mul_assoc]
  have hc1 : Q * (((‖w‖ ^ 2 : ℝ) : ℂ) • (star y * y)) * Q =
      ((‖w‖ ^ 2 : ℝ) : ℂ) • (star y * y) := by
    rw [mul_smul_comm, smul_mul_assoc, hyyQ]
  have hc2 : Q * ((-1 : ℂ) • (star (w * y) * (w * y))) * Q =
      (-1 : ℂ) • (star (w * y) * (w * y)) := by
    rw [mul_smul_comm, smul_mul_assoc, hwyQ]
  rw [h1, hEadd _ (R.smul_mem _ hyyR) _ (R.smul_mem _ hwyR) hc1 hc2, hEsmul _ _ hyyR hyyQ,
    hEsmul _ _ hwyR hwyQ, neg_one_smul, ← sub_eq_add_neg, sub_nonneg] at hpos
  exact hpos

/-- **A quasi-basis gives the Pimsner–Popa inequality.** Let `E` be a trace-preserving additive
map of the corner `Q R Q` onto `θ N` that is bimodular over `θ N` and fixes `Q`. If the corner
has a finite quasi-basis, `y = ∑ l, u l * E (u' l * y)` for all `y` in the corner, then
`‖star y * y‖ ≤ C * ‖E (star y * y)‖` on the corner for some constant `C > 0`. -/
theorem exists_norm_star_mul_self_le_of_quasiBasis (ht : R.IsTrace t) (hθR : ∀ a ∈ N, θ a ∈ R)
    (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    (hE : ∀ y ∈ R, Q * y * Q = y → ∃ a ∈ N, E y = θ a)
    (hEbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R, Q * y * Q = y → E (θ a * y * θ b) = θ a * E y * θ b)
    (hEt : ∀ y ∈ R, Q * y * Q = y → t (E y) = t y)
    (hEadd : ∀ y ∈ R, ∀ z ∈ R, Q * y * Q = y → Q * z * Q = z → E (y + z) = E y + E z)
    (hEsmul : ∀ (c : ℂ), ∀ y ∈ R, Q * y * Q = y → E (c • y) = c • E y) (hEQ : E Q = Q)
    {m : ℕ} (u u' : Fin m → K →L[ℂ] K) (hu' : ∀ l, u' l ∈ R ∧ Q * u' l * Q = u' l)
    (hqb : ∀ y ∈ R, Q * y * Q = y → y = ∑ l, u l * E (u' l * y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ R, Q * y * Q = y → ‖star y * y‖ ≤ C * ‖E (star y * y)‖ := by
  have hQQ : Q * Q = Q := by rw [← hθone, ← hθmul 1 (one_mem N) 1 (one_mem N), one_mul]
  set B : ℝ := ∑ l, ‖u l‖ * ‖u' l‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun l _ => by positivity
  refine ⟨B ^ 2 + 1, by positivity, fun y hy hyQ => ?_⟩
  have hyQ' : y * Q = y := by
    calc y * Q = Q * y * Q * Q := by rw [hyQ]
      _ = Q * y * Q := by rw [mul_assoc (Q * y), hQQ]
      _ = y := hyQ
  set ρ : ℝ := Real.sqrt ‖E (star y * y)‖ with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρρ : ρ * ρ = ‖E (star y * y)‖ := Real.mul_self_sqrt (norm_nonneg _)
  have hterm : ∀ l, ‖E (u' l * y)‖ ≤ ‖u' l‖ * ρ := by
    intro l
    obtain ⟨hul, hulQ⟩ := hu' l
    have hQu : Q * u' l = u' l := by
      calc Q * u' l = Q * (Q * u' l * Q) := by rw [hulQ]
        _ = Q * u' l * Q := by rw [← mul_assoc, ← mul_assoc, hQQ]
        _ = u' l := hulQ
    have hxR : u' l * y ∈ R := mul_mem hul hy
    have hxQ : Q * (u' l * y) * Q = u' l * y := by
      rw [← mul_assoc, hQu, mul_assoc, hyQ']
    have h1 := star_expectation_mul_le ht hθR hθadd hθsmul hθmul hθstar hθone hE hEbim hEt
      hEadd hEsmul hEQ hxR hxQ
    have h2 := expectation_star_mul_mul_le ht hθR hθadd hθsmul hθmul hθstar hθone hE hEbim hEt
      hEadd hEsmul hul hulQ hy hyQ
    have h3 : ‖star (E (u' l * y)) * E (u' l * y)‖ ≤
        ‖((‖u' l‖ ^ 2 : ℝ) : ℂ) • E (star y * y)‖ :=
      CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg _) (h1.trans h2)
    rw [CStarRing.norm_star_mul_self, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← hρρ] at h3
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    calc ‖E (u' l * y)‖ * ‖E (u' l * y)‖ ≤ ‖u' l‖ ^ 2 * (ρ * ρ) := h3
      _ = ‖u' l‖ * ρ * (‖u' l‖ * ρ) := by ring
  have hynorm : ‖y‖ ≤ B * ρ := by
    calc ‖y‖ = ‖∑ l, u l * E (u' l * y)‖ := by rw [← hqb y hy hyQ]
      _ ≤ ∑ l, ‖u l * E (u' l * y)‖ := norm_sum_le _ _
      _ ≤ ∑ l, ‖u l‖ * ‖u' l‖ * ρ := by
        refine Finset.sum_le_sum fun l _ => ?_
        calc ‖u l * E (u' l * y)‖ ≤ ‖u l‖ * ‖E (u' l * y)‖ := norm_mul_le _ _
          _ ≤ ‖u l‖ * (‖u' l‖ * ρ) := mul_le_mul_of_nonneg_left (hterm l) (norm_nonneg _)
          _ = ‖u l‖ * ‖u' l‖ * ρ := by ring
      _ = B * ρ := by rw [hB, Finset.sum_mul]
  rw [CStarRing.norm_star_mul_self]
  calc ‖y‖ * ‖y‖ ≤ B * ρ * (B * ρ) := mul_le_mul hynorm hynorm (norm_nonneg _) (by positivity)
    _ = B ^ 2 * ‖E (star y * y)‖ := by rw [← hρρ]; ring
    _ ≤ (B ^ 2 + 1) * ‖E (star y * y)‖ := by nlinarith [norm_nonneg (E (star y * y))]

end Expectation

section Step

variable {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
variable {N : VonNeumannAlgebra H} {R : VonNeumannAlgebra K}
  {t : (K →L[ℂ] K) → ℂ} {R' : VonNeumannAlgebra K'} {t' : (K' →L[ℂ] K') → ℂ} {Q : K →L[ℂ] K}
  {θ : (H →L[ℂ] H) → (K →L[ℂ] K)} {E : (K →L[ℂ] K) → (K →L[ℂ] K)}
  {Lam : (K →L[ℂ] K) → (K' →L[ℂ] K')} {Phi : (K' →L[ℂ] K') → (K →L[ℂ] K)}

/-- **Composition of corners of finite index.** Let `θ` map the factor `N` into a corner `Q R Q`
of a factor `R` with a trace `t`, with a trace-preserving bimodular map `E` of the corner into
`θ N` that satisfies the Pimsner–Popa inequality. Let `Lam` be a star-homomorphism of `R` into a
von Neumann algebra `R'` with a trace `t'` that scales the traces, and `Phi` a map of the corner
`Lam 1 * R' * Lam 1` into `R` that is bimodular over `Lam`, inverts `Lam`, preserves the trace
after `Lam`, and has a finite quasi-basis. Then `Lam ∘ θ` maps `N` into the corner of `R'` under
the nonzero projection `Lam Q` as a star-homomorphism, and `Lam ∘ E ∘ Phi` is a trace-preserving
bimodular map of this corner into the image of `N` that satisfies the Pimsner–Popa inequality
again. -/
theorem exists_norm_star_mul_self_le_comp (hR : R.IsFactorB) (ht : R.IsTrace t)
    (ht' : R'.IsTrace t') (hQ0 : Q ≠ 0)
    (hθR : ∀ a ∈ N, θ a ∈ R) (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    (hE : ∀ y ∈ R, Q * y * Q = y → ∃ a ∈ N, E y = θ a)
    (hEbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R, Q * y * Q = y → E (θ a * y * θ b) = θ a * E y * θ b)
    (hEt : ∀ y ∈ R, Q * y * Q = y → t (E y) = t y) {C : ℝ}
    (hEpp : ∀ y ∈ R, Q * y * Q = y → ‖star y * y‖ ≤ C * ‖E (star y * y)‖)
    (hLR : ∀ S ∈ R, Lam S ∈ R') (hLadd : ∀ S ∈ R, ∀ T ∈ R, Lam (S + T) = Lam S + Lam T)
    (hLsmul : ∀ (c : ℂ), ∀ S ∈ R, Lam (c • S) = c • Lam S)
    (hLmul : ∀ S ∈ R, ∀ T ∈ R, Lam (S * T) = Lam S * Lam T)
    (hLstar : ∀ S ∈ R, Lam (star S) = star (Lam S)) (hLone : Lam 1 ≠ 0) {κ : ℂ}
    (hLt : ∀ S ∈ R, t' (Lam S) = κ * t S)
    (hPR : ∀ Y ∈ R', Lam 1 * Y * Lam 1 = Y → Phi Y ∈ R)
    (hPadd : ∀ Y ∈ R', ∀ Z ∈ R', Lam 1 * Y * Lam 1 = Y → Lam 1 * Z * Lam 1 = Z →
      Phi (Y + Z) = Phi Y + Phi Z)
    (hPsmul : ∀ (c : ℂ), ∀ Y ∈ R', Lam 1 * Y * Lam 1 = Y → Phi (c • Y) = c • Phi Y)
    (hPbim : ∀ S ∈ R, ∀ T ∈ R, ∀ Y ∈ R', Lam 1 * Y * Lam 1 = Y →
      Phi (Lam S * Y * Lam T) = S * Phi Y * T)
    (hPL : ∀ S ∈ R, Phi (Lam S) = S)
    (hPt : ∀ Y ∈ R', Lam 1 * Y * Lam 1 = Y → t' (Lam (Phi Y)) = t' Y)
    {σ : Type*} [Fintype σ] (u u' : σ → K' →L[ℂ] K')
    (hu' : ∀ l, u' l ∈ R' ∧ Lam 1 * u' l * Lam 1 = u' l)
    (hqb : ∀ Y ∈ R', Lam 1 * Y * Lam 1 = Y → Y = ∑ l, u l * Lam (Phi (u' l * Y))) :
    IsStarProjection (Lam Q) ∧ Lam Q ∈ R' ∧ Lam Q ≠ 0 ∧ (∀ a ∈ N, Lam (θ a) ∈ R') ∧
      (∀ a ∈ N, ∀ b ∈ N, Lam (θ (a + b)) = Lam (θ a) + Lam (θ b)) ∧
      (∀ (c : ℂ), ∀ a ∈ N, Lam (θ (c • a)) = c • Lam (θ a)) ∧
      (∀ a ∈ N, ∀ b ∈ N, Lam (θ (a * b)) = Lam (θ a) * Lam (θ b)) ∧
      (∀ a ∈ N, Lam (θ (star a)) = star (Lam (θ a))) ∧ Lam (θ 1) = Lam Q ∧
      (∀ y ∈ R', Lam Q * y * Lam Q = y → ∃ a ∈ N, Lam (E (Phi y)) = Lam (θ a)) ∧
      (∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R', Lam Q * y * Lam Q = y →
        Lam (E (Phi (Lam (θ a) * y * Lam (θ b)))) = Lam (θ a) * Lam (E (Phi y)) * Lam (θ b)) ∧
      (∀ y ∈ R', Lam Q * y * Lam Q = y → t' (Lam (E (Phi y))) = t' y) ∧
      ∃ C' : ℝ, ∀ y ∈ R', Lam Q * y * Lam Q = y →
        ‖star y * y‖ ≤ C' * ‖Lam (E (Phi (star y * y)))‖ := by
  have hQR : Q ∈ R := hθone ▸ hθR 1 (one_mem N)
  have hQQ : Q * Q = Q := by rw [← hθone, ← hθmul 1 (one_mem N) 1 (one_mem N), one_mul]
  have hQstar : star Q = Q := by rw [← hθone, ← hθstar 1 (one_mem N), star_one]
  have h1L : ∀ S ∈ R, Lam 1 * Lam S = Lam S := fun S hS => by
    rw [← hLmul 1 (one_mem R) S hS, one_mul]
  have hL1 : ∀ S ∈ R, Lam S * Lam 1 = Lam S := fun S hS => by
    rw [← hLmul S hS 1 (one_mem R), mul_one]
  have hLQQ : Lam Q * Lam Q = Lam Q := by rw [← hLmul Q hQR Q hQR, hQQ]
  have hLQstar : star (Lam Q) = Lam Q := by rw [← hLstar Q hQR, hQstar]
  have hcorner : ∀ y ∈ R', Lam Q * y * Lam Q = y → Lam 1 * y * Lam 1 = y := by
    intro y _ hyQ
    rw [← hyQ, ← mul_assoc, ← mul_assoc, h1L Q hQR, mul_assoc, hL1 Q hQR]
  have hPhiQ : ∀ y ∈ R', Lam Q * y * Lam Q = y → Q * Phi y * Q = Phi y := by
    intro y hy hyQ
    have h := hPbim Q hQR Q hQR y hy (hcorner y hy hyQ)
    rw [hyQ] at h
    exact h.symm
  have hEval : ∀ y ∈ R', Lam Q * y * Lam Q = y → ∃ a ∈ N, E (Phi y) = θ a := fun y hy hyQ =>
    hE _ (hPR y hy (hcorner y hy hyQ)) (hPhiQ y hy hyQ)
  -- the Pimsner–Popa inequality of the step, from its quasi-basis
  obtain ⟨C₁, hC₁, hpp₁⟩ := exists_norm_star_mul_self_le_of_quasiBasis (N := R) (R := R')
    (Q := Lam 1) (θ := Lam) (E := fun y => Lam (Phi y)) ht' hLR hLadd hLsmul hLmul hLstar rfl
    (fun y hy hyP => ⟨Phi y, hPR y hy hyP, rfl⟩)
    (fun a ha b hb y hy hyP => by
      rw [hPbim a ha b hb y hy hyP, hLmul _ (mul_mem ha (hPR y hy hyP)) b hb,
        hLmul a ha _ (hPR y hy hyP)])
    hPt
    (fun y hy z hz hyP hzP => by
      rw [hPadd y hy z hz hyP hzP, hLadd _ (hPR y hy hyP) _ (hPR z hz hzP)])
    (fun c y hy hyP => by rw [hPsmul c y hy hyP, hLsmul c _ (hPR y hy hyP)])
    (by rw [hPL 1 (one_mem R)])
    (fun l => u ((Fintype.equivFin σ).symm l)) (fun l => u' ((Fintype.equivFin σ).symm l))
    (fun l => hu' _)
    (fun y hy hyP => by
      rw [Equiv.sum_comp (Fintype.equivFin σ).symm (fun l => u l * Lam (Phi (u' l * y)))]
      exact hqb y hy hyP)
  refine ⟨⟨hLQQ, hLQstar⟩, hLR Q hQR, fun h0 =>
    hQ0 (eq_zero_of_map_eq_zero hR ht hLadd hLmul hLone hQR h0), fun a ha => hLR _ (hθR a ha),
    fun a ha b hb => by rw [hθadd a ha b hb, hLadd _ (hθR a ha) _ (hθR b hb)],
    fun c a ha => by rw [hθsmul c a ha, hLsmul c _ (hθR a ha)],
    fun a ha b hb => by rw [hθmul a ha b hb, hLmul _ (hθR a ha) _ (hθR b hb)],
    fun a ha => by rw [hθstar a ha, hLstar _ (hθR a ha)], by rw [hθone], ?_, ?_, ?_, C₁ * C, ?_⟩
  · intro y hy hyQ
    obtain ⟨a, ha, hEa⟩ := hEval y hy hyQ
    exact ⟨a, ha, by rw [hEa]⟩
  · intro a ha b hb y hy hyQ
    obtain ⟨c, hc, hEc⟩ := hEval y hy hyQ
    have hPy := hPR y hy (hcorner y hy hyQ)
    rw [hPbim _ (hθR a ha) _ (hθR b hb) y hy (hcorner y hy hyQ),
      hEbim a ha b hb _ hPy (hPhiQ y hy hyQ), hEc,
      hLmul _ (mul_mem (hθR a ha) (hθR c hc)) _ (hθR b hb), hLmul _ (hθR a ha) _ (hθR c hc)]
  · intro y hy hyQ
    obtain ⟨c, hc, hEc⟩ := hEval y hy hyQ
    have hPy := hPR y hy (hcorner y hy hyQ)
    rw [hLt _ (hEc ▸ hθR c hc), hEt _ hPy (hPhiQ y hy hyQ), ← hLt _ hPy,
      hPt y hy (hcorner y hy hyQ)]
  · intro y hy hyQ
    have hyP := hcorner y hy hyQ
    have hY : star y * y ∈ R' := mul_mem (star_mem hy) hy
    have hyQ' : y * Lam Q = y := by
      conv_lhs => rw [← hyQ]
      rw [mul_assoc, hLQQ, hyQ]
    have hYQ : Lam Q * (star y * y) * Lam Q = star y * y := by
      have h1 : Lam Q * star y = star y := by
        conv_rhs => rw [← hyQ']
        rw [star_mul, hLQstar]
      rw [← mul_assoc, h1, mul_assoc, hyQ']
    have hYP := hcorner _ hY hYQ
    obtain ⟨c, hcR, hc0, hc⟩ := exists_nonneg_map_eq (N := R) (R := R') (Q := Lam 1) (θ := Lam)
      (E := fun y => Lam (Phi y)) ht' hLR hLadd hLsmul hLmul hLstar rfl
      (fun y hy hyP => ⟨Phi y, hPR y hy hyP, rfl⟩)
      (fun a ha b hb y hy hyP => by
        rw [hPbim a ha b hb y hy hyP, hLmul _ (mul_mem ha (hPR y hy hyP)) b hb,
          hLmul a ha _ (hPR y hy hyP)])
      hPt hy hyP
    have hc' : Phi (star y * y) = c := by
      have h := congrArg Phi hc
      rwa [hPL _ (hPR _ hY hYP), hPL c hcR] at h
    have hcQ : Q * c * Q = c := hc' ▸ hPhiQ _ hY hYQ
    obtain ⟨s, hsR, hsa, hss, hscomm⟩ := exists_mem_commute_mul_self_eq R hcR hc0
    have hQc : Q * c = c * Q := by
      rw [← hcQ, ← mul_assoc, ← mul_assoc, hQQ, mul_assoc (Q * c), hQQ]
    have hQs := hscomm Q hQc
    have hzR : s * Q ∈ R := mul_mem hsR hQR
    have hzQ : Q * (s * Q) * Q = s * Q := by
      rw [← mul_assoc, hQs, mul_assoc, mul_assoc, hQQ, hQQ]
    have hzz : star (s * Q) * (s * Q) = c := by
      rw [star_mul, hQstar, hsa.star_eq, mul_assoc, ← mul_assoc s s Q, hss, ← mul_assoc, hcQ]
    have h4 := hEpp _ hzR hzQ
    obtain ⟨a, haN, ha0, hEa⟩ := exists_nonneg_map_eq ht hθR hθadd hθsmul hθmul hθstar hθone hE
      hEbim hEt hzR hzQ
    rw [hzz] at h4 hEa
    have hEc0 : 0 ≤ E c := hEa ▸ map_nonneg_of_forall_map_mul hθmul hθstar haN ha0
    have hEcR : E c ∈ R := hEa ▸ hθR a haN
    have h5 : ‖Lam c‖ = ‖c‖ :=
      norm_map_eq_of_nonneg hR ht ht' hLR hLadd hLsmul hLmul hLstar hLone hcR hc0
    have h6 : ‖Lam (E c)‖ = ‖E c‖ :=
      norm_map_eq_of_nonneg hR ht ht' hLR hLadd hLsmul hLmul hLstar hLone hEcR hEc0
    calc ‖star y * y‖ ≤ C₁ * ‖Lam (Phi (star y * y))‖ := hpp₁ y hy hyP
      _ = C₁ * ‖c‖ := by rw [hc', h5]
      _ ≤ C₁ * (C * ‖E c‖) := mul_le_mul_of_nonneg_left h4 hC₁.le
      _ = C₁ * C * ‖Lam (E (Phi (star y * y)))‖ := by rw [hc', h6, mul_assoc]

end Step

end VonNeumannAlgebra
