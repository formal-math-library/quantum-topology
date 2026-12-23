import Canon.Lemmas.Subfactor.OrthonormalBasis
import Canon.Lemmas.VonNeumann.SmallProjection
import Canon.Lemmas.VonNeumann.RadonNikodym
import Canon.Lemmas.VonNeumann.TraceUnique

/-!
# Vectors whose vector functional is a compression of the trace

Let `M` be a factor on a Hilbert space `H` with a trace `τ`, and `N ≤ M` a factor of type II₁.
The range of every nonzero projection of the commutant of `M`, that is, every nonzero closed
subspace of `H` that is invariant under `M`, contains a nonzero vector `ξ` whose vector functional
on `M` is `x ↦ τ (q * x)` for a projection `q` of `N`
(`VonNeumannAlgebra.IsTrace.exists_vector_inner_apply_eq_trace_mul`). For `M = N`, finitely many
vectors of the range have vector functionals that add up to the trace
(`VonNeumannAlgebra.IsTrace.exists_vectors_sum_inner_apply_eq`).

The proof takes a vector `f (a' (Ξ i))` of the subspace, with `a'` in the commutant of `M` and
`Ξ` a family that gives the trace; its functional is dominated by a multiple of the trace, hence
of the form `x ↦ C * τ (h * x)` by the Radon–Nikodym lemma; a spectral gap projection of `h`
is moved onto a small projection of `N` by comparison of projections in `M`.
-/

open scoped InnerProductSpace ComplexOrder

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- An operator of the commutant of `M` commutes with the operators of `M`, on vectors. -/
theorem apply_apply_comm_of_mem_commutant {f x : H →L[ℂ] H} (hf : f ∈ M.commutant) (hx : x ∈ M)
    (v : H) : f (x v) = x (f v) := by
  have h := mem_commutant_iff.1 hf x hx
  exact (congrArg (fun T : H →L[ℂ] H => T v) h).symm

/-- For a trace `τ` of `M`, every nonzero projection `f` of the commutant of `M` has in its range
a nonzero vector `ζ` whose vector functional on `M` is `a ↦ C * τ (h * a)` for a positive `h` in
`M` and a real number `C > 0`. -/
theorem IsTrace.exists_vector_inner_apply_eq_mul_trace (hτ : M.IsTrace τ) {f : H →L[ℂ] H}
    (hf : f ∈ M.commutant) (hfp : IsStarProjection f) (hf0 : f ≠ 0) :
    ∃ (ζ : H) (h : H →L[ℂ] H) (C : ℝ), ζ ≠ 0 ∧ f ζ = ζ ∧ 0 < C ∧ h ∈ M ∧ 0 ≤ h ∧
      ∀ a ∈ M, ⟪ζ, a ζ⟫_ℂ = C * τ (h * a) := by
  classical
  obtain ⟨Ξ, hΞ, hΞf⟩ := hτ.exists_vecSum
  have hdense := topologicalClosure_span_commutant_eq_top M Ξ hΞf
  -- a vector `f (a' (Ξ i))` that does not vanish
  have hex : ∃ a' ∈ M.commutant, ∃ i, f (a' (Ξ i)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hf0
    have hle : Submodule.span ℂ {x : H | ∃ a' ∈ M.commutant, ∃ i, x = a' (Ξ i)} ≤
        LinearMap.ker (f : H →ₗ[ℂ] H) := by
      rw [Submodule.span_le]
      rintro x ⟨a', ha', i, rfl⟩
      exact hcon a' ha' i
    have hcl := Submodule.topologicalClosure_minimal _ hle f.isClosed_ker
    rw [hdense] at hcl
    ext x
    exact hcl (Submodule.mem_top (x := x))
  obtain ⟨a', ha', i, hne⟩ := hex
  have ha'0 : a' ≠ 0 := by
    rintro rfl
    exact hne (by simp)
  set ζ₀ : H := f (a' (Ξ i)) with hζ₀
  set C : ℝ := ‖a'‖ ^ 2 with hCdef
  have hC : 0 < C := by positivity
  have hff : f * f = f := hfp.isIdempotentElem.eq
  have hfs : star f = f := hfp.isSelfAdjoint.star_eq
  have hfζ : f ζ₀ = ζ₀ := by
    rw [hζ₀, ← mul_apply_eq_comp, hff]
  have hfnorm : ‖f‖ ≤ 1 := by
    apply norm_le_one_of_partialIsometry
    rw [hfs, hff, hff]
  -- the functional of `ζ₀` on squares
  have hsq : ∀ s ∈ M, IsSelfAdjoint s → ⟪ζ₀, (s * s) ζ₀⟫_ℂ = ((‖s ζ₀‖ ^ 2 : ℝ) : ℂ) := by
    intro s _ hs
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hs.star_eq, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hbound : ∀ s ∈ M, ‖s ζ₀‖ ≤ ‖a'‖ * ‖ampApply Ξ s‖ := by
    intro s hs
    have h1 : s ζ₀ = f (a' (s (Ξ i))) := by
      rw [hζ₀, ← apply_apply_comm_of_mem_commutant hf hs,
        ← apply_apply_comm_of_mem_commutant ha' hs]
    have h2 : ‖s (Ξ i)‖ ≤ ‖ampApply Ξ s‖ := by
      have := lp.norm_apply_le_norm (p := 2) (by norm_num) (ampApply Ξ s) i
      simpa using this
    calc ‖s ζ₀‖ = ‖f (a' (s (Ξ i)))‖ := by rw [h1]
      _ ≤ ‖f‖ * ‖a' (s (Ξ i))‖ := f.le_opNorm _
      _ ≤ 1 * (‖a'‖ * ‖s (Ξ i)‖) :=
          mul_le_mul hfnorm (a'.le_opNorm _) (norm_nonneg _) zero_le_one
      _ ≤ ‖a'‖ * ‖ampApply Ξ s‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  -- the vector of `ℓ²` that gives the functional of `ζ₀`, divided by `C`
  set g : H →L[ℂ] H := star a' * f * a' with hg
  set ζl : lp (fun _ : ℕ => H) 2 := lp.single 2 i (((C : ℂ)⁻¹) • g (Ξ i)) with hζl
  have hinner : ∀ a ∈ M, ⟪ζl, ampApply Ξ a⟫_ℂ = (C : ℂ)⁻¹ * ⟪ζ₀, a ζ₀⟫_ℂ := by
    intro a ha
    rw [hζl, lp.inner_single_left, ampApply_apply, inner_smul_left]
    have h1 : a ζ₀ = f (a' (a (Ξ i))) := by
      rw [hζ₀, ← apply_apply_comm_of_mem_commutant hf ha,
        ← apply_apply_comm_of_mem_commutant ha' ha]
    have h2 : ⟪g (Ξ i), a (Ξ i)⟫_ℂ = ⟪ζ₀, a ζ₀⟫_ℂ := by
      have e1 : ⟪g (Ξ i), a (Ξ i)⟫_ℂ = ⟪ζ₀, a' (a (Ξ i))⟫_ℂ := by
        rw [hg, mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      have e2 : ⟪ζ₀, a ζ₀⟫_ℂ = ⟪ζ₀, a' (a (Ξ i))⟫_ℂ := by
        rw [h1, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hfs, hfζ]
      rw [e1, e2]
    rw [h2]
    congr 1
    rw [map_inv₀, Complex.conj_ofReal]
  have htr : ∀ a ∈ M, ∀ b ∈ M, vecSum Ξ (a * b) = vecSum Ξ (b * a) := fun a ha b hb => by
    rw [← hΞ _ (mul_mem ha hb), ← hΞ _ (mul_mem hb ha), hτ.mul_comm ha hb]
  have hpos : ∀ a ∈ M, 0 ≤ a →
      0 ≤ ⟪ζl, ampApply Ξ a⟫_ℂ ∧ ⟪ζl, ampApply Ξ a⟫_ℂ ≤ vecSum Ξ a := by
    intro a ha ha0
    obtain ⟨s, hsM, hs, rfl⟩ := exists_mem_isSelfAdjoint_mul_self_eq M ha ha0
    rw [hinner _ ha, hsq s hsM hs]
    have hv : vecSum Ξ (s * s) = ((‖ampApply Ξ s‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [← hs.star_eq]
      rw [hs.star_eq] at *
      rw [← vecSum_star_mul_self, hs.star_eq]
    rw [hv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    refine ⟨Complex.zero_le_real.2 (by positivity), Complex.real_le_real.2 ?_⟩
    have h3 := hbound s hsM
    have h4 : ‖s ζ₀‖ ^ 2 ≤ C * ‖ampApply Ξ s‖ ^ 2 := by
      rw [hCdef, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [inv_mul_le_iff₀ hC]
    exact h4
  obtain ⟨h, hhM, hh0, -, hval⟩ := exists_radonNikodym M Ξ ζl htr hΞf hpos
  refine ⟨ζ₀, h, C, hne, hfζ, hC, hhM, hh0, fun a ha => ?_⟩
  have h5 := hval a ha
  rw [hinner a ha, ← hΞ _ (mul_mem hhM ha)] at h5
  rw [← h5, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hC.ne'), one_mul]

/-- **Vectors with a compressed trace as vector functional.** Let `M` be a factor on `H` with
trace `τ` and `N ≤ M` a factor of type II₁. Every nonzero projection `f` of the commutant of `M`
has in its range a nonzero vector `ξ` such that `⟪ξ, x ξ⟫ = τ (q * x)` for all `x` in `M`, where
`q` is a projection of `N`. -/
theorem IsTrace.exists_vector_inner_apply_eq_trace_mul (hτ : M.IsTrace τ) (hM : M.IsFactorB)
    (hN : N.IsIIOneFactor) (hNM : N ≤ M) {f : H →L[ℂ] H} (hf : f ∈ M.commutant)
    (hfp : IsStarProjection f) (hf0 : f ≠ 0) :
    ∃ (ξ : H) (q : H →L[ℂ] H), ξ ≠ 0 ∧ f ξ = ξ ∧ q ∈ N ∧ IsStarProjection q ∧
      ∀ x ∈ M, ⟪ξ, x ξ⟫_ℂ = τ (q * x) := by
  obtain ⟨ζ, h, C, hζ0, hfζ, hC, hhM, hh0, hval⟩ :=
    hτ.exists_vector_inner_apply_eq_mul_trace hf hfp hf0
  have hhne : h ≠ 0 := by
    rintro rfl
    have h1 := hval 1 (one_mem M)
    rw [zero_mul, hτ.map_zero, mul_zero, one_apply_eq_self, inner_self_eq_zero] at h1
    exact hζ0 h1
  obtain ⟨r₀, k, hr₀M, hkM, hr₀p, hr₀ne, hksa, -, hfix⟩ := exists_gap_projection M hhM hh0 hhne
  have hr₀pos := hτ.re_pos_of_isStarProjection hr₀M hr₀p hr₀ne
  obtain ⟨q, hqN, hqp, hq0, hqlt⟩ := hN.exists_isStarProjection_trace_lt (hτ.of_le hNM) hr₀pos
  have hqM : q ∈ M := hNM hqN
  obtain ⟨v, hvM, hvvv, hvr, hqv, hcase⟩ :=
    exists_partialIsometry_comparison M hM hr₀M hqM hr₀p hqp
  have hsvM : star v ∈ M := star_mem hvM
  -- the final projection of `v` is `q`, because `q` is smaller than `r₀`
  have hvv : IsStarProjection (v * star v) := by
    refine ⟨?_, by rw [IsSelfAdjoint, star_mul, star_star]⟩
    show v * star v * (v * star v) = v * star v
    rw [← mul_assoc, hvvv]
  have hvq : v * star v = q := by
    rcases hcase with h1 | h1
    · exfalso
      have hd : IsStarProjection (q - v * star v) :=
        hvv.sub_of_mul_eq_right hqp (by rw [← mul_assoc, hqv])
      have h2 := (Complex.nonneg_iff.1
        (hτ.nonneg (sub_mem hqM (mul_mem hvM hsvM)) hd.nonneg)).1
      rw [hτ.map_sub hqM (mul_mem hvM hsvM), Complex.sub_re, hτ.mul_comm hvM hsvM, h1] at h2
      linarith
    · exact h1
  -- `r₀ * k * h * k = r₀`
  have hhs : star h = h := (IsSelfAdjoint.of_nonneg hh0).star_eq
  have hfix' : r₀ * k * h * k = r₀ := by
    have := congrArg star hfix
    rwa [star_mul, star_mul, star_mul, hksa.star_eq, hhs, hr₀p.isSelfAdjoint.star_eq,
      ← mul_assoc, ← mul_assoc] at this
  have hq' : v * k * h * k * star v = q := by
    calc v * k * h * k * star v = v * r₀ * k * h * k * star v := by rw [hvr]
      _ = v * (r₀ * k * h * k) * star v := by simp only [mul_assoc]
      _ = q := by rw [hfix', hvr, hvq]
  set c₀ : ℝ := (Real.sqrt C)⁻¹ with hc₀
  have hc₀sq : c₀ * c₀ * C = 1 := by
    have h1 : Real.sqrt C ≠ 0 := (Real.sqrt_pos.2 hC).ne'
    rw [hc₀]
    field_simp
    rw [Real.sq_sqrt hC.le]
  have hinner : ∀ x ∈ M, ⟪(c₀ : ℂ) • v (k ζ), x ((c₀ : ℂ) • v (k ζ))⟫_ℂ = τ (q * x) := by
    intro x hx
    have hyM : k * star v * x * v * k ∈ M :=
      mul_mem (mul_mem (mul_mem (mul_mem hkM hsvM) hx) hvM) hkM
    have h1 : ⟪v (k ζ), x (v (k ζ))⟫_ℂ = ⟪ζ, (k * star v * x * v * k) ζ⟫_ℂ := by
      simp only [mul_apply_eq_comp]
      rw [← ContinuousLinearMap.adjoint_inner_left k, ← ContinuousLinearMap.star_eq_adjoint,
        hksa.star_eq, ContinuousLinearMap.star_eq_adjoint v,
        ContinuousLinearMap.adjoint_inner_right]
    have h2 : τ (h * (k * star v * x * v * k)) = τ (q * x) := by
      calc τ (h * (k * star v * x * v * k)) = τ (h * k * star v * x * (v * k)) := by
            simp only [mul_assoc]
        _ = τ (v * k * (h * k * star v * x)) :=
            hτ.mul_comm (mul_mem (mul_mem (mul_mem hhM hkM) hsvM) hx) (mul_mem hvM hkM)
        _ = τ (v * k * h * k * star v * x) := by simp only [mul_assoc]
        _ = τ (q * x) := by rw [hq']
    rw [_root_.map_smul x, inner_smul_left, inner_smul_right, h1, hval _ hyM, h2,
      Complex.conj_ofReal, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      hc₀sq, Complex.ofReal_one, one_mul]
  refine ⟨(c₀ : ℂ) • v (k ζ), q, ?_, ?_, hqN, hqp, hinner⟩
  · intro h0
    have h1 := hinner 1 (one_mem M)
    rw [h0, inner_zero_left, mul_one] at h1
    have h2 := hτ.re_pos_of_isStarProjection hqM hqp hq0
    rw [← h1, Complex.zero_re] at h2
    exact lt_irrefl _ h2
  · rw [_root_.map_smul f, apply_apply_comm_of_mem_commutant hf hvM,
      apply_apply_comm_of_mem_commutant hf hkM, hfζ]

/-- **Finite cover of the identity.** In a factor `N` with a trace, for every nonzero projection
`q` of `N` there are finitely many `v m` in `N` with `v m * q = v m` and
`∑ v m * star (v m) = 1`: a frame of copies of `q`
(`VonNeumannAlgebra.IsTrace.exists_frame_of_isStarProjection`). -/
theorem IsFactorB.exists_sum_mul_star_eq_one (hN : N.IsFactorB) (hτ : N.IsTrace τ)
    {q : H →L[ℂ] H} (hqN : q ∈ N) (hq : IsStarProjection q) (hq0 : q ≠ 0) :
    ∃ (K : ℕ) (v : Fin K → H →L[ℂ] H), (∀ m, v m ∈ N) ∧ (∀ m, v m * q = v m) ∧
      ∑ m, v m * star (v m) = 1 := by
  have ht : 0 < (τ q).re := hτ.re_pos_of_isStarProjection hqN hq hq0
  have hτq : τ q = (((τ q).re : ℝ) : ℂ) := by
    have h := Complex.nonneg_iff.1 (hτ.nonneg_of_isStarProjection hqN hq)
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact h.2.symm)
  obtain ⟨v, w, hvN, hwN, hv, -, hwq, -, hsum⟩ :=
    hτ.exists_frame_of_isStarProjection hN hqN hq hτq (n := ⌊1 / (τ q).re⌋₊)
      (by
        have h := Nat.floor_le (one_div_nonneg.2 ht.le)
        rwa [le_div_iff₀ ht] at h)
      (by
        have h := Nat.lt_floor_add_one (1 / (τ q).re)
        rwa [div_lt_iff₀ ht] at h)
  refine ⟨_, Fin.snoc v w, fun m => ?_, fun m => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) m
    · simpa using hwN
    · simpa using hvN i
  · refine Fin.lastCases ?_ (fun i => ?_) m
    · simpa using hwq
    · simpa using mul_eq_self_of_star_mul_self_eq hq (by simpa using hv i i)
  · rw [Fin.sum_univ_castSucc]
    simpa using hsum

/-- **Finitely many vectors of an invariant subspace that give the trace.** Let `N` be a factor
of type II₁ on `H` with trace `τ`. The range of every nonzero projection `e` of the commutant of
`N` contains finitely many vectors `ζ m` with `∑ m, ⟪ζ m, a (ζ m)⟫ = τ a` for all `a` in `N`. -/
theorem IsTrace.exists_vectors_sum_inner_apply_eq (hτ : N.IsTrace τ) (hN : N.IsIIOneFactor)
    {e : H →L[ℂ] H} (heN : e ∈ N.commutant) (he : IsStarProjection e) (he0 : e ≠ 0) :
    ∃ (K : ℕ) (ζ : Fin K → H), (∀ m, e (ζ m) = ζ m) ∧
      ∀ a ∈ N, ∑ m, ⟪ζ m, a (ζ m)⟫_ℂ = τ a := by
  obtain ⟨ξ, q, hξ0, heξ, hqN, hq, hξ⟩ :=
    hτ.exists_vector_inner_apply_eq_trace_mul hN.1 hN le_rfl heN he he0
  have hq0 : q ≠ 0 := by
    rintro rfl
    have h1 := hξ 1 (one_mem N)
    rw [zero_mul, hτ.map_zero, one_apply_eq_self, inner_self_eq_zero] at h1
    exact hξ0 h1
  obtain ⟨K, v, hvN, hvq, hsum⟩ := hN.1.exists_sum_mul_star_eq_one hτ hqN hq hq0
  refine ⟨K, fun m => v m ξ, fun m => ?_, fun a ha => ?_⟩
  · rw [apply_apply_comm_of_mem_commutant heN (hvN m), heξ]
  · have h1 : ∀ m, ⟪v m ξ, a (v m ξ)⟫_ℂ = τ (a * (v m * star (v m))) := by
      intro m
      have hsv : star (v m) ∈ N := star_mem (hvN m)
      calc ⟪v m ξ, a (v m ξ)⟫_ℂ = ⟪ξ, (star (v m) * a * v m) ξ⟫_ℂ := by
            simp only [mul_apply_eq_comp]
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        _ = τ (q * (star (v m) * a * v m)) := hξ _ (mul_mem (mul_mem hsv ha) (hvN m))
        _ = τ (q * star (v m) * a * v m) := by simp only [mul_assoc]
        _ = τ (v m * (q * star (v m) * a)) :=
            hτ.mul_comm (mul_mem (mul_mem hqN hsv) ha) (hvN m)
        _ = τ (v m * q * star (v m) * a) := by simp only [mul_assoc]
        _ = τ (v m * star (v m) * a) := by rw [hvq m]
        _ = τ (a * (v m * star (v m))) := hτ.mul_comm (mul_mem (hvN m) hsv) ha
    rw [Finset.sum_congr rfl fun m _ => h1 m,
      ← hτ.map_sum _ _ fun m _ => mul_mem ha (mul_mem (hvN m) (star_mem (hvN m))),
      ← Finset.mul_sum, hsum, mul_one]

end VonNeumannAlgebra
