import Canon.Lemmas.Published5.Tunnel.Projection
import Canon.Lemmas.Subfactor.JonesTowerOnSpace
import Canon.Lemmas.VonNeumann.FiniteFactor.Basic
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Projections

/-!
# Existence of the projections of downward basic constructions

Let `Q ≤ R` be factors of type II₁ of finite index `r`.

* `Published5.isMarkovProjection`: a projection `e` of `R` whose expectation onto `Q` is the scalar
  `r⁻¹` has `R e = Q e`.
* `Published5.exists_isMarkovProjection`: there is such a projection.
-/

namespace Published5

open VonNeumannAlgebra Subfactor BasicConstruction

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Q R R₁ : VonNeumannAlgebra H} {e f : H →L[ℂ] H}

/-- A trace is the restriction of a linear functional on the bounded operators. -/
theorem exists_linearMap_eq_of_isTrace {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) :
    ∃ tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ, ∀ x ∈ R, tr x = τ x := by
  let g : R.toStarSubalgebra.toSubalgebra.toSubmodule →ₗ[ℂ] ℂ :=
    { toFun := fun x => τ x
      map_add' := fun x y => hτ.map_add x.2 y.2
      map_smul' := fun a x => hτ.map_smul a x.2 }
  obtain ⟨tr, htr⟩ := LinearMap.exists_extend g
  exact ⟨tr, fun x hx => LinearMap.congr_fun htr ⟨x, hx⟩⟩

/-- The index of factors of type II₁, when finite, is a positive real number. -/
theorem exists_pos_jonesIndex_eq (hQ : Q.IsIIOneFactor) (hR : R.IsIIOneFactor) (hQR : Q ≤ R)
    (hfin : jonesIndex Q R ≠ ⊤) : ∃ r : ℝ, 0 < r ∧ jonesIndex Q R = ENNReal.ofReal r := by
  obtain ⟨τ, hτ⟩ := hR.2.2
  obtain ⟨n, b, r, hr, -, -, h⟩ := exists_isQuasiBasis_sum_mul_star_eq hQ.1 hR.1 hQR hτ hfin
  exact ⟨r, hr, h⟩

section
variable {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ} {r : ℝ}

/-- **A projection of expectation `[R : Q]⁻¹`.** Let `Q ≤ R` be factors of type II₁ of finite index
`r` and `e` a projection of `R` with `tr (e z) = r⁻¹ tr z` for `z` in `Q`. Then `R e = Q e`. -/
theorem isMarkovProjection (hQ : Q.IsIIOneFactor) (hR : R.IsIIOneFactor) (hQR : Q ≤ R)
    (hr : 0 < r) (hidx : jonesIndex Q R = ENNReal.ofReal r) (htr : R.IsTrace (fun x => tr x))
    (heR : e ∈ R) (he : IsStarProjection e) (hez : ∀ z ∈ Q, tr (e * z) = ((r⁻¹ : ℝ) : ℂ) * tr z) :
    IsMarkovProjection Q R e tr ((r⁻¹ : ℝ) : ℂ) := by
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hr.ne')
  have hes : star e = e := he.isSelfAdjoint.star_eq
  obtain ⟨R₁, f, hf⟩ := exists_isBasicConstruction hQ hR hQR (by
    rw [hidx]; exact ENNReal.ofReal_ne_top)
  obtain ⟨τ₁, hτ₁⟩ := hf.isIIOneFactor.2.2
  obtain ⟨t, ht⟩ := exists_linearMap_eq_of_isTrace hτ₁
  have htR₁ : R₁.IsTrace (fun x => t x) := hτ₁.of_forall_eq ht
  have htR : ∀ x ∈ R, tr x = t x := fun x hx =>
    (htR₁.of_le hf.le).eq_of_isFactor hR.1 htr hx
  have hfR₁ : f ∈ R₁ :=
    e_mem_of_span (A := R.toStarSubalgebra) (D := R₁.toStarSubalgebra) hf.span_eq
  have hpos : ∀ x ∈ R₁, x ≠ 0 → ∃ s : ℝ, 0 < s ∧ t (star x * x) = s := fun x hx hx0 =>
    htR₁.exists_pos_eq_star_mul_self hx hx0
  have hmarkov : ∀ x ∈ R, t (x * f) = ((r⁻¹ : ℝ) : ℂ) * t x := fun x hx => by
    have h1 := hf.markov _ htR₁ x hx
    rwa [hidx, ENNReal.toReal_ofReal hr.le] at h1
  -- the compression of `e` by the projection of the basic construction
  have hfef : f * e * f = ((r⁻¹ : ℝ) : ℂ) • f := by
    obtain ⟨y, hy, hyz, hye⟩ := hf.mul_mul_eq _ htr e heR
    have h1 : y = ((r⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
      (htr.of_le hQR).eq_of_forall_mul_eq hy (Q.smul_one_mem _) fun z hz => by
        rw [hyz z hz, hez z hz, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
    rw [hye, h1, smul_mul_assoc, one_mul]
  have hte : t e = ((r⁻¹ : ℝ) : ℂ) := by
    have h1 := hez 1 (one_mem Q)
    rwa [mul_one, htr.map_one, mul_one, htR e heR] at h1
  have hefe : e * f * e = ((r⁻¹ : ℝ) : ℂ) • e :=
    e_mul_f_mul_e (S := R₁.toStarSubalgebra) hpos (fun x hx y hy => htR₁.mul_comm hx hy) he
      hf.isStarProjection (hf.le heR) hfR₁ hfef (Complex.conj_ofReal _) hte
      (by rw [hmarkov e heR, hte])
  have key : ∀ x ∈ R, ∃ y ∈ Q, e * x = e * y := by
    intro x hx
    obtain ⟨y, hy, -, hye⟩ := hf.mul_mul_eq _ htr (e * x) (mul_mem heR hx)
    refine ⟨(r : ℂ) • y, Q.smul_mem _ hy, ?_⟩
    have h1 : e * y - ((r⁻¹ : ℝ) : ℂ) • (e * x) = 0 := by
      refine eq_zero_of_mul_e (A := R.toStarSubalgebra) (fun x hx => hpos x (hf.le hx)) hmarkov hr0
        (sub_mem (mul_mem heR (hQR hy)) (R.smul_mem _ (mul_mem heR hx))) ?_
      rw [sub_mul, mul_assoc, ← hye, ← mul_assoc, ← mul_assoc, ← mul_assoc, hefe, smul_mul_assoc,
        smul_mul_assoc, sub_self]
    rw [sub_eq_zero] at h1
    rw [mul_smul_comm, h1, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne',
      Complex.ofReal_one, one_smul]
  refine ⟨hQR, hR.1, htr, heR, he, hr0, hez, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := key (star x) (star_mem hx)
  refine ⟨star y, star_mem hy, ?_⟩
  have h1 := congrArg star hxy
  rwa [star_mul, star_mul, star_star, hes] at h1

/-- **Existence of the projection.** Factors `Q ≤ R` of type II₁ of finite index `r` have a
projection `e` of `R` with `tr (e z) = r⁻¹ tr z` for `z` in `Q`. -/
theorem exists_projection (hQ : Q.IsIIOneFactor) (hR : R.IsIIOneFactor) (hQR : Q ≤ R)
    (hr : 0 < r) (hidx : jonesIndex Q R = ENNReal.ofReal r) (htr : R.IsTrace (fun x => tr x)) :
    ∃ e ∈ R, IsStarProjection e ∧ ∀ z ∈ Q, tr (e * z) = ((r⁻¹ : ℝ) : ℂ) * tr z := by
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hr.ne')
  have hrr : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one]
  obtain ⟨R₁, f, hf⟩ := exists_isBasicConstruction hQ hR hQR (by
    rw [hidx]; exact ENNReal.ofReal_ne_top)
  obtain ⟨τ₁, hτ₁⟩ := hf.isIIOneFactor.2.2
  obtain ⟨Ξ, hΞ, -⟩ := hτ₁.exists_isTraceVector
  have hΞ₁ := hΞ.isTrace
  have hΞR : R.IsTraceSeq Ξ :=
    ⟨hΞ.norm_eq, fun a ha b hb => hΞ.mul_comm a (hf.le ha) b (hf.le hb),
      fun a ha => hΞ.faithful a (hf.le ha)⟩
  have htR : ∀ x ∈ R, tr x = vecSum Ξ x := fun x hx => hΞR.isTrace.eq_of_isFactor hR.1 htr hx
  have hfR₁ : f ∈ R₁ :=
    e_mem_of_span (A := R.toStarSubalgebra) (D := R₁.toStarSubalgebra) hf.span_eq
  have hmarkov : ∀ x ∈ R, vecSum Ξ (x * f) = ((r⁻¹ : ℝ) : ℂ) * vecSum Ξ x := fun x hx => by
    have h1 := hf.markov _ hΞ₁ x hx
    rwa [hidx, ENNReal.toReal_ofReal hr.le] at h1
  have hτf : vecSum Ξ f = ((r⁻¹ : ℝ) : ℂ) := by
    have h1 := hmarkov 1 (one_mem R)
    rwa [one_mul, hΞ.vecSum_one, mul_one] at h1
  have hff := hf.isStarProjection.isIdempotentElem.eq
  have hfs := hf.isStarProjection.isSelfAdjoint.star_eq
  -- a projection `q` of `R` with the trace of `f`, equivalent to `f` in `R₁`
  obtain ⟨q, hqR, hq, -, hτq⟩ := hR.exists_isStarProjection_vecSum_eq hΞR (one_mem R)
    (IsStarProjection.one _) (inv_nonneg.2 hr.le) (by
      have h1 := (Complex.nonneg_iff.1 (vecSum_nonneg Ξ hf.isStarProjection.one_sub.nonneg)).1
      rw [vecSum_sub, hτf, Complex.sub_re, Complex.ofReal_re] at h1
      linarith)
  obtain ⟨v, hv, hvq, hvf⟩ := hΞ.exists_partialIsometry_of_vecSum_eq hf.isIIOneFactor.1
    (hf.le hqR) hfR₁ hq hf.isStarProjection (hτq.trans hτf.symm)
  -- the partial isometry is `f * m` with `m` in `R`
  have hpull : ∀ z ∈ Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ R, ∃ y ∈ R, z = x * f * y},
      ∃ m ∈ R, f * z = f * m := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      obtain ⟨w, hw, hwz, hwf⟩ := hf.mul_mul_eq _ htr x hx
      obtain ⟨w', hw', hwz', hwf'⟩ := hf.mul_mul_eq _ htr (star x) (star_mem hx)
      refine ⟨star w' * y, mul_mem (star_mem (hQR hw')) hy, ?_⟩
      have h1 := congrArg star hwf'
      rw [star_mul, star_mul, star_mul, star_star, hfs, ← mul_assoc] at h1
      rw [← mul_assoc, ← mul_assoc, h1, mul_assoc]
    | zero => exact ⟨0, zero_mem R, rfl⟩
    | add z w _ _ hz hw =>
      obtain ⟨m, hm, hzm⟩ := hz
      obtain ⟨n, hn, hwn⟩ := hw
      exact ⟨m + n, add_mem hm hn, by rw [mul_add, mul_add, hzm, hwn]⟩
    | smul a z _ hz =>
      obtain ⟨m, hm, hzm⟩ := hz
      exact ⟨a • m, R.smul_mem a hm, by rw [mul_smul_comm, mul_smul_comm, hzm]⟩
  have hfv : f * v = v := by
    have h1 : v * star v * v = v := mul_star_mul_of_isStarProjection (by rw [hvq]; exact hq)
    rwa [hvf] at h1
  obtain ⟨m, hm, hvm⟩ := hpull v (by rw [hf.span_eq]; exact hv)
  rw [hfv] at hvm
  have hms := star_mem hm
  have hsv : star v = star m * f := by rw [hvm, star_mul, hfs]
  -- the traces of `star m * m`
  have hmm : star m * m = (r : ℂ) • q := by
    refine hΞR.isTrace.eq_of_forall_mul_eq (mul_mem hms hm) (R.smul_mem _ hqR) fun z hz => ?_
    have hmz := mul_mem hm hz
    have h1 : q * z = star m * (f * (m * z)) := by
      rw [← hvq, hsv, hvm, mul_assoc (star m) f, ← mul_assoc f f, hff]
      simp only [mul_assoc]
    have h2 : vecSum Ξ (q * z) = ((r⁻¹ : ℝ) : ℂ) * vecSum Ξ (star m * m * z) := by
      rw [h1, hΞ.mul_comm _ (hf.le hms) _ (mul_mem hfR₁ (hf.le hmz)), mul_assoc,
        hΞ.mul_comm _ hfR₁ _ (hf.le (mul_mem hmz hms)), hmarkov _ (mul_mem hmz hms),
        hΞR.mul_comm _ hmz _ hms, mul_assoc]
    rw [smul_mul_assoc, hΞR.isTrace.map_smul _ (mul_mem hqR hz), h2, ← mul_assoc, hrr, one_mul]
  have hmq : m * q = m := by
    have h1 : star (m * (1 - q)) * (m * (1 - q)) = 0 := by
      rw [star_mul, star_sub, star_one, hq.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star m),
        hmm, smul_mul_assoc, mul_sub, mul_one, hq.isIdempotentElem.eq, sub_self, smul_zero,
        mul_zero]
    rw [CStarRing.star_mul_self_eq_zero_iff, mul_sub, mul_one, sub_eq_zero] at h1
    exact h1.symm
  refine ⟨((r⁻¹ : ℝ) : ℂ) • (m * star m), R.smul_mem _ (mul_mem hm hms), ⟨?_, ?_⟩, fun z hz => ?_⟩
  · show ((r⁻¹ : ℝ) : ℂ) • (m * star m) * (((r⁻¹ : ℝ) : ℂ) • (m * star m)) = _
    rw [smul_mul_smul_comm, mul_assoc m, ← mul_assoc (star m), hmm, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc, hmq, smul_smul, mul_assoc, mul_comm _ (r : ℂ), hrr, mul_one]
  · show star (((r⁻¹ : ℝ) : ℂ) • (m * star m)) = _
    rw [star_smul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
  · obtain ⟨y, hy, hyz, hyf⟩ := hf.mul_mul_eq _ htr (m * star m) (mul_mem hm hms)
    have h1 : (y - 1) * f = 0 := by
      rw [sub_mul, one_mul, ← hyf, ← mul_assoc f m, ← hvm, mul_assoc, ← hsv, hvf, sub_self]
    have hy1 : y - 1 ∈ R := sub_mem (hQR hy) (one_mem R)
    have h2 := hmarkov _ (mul_mem (star_mem hy1) hy1)
    rw [mul_assoc, h1, mul_zero, hΞ₁.map_zero, eq_comm, mul_eq_zero] at h2
    have h3 : y = 1 := sub_eq_zero.1 (hΞR.isTrace.eq_zero_of_star_mul_self hy1
      (h2.resolve_left hr0))
    have h4 := hyz z hz
    rw [h3, one_mul] at h4
    rw [smul_mul_assoc, map_smul, smul_eq_mul, ← h4]

/-- Factors `Q ≤ R` of type II₁ of finite index have a projection `e` of `R` whose expectation onto
`Q` is the inverse of the index, and `R e = Q e`. -/
theorem exists_isMarkovProjection (hQ : Q.IsIIOneFactor) (hR : R.IsIIOneFactor) (hQR : Q ≤ R)
    (hfin : jonesIndex Q R ≠ ⊤) (htr : R.IsTrace (fun x => tr x)) :
    ∃ e, IsMarkovProjection Q R e tr (((jonesIndex Q R).toReal⁻¹ : ℝ) : ℂ) := by
  obtain ⟨r, hr, hidx⟩ := exists_pos_jonesIndex_eq hQ hR hQR hfin
  obtain ⟨e, heR, he, hez⟩ := exists_projection hQ hR hQR hr hidx htr
  rw [hidx, ENNReal.toReal_ofReal hr.le]
  exact ⟨e, isMarkovProjection hQ hR hQR hr hidx htr heR he hez⟩

end

end Published5
