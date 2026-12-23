import Canon.Lemmas.VonNeumann.TraceUnique

/-!
# The commutation theorem for a trace vector, in vector form

Let `N` be a von Neumann algebra on a Hilbert space `K` and `Ω : K` a vector that is separating
for `N` and whose vector functional is tracial on `N`. This file contains single-vector forms of
the Radon–Nikodym lemma and its consequence for the commutant:

* `VonNeumannAlgebra.exists_radonNikodym_vector`: a vector `ζ` with `0 ≤ ⟪ζ, a Ω⟫ ≤ ⟪Ω, a Ω⟫` for
  positive `a ∈ N` agrees with some `h Ω`, `h ∈ N`, `0 ≤ h ≤ 1`, against `N Ω`;
* `VonNeumannAlgebra.exists_mem_inner_apply_eq_of_mem_commutant`: for `T` in the commutant of `N`
  the projection of `T Ω` onto the closure of `N Ω` is `c Ω` for some `c ∈ N` (the commutation
  theorem in vector form).
-/

open scoped InnerProductSpace ComplexOrder ENNReal

namespace VonNeumannAlgebra

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Induction principle: a property of operators that is stable under differences and scalar
multiples and holds for the elements `0 ≤ x ≤ 1` of a von Neumann algebra holds for all its
elements. -/
theorem induction_of_nonneg_le_one (A : VonNeumannAlgebra K) (P : (K →L[ℂ] K) → Prop)
    (hsub : ∀ x y, P x → P y → P (x - y)) (hsmul : ∀ (c : ℂ) x, P x → P (c • x))
    (h01 : ∀ x ∈ A, 0 ≤ x → x ≤ 1 → P x) {x : K →L[ℂ] K} (hx : x ∈ A) : P x := by
  have hpos : ∀ y ∈ A, 0 ≤ y → P y := by
    intro y hy hy0
    rcases eq_or_ne y 0 with rfl | hy'
    · exact h01 0 hy le_rfl zero_le_one
    have hc : 0 < ‖y‖ := norm_pos_iff.mpr hy'
    set y' : K →L[ℂ] K := ((‖y‖⁻¹ : ℝ) : ℂ) • y with hy'def
    have hy'0 : 0 ≤ y' := smul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hc.le)) hy0
    have hy'1 : y' ≤ 1 := by
      rw [← CStarAlgebra.norm_le_one_iff_of_nonneg y' hy'0, hy'def, norm_smul, Complex.norm_real,
        norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
    have h := hsmul ((‖y‖ : ℝ) : ℂ) y' (h01 y' (A.smul_mem _ hy) hy'0 hy'1)
    rwa [hy'def, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one,
      one_smul] at h
  have hsa : ∀ y ∈ A, IsSelfAdjoint y → P y := by
    intro y hy hs
    have h := hsub _ _ (hpos _ (A.posPart_mem hy) (CFC.posPart_nonneg y))
      (hpos _ (A.negPart_mem hy) (CFC.negPart_nonneg y))
    rwa [CFC.posPart_sub_negPart y hs] at h
  set s₁ : K →L[ℂ] K := (1 / 2 : ℂ) • (x + star x) with hs₁
  set s₂ : K →L[ℂ] K := (Complex.I / 2 : ℂ) • (x - star x) with hs₂
  have hs₁M : s₁ ∈ A := A.smul_mem _ (add_mem hx (star_mem hx))
  have hs₂M : s₂ ∈ A := A.smul_mem _ (sub_mem hx (star_mem hx))
  have hs₁sa : IsSelfAdjoint s₁ := by
    rw [IsSelfAdjoint, hs₁, star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hs₂sa : IsSelfAdjoint s₂ := by
    rw [IsSelfAdjoint, hs₂, star_smul, star_sub, star_star, ← neg_sub x (star x), smul_neg,
      ← neg_smul]
    congr 1
    simp [neg_div]
  have hx' : x = s₁ - Complex.I • s₂ := by
    rw [hs₁, hs₂, smul_smul]
    have : Complex.I * (Complex.I / 2) = -(1 / 2) := by
      rw [mul_div_assoc', Complex.I_mul_I]; ring
    rw [this, neg_smul, sub_neg_eq_add, ← smul_add]
    rw [show x + star x + (x - star x) = (2 : ℂ) • x by rw [two_smul]; abel, smul_smul]
    norm_num
  rw [hx']
  exact hsub _ _ (hsa _ hs₁M hs₁sa) (hsmul _ _ (hsa _ hs₂M hs₂sa))

/-- The one-term square-summable family with value `Ω`. -/
noncomputable def lpConst (Ω : K) : lp (fun _ : Unit => K) 2 :=
  ⟨fun _ => Ω, memℓp_gen (Summable.of_finite)⟩

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- The only coordinate of `lpConst Ω` is `Ω`. -/
@[simp] theorem lpConst_apply (Ω : K) (i : Unit) : lpConst Ω i = Ω := rfl

omit [CompleteSpace K] in
/-- The `ℓ²` inner product of one-term families is the inner product of their values. -/
theorem inner_lpConst (ζ η : K) : ⟪lpConst ζ, lpConst η⟫_ℂ = ⟪ζ, η⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_fintype]
  simp

omit [CompleteSpace K] in
/-- Applying an operator to a one-term family. -/
theorem ampApply_lpConst (Ω : K) (a : K →L[ℂ] K) : ampApply (lpConst Ω) a = lpConst (a Ω) := by
  ext i; simp

omit [CompleteSpace K] in
/-- The vector-sum functional of a one-term family is the vector functional of its value. -/
theorem vecSum_lpConst (Ω : K) (a : K →L[ℂ] K) : vecSum (lpConst Ω) a = ⟪Ω, a Ω⟫_ℂ := by
  rw [vecSum, ampApply_lpConst, inner_lpConst]

/-- **Radon–Nikodym lemma, single-vector form.** Let `Ω` be a separating trace vector for the von
Neumann algebra `N`. If `0 ≤ ⟪ζ, a Ω⟫ ≤ ⟪Ω, a Ω⟫` for all positive `a ∈ N`, then there is `h ∈ N`
with `0 ≤ h ≤ 1` such that `ζ` and `h Ω` have the same inner products against `N Ω`. -/
theorem exists_radonNikodym_vector (N : VonNeumannAlgebra K) (Ω ζ : K)
    (htr : ∀ a ∈ N, ∀ b ∈ N, ⟪Ω, (a * b) Ω⟫_ℂ = ⟪Ω, (b * a) Ω⟫_ℂ)
    (hsep : ∀ a ∈ N, a Ω = 0 → a = 0)
    (hpos : ∀ a ∈ N, 0 ≤ a → 0 ≤ ⟪ζ, a Ω⟫_ℂ ∧ ⟪ζ, a Ω⟫_ℂ ≤ ⟪Ω, a Ω⟫_ℂ) :
    ∃ h ∈ N, 0 ≤ h ∧ h ≤ 1 ∧ ∀ a ∈ N, ⟪ζ, a Ω⟫_ℂ = ⟪h Ω, a Ω⟫_ℂ := by
  obtain ⟨h, hN, h0, h1, hh⟩ := exists_radonNikodym N (lpConst Ω) (lpConst ζ)
    (fun a ha b hb => by rw [vecSum_lpConst, vecSum_lpConst, htr a ha b hb])
    (fun a ha h0 => hsep a ha (by
      have := congrArg (fun η : lp (fun _ : Unit => K) 2 => η ()) h0
      simpa using this))
    (fun a ha ha0 => by
      rw [ampApply_lpConst, inner_lpConst, vecSum_lpConst]
      exact hpos a ha ha0)
  refine ⟨h, hN, h0, h1, fun a ha => ?_⟩
  have e := hh a ha
  rw [ampApply_lpConst, inner_lpConst, vecSum_lpConst] at e
  rw [e, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, (IsSelfAdjoint.of_nonneg h0).star_eq]

omit [CompleteSpace K] in
/-- For a positive operator `T`, the number `⟪T v, v⟫` is nonnegative. -/
theorem inner_apply_self_nonneg {T : K →L[ℂ] K} (hT : 0 ≤ T) (v : K) : 0 ≤ ⟪T v, v⟫_ℂ := by
  have h := (ContinuousLinearMap.isPositive_iff_complex T).mp
    ((ContinuousLinearMap.nonneg_iff_isPositive T).mp hT) v
  rw [← h.1]
  exact Complex.zero_le_real.mpr h.2

/-- **Commutation theorem, vector form, for positive contractions.** Let `Ω` be a separating trace
vector for the von Neumann algebra `N`. For `T` in the commutant of `N` with `0 ≤ T ≤ 1` there is
`c ∈ N` with `0 ≤ c ≤ 1` such that `T Ω` and `c Ω` have the same inner products against `N Ω`. -/
theorem exists_mem_inner_apply_eq_of_nonneg_le_one (N : VonNeumannAlgebra K) (Ω : K)
    (htr : ∀ a ∈ N, ∀ b ∈ N, ⟪Ω, (a * b) Ω⟫_ℂ = ⟪Ω, (b * a) Ω⟫_ℂ)
    (hsep : ∀ a ∈ N, a Ω = 0 → a = 0) {T : K →L[ℂ] K} (hT : T ∈ N.commutant)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ∃ c ∈ N, 0 ≤ c ∧ c ≤ 1 ∧ ∀ a ∈ N, ⟪T Ω, a Ω⟫_ℂ = ⟪c Ω, a Ω⟫_ℂ := by
  refine exists_radonNikodym_vector N Ω (T Ω) htr hsep fun a ha ha0 => ?_
  set r := CFC.sqrt a with hr
  have hrN : r ∈ N := N.sqrt_mem ha
  have hr0 : 0 ≤ r := CFC.sqrt_nonneg a
  have hrr : r * r = a := CFC.sqrt_mul_sqrt_self a ha0
  have hrs : star r = r := (IsSelfAdjoint.of_nonneg hr0).star_eq
  have hmove : ∀ x y : K, ⟪x, r y⟫_ℂ = ⟪r x, y⟫_ℂ := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hrs]
  have hcomm : r (T Ω) = T (r Ω) := by
    have h := (mem_commutant_iff.mp hT) r hrN
    exact congrArg (fun A : K →L[ℂ] K => A Ω) h
  have e1 : ⟪T Ω, a Ω⟫_ℂ = ⟪T (r Ω), r Ω⟫_ℂ := by
    rw [← hrr, mul_apply_eq_comp, hmove, hcomm]
  have e2 : ⟪Ω, a Ω⟫_ℂ = ⟪r Ω, r Ω⟫_ℂ := by
    rw [← hrr, mul_apply_eq_comp, hmove]
  rw [e1, e2]
  refine ⟨inner_apply_self_nonneg hT0 _, ?_⟩
  have h := inner_apply_self_nonneg (sub_nonneg.mpr hT1) (r Ω)
  rw [sub_apply, one_apply_eq_self, inner_sub_left] at h
  exact sub_nonneg.mp h

/-- **Commutation theorem, vector form.** Let `Ω` be a separating trace vector for the von
Neumann algebra `N`. For every `T` in the commutant of `N` there is `c ∈ N` such that `T Ω` and
`c Ω` have the same inner products against the vectors `a Ω`, `a ∈ N`; that is, the projection of
`T Ω` onto the closure of `N Ω` is `c Ω`. -/
theorem exists_mem_inner_apply_eq_of_mem_commutant (N : VonNeumannAlgebra K) (Ω : K)
    (htr : ∀ a ∈ N, ∀ b ∈ N, ⟪Ω, (a * b) Ω⟫_ℂ = ⟪Ω, (b * a) Ω⟫_ℂ)
    (hsep : ∀ a ∈ N, a Ω = 0 → a = 0) {T : K →L[ℂ] K} (hT : T ∈ N.commutant) :
    ∃ c ∈ N, ∀ a ∈ N, ⟪T Ω, a Ω⟫_ℂ = ⟪c Ω, a Ω⟫_ℂ := by
  refine induction_of_nonneg_le_one N.commutant
    (fun T => ∃ c ∈ N, ∀ a ∈ N, ⟪T Ω, a Ω⟫_ℂ = ⟪c Ω, a Ω⟫_ℂ) ?_ ?_ ?_ hT
  · rintro T₁ T₂ ⟨c₁, h₁, e₁⟩ ⟨c₂, h₂, e₂⟩
    exact ⟨c₁ - c₂, sub_mem h₁ h₂, fun a ha => by
      rw [sub_apply, sub_apply, inner_sub_left, inner_sub_left, e₁ a ha, e₂ a ha]⟩
  · rintro z T₁ ⟨c₁, h₁, e₁⟩
    exact ⟨z • c₁, N.smul_mem z h₁, fun a ha => by
      rw [smul_apply, smul_apply, inner_smul_left, inner_smul_left, e₁ a ha]⟩
  · intro T₁ hT₁ h0 h1
    obtain ⟨c, hc, -, -, e⟩ :=
      exists_mem_inner_apply_eq_of_nonneg_le_one N Ω htr hsep hT₁ h0 h1
    exact ⟨c, hc, e⟩

end VonNeumannAlgebra
