import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.Subfactor.ConditionalExpectation

/-!
# The trace-preserving conditional expectation

Let `N ≤ M` be von Neumann algebras on a Hilbert space and `τ` a trace of `M`
(`VonNeumannAlgebra.IsTrace`). For every `x ∈ M` there is exactly one `y ∈ N` with
`τ (y * a) = τ (x * a)` for all `a ∈ N`; the map `x ↦ y` is
`VonNeumannAlgebra.traceExpectation N τ`.

* `VonNeumannAlgebra.IsTrace.isExpectation_traceExpectation`: it is a conditional
  expectation of `M` onto `N` (`Subfactor.IsExpectation`);
* `VonNeumannAlgebra.IsTrace.traceExpectation_trace`: it preserves `τ`;
* `VonNeumannAlgebra.IsTrace.isFaithfulOn_traceExpectation`: it is faithful;
* `VonNeumannAlgebra.IsTrace.eq_traceExpectation`: it is the only `τ`-preserving conditional
  expectation of `M` onto `N`;
* `VonNeumannAlgebra.IsTrace.traceExpectation_traceExpectation`: transitivity along `N ≤ M ≤ P`.

Existence is the Radon–Nikodym lemma `VonNeumannAlgebra.exists_radonNikodym` applied to the
functional `a ↦ τ (x * a)` on `N` for `0 ≤ x ≤ 1`.
-/

open scoped InnerProductSpace ComplexOrder ENNReal

namespace VonNeumannAlgebra

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If the vector-sum functional `ω` of `ξ` is tracial on `M`, then `0 ≤ ω (x * a) ≤ ω a` for
`x ∈ M` with `0 ≤ x ≤ 1` and positive `a ∈ M`. -/
theorem vecSum_mul_nonneg_and_le (M : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2)
    (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    {x a : H →L[ℂ] H} (hx : x ∈ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha : a ∈ M) (ha0 : 0 ≤ a) :
    0 ≤ vecSum ξ (x * a) ∧ vecSum ξ (x * a) ≤ vecSum ξ a := by
  set r := CFC.sqrt a with hr
  have hrM : r ∈ M := M.sqrt_mem ha
  have hr0 : 0 ≤ r := CFC.sqrt_nonneg a
  have hrr : r * r = a := CFC.sqrt_mul_sqrt_self a ha0
  have hrs : star r = r := (IsSelfAdjoint.of_nonneg hr0).star_eq
  have e : vecSum ξ (x * a) = vecSum ξ (star r * x * r) := by
    rw [← hrr, ← mul_assoc, htr _ (mul_mem hx hrM) _ hrM, hrs, mul_assoc]
  rw [e]
  refine ⟨vecSum_nonneg ξ (star_left_conjugate_nonneg hx0 r), ?_⟩
  have h2 := star_left_conjugate_le_conjugate hx1 r
  rw [mul_one, hrs, hrr] at h2
  rw [hrs] at e ⊢
  exact vecSum_mono ξ h2

/-- Radon–Nikodym step for the conditional expectation: for `N ≤ M`, a tracial faithful vector-sum
functional `ω` on `M` and `x ∈ M` with `0 ≤ x ≤ 1` there is `y ∈ N` with `0 ≤ y ≤ 1` and
`ω (y * a) = ω (x * a)` for all `a ∈ N`. -/
theorem exists_mem_vecSum_mul_eq_of_le_one {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    (ξ : lp (fun _ : ι => H) 2)
    (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0)
    {x : H →L[ℂ] H} (hx : x ∈ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ y ∈ N, 0 ≤ y ∧ y ≤ 1 ∧ ∀ a ∈ N, vecSum ξ (y * a) = vecSum ξ (x * a) := by
  have hxs : star x = x := (IsSelfAdjoint.of_nonneg hx0).star_eq
  have hφ : ∀ a, ⟪ampApply ξ x, ampApply ξ a⟫_ℂ = vecSum ξ (x * a) := by
    intro a; rw [inner_ampApply, hxs]
  obtain ⟨h, hhN, hh0, hh1, hh⟩ := exists_radonNikodym N ξ (ampApply ξ x)
    (fun a ha b hb => htr a (hNM ha) b (hNM hb)) (fun a ha => hf a (hNM ha)) (by
      intro a ha ha0
      rw [hφ]
      exact vecSum_mul_nonneg_and_le M ξ htr hx hx0 hx1 (hNM ha) ha0)
  exact ⟨h, hhN, hh0, hh1, fun a ha => by rw [← hh a ha, hφ]⟩

/-- For `N ≤ M`, a tracial faithful vector-sum functional `ω` on `M` and positive `x ∈ M` there
is a positive `y ∈ N` with `ω (y * a) = ω (x * a)` for all `a ∈ N`. -/
theorem exists_mem_vecSum_mul_eq_of_nonneg {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    (ξ : lp (fun _ : ι => H) 2)
    (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0)
    {x : H →L[ℂ] H} (hx : x ∈ M) (hx0 : 0 ≤ x) :
    ∃ y ∈ N, 0 ≤ y ∧ ∀ a ∈ N, vecSum ξ (y * a) = vecSum ξ (x * a) := by
  rcases eq_or_ne x 0 with rfl | hx'
  · exact ⟨0, zero_mem N, le_rfl, fun a _ => rfl⟩
  have hc : 0 < ‖x‖ := norm_pos_iff.mpr hx'
  set x' : H →L[ℂ] H := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hx'def
  have hx'M : x' ∈ M := M.smul_mem _ hx
  have hx'0 : 0 ≤ x' := smul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hc.le)) hx0
  have hx'1 : x' ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg x' hx'0, hx'def, norm_smul, Complex.norm_real,
      norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  obtain ⟨y', hy'N, hy'0, -, hy'⟩ :=
    exists_mem_vecSum_mul_eq_of_le_one hNM ξ htr hf hx'M hx'0 hx'1
  refine ⟨((‖x‖ : ℝ) : ℂ) • y', N.smul_mem _ hy'N,
    smul_nonneg (Complex.zero_le_real.mpr hc.le) hy'0, fun a ha => ?_⟩
  rw [smul_mul_assoc, vecSum_smul, hy' a ha, hx'def, smul_mul_assoc, vecSum_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul]

/-- For `N ≤ M`, a tracial faithful vector-sum functional `ω` on `M` and `x ∈ M` there is `y ∈ N`
with `ω (y * a) = ω (x * a)` for all `a ∈ N`. -/
theorem exists_mem_vecSum_mul_eq {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    (ξ : lp (fun _ : ι => H) 2)
    (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0)
    {x : H →L[ℂ] H} (hx : x ∈ M) :
    ∃ y ∈ N, ∀ a ∈ N, vecSum ξ (y * a) = vecSum ξ (x * a) := by
  -- the set of good `x` is closed under subtraction and scalar multiplication
  have hsub : ∀ x₁ x₂ : H →L[ℂ] H,
      (∃ y ∈ N, ∀ a ∈ N, vecSum ξ (y * a) = vecSum ξ (x₁ * a)) →
      (∃ y ∈ N, ∀ a ∈ N, vecSum ξ (y * a) = vecSum ξ (x₂ * a)) →
      ∃ y ∈ N, ∀ a ∈ N, vecSum ξ (y * a) = vecSum ξ ((x₁ - x₂) * a) := by
    rintro x₁ x₂ ⟨y₁, h₁, e₁⟩ ⟨y₂, h₂, e₂⟩
    exact ⟨y₁ - y₂, sub_mem h₁ h₂, fun a ha => by
      rw [sub_mul, sub_mul, vecSum_sub, vecSum_sub, e₁ a ha, e₂ a ha]⟩
  have hsmul : ∀ (c : ℂ) (x₁ : H →L[ℂ] H),
      (∃ y ∈ N, ∀ a ∈ N, vecSum ξ (y * a) = vecSum ξ (x₁ * a)) →
      ∃ y ∈ N, ∀ a ∈ N, vecSum ξ (y * a) = vecSum ξ ((c • x₁) * a) := by
    rintro c x₁ ⟨y₁, h₁, e₁⟩
    exact ⟨c • y₁, N.smul_mem c h₁, fun a ha => by
      rw [smul_mul_assoc, smul_mul_assoc, vecSum_smul, vecSum_smul, e₁ a ha]⟩
  have hpos : ∀ x₁ ∈ M, 0 ≤ x₁ → ∃ y ∈ N, ∀ a ∈ N, vecSum ξ (y * a) = vecSum ξ (x₁ * a) := by
    intro x₁ h₁ h0
    obtain ⟨y, hy, -, e⟩ := exists_mem_vecSum_mul_eq_of_nonneg hNM ξ htr hf h₁ h0
    exact ⟨y, hy, e⟩
  have hsa : ∀ x₁ ∈ M, IsSelfAdjoint x₁ →
      ∃ y ∈ N, ∀ a ∈ N, vecSum ξ (y * a) = vecSum ξ (x₁ * a) := by
    intro x₁ h₁ hs
    have h := hsub _ _ (hpos _ (M.posPart_mem h₁) (CFC.posPart_nonneg x₁))
      (hpos _ (M.negPart_mem h₁) (CFC.negPart_nonneg x₁))
    rwa [CFC.posPart_sub_negPart x₁ hs] at h
  set s₁ : H →L[ℂ] H := (1 / 2 : ℂ) • (x + star x) with hs₁
  set s₂ : H →L[ℂ] H := (Complex.I / 2 : ℂ) • (x - star x) with hs₂
  have hs₁M : s₁ ∈ M := M.smul_mem _ (add_mem hx (star_mem hx))
  have hs₂M : s₂ ∈ M := M.smul_mem _ (sub_mem hx (star_mem hx))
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

namespace IsTrace

variable {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- For a trace `τ` of `M`, a von Neumann subalgebra `N ≤ M` and `x ∈ M` there is `y ∈ N` with
`τ (y * a) = τ (x * a)` for all `a ∈ N`. -/
theorem exists_mem_mul_eq (hτ : M.IsTrace τ) (hNM : N ≤ M) {x : H →L[ℂ] H} (hx : x ∈ M) :
    ∃ y ∈ N, ∀ a ∈ N, τ (y * a) = τ (x * a) := by
  obtain ⟨Ξ, hΞ, hΞf⟩ := hτ.exists_vecSum
  obtain ⟨y, hy, h⟩ := exists_mem_vecSum_mul_eq hNM Ξ
    (fun a ha b hb => by
      rw [← hΞ _ (mul_mem ha hb), ← hΞ _ (mul_mem hb ha), hτ.mul_comm ha hb]) hΞf hx
  exact ⟨y, hy, fun a ha => by
    rw [hΞ _ (mul_mem (hNM hy) (hNM ha)), hΞ _ (mul_mem hx (hNM ha)), h a ha]⟩

/-- For a trace `τ` of `M`, a von Neumann subalgebra `N ≤ M` and a positive `x ∈ M` there is a
positive `y ∈ N` with `τ (y * a) = τ (x * a)` for all `a ∈ N`. -/
theorem exists_mem_mul_eq_of_nonneg (hτ : M.IsTrace τ) (hNM : N ≤ M) {x : H →L[ℂ] H}
    (hx : x ∈ M) (hx0 : 0 ≤ x) : ∃ y ∈ N, 0 ≤ y ∧ ∀ a ∈ N, τ (y * a) = τ (x * a) := by
  obtain ⟨Ξ, hΞ, hΞf⟩ := hτ.exists_vecSum
  obtain ⟨y, hy, hy0, h⟩ := exists_mem_vecSum_mul_eq_of_nonneg hNM Ξ
    (fun a ha b hb => by
      rw [← hΞ _ (mul_mem ha hb), ← hΞ _ (mul_mem hb ha), hτ.mul_comm ha hb]) hΞf hx hx0
  exact ⟨y, hy, hy0, fun a ha => by
    rw [hΞ _ (mul_mem (hNM hy) (hNM ha)), hΞ _ (mul_mem hx (hNM ha)), h a ha]⟩

/-- An element `y` of `N` is determined by the functional `a ↦ τ (y * a)` on `N`, for a trace
`τ` of `N`. -/
theorem eq_of_forall_mul_eq (hτ : N.IsTrace τ) {y y' : H →L[ℂ] H} (hy : y ∈ N) (hy' : y' ∈ N)
    (h : ∀ a ∈ N, τ (y * a) = τ (y' * a)) : y = y' := by
  have hd : y - y' ∈ N := sub_mem hy hy'
  have h1 : τ (star (star (y - y')) * star (y - y')) = 0 := by
    rw [star_star, sub_mul, hτ.map_sub (mul_mem hy (star_mem hd)) (mul_mem hy' (star_mem hd)),
      h _ (star_mem hd), sub_self]
  have h2 := hτ.eq_zero_of_star_mul_self (star_mem hd) h1
  exact sub_eq_zero.mp (by simpa using congrArg star h2)

end IsTrace

/-- The `τ`-preserving conditional expectation onto `N`: `traceExpectation N τ x` is the element
`y` of `N` with `τ (y * a) = τ (x * a)` for all `a ∈ N` (and `0` if there is none). For a trace
`τ` of a von Neumann algebra `M ≥ N` this is the unique trace-preserving conditional expectation
of `M` onto `N`. -/
noncomputable def traceExpectation (N : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ)
    (x : H →L[ℂ] H) : H →L[ℂ] H :=
  open Classical in if h : ∃ y ∈ N, ∀ a ∈ N, τ (y * a) = τ (x * a) then h.choose else 0

namespace IsTrace

variable {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- The trace-preserving conditional expectation maps `M` into `N`. -/
theorem traceExpectation_mem (hτ : M.IsTrace τ) (hNM : N ≤ M) {x : H →L[ℂ] H} (hx : x ∈ M) :
    traceExpectation N τ x ∈ N := by
  have h := hτ.exists_mem_mul_eq hNM hx
  rw [traceExpectation, dif_pos h]
  exact h.choose_spec.1

/-- The defining property of the trace-preserving conditional expectation `E` onto `N`:
`τ (E x * a) = τ (x * a)` for `x ∈ M` and `a ∈ N`. -/
theorem traceExpectation_mul (hτ : M.IsTrace τ) (hNM : N ≤ M) {x a : H →L[ℂ] H} (hx : x ∈ M)
    (ha : a ∈ N) : τ (traceExpectation N τ x * a) = τ (x * a) := by
  have h := hτ.exists_mem_mul_eq hNM hx
  rw [traceExpectation, dif_pos h]
  exact h.choose_spec.2 a ha

/-- The trace-preserving conditional expectation of `x ∈ M` is the only `y ∈ N` with
`τ (y * a) = τ (x * a)` for all `a ∈ N`. -/
theorem traceExpectation_eq (hτ : M.IsTrace τ) (hNM : N ≤ M) {x y : H →L[ℂ] H} (hx : x ∈ M)
    (hy : y ∈ N) (h : ∀ a ∈ N, τ (y * a) = τ (x * a)) : traceExpectation N τ x = y :=
  (hτ.of_le hNM).eq_of_forall_mul_eq (hτ.traceExpectation_mem hNM hx) hy fun a ha => by
    rw [hτ.traceExpectation_mul hNM hx ha, h a ha]

/-- The trace-preserving conditional expectation preserves the trace. -/
theorem traceExpectation_trace (hτ : M.IsTrace τ) (hNM : N ≤ M) {x : H →L[ℂ] H} (hx : x ∈ M) :
    τ (traceExpectation N τ x) = τ x := by
  have h := hτ.traceExpectation_mul hNM hx (one_mem N)
  rwa [mul_one, mul_one] at h

/-- **Existence of the trace-preserving conditional expectation.** For a trace `τ` of `M` and a
von Neumann subalgebra `N ≤ M`, `traceExpectation N τ` is a conditional expectation of `M` onto
`N`. -/
theorem isExpectation_traceExpectation (hτ : M.IsTrace τ) (hNM : N ≤ M) :
    Subfactor.IsExpectation N M (traceExpectation N τ) := by
  refine ⟨hNM, fun x hx => hτ.traceExpectation_mem hNM hx, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    refine hτ.traceExpectation_eq hNM (add_mem hx hy)
      (add_mem (hτ.traceExpectation_mem hNM hx) (hτ.traceExpectation_mem hNM hy)) fun a ha => ?_
    rw [add_mul, add_mul,
      hτ.map_add (mul_mem (hNM (hτ.traceExpectation_mem hNM hx)) (hNM ha))
        (mul_mem (hNM (hτ.traceExpectation_mem hNM hy)) (hNM ha)),
      hτ.map_add (mul_mem hx (hNM ha)) (mul_mem hy (hNM ha)),
      hτ.traceExpectation_mul hNM hx ha, hτ.traceExpectation_mul hNM hy ha]
  · intro c x hx
    refine hτ.traceExpectation_eq hNM (M.smul_mem c hx)
      (N.smul_mem c (hτ.traceExpectation_mem hNM hx)) fun a ha => ?_
    rw [smul_mul_assoc, smul_mul_assoc,
      hτ.map_smul c (mul_mem (hNM (hτ.traceExpectation_mem hNM hx)) (hNM ha)),
      hτ.map_smul c (mul_mem hx (hNM ha)), hτ.traceExpectation_mul hNM hx ha]
  · intro x hx hx0
    obtain ⟨y, hy, hy0, h⟩ := hτ.exists_mem_mul_eq_of_nonneg hNM hx hx0
    rwa [hτ.traceExpectation_eq hNM hx hy h]
  · intro a ha x hx b hb
    have hE := hτ.traceExpectation_mem hNM hx
    refine hτ.traceExpectation_eq hNM (mul_mem (mul_mem (hNM ha) hx) (hNM hb))
      (mul_mem (mul_mem ha hE) hb) fun c hc => ?_
    calc τ (a * traceExpectation N τ x * b * c)
        = τ (a * (traceExpectation N τ x * (b * c))) := by simp only [mul_assoc]
      _ = τ (traceExpectation N τ x * (b * c) * a) :=
          hτ.mul_comm (hNM ha) (mul_mem (hNM hE) (mul_mem (hNM hb) (hNM hc)))
      _ = τ (traceExpectation N τ x * (b * c * a)) := by simp only [mul_assoc]
      _ = τ (x * (b * c * a)) :=
          hτ.traceExpectation_mul hNM hx (mul_mem (mul_mem hb hc) ha)
      _ = τ (x * (b * c) * a) := by simp only [mul_assoc]
      _ = τ (a * (x * (b * c))) :=
          (hτ.mul_comm (hNM ha) (mul_mem hx (mul_mem (hNM hb) (hNM hc)))).symm
      _ = τ (a * x * b * c) := by simp only [mul_assoc]
  · intro a ha
    exact hτ.traceExpectation_eq hNM (hNM ha) ha fun _ _ => rfl

/-- The trace-preserving conditional expectation is faithful on `M`. -/
theorem isFaithfulOn_traceExpectation (hτ : M.IsTrace τ) (hNM : N ≤ M) :
    Subfactor.IsFaithfulOn M (traceExpectation N τ) := by
  intro x hx h
  apply hτ.eq_zero_of_star_mul_self hx
  rw [← hτ.traceExpectation_trace hNM (mul_mem (star_mem hx) hx), h, hτ.map_zero]

/-- **Uniqueness of the trace-preserving conditional expectation.** A conditional expectation
of `M` onto `N` that preserves the trace `τ` of `M` agrees on `M` with `traceExpectation N τ`. -/
theorem eq_traceExpectation (hτ : M.IsTrace τ) {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : Subfactor.IsExpectation N M E) (hτE : ∀ x ∈ M, τ (E x) = τ x)
    {x : H →L[ℂ] H} (hx : x ∈ M) : E x = traceExpectation N τ x :=
  (hτ.traceExpectation_eq hE.le hx (hE.map_mem hx) fun a ha => by
    rw [← hE.map_mul_right hx ha, hτE _ (mul_mem hx (hE.le ha))]).symm

/-- Trace-preserving conditional expectations compose along a chain `N ≤ M ≤ P`. -/
theorem traceExpectation_traceExpectation {P : VonNeumannAlgebra H} (hτ : P.IsTrace τ)
    (hNM : N ≤ M) (hMP : M ≤ P) {x : H →L[ℂ] H} (hx : x ∈ P) :
    traceExpectation N τ (traceExpectation M τ x) = traceExpectation N τ x := by
  have hxM := hτ.traceExpectation_mem hMP hx
  refine (hτ.traceExpectation_eq (hNM.trans hMP) hx
    ((hτ.of_le hMP).traceExpectation_mem hNM hxM) fun a ha => ?_).symm
  rw [(hτ.of_le hMP).traceExpectation_mul hNM hxM ha, hτ.traceExpectation_mul hMP hx (hNM ha)]

end IsTrace

end VonNeumannAlgebra
