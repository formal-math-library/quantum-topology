import Canon.Lemmas.SU2Rep.SU2

/-!
# Invariant subspaces of families of elements of `SU(2)`: the commutator criterion

For a homomorphism `ρ` from a group to `SU(2)`, the only subspaces of `ℂ²` stable under all
`ρ γ` are `0` and `ℂ²` if and only if two of the values of `ρ` do not commute.  The centraliser
in `SU(2)` of an element other than `1` and `-1` is abelian; hence `1` and `-1` are the only
elements fixing `ρ` under conjugation if and only if two of the values of `ρ` do not commute.
For a pair `A`, `B` the trace of the commutator is a polynomial in the traces of `A`, `B`, `AB`
(Fricke), a non-commuting pair is determined up to simultaneous conjugation by these three traces,
and the triples of traces that occur are described.  The statements are written out in terms of
Mathlib alone.
-/

open Matrix Complex

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-- Diagonal elements of `SU(2)` commute: two elements whose lower left entries vanish
commute. -/
theorem su2_commute_of_apply_one_zero {A B : specialUnitaryGroup (Fin 2) ℂ}
    (hA : A.1 1 0 = 0) (hB : B.1 1 0 = 0) : A * B = B * A := by
  obtain ⟨a11, a10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  obtain ⟨b11, b10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff B.1).1 B.2
  have a01 : A.1 0 1 = 0 := by
    rw [hA] at a10
    have h2 := congrArg (starRingEnd ℂ) a10
    simpa using h2.symm
  have b01 : B.1 0 1 = 0 := by
    rw [hB] at b10
    have h2 := congrArg (starRingEnd ℂ) b10
    simpa using h2.symm
  apply su2_ext
  · show (A.1 * B.1) 0 0 = (B.1 * A.1) 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, a01, b01, mul_comm]
  · show (A.1 * B.1) 0 1 = (B.1 * A.1) 0 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, a01, b01]

/-- A `2 × 2` matrix acts on a vector through its action on the two standard basis vectors. -/
theorem mulVec_eq_smul_add_smul (M : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin 2 → ℂ) :
    M *ᵥ y = y 0 • M *ᵥ ![1, 0] + y 1 • M *ᵥ ![0, 1] := by
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Every non-zero subspace of `ℂ²` contains the first column of an element of `SU(2)`. -/
theorem exists_su2_mulVec_mem {W : Submodule ℂ (Fin 2 → ℂ)} (hW : W ≠ ⊥) :
    ∃ h : specialUnitaryGroup (Fin 2) ℂ, h.1 *ᵥ ![1, 0] ∈ W := by
  obtain ⟨v, hvW, hv⟩ := (Submodule.ne_bot_iff W).1 hW
  set r : ℝ := Real.sqrt (normSq (v 0) + normSq (v 1)) with hr
  have hpos : 0 < normSq (v 0) + normSq (v 1) := by
    by_contra hcon
    have h0 : normSq (v 0) = 0 := by linarith [normSq_nonneg (v 0), normSq_nonneg (v 1)]
    have h1 : normSq (v 1) = 0 := by linarith [normSq_nonneg (v 0), normSq_nonneg (v 1)]
    apply hv
    ext k
    fin_cases k
    · simpa using normSq_eq_zero.1 h0
    · simpa using normSq_eq_zero.1 h1
  have hr2 : r * r = normSq (v 0) + normSq (v 1) := Real.mul_self_sqrt hpos.le
  have hunit : (normSq (v 0 / r) : ℂ) + normSq (-starRingEnd ℂ (v 1 / r)) = 1 := by
    simp only [normSq_neg, normSq_conj, normSq_div, normSq_ofReal]
    norm_cast
    rw [← add_div, hr2, div_self hpos.ne']
  refine ⟨su2Mk (v 0 / r) (-starRingEnd ℂ (v 1 / r)) hunit, ?_⟩
  have : (su2Mk (v 0 / r) (-starRingEnd ℂ (v 1 / r)) hunit).1 *ᵥ ![1, 0] = ((r : ℂ)⁻¹) • v := by
    ext k
    fin_cases k <;> simp [su2Mk, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]
  rw [this]
  exact W.smul_mem _ hvW

/-- If two values of a homomorphism to `SU(2)` do not commute, then every subspace of `ℂ²`
stable under all its values is zero or everything. -/
theorem eq_bot_or_eq_top_of_not_commute (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {γ δ : Γ}
    (hne : ρ γ * ρ δ ≠ ρ δ * ρ γ) (W : Submodule ℂ (Fin 2 → ℂ))
    (hW : ∀ (γ : Γ), ∀ v ∈ W, (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hbot, htop⟩ := hcon
  obtain ⟨h, hu⟩ := exists_su2_mulVec_mem hbot
  have hh : h.1 * (h⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel h)
  have key : ∀ γ' : Γ, (h⁻¹ * ρ γ' * h).1 1 0 = 0 := by
    intro γ'
    by_contra hne0
    apply htop
    set M := h⁻¹ * ρ γ' * h with hM
    have hA : ρ γ' = h * M * h⁻¹ := by rw [hM]; group
    have hAu : (ρ γ').1 *ᵥ (h.1 *ᵥ ![1, 0]) =
        M.1 0 0 • h.1 *ᵥ ![1, 0] + M.1 1 0 • h.1 *ᵥ ![0, 1] := by
      rw [hA]
      show (h.1 * M.1 * (h⁻¹).1) *ᵥ (h.1 *ᵥ ![1, 0]) = _
      rw [Matrix.mulVec_mulVec, mul_assoc, mul_assoc, coe_inv_mul_self, mul_one,
        ← Matrix.mulVec_mulVec, mulVec_eq_smul_add_smul h.1 (M.1 *ᵥ ![1, 0])]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hw : h.1 *ᵥ ![0, 1] ∈ W := by
      have h1 : M.1 1 0 • h.1 *ᵥ ![0, 1] ∈ W := by
        have h2 := W.sub_mem (hW γ' _ hu) (W.smul_mem (M.1 0 0) hu)
        rw [hAu, add_sub_cancel_left] at h2
        exact h2
      have h3 := W.smul_mem (M.1 1 0)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at h3
    rw [eq_top_iff]
    intro x _
    have hx : x = h.1 *ᵥ ((h⁻¹).1 *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, hh, Matrix.one_mulVec]
    rw [hx, mulVec_eq_smul_add_smul h.1]
    exact W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hw)
  apply hne
  have e1 : ρ γ * ρ δ = h * ((h⁻¹ * ρ γ * h) * (h⁻¹ * ρ δ * h)) * h⁻¹ := by group
  have e2 : ρ δ * ρ γ = h * ((h⁻¹ * ρ δ * h) * (h⁻¹ * ρ γ * h)) * h⁻¹ := by group
  rw [e1, e2, su2_commute_of_apply_one_zero (key γ) (key δ)]

/-- If the values of a homomorphism to `SU(2)` commute pairwise, then some subspace of `ℂ²`
other than zero and everything is stable under all of them. -/
theorem exists_invariant_of_commute (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (hc : ∀ γ δ : Γ, ρ γ * ρ δ = ρ δ * ρ γ) :
    ∃ W : Submodule ℂ (Fin 2 → ℂ),
      (∀ (γ : Γ), ∀ v ∈ W, (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ W) ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
  by_contra hirr'
  have hirr : ∀ W : Submodule ℂ (Fin 2 → ℂ),
      (∀ (γ : Γ), ∀ v ∈ W, (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    by_contra hcon
    push Not at hcon
    exact hirr' ⟨W, hW, hcon.1, hcon.2⟩
  by_cases hs : ∀ γ : Γ, ∃ c : ℂ, (ρ γ).1 = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  · -- all values are scalar: the first coordinate axis is invariant
    have hinv : ∀ (γ : Γ), ∀ v ∈ Submodule.span ℂ {(![1, 0] : Fin 2 → ℂ)},
        (ρ γ).1 *ᵥ v ∈ Submodule.span ℂ {(![1, 0] : Fin 2 → ℂ)} := by
      intro γ v hv
      obtain ⟨c, hc'⟩ := hs γ
      rw [hc', Matrix.smul_mulVec, Matrix.one_mulVec]
      exact Submodule.smul_mem _ c hv
    rcases hirr _ hinv with h | h
    · have h1 : (![1, 0] : Fin 2 → ℂ) ∈ Submodule.span ℂ {(![1, 0] : Fin 2 → ℂ)} :=
        Submodule.mem_span_singleton_self _
      rw [h, Submodule.mem_bot] at h1
      simpa using congrFun h1 0
    · have h1 : (![0, 1] : Fin 2 → ℂ) ∈ Submodule.span ℂ {(![1, 0] : Fin 2 → ℂ)} := by
        rw [h]; trivial
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
      simpa using congrFun ha 1
  · push Not at hs
    obtain ⟨γ₀, hγ₀⟩ := hs
    set z := upperEigenvalue (ρ γ₀) with hz
    set E : Submodule ℂ (Fin 2 → ℂ) :=
      LinearMap.ker (Matrix.toLin' (ρ γ₀).1 - z • LinearMap.id) with hE
    have hmem : ∀ v : Fin 2 → ℂ, v ∈ E ↔ (ρ γ₀).1 *ᵥ v = z • v := by
      intro v
      rw [hE, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero]
    have hinv : ∀ (γ : Γ), ∀ v ∈ E, (ρ γ).1 *ᵥ v ∈ E := by
      intro γ v hv
      rw [hmem] at hv ⊢
      have hcomm : (ρ γ₀).1 * (ρ γ).1 = (ρ γ).1 * (ρ γ₀).1 := congrArg Subtype.val (hc γ₀ γ)
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    rcases hirr E hinv with h | h
    · obtain ⟨v, hv0, hv⟩ := exists_eigenvector (ρ γ₀)
      have : v ∈ E := (hmem v).2 hv
      rw [h, Submodule.mem_bot] at this
      exact hv0 this
    · apply hγ₀ z
      have hall : ∀ v : Fin 2 → ℂ, (ρ γ₀).1 *ᵥ v = z • v := fun v =>
        (hmem v).1 (by rw [h]; trivial)
      ext i j
      have := congrFun (hall (Pi.single j 1)) i
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

/-- The only subspaces of `ℂ²` stable under all values of a homomorphism to `SU(2)` are zero and
everything if and only if two of its values do not commute. -/
theorem forall_invariant_iff_exists_not_commute (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    (∀ W : Submodule ℂ (Fin 2 → ℂ),
      (∀ (γ : Γ), ∀ v ∈ W, (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ↔
      ∃ γ δ : Γ, ρ γ * ρ δ ≠ ρ δ * ρ γ := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨W, hW, hbot, htop⟩ := exists_invariant_of_commute ρ hcon
    rcases h W hW with h' | h'
    · exact hbot h'
    · exact htop h'
  · rintro ⟨γ, δ, h⟩
    exact eq_bot_or_eq_top_of_not_commute ρ h

/-- Two elements of `SU(2)` that commute with an element other than `1` and `-1` commute with
each other. -/
theorem su2_commute_of_commute_noncentral {g A B : specialUnitaryGroup (Fin 2) ℂ}
    (hg1 : g.1 ≠ 1) (hg2 : g.1 ≠ -1) (hA : g * A = A * g) (hB : g * B = B * g) :
    A * B = B * A := by
  obtain ⟨k, hk⟩ := exists_conj_eq_su2Diag g
  have hg : g = k⁻¹ * su2Diag (upperEigenvalue g) (normSq_upperEigenvalue g) * k := by
    rw [← hk]; group
  have hz : starRingEnd ℂ (upperEigenvalue g) ≠ upperEigenvalue g := by
    intro hzz
    have him : (upperEigenvalue g).im = 0 := Complex.conj_eq_iff_im.1 hzz
    have hn := normSq_upperEigenvalue g
    rw [Complex.normSq_apply, him, mul_zero, add_zero] at hn
    have hre : (upperEigenvalue g).re = 1 ∨ (upperEigenvalue g).re = -1 :=
      mul_self_eq_one_iff.1 hn
    have hD : ∀ c : ℂ, upperEigenvalue g = c → starRingEnd ℂ c = c →
        g.1 = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro c hc hcc
      have hd : (su2Diag (upperEigenvalue g) (normSq_upperEigenvalue g)).1 =
          c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [su2Diag, su2Mk, hc, hcc]
      have h1 : g.1 = (k⁻¹).1 * (su2Diag (upperEigenvalue g) (normSq_upperEigenvalue g)).1 * k.1 :=
        congrArg Subtype.val hg
      rw [h1, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, coe_inv_mul_self]
    rcases hre with hre | hre
    · apply hg1
      have := hD 1 (Complex.ext hre him) (by simp)
      rwa [one_smul] at this
    · apply hg2
      have := hD (-1) (Complex.ext hre (by simpa using him)) (by simp)
      rw [this]; simp
  have key : ∀ X : specialUnitaryGroup (Fin 2) ℂ, g * X = X * g → (k * X * k⁻¹).1 1 0 = 0 := by
    intro X hX
    have h1 : (k * g * k⁻¹) * (k * X * k⁻¹) = (k * X * k⁻¹) * (k * g * k⁻¹) := by
      have e : k * g * k⁻¹ * (k * X * k⁻¹) = k * (g * X) * k⁻¹ := by group
      rw [e, hX]; group
    rw [hk] at h1
    have h2 := congrArg (fun M : specialUnitaryGroup (Fin 2) ℂ => M.1 1 0) h1
    have h3 : starRingEnd ℂ (upperEigenvalue g) * (k * X * k⁻¹).1 1 0 =
        (k * X * k⁻¹).1 1 0 * upperEigenvalue g := by
      simpa [su2Diag, su2Mk, Matrix.mul_apply, Fin.sum_univ_two] using h2
    have h4 : (starRingEnd ℂ (upperEigenvalue g) - upperEigenvalue g) * (k * X * k⁻¹).1 1 0 = 0 := by
      rw [sub_mul, h3]; ring
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd (sub_eq_zero.1 h5) hz
    · exact h5
  have h3 := su2_commute_of_apply_one_zero (key A hA) (key B hB)
  have h4 : k * (A * B) * k⁻¹ = k * (B * A) * k⁻¹ := by
    have e1 : k * (A * B) * k⁻¹ = k * A * k⁻¹ * (k * B * k⁻¹) := by group
    have e2 : k * (B * A) * k⁻¹ = k * B * k⁻¹ * (k * A * k⁻¹) := by group
    rw [e1, e2, h3]
  exact mul_left_cancel (mul_right_cancel h4)

/-- Only `1` and `-1` fix a representation in `SU(2)` under conjugation exactly when two values
of the representation do not commute. -/
theorem forall_conj_eq_iff_exists_not_commute (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    (∀ g : specialUnitaryGroup (Fin 2) ℂ, (∀ γ : Γ, g * ρ γ * g⁻¹ = ρ γ) → g.1 = 1 ∨ g.1 = -1) ↔
      ∃ γ δ : Γ, ρ γ * ρ δ ≠ ρ δ * ρ γ := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    by_cases hc : ∃ γ₀ : Γ, (ρ γ₀).1 ≠ 1 ∧ (ρ γ₀).1 ≠ -1
    · obtain ⟨γ₀, h1, h2⟩ := hc
      rcases h (ρ γ₀) (fun γ => by rw [hcon γ₀ γ, mul_inv_cancel_right]) with h3 | h3
      · exact h1 h3
      · exact h2 h3
    · push Not at hc
      have hfix : ∀ γ : Γ, su2Mk Complex.I 0 (by simp) * ρ γ * (su2Mk Complex.I 0 (by simp))⁻¹ =
          ρ γ := by
        intro γ
        rw [mul_inv_eq_iff_eq_mul]
        apply Subtype.ext
        show (su2Mk Complex.I 0 (by simp)).1 * (ρ γ).1 = (ρ γ).1 * (su2Mk Complex.I 0 (by simp)).1
        by_cases h1 : (ρ γ).1 = 1
        · rw [h1, mul_one, one_mul]
        · rw [hc γ h1, mul_neg, mul_one, neg_mul, one_mul]
      rcases h _ hfix with h3 | h3
      · have := congrFun (congrFun h3 0) 0
        simp [su2Mk] at this
        have h4 := congrArg Complex.im this
        simp at h4
      · have := congrFun (congrFun h3 0) 0
        simp [su2Mk] at this
        have h4 := congrArg Complex.im this
        simp at h4
  · rintro ⟨γ, δ, hne⟩ g hg
    by_contra hcon
    push Not at hcon
    have hc : ∀ γ : Γ, g * ρ γ = ρ γ * g := fun γ => mul_inv_eq_iff_eq_mul.1 (hg γ)
    exact hne (su2_commute_of_commute_noncentral hcon.1 hcon.2 (hc γ) (hc δ))

/-! ### Pairs of elements of `SU(2)`: the trace of the commutator and a normal form -/

/-- The identity element of `SU(2)` has upper left entry `1`. -/
theorem re_apply_zero_zero_one : ((1 : specialUnitaryGroup (Fin 2) ℂ).1 0 0).re = 1 := by
  show ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = 1
  simp

/-- The trace identity of `SU(2)` for half traces:
`Re (AB)₀₀ + Re (AB⁻¹)₀₀ = 2 Re A₀₀ Re B₀₀`. -/
theorem re_apply_zero_zero_mul_add_mul_inv (A B : specialUnitaryGroup (Fin 2) ℂ) :
    ((A * B).1 0 0).re + ((A * B⁻¹).1 0 0).re = 2 * (A.1 0 0).re * (B.1 0 0).re := by
  obtain ⟨b11, b10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff B.1).1 B.2
  have h1 : ((A * B).1 0 0) = A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 := by
    show (A.1 * B.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : ((A * B⁻¹).1 0 0) = A.1 0 0 * starRingEnd ℂ (B.1 0 0) +
      A.1 0 1 * starRingEnd ℂ (B.1 0 1) := by
    show (A.1 * star B.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [star_apply]
  rw [h1, h2, b10]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Half traces in `SU(2)` are invariant under cyclic permutation of a product. -/
theorem re_apply_zero_zero_mul_comm (A B : specialUnitaryGroup (Fin 2) ℂ) :
    ((A * B).1 0 0).re = ((B * A).1 0 0).re := by
  have h : Matrix.trace (A * B).1 = Matrix.trace (B * A).1 := Matrix.trace_mul_comm A.1 B.1
  rw [trace_su2, trace_su2] at h
  have := Complex.ofReal_injective h
  linarith

/-- An element of `SU(2)` and its inverse have the same half trace. -/
theorem re_apply_zero_zero_inv (A : specialUnitaryGroup (Fin 2) ℂ) :
    ((A⁻¹).1 0 0).re = (A.1 0 0).re := by
  show ((star A.1) 0 0).re = _
  simp [star_apply]

/-- The trace of a commutator in `SU(2)` (Fricke), for half traces: with `p = Re A₀₀`,
`q = Re B₀₀` and `r = Re (AB)₀₀`, the commutator `A B A⁻¹ B⁻¹` has half trace
`2p² + 2q² + 2r² - 4pqr - 1`. -/
theorem re_apply_zero_zero_commutator (A B : specialUnitaryGroup (Fin 2) ℂ) :
    ((A * B * A⁻¹ * B⁻¹).1 0 0).re =
      2 * (A.1 0 0).re ^ 2 + 2 * (B.1 0 0).re ^ 2 + 2 * ((A * B).1 0 0).re ^ 2 -
        4 * (A.1 0 0).re * (B.1 0 0).re * ((A * B).1 0 0).re - 1 := by
  have e1 := re_apply_zero_zero_mul_add_mul_inv (A * B) (B * A)
  have e2 : A * B * (B * A)⁻¹ = A * B * A⁻¹ * B⁻¹ := by group
  have e3 := re_apply_zero_zero_mul_comm (A * B * B) A
  have e4 : A * B * B * A = A * B * (B * A) := by group
  have e5 := re_apply_zero_zero_mul_add_mul_inv (A * A * B) B
  have e6 : A * A * B * B⁻¹ = A * A := by group
  have e7 : A * A * B * B = A * (A * B * B) := by group
  have e8 := re_apply_zero_zero_mul_add_mul_inv A (A * B)
  have e9 : A * (A * B) = A * A * B := by group
  have e10 : ((A * (A * B)⁻¹).1 0 0).re = (B.1 0 0).re := by
    have e : A * (A * B)⁻¹ = A * (B⁻¹ * A⁻¹) := by group
    have e' : B⁻¹ * A⁻¹ * A = B⁻¹ := by group
    rw [e, re_apply_zero_zero_mul_comm, e', re_apply_zero_zero_inv]
  have e11 := re_apply_zero_zero_mul_add_mul_inv A A
  have e12 : A * A⁻¹ = 1 := by group
  have e13 := re_apply_zero_zero_mul_comm A B
  rw [e2, ← e4] at e1
  rw [e6] at e5
  rw [e7] at e5
  rw [e9, e10] at e8
  rw [e12, re_apply_zero_zero_one] at e11
  rw [← e13] at e1
  linear_combination e1 - e3 - e5 - 2 * (B.1 0 0).re * e8 + e11

/-- An element of `SU(2)` whose upper left entry has real part `1` is the identity. -/
theorem eq_one_of_re_apply_zero_zero_eq_one {A : specialUnitaryGroup (Fin 2) ℂ}
    (h : (A.1 0 0).re = 1) : A = 1 := by
  obtain ⟨-, -, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  have hn' : normSq (A.1 0 0) + normSq (A.1 0 1) = 1 := by exact_mod_cast hn
  rw [normSq_apply, normSq_apply, h] at hn'
  have h0 := mul_self_nonneg (A.1 0 0).im
  have h1 := mul_self_nonneg (A.1 0 1).re
  have h2 := mul_self_nonneg (A.1 0 1).im
  have him : (A.1 0 0).im = 0 := by nlinarith
  have hre1 : (A.1 0 1).re = 0 := by nlinarith
  have him1 : (A.1 0 1).im = 0 := by nlinarith
  apply su2_ext
  · show A.1 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    rw [Matrix.one_apply_eq]
    exact Complex.ext h him
  · show A.1 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    rw [Matrix.one_apply_ne (by decide)]
    exact Complex.ext hre1 him1

/-- Two elements `A`, `B` of `SU(2)` commute exactly when the numbers `p = Re A₀₀`,
`q = Re B₀₀`, `r = Re (AB)₀₀` satisfy `p² + q² + r² - 2pqr = 1`; in general the left side is at
most `1`. -/
theorem commute_iff_re_eq (A B : specialUnitaryGroup (Fin 2) ℂ) :
    A * B = B * A ↔
      (A.1 0 0).re ^ 2 + (B.1 0 0).re ^ 2 + ((A * B).1 0 0).re ^ 2 -
        2 * (A.1 0 0).re * (B.1 0 0).re * ((A * B).1 0 0).re = 1 := by
  have hF := re_apply_zero_zero_commutator A B
  constructor
  · intro h
    have h1 : A * B * A⁻¹ * B⁻¹ = 1 := by rw [h]; group
    rw [h1, re_apply_zero_zero_one] at hF
    linarith
  · intro h
    have h1 : A * B * A⁻¹ * B⁻¹ = 1 := eq_one_of_re_apply_zero_zero_eq_one (by rw [hF]; linarith)
    have h2 : A * B = A * B * A⁻¹ * B⁻¹ * (B * A) := by group
    rw [h2, h1, one_mul]

/-- For non-commuting `A`, `B` in `SU(2)` the numbers `p = Re A₀₀`, `q = Re B₀₀`,
`r = Re (AB)₀₀` satisfy `p² < 1` and `p² + q² + r² - 2pqr < 1`. -/
theorem re_lt_of_not_commute {A B : specialUnitaryGroup (Fin 2) ℂ} (h : A * B ≠ B * A) :
    (A.1 0 0).re ^ 2 < 1 ∧
      (A.1 0 0).re ^ 2 + (B.1 0 0).re ^ 2 + ((A * B).1 0 0).re ^ 2 -
        2 * (A.1 0 0).re * (B.1 0 0).re * ((A * B).1 0 0).re < 1 := by
  have hF := re_apply_zero_zero_commutator A B
  have hle := re_sq_le_one (A * B * A⁻¹ * B⁻¹)
  have hne : (A.1 0 0).re ^ 2 + (B.1 0 0).re ^ 2 + ((A * B).1 0 0).re ^ 2 -
        2 * (A.1 0 0).re * (B.1 0 0).re * ((A * B).1 0 0).re ≠ 1 :=
    fun h1 => h ((commute_iff_re_eq A B).2 h1)
  have hlt : (A.1 0 0).re ^ 2 + (B.1 0 0).re ^ 2 + ((A * B).1 0 0).re ^ 2 -
        2 * (A.1 0 0).re * (B.1 0 0).re * ((A * B).1 0 0).re < 1 := by
    refine lt_of_le_of_ne ?_ hne
    have h2 := (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hle)).2
    linarith
  refine ⟨?_, hlt⟩
  refine lt_of_le_of_ne (re_sq_le_one A) fun h1 => ?_
  nlinarith [sq_nonneg ((A.1 0 0).re * (B.1 0 0).re - ((A * B).1 0 0).re)]

/-- Normal form of a non-commuting pair in `SU(2)`: a simultaneous conjugation makes the first
element diagonal, with its eigenvalue of non-negative imaginary part in the upper left corner,
and makes the upper right entry of the second element real and positive. -/
theorem exists_conj_normalForm {A B : specialUnitaryGroup (Fin 2) ℂ} (h : A * B ≠ B * A) :
    ∃ (g : specialUnitaryGroup (Fin 2) ℂ) (u : ℂ) (v : ℝ)
      (huv : (normSq u : ℂ) + normSq (v : ℂ) = 1), 0 < v ∧
        g * A * g⁻¹ = su2Diag (upperEigenvalue A) (normSq_upperEigenvalue A) ∧
        g * B * g⁻¹ = su2Mk u v huv := by
  obtain ⟨g₁, hg₁⟩ := exists_conj_eq_su2Diag A
  obtain ⟨b11, b10, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff (g₁ * B * g₁⁻¹).1).1
    (g₁ * B * g₁⁻¹).2
  have hv₁ : (g₁ * B * g₁⁻¹).1 0 1 ≠ 0 := by
    intro h0
    apply h
    have h1 : (g₁ * B * g₁⁻¹).1 1 0 = 0 := by rw [b10, h0]; simp
    have h2 : (g₁ * A * g₁⁻¹).1 1 0 = 0 := by rw [hg₁]; simp [su2Diag, su2Mk]
    have h3 := su2_commute_of_apply_one_zero h2 h1
    have h4 : g₁ * (A * B) * g₁⁻¹ = g₁ * (B * A) * g₁⁻¹ := by
      have e1 : g₁ * (A * B) * g₁⁻¹ = g₁ * A * g₁⁻¹ * (g₁ * B * g₁⁻¹) := by group
      have e2 : g₁ * (B * A) * g₁⁻¹ = g₁ * B * g₁⁻¹ * (g₁ * A * g₁⁻¹) := by group
      rw [e1, e2, h3]
    exact mul_left_cancel (mul_right_cancel h4)
  set v₁ := (g₁ * B * g₁⁻¹).1 0 1 with hv₁def
  set μ : ℂ := Complex.exp (-(Complex.arg v₁ / 2 : ℝ) * Complex.I) with hμdef
  have hμ : normSq μ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hμdef]
    have : ‖Complex.exp (-(Complex.arg v₁ / 2 : ℝ) * Complex.I)‖ = 1 := by
      have := Complex.norm_exp_ofReal_mul_I (-(Complex.arg v₁ / 2))
      simpa using this
    rw [this]; norm_num
  have hμμ : μ * starRingEnd ℂ μ = 1 := by
    rw [Complex.mul_conj, hμ]; simp
  have hμ2 : μ * v₁ * μ = (‖v₁‖ : ℂ) := by
    have h1 : μ * μ = Complex.exp (-(Complex.arg v₁ : ℝ) * Complex.I) := by
      rw [hμdef, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : (‖v₁‖ : ℂ) * Complex.exp (Complex.arg v₁ * Complex.I) = v₁ :=
      Complex.norm_mul_exp_arg_mul_I v₁
    calc μ * v₁ * μ = (μ * μ) * v₁ := by ring
      _ = Complex.exp (-(Complex.arg v₁ : ℝ) * Complex.I) *
            ((‖v₁‖ : ℂ) * Complex.exp (Complex.arg v₁ * Complex.I)) := by rw [h1, h2]
      _ = (‖v₁‖ : ℂ) * (Complex.exp (-(Complex.arg v₁ : ℝ) * Complex.I) *
            Complex.exp (Complex.arg v₁ * Complex.I)) := by ring
      _ = (‖v₁‖ : ℂ) := by
        rw [← Complex.exp_add]
        simp
  have huv : (normSq ((g₁ * B * g₁⁻¹).1 0 0) : ℂ) + normSq ((‖v₁‖ : ℝ) : ℂ) = 1 := by
    rw [← hn]
    congr 2
    rw [Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
    ring
  refine ⟨su2Diag μ hμ * g₁, (g₁ * B * g₁⁻¹).1 0 0, ‖v₁‖, huv, norm_pos_iff.2 hv₁, ?_, ?_⟩
  · have h1 : (su2Diag μ hμ).1 1 0 = 0 := by simp [su2Diag, su2Mk]
    have h2 : (su2Diag (upperEigenvalue A) (normSq_upperEigenvalue A)).1 1 0 = 0 := by
      simp [su2Diag, su2Mk]
    have h3 := su2_commute_of_apply_one_zero h1 h2
    have e : su2Diag μ hμ * g₁ * A * (su2Diag μ hμ * g₁)⁻¹ =
        su2Diag μ hμ * (g₁ * A * g₁⁻¹) * (su2Diag μ hμ)⁻¹ := by group
    rw [e, hg₁, h3, mul_inv_cancel_right]
  · have e : su2Diag μ hμ * g₁ * B * (su2Diag μ hμ * g₁)⁻¹ =
        su2Diag μ hμ * (g₁ * B * g₁⁻¹) * (su2Diag μ hμ)⁻¹ := by group
    rw [e]
    apply su2_ext
    · show ((su2Diag μ hμ).1 * (g₁ * B * g₁⁻¹).1 * star (su2Diag μ hμ).1) 0 0 = _
      simp only [su2Diag, su2Mk, Matrix.mul_apply, Fin.sum_univ_two, star_apply]
      simp
      linear_combination ((g₁ * B * g₁⁻¹).1 0 0) * hμμ
    · show ((su2Diag μ hμ).1 * (g₁ * B * g₁⁻¹).1 * star (su2Diag μ hμ).1) 0 1 = _
      simp only [su2Diag, su2Mk, Matrix.mul_apply, Fin.sum_univ_two, star_apply]
      simp
      exact hμ2

/-- A non-commuting pair in `SU(2)` is determined up to simultaneous conjugation by the real
parts of the upper left entries of `A`, `B` and `AB` (half the traces): if these three numbers
agree for `(A, B)` and `(A', B')`, one element of `SU(2)` conjugates `A` to `A'` and `B` to
`B'`. -/
theorem exists_conj_pair_of_re_eq {A B A' B' : specialUnitaryGroup (Fin 2) ℂ}
    (h : A * B ≠ B * A) (hA : (A.1 0 0).re = (A'.1 0 0).re) (hB : (B.1 0 0).re = (B'.1 0 0).re)
    (hAB : ((A * B).1 0 0).re = ((A' * B').1 0 0).re) :
    ∃ g : specialUnitaryGroup (Fin 2) ℂ, g * A * g⁻¹ = A' ∧ g * B * g⁻¹ = B' := by
  have h' : A' * B' ≠ B' * A' := by
    intro hc
    apply h
    rw [commute_iff_re_eq] at hc ⊢
    rw [hA, hB, hAB]
    exact hc
  obtain ⟨hp, -⟩ := re_lt_of_not_commute h
  obtain ⟨g, u, v, huv, hv, hgA, hgB⟩ := exists_conj_normalForm h
  obtain ⟨g', u', v', huv', hv', hgA', hgB'⟩ := exists_conj_normalForm h'
  -- the product of the normal forms has upper left entry `λ u`
  have key : ∀ (X Y k : specialUnitaryGroup (Fin 2) ℂ) (w : ℂ) (t : ℝ)
      (hwt : (normSq w : ℂ) + normSq (t : ℂ) = 1),
      k * X * k⁻¹ = su2Diag (upperEigenvalue X) (normSq_upperEigenvalue X) →
      k * Y * k⁻¹ = su2Mk w t hwt →
      w.re = (Y.1 0 0).re ∧
        ((X * Y).1 0 0).re = (X.1 0 0).re * w.re - Real.sqrt (1 - (X.1 0 0).re ^ 2) * w.im ∧
        t ^ 2 = 1 - normSq w := by
    intro X Y k w t hwt hX hY
    refine ⟨?_, ?_, ?_⟩
    · rw [← re_apply_zero_zero_conj k Y, hY]
      simp [su2Mk]
    · have e : k * (X * Y) * k⁻¹ = k * X * k⁻¹ * (k * Y * k⁻¹) := by group
      rw [← re_apply_zero_zero_conj k (X * Y), e, hX, hY]
      show (((su2Diag (upperEigenvalue X) (normSq_upperEigenvalue X)).1 *
        (su2Mk w t hwt).1) 0 0).re = _
      simp only [su2Diag, su2Mk, Matrix.mul_apply, Fin.sum_univ_two]
      simp [upperEigenvalue]
    · have h1 : normSq w + normSq (t : ℂ) = 1 := by exact_mod_cast hwt
      rw [Complex.normSq_ofReal] at h1
      nlinarith
  obtain ⟨k1, k2, k3⟩ := key A B g u v huv hgA hgB
  obtain ⟨k1', k2', k3'⟩ := key A' B' g' u' v' huv' hgA' hgB'
  have hs : 0 < Real.sqrt (1 - (A.1 0 0).re ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hure : u.re = u'.re := by rw [k1, k1', hB]
  have huim : u.im = u'.im := by
    rw [← hA] at k2'
    have h1 : Real.sqrt (1 - (A.1 0 0).re ^ 2) * u.im =
        Real.sqrt (1 - (A.1 0 0).re ^ 2) * u'.im := by
      rw [hure] at k2
      linarith
    exact mul_left_cancel₀ hs.ne' h1
  have hu : u = u' := Complex.ext hure huim
  have hvv : v = v' := by
    have h1 : v ^ 2 = v' ^ 2 := by rw [k3, k3', hu]
    nlinarith
  have hnf : su2Mk u v huv = su2Mk u' v' huv' := by
    apply su2_ext <;> simp [su2Mk, hu, hvv]
  have hd : su2Diag (upperEigenvalue A) (normSq_upperEigenvalue A) =
      su2Diag (upperEigenvalue A') (normSq_upperEigenvalue A') := by
    apply su2_ext <;> simp [su2Diag, su2Mk, upperEigenvalue_congr hA]
  refine ⟨g'⁻¹ * g, ?_, ?_⟩
  · have e : g'⁻¹ * g * A * (g'⁻¹ * g)⁻¹ = g'⁻¹ * (g * A * g⁻¹) * g' := by group
    rw [e, hgA, hd, ← hgA']
    group
  · have e : g'⁻¹ * g * B * (g'⁻¹ * g)⁻¹ = g'⁻¹ * (g * B * g⁻¹) * g' := by group
    rw [e, hgB, hnf, ← hgB']
    group

/-- Every triple of real numbers `(p, q, r)` with `p² < 1` and `p² + q² + r² - 2pqr < 1` is
realised by a pair in `SU(2)`: there are `A`, `B` with `Re A₀₀ = p`, `Re B₀₀ = q` and
`Re (AB)₀₀ = r`. -/
theorem exists_pair_re_eq {p q r : ℝ} (hp : p ^ 2 < 1)
    (hpqr : p ^ 2 + q ^ 2 + r ^ 2 - 2 * p * q * r < 1) :
    ∃ A B : specialUnitaryGroup (Fin 2) ℂ,
      (A.1 0 0).re = p ∧ (B.1 0 0).re = q ∧ ((A * B).1 0 0).re = r := by
  have hs : 0 < Real.sqrt (1 - p ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hs2 : Real.sqrt (1 - p ^ 2) ^ 2 = 1 - p ^ 2 := Real.sq_sqrt (by linarith)
  set s := Real.sqrt (1 - p ^ 2) with hsdef
  set t := (p * q - r) / s with htdef
  have hts : t * s = p * q - r := div_mul_cancel₀ _ hs.ne'
  have hw : 0 < 1 - q ^ 2 - t ^ 2 := by
    have h1 : (1 - q ^ 2 - t ^ 2) * s ^ 2 = 1 - p ^ 2 - q ^ 2 - r ^ 2 + 2 * p * q * r := by
      have : t ^ 2 * s ^ 2 = (p * q - r) ^ 2 := by rw [← mul_pow, hts]
      rw [sub_mul, this, hs2]
      ring
    have h2 : 0 < (1 - q ^ 2 - t ^ 2) * s ^ 2 := by rw [h1]; linarith
    have h3 : 0 < s ^ 2 := by positivity
    by_contra hneg
    have h4 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) h3.le
    linarith
  have hv2 : Real.sqrt (1 - q ^ 2 - t ^ 2) ^ 2 = 1 - q ^ 2 - t ^ 2 := Real.sq_sqrt hw.le
  have hl : normSq (⟨p, s⟩ : ℂ) = 1 := by
    rw [Complex.normSq_mk]
    nlinarith
  have hu : (normSq (⟨q, t⟩ : ℂ) : ℂ) + normSq ((Real.sqrt (1 - q ^ 2 - t ^ 2) : ℝ) : ℂ) = 1 := by
    rw [Complex.normSq_mk, Complex.normSq_ofReal]
    norm_cast
    nlinarith
  refine ⟨su2Diag ⟨p, s⟩ hl, su2Mk ⟨q, t⟩ (Real.sqrt (1 - q ^ 2 - t ^ 2)) hu, ?_, ?_, ?_⟩
  · simp [su2Diag, su2Mk]
  · simp [su2Mk]
  · show (((su2Diag ⟨p, s⟩ hl).1 *
      (su2Mk ⟨q, t⟩ (Real.sqrt (1 - q ^ 2 - t ^ 2)) hu).1) 0 0).re = r
    simp only [su2Diag, su2Mk, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    linarith [mul_comm s t]

end SU2Rep
