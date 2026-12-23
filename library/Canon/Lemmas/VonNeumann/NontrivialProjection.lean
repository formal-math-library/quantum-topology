import Canon.Lemmas.VonNeumann.Comparison

/-!
# Projections in a von Neumann algebra that is not the scalars

A von Neumann algebra on a complex Hilbert space `H` that contains an operator which is not a
scalar multiple of the identity contains a projection other than `0` and `1`
(`VonNeumannAlgebra.exists_isStarProjection_ne_zero_ne_one`).

For the proof one passes to a self-adjoint element `a` that is not a real multiple of the
identity. Its spectrum has two points `l < m`; with `t` between them the positive and negative
parts `b₊`, `b₋` of `a - t` are nonzero elements of the algebra with `b₋ * b₊ = 0`, and the
projection onto the closure of the range of `b₊` is the projection sought.
-/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A self-adjoint element of a von Neumann algebra `M` that is not a real multiple of the
identity gives a projection of `M` other than `0` and `1`. -/
theorem exists_isStarProjection_ne_zero_ne_one_of_isSelfAdjoint (M : VonNeumannAlgebra H)
    {a : H →L[ℂ] H} (ha : a ∈ M) (hsa : IsSelfAdjoint a)
    (hns : ∀ r : ℝ, a ≠ algebraMap ℝ (H →L[ℂ] H) r) :
    ∃ e ∈ M, IsStarProjection e ∧ e ≠ 0 ∧ e ≠ 1 := by
  -- two points of the spectrum
  have hnot : ∀ r : ℝ, ¬ spectrum ℝ a ⊆ {r} := fun r h =>
    hns r (CFC.eq_algebraMap_of_spectrum_subset_singleton a r h hsa)
  obtain ⟨l, hl⟩ : ∃ l, l ∈ spectrum ℝ a := by
    by_contra hcon
    push Not at hcon
    exact hnot 0 fun s hs => absurd hs (hcon s)
  obtain ⟨m, hm, hml⟩ : ∃ m ∈ spectrum ℝ a, m ≠ l := by
    by_contra hcon
    push Not at hcon
    exact hnot l fun s hs => hcon s hs
  -- we may assume `l < m`
  wlog hlt : l < m generalizing l m
  · exact this m hm l hl (Ne.symm hml) (lt_of_le_of_ne (not_lt.mp hlt) hml)
  set t : ℝ := (l + m) / 2 with ht
  set f : ℝ → ℝ := fun s => max (s - t) 0 with hf
  set g : ℝ → ℝ := fun s => max (t - s) 0 with hg
  have hfc : Continuous f := by fun_prop
  have hgc : Continuous g := by fun_prop
  set b := cfc f a with hb
  set c := cfc g a with hc
  have hbM : b ∈ M := cfc_mem M ha f
  have hcb : c * b = 0 := by
    rw [hc, hb, ← cfc_mul g f a hgc.continuousOn hfc.continuousOn, ← cfc_zero ℝ a]
    apply cfc_congr
    intro s _
    simp only [hf, hg, Pi.zero_apply]
    rcases le_total s t with h | h
    · rw [max_eq_right (sub_nonpos.2 h), mul_zero]
    · rw [max_eq_right (sub_nonpos.2 h), zero_mul]
  have hbne : b ≠ 0 := by
    intro h0
    rw [hb, ← cfc_zero ℝ a] at h0
    have h1 := (cfc_eq_cfc_iff_eqOn (g := (0 : ℝ → ℝ)) hsa hfc.continuousOn
      continuous_zero.continuousOn).1 h0 hm
    simp only [hf, Pi.zero_apply] at h1
    have h2 : 0 < m - t := by rw [ht]; linarith
    rw [max_eq_left h2.le] at h1
    exact h2.ne' h1
  have hcne : c ≠ 0 := by
    intro h0
    rw [hc, ← cfc_zero ℝ a] at h0
    have h1 := (cfc_eq_cfc_iff_eqOn (g := (0 : ℝ → ℝ)) hsa hgc.continuousOn
      continuous_zero.continuousOn).1 h0 hl
    simp only [hg, Pi.zero_apply] at h1
    have h2 : 0 < t - l := by rw [ht]; linarith
    rw [max_eq_left h2.le] at h1
    exact h2.ne' h1
  set S : Submodule ℂ H := LinearMap.range (b : H →ₗ[ℂ] H) with hS
  refine ⟨S.topologicalClosure.starProjection, ?_, isStarProjection_closureProj S, ?_, ?_⟩
  · apply closureProj_mem S M
    rintro y hy _ ⟨η, rfl⟩
    refine ⟨y η, ?_⟩
    have h1 := (mem_iff_forall_commutant M).1 hbM y hy
    have h2 := congrArg (fun T : H →L[ℂ] H => T η) h1
    simpa using h2.symm
  · intro h0
    have h1 : S.topologicalClosure.starProjection * b = b :=
      closureProj_mul_eq_self S fun ξ => ⟨ξ, rfl⟩
    rw [h0, zero_mul] at h1
    exact hbne h1.symm
  · intro h1
    have h2 : c * S.topologicalClosure.starProjection = 0 := by
      apply mul_closureProj_eq_zero S
      rintro _ ⟨η, rfl⟩
      have h3 := congrArg (fun T : H →L[ℂ] H => T η) hcb
      simpa using h3
    rw [h1, mul_one] at h2
    exact hcne h2

/-- A von Neumann algebra that contains an operator which is not a scalar multiple of the
identity contains a projection other than `0` and `1`. -/
theorem exists_isStarProjection_ne_zero_ne_one (M : VonNeumannAlgebra H) {x : H →L[ℂ] H}
    (hx : x ∈ M) (hns : ∀ c : ℂ, x ≠ c • (1 : H →L[ℂ] H)) :
    ∃ e ∈ M, IsStarProjection e ∧ e ≠ 0 ∧ e ≠ 1 := by
  set a₁ : H →L[ℂ] H := (2⁻¹ : ℂ) • (x + star x) with ha₁
  set a₂ : H →L[ℂ] H := (-Complex.I * 2⁻¹ : ℂ) • (x - star x) with ha₂
  have hx' : star x ∈ M := star_mem hx
  have h₁M : a₁ ∈ M := M.toStarSubalgebra.smul_mem (add_mem hx hx') _
  have h₂M : a₂ ∈ M := M.toStarSubalgebra.smul_mem (sub_mem hx hx') _
  have h₁sa : IsSelfAdjoint a₁ := by
    rw [IsSelfAdjoint, ha₁, star_smul, star_add, star_star, add_comm]
    simp
  have h₂sa : IsSelfAdjoint a₂ := by
    rw [IsSelfAdjoint, ha₂, star_smul, star_sub, star_star]
    simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_inv₀,
      map_ofNat]
    rw [← neg_sub x (star x), smul_neg, ← neg_smul]
    congr 1
    ring
  have hsum : x = a₁ + Complex.I • a₂ := by
    rw [ha₁, ha₂, smul_smul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
      ← smul_add]
    have : x + star x + (x - star x) = (2 : ℂ) • x := by rw [two_smul]; abel
    rw [this, smul_smul]
    norm_num
  by_cases h₁ : ∀ r : ℝ, a₁ ≠ algebraMap ℝ (H →L[ℂ] H) r
  · exact exists_isStarProjection_ne_zero_ne_one_of_isSelfAdjoint M h₁M h₁sa h₁
  by_cases h₂ : ∀ r : ℝ, a₂ ≠ algebraMap ℝ (H →L[ℂ] H) r
  · exact exists_isStarProjection_ne_zero_ne_one_of_isSelfAdjoint M h₂M h₂sa h₂
  exfalso
  push Not at h₁ h₂
  obtain ⟨r₁, hr₁⟩ := h₁
  obtain ⟨r₂, hr₂⟩ := h₂
  refine hns ((r₁ : ℂ) + Complex.I * r₂) ?_
  rw [hsum, hr₁, hr₂, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, add_smul,
    mul_smul]
  simp

end VonNeumannAlgebra
