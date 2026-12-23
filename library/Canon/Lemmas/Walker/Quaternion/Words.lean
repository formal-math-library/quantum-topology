/-
A Heegaard splitting of genus two whose fundamental group is the quaternion group, in words.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.HandleTransitive
import Canon.Lemmas.SU2Rep.FreeTraceCharts

/-!
# The quaternion splitting

Two homomorphisms of the group of a surface of genus two onto free groups, given by words.  They are
those of a Heegaard splitting of a 3-manifold whose fundamental group is the quaternion group.  The
representation spaces of the free groups have exactly one irreducible class in common in that of the
surface group: the inclusion of the quaternion group in `SU(2)`.

## Main definitions and results

* `ComparisonTheorems.Walker.Quaternion.IsSplitting`: the words.
* `ComparisonTheorems.Walker.Quaternion.IsSplitting.mk_eq`: the common irreducible class.
-/

open Matrix SU2Rep

noncomputable section

namespace ComparisonTheorems.Walker.Quaternion

/-- Elements of `SU(2)` as in `exists_conj_eq_units`, of which the first is diagonal. -/
theorem exists_conj_su2Diag_eq_units {z : ℂ} (hz : Complex.normSq z = 1) (hi : 0 ≤ z.im)
    {E : specialUnitaryGroup (Fin 2) ℂ} (h₁ : su2Diag z hz * E * su2Diag z hz = E)
    (h₂ : E * E = su2Diag z hz * su2Diag z hz) (h : su2Diag z hz * E ≠ E * su2Diag z hz) :
    ∃ k, k * su2Diag z hz * k⁻¹ = diagI ∧ k * E * k⁻¹ = rotJ := by
  obtain ⟨E11, E10, hE⟩ := (mem_specialUnitaryGroup_fin_two_iff E.1).1 E.2
  -- the diagonal element is not real, so the second one has no diagonal part
  have h0 : E.1 0 0 = 0 := by
    have e := congrArg (fun M : specialUnitaryGroup (Fin 2) ℂ => M.1 0 0) h₁
    have e' : z * E.1 0 0 * z = E.1 0 0 := by
      refine Eq.trans ?_ e
      simp [su2Diag, su2Mk, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
    by_contra hne
    have hzz : z * z = 1 := mul_left_cancel₀ hne (by linear_combination e')
    have hr : starRingEnd ℂ z = z := by
      have h3 : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj, hz, Complex.ofReal_one]
      linear_combination z * h3 - starRingEnd ℂ z * hzz
    refine h (su2_ext ?_ ?_) <;>
      simp [su2Diag, su2Mk, Matrix.mul_apply, Fin.sum_univ_two, hr, mul_comm]
  rw [h0, Complex.normSq_zero, Complex.ofReal_zero, zero_add] at hE
  have hE' : Complex.normSq (E.1 0 1) = 1 := by exact_mod_cast hE
  -- the squares are `-1`
  have hzI : z = Complex.I := by
    have e := congrArg (fun M : specialUnitaryGroup (Fin 2) ℂ => M.1 0 0) h₂
    have e' : -(E.1 0 1 * starRingEnd ℂ (E.1 0 1)) = z * z := by
      simpa [su2Diag, su2Mk, Matrix.mul_apply, Fin.sum_univ_two, h0, E10] using e
    rw [Complex.mul_conj, hE', Complex.ofReal_one] at e'
    have h4 : (z - Complex.I) * (z + Complex.I) = 0 := by
      linear_combination -e' - Complex.I_mul_I
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact sub_eq_zero.1 h5
    · rw [eq_neg_of_add_eq_zero_left h5] at hi
      norm_num at hi
  subst hzI
  -- a square root of the inverse of the upper right entry
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (starRingEnd ℂ (E.1 0 1)) two_pos
  have hw1 : Complex.normSq w = 1 := by
    have h6 : Complex.normSq w ^ 2 = 1 := by rw [← map_pow, hw, Complex.normSq_conj, hE']
    nlinarith [Complex.normSq_nonneg w]
  refine ⟨su2Diag w hw1, su2_ext ?_ ?_, su2_ext ?_ ?_⟩
  · rw [(su2Diag_conj_apply hw1 _).1]; rfl
  · rw [(su2Diag_conj_apply hw1 _).2]
    simp [su2Diag, su2Mk, diagI]
  · rw [(su2Diag_conj_apply hw1 _).1, h0]; rfl
  · rw [(su2Diag_conj_apply hw1 _).2, ← sq, hw, mul_comm, Complex.mul_conj, hE']
    simp [rotJ]

/-- Two elements of `SU(2)` that do not commute, have the same square and of which the second
inverts the first are conjugate to the two quaternion units. -/
theorem exists_conj_eq_units {A B : specialUnitaryGroup (Fin 2) ℂ} (h₁ : A * B * A = B)
    (h₂ : B * B = A * A) (h : A * B ≠ B * A) :
    ∃ k, k * A * k⁻¹ = diagI ∧ k * B * k⁻¹ = rotJ := by
  obtain ⟨k, hk⟩ := exists_conj_eq_su2Diag A
  have hc : ∀ X Y : specialUnitaryGroup (Fin 2) ℂ,
      k * X * k⁻¹ * (k * Y * k⁻¹) = k * (X * Y) * k⁻¹ := fun X Y => by group
  obtain ⟨l, hl, hl'⟩ := exists_conj_su2Diag_eq_units (E := k * B * k⁻¹)
    (normSq_upperEigenvalue A) (Real.sqrt_nonneg _) (by rw [← hk, hc, hc, h₁])
    (by rw [← hk, hc, hc, h₂]) (by
      rw [← hk, hc, hc]
      exact fun e => h (mul_left_cancel (mul_right_cancel e)))
  refine ⟨l * k, ?_, ?_⟩
  · rw [← hl, ← hk]; group
  · rw [← hl']; group

variable {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂]

/-- The homomorphisms `j₁`, `j₂` from the group of a surface of genus two with standard generators
`a`, `b` to free groups with bases `x₁`, `x₂` are given by the words of a Heegaard splitting of a
3-manifold with the quaternion group as its fundamental group. -/
structure IsSplitting (a b : Fin 2 → Γ) (j₁ : Γ →* G₁) (j₂ : Γ →* G₂)
    (x₁ : FreeGroupBasis (Fin 2) G₁) (x₂ : FreeGroupBasis (Fin 2) G₂) : Prop where
  /-- The generators of the group of the surface are standard. -/
  gens : IsStandardGenerators a b
  /-- The generators `a` give the basis of the first free group. -/
  fst_a (i : Fin 2) : j₁ (a i) = x₁ i
  /-- The generators `b` die in the first free group. -/
  fst_b (i : Fin 2) : j₁ (b i) = 1
  /-- The word of the first generator in the second free group. -/
  snd_a_zero : j₂ (a 0) = x₂ 0
  /-- The word of the second generator. -/
  snd_b_zero : j₂ (b 0) = (x₂ 0)⁻¹ * x₂ 1 * x₂ 1 * (x₂ 0)⁻¹
  /-- The word of the third generator. -/
  snd_a_one : j₂ (a 1) = (x₂ 0)⁻¹ * x₂ 1
  /-- The word of the last generator. -/
  snd_b_one : j₂ (b 1) = x₂ 1 * x₂ 0 * (x₂ 1)⁻¹ * x₂ 0

/-- The representation of the first free group that extends to the quaternion group. -/
def fstRep (x₁ : FreeGroupBasis (Fin 2) G₁) : G₁ →* specialUnitaryGroup (Fin 2) ℂ :=
  x₁.lift ![diagI, diagI⁻¹ * rotJ]

/-- The representation of the second free group that extends to the quaternion group. -/
def sndRep (x₂ : FreeGroupBasis (Fin 2) G₂) : G₂ →* specialUnitaryGroup (Fin 2) ℂ :=
  x₂.lift ![diagI, rotJ]

variable {a b : Fin 2 → Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂} {x₁ : FreeGroupBasis (Fin 2) G₁}
  {x₂ : FreeGroupBasis (Fin 2) G₂}

/-- The two representations agree on the group of the surface. -/
theorem IsSplitting.comp_eq (h : IsSplitting a b j₁ j₂ x₁ x₂) :
    (fstRep x₁).comp j₁ = (sndRep x₂).comp j₂ := by
  have h₀ : diagI⁻¹ * rotJ * rotJ * diagI⁻¹ = 1 := by
    rw [mul_assoc diagI⁻¹, rotJ_mul_self]
    group
  have h₁ : rotJ * diagI * rotJ⁻¹ * diagI = 1 := by
    rw [show rotJ * diagI = diagI⁻¹ * rotJ by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, diagI_mul_rotJ_mul_diagI]]
    group
  refine h.gens.hom_ext fun k => ?_
  rcases k with i | i <;> fin_cases i
  · simp [h.fst_a, h.snd_a_zero, fstRep, sndRep]
  · simp [h.fst_a, h.snd_a_one, fstRep, sndRep]
  · simp [h.fst_b, h.snd_b_zero, sndRep, h₀]
  · simp [h.fst_b, h.snd_b_one, sndRep, h₁]

/-- The first representation is irreducible. -/
theorem mk_fstRep_mem (x₁ : FreeGroupBasis (Fin 2) G₁) :
    RepSpace.mk (fstRep x₁) ∈ irreducibleLocus G₁ :=
  ⟨_, rfl, (forall_invariant_iff_exists_not_commute _).2 ⟨x₁ 0, x₁ 1, fun e => diagI_mul_rotJ_ne
    (congrArg Subtype.val (eq_inv_mul_iff_mul_eq.1 (by simpa [fstRep, mul_assoc] using e)))⟩⟩

/-- The second representation is irreducible. -/
theorem mk_sndRep_mem (x₂ : FreeGroupBasis (Fin 2) G₂) :
    RepSpace.mk (sndRep x₂) ∈ irreducibleLocus G₂ :=
  ⟨_, rfl, (forall_invariant_iff_exists_not_commute _).2 ⟨x₂ 0, x₂ 1, fun e => diagI_mul_rotJ_ne
    (congrArg Subtype.val (by simpa [sndRep] using e))⟩⟩

/-- **The only common irreducible class.**  Irreducible representations of the two free groups with
the same class on the surface are conjugate to those that extend to the quaternion group. -/
theorem IsSplitting.mk_eq (h : IsSplitting a b j₁ j₂ x₁ x₂)
    {σ₁ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {σ₂ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ : IsIrreducible σ₂) (he : RepSpace.mk (σ₁.comp j₁) = RepSpace.mk (σ₂.comp j₂)) :
    RepSpace.mk σ₁ = RepSpace.mk (fstRep x₁) ∧ RepSpace.mk σ₂ = RepSpace.mk (sndRep x₂) := by
  obtain ⟨k, hk⟩ : ∃ k, conj k (σ₁.comp j₁) = σ₂.comp j₂ := Quotient.exact he
  have hb : ∀ i, σ₂ (j₂ (b i)) = 1 := fun i => by
    have := DFunLike.congr_fun hk (b i)
    simpa [conj, h.fst_b] using this.symm
  have h₀ := hb 0
  have h₁ := hb 1
  simp only [h.snd_b_zero, h.snd_b_one, map_mul, map_inv] at h₀ h₁
  have hne : σ₂ (x₂ 0) * σ₂ (x₂ 1) ≠ σ₂ (x₂ 1) * σ₂ (x₂ 0) := by
    obtain ⟨m, n, hmn⟩ := exists_not_commute_of_freeGroupBasis x₂ hσ
    fin_cases m <;> fin_cases n
    exacts [absurd rfl hmn, hmn, hmn.symm, absurd rfl hmn]
  obtain ⟨l, hl, hl'⟩ := exists_conj_eq_units (A := σ₂ (x₂ 0)) (B := σ₂ (x₂ 1))
    (by rw [mul_assoc, ← eq_inv_mul_iff_mul_eq, ← mul_inv_eq_iff_eq_mul,
      eq_inv_of_mul_eq_one_left h₁])
    (by rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_of_mul_inv_eq_one h₀]) hne
  have e₂ : conj l σ₂ = sndRep x₂ := x₂.ext_hom _ _ fun i => by
    fin_cases i <;> simp [conj, sndRep, hl, hl']
  have e₁ : conj (l * k) σ₁ = fstRep x₁ := x₁.ext_hom _ _ fun i => by
    have h₂ := DFunLike.congr_fun h.comp_eq (a i)
    have h₃ := DFunLike.congr_fun hk (a i)
    simp only [MonoidHom.comp_apply, h.fst_a, conj] at h₂ h₃ ⊢
    rw [h₂, ← e₂]
    simp [conj, ← h₃, mul_assoc]
  exact ⟨Quotient.sound (s := conjSetoid G₁) ⟨_, e₁⟩, Quotient.sound (s := conjSetoid G₂) ⟨_, e₂⟩⟩

end ComparisonTheorems.Walker.Quaternion

end
