import Canon.Lemmas.JonesRep.SuTwo
import Canon.Lemmas.JonesRep.TorusLift
import Canon.Lemmas.JonesRep.UnitaryLift
import Canon.Lemmas.WRT.LarsenWang.BraidedPair
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# The seed: the traceless matrices of one block of size two

Two unitary elements `τ`, `τ'` of a product of matrix algebras, the first factor of size two and
`τ` diagonal, lie with their adjoints in a closed multiplicative set `H` of unitary elements. If
the eigenvalues of `τ τ'*` in the first factor have a quotient that is no root of unity, the Lie
algebra of `H` projects onto the traceless matrices of this factor. If moreover the only traceless
matrix of another factor that commutes with `τ'` and joins only eigenvalues of `τ` with the
quotient `1`, `ω` or `ω⁻¹` is zero, the complex span of the Lie algebra contains the traceless
matrices of the first factor extended by zero.

The proof takes the complement, for the trace form, of the kernel of the projection: the two
conjugations act on it as on the traceless matrices of size two.

## Main results

* `WRT.LarsenWang.inl_mem_span_lieSet`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix JonesRep
open scoped Matrix.Norms.L2Operator

/-- The one-parameter groups of a set of unitary elements have skew-adjoint generators. -/
lemma star_eq_neg_of_mem_lieSet {𝔸 : Type*} [NormedRing 𝔸] [StarRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] {H : Set 𝔸}
    (hu : ∀ u ∈ H, star u * u = 1) {X : 𝔸} (hX : X ∈ lieSet H) : star X = -X := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hd := ((hasDerivAt_exp_smul_zero X).star).mul (hasDerivAt_exp_smul_zero X)
  simp only [zero_smul, NormedSpace.exp_zero, star_one, one_mul, mul_one] at hd
  have h1 : (fun s : ℝ => star (NormedSpace.exp (s • X))) * (fun s => NormedSpace.exp (s • X)) =
      fun _ => (1 : 𝔸) := funext fun t => hu _ (hX t)
  exact eq_neg_of_add_eq_zero_left ((h1 ▸ hd).unique (hasDerivAt_const 0 1))

/-- A matrix of size two that commutes with a matrix `Z`, which is no scalar, lies in the span of
`1` and `Z`. -/
lemma exists_eq_smul_one_add_smul {Z A : Matrix (Fin 2) (Fin 2) ℂ} (hZ : ∀ c : ℂ, Z ≠ c • 1)
    (hA : A * Z = Z * A) : ∃ p q : ℂ, A = p • 1 + q • Z := by
  have e00 := congrFun (congrFun hA 0) 0
  have e01 := congrFun (congrFun hA 0) 1
  have e10 := congrFun (congrFun hA 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
  by_cases h01 : Z 0 1 = 0
  · rw [h01] at e00 e01
    by_cases h10 : Z 1 0 = 0
    · rw [h10] at e00 e10
      have hd : Z 0 0 - Z 1 1 ≠ 0 := fun h => hZ (Z 0 0) (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10]
        linear_combination -h)
      have a01 : A 0 1 = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_right hd
        linear_combination -e01
      have a10 : A 1 0 = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_right hd
        linear_combination e10
      refine ⟨A 0 0 - (A 0 0 - A 1 1) / (Z 0 0 - Z 1 1) * Z 0 0,
        (A 0 0 - A 1 1) / (Z 0 0 - Z 1 1), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h01, h10, a01, a10]
      field_simp
      ring
    · have a01 : A 0 1 = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_right h10
        linear_combination e00
      refine ⟨A 0 0 - A 1 0 / Z 1 0 * Z 0 0, A 1 0 / Z 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h01, a01] <;> field_simp
      linear_combination e10
  · refine ⟨A 0 0 - A 0 1 / Z 0 1 * Z 0 0, A 0 1 / Z 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
    · linear_combination -e00
    · linear_combination -e01

/-- For unitary matrices `X`, `Y` of size two that do not commute, `X` not traceless, and a
skew-Hermitian matrix that is no scalar and commutes with `X Y*`, its conjugate by `X` does not
commute with it. -/
lemma mul_conj_ne {X Y Z : Matrix (Fin 2) (Fin 2) ℂ} (hX : star X * X = 1)
    (hY : star Y * Y = 1) (hne : X * Y ≠ Y * X) (hs : X.trace ≠ 0) (hZs : Zᴴ = -Z)
    (hZ : ∀ c : ℂ, Z ≠ c • 1) (hg : (X * star Y) * Z = Z * (X * star Y)) :
    Z * (X * Z * star X) ≠ (X * Z * star X) * Z := by
  have hX' : X * star X = 1 := mul_eq_one_comm.1 hX
  intro hcomm
  obtain ⟨P, hP⟩ : ∃ P, P = Z - (Z.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := ⟨_, rfl⟩
  have hPt : P.trace = 0 := by
    rw [hP, trace_sub, trace_smul, trace_one, smul_eq_mul, Fintype.card_fin]
    push_cast
    ring
  have hPne : ∀ c : ℂ, P ≠ c • 1 := fun c h =>
    hZ (c + Z.trace / 2) (by rw [add_smul, ← h, hP, sub_add_cancel])
  have hgP : (X * star Y) * P = P * (X * star Y) := by
    rw [hP, mul_sub, sub_mul, hg, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  have hcP : (X * P * star X) * P = P * (X * P * star X) := by
    have e : X * P * star X = X * Z * star X - (Z.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hP, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hX']
    rw [e, hP]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, hcomm]
    module
  -- the conjugate is a multiple of `P`
  obtain ⟨p, q, hq⟩ := exists_eq_smul_one_add_smul hPne hcP
  obtain rfl : p = 0 := by
    have h := congrArg Matrix.trace hq
    rw [trace_mul_cycle, hX, one_mul, trace_add, trace_smul, trace_smul, hPt, trace_one] at h
    simpa using h.symm
  rw [zero_smul, zero_add] at hq
  have hXP : X * P = q • (P * X) := by
    rw [← smul_mul_assoc, ← hq, mul_assoc, hX, mul_one]
  by_cases hq1 : q = 1
  · rw [hq1, one_smul] at hXP
    -- then `X`, which is no scalar, commutes with `X Y*`
    obtain ⟨p', q', hgp⟩ := exists_eq_smul_one_add_smul hPne hgP
    have hXg : X * (X * star Y) = X * star Y * X := by
      rw [hgp, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        hXP, mul_one, one_mul]
    have hXu : IsUnit X := ⟨⟨X, star X, hX', hX⟩, rfl⟩
    have hXY : X * star Y = star Y * X := hXu.mul_left_cancel (by rw [hXg, mul_assoc])
    refine hne ?_
    calc X * Y = (Y * star Y) * X * Y := by rw [mul_eq_one_comm.1 hY, one_mul]
      _ = Y * (star Y * X) * Y := by simp only [mul_assoc]
      _ = Y * (X * star Y) * Y := by rw [hXY]
      _ = Y * X := by rw [mul_assoc, mul_assoc, hY, mul_one]
  · have hPX : (P * X).trace = 0 := by
      have h := congrArg Matrix.trace hXP
      rw [trace_mul_comm, trace_smul, smul_eq_mul] at h
      exact (mul_eq_zero.1 (by linear_combination h :
        (1 - q) * (P * X).trace = 0)).resolve_left (sub_ne_zero.2 (Ne.symm hq1))
    have hanti : X * P + P * X = X.trace • P := by
      rw [trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two] at hPX
      rw [trace_fin_two] at hPt
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two,
          trace_fin_two, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one]
      · linear_combination hPX - X 1 1 * hPt
      · linear_combination X 0 1 * hPt
      · linear_combination X 1 0 * hPt
      · linear_combination hPX - X 0 0 * hPt
    rw [hXP, show q • (P * X) + P * X = (q + 1) • (P * X) by module] at hanti
    have hPu : IsUnit P := by
      rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro h0
      have hP2 := mul_self_eq P
      rw [hPt, h0, zero_smul, zero_smul, sub_zero] at hP2
      have hstar : Pᴴ = -P := by
        have h : star (Z.trace / 2) = -(Z.trace / 2) := by
          rw [star_div₀, ← trace_conjTranspose, hZs, trace_neg]
          simp [neg_div]
        rw [hP, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hZs, h]
        module
      refine hPne 0 ?_
      rw [zero_smul, ← CStarRing.star_mul_self_eq_zero_iff, star_eq_conjTranspose, hstar,
        neg_mul, hP2, neg_zero]
    have hXs : (q + 1) • X = X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      hPu.mul_left_cancel (by rw [mul_smul_comm, mul_smul_comm, mul_one, hanti])
    have hq2 : q + 1 ≠ 0 := fun h0 => by
      rw [h0, zero_smul, eq_comm, smul_eq_zero] at hXs
      exact hXs.elim hs one_ne_zero
    have hXc : X = (X.trace / (q + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      smul_right_injective _ hq2 (by simp only [smul_smul, mul_div_cancel₀ _ hq2]; exact hXs)
    exact hne (by rw [hXc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])

variable {ι : Type*} [Fintype ι] {L : ι → ℕ}
  {H : Set (Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ))}
  {τ τ' : Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)}

/-- The Lie algebra has an element whose first factor is skew-adjoint, is no scalar and commutes
with the first factor of `τ τ'*`. -/
lemma exists_mem_lieSet_fst (hcl : IsClosed H) (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hu : ∀ u ∈ H, star u * u = 1) (hτ : τ ∈ H) (hτs : star τ ∈ H) (hτ' : τ' ∈ H)
    (hτs' : star τ' ∈ H)
    (hinf : ∀ μ ν : ℂ, μ + ν = (τ.1 * star τ'.1).trace → μ * ν = (τ.1 * star τ'.1).det →
      ∀ k : ℕ, 0 < k → μ ^ k ≠ ν ^ k) :
    ∃ Z ∈ lieSet H, (∀ c : ℂ, Z.1 ≠ c • 1) ∧
      (τ.1 * star τ'.1) * Z.1 = Z.1 * (τ.1 * star τ'.1) := by
  set g := τ * star τ' with hgdef
  have hg : g ∈ H := hmul _ hτ _ hτs'
  have hone : (1 : _) ∈ H := hu _ hτ ▸ hmul _ hτs _ hτ
  have hpow : ∀ k : ℕ, g ^ k ∈ H := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact hone
    | succ k ih => rw [pow_succ]; exact hmul _ ih _ hg
  have hgs' : g * star g = 1 := by
    have h := hu _ hτs
    have h' := hu _ hτ'
    rw [star_star] at h
    rw [hgdef, star_mul, star_star, mul_assoc, ← mul_assoc (star τ'), h', one_mul, h]
  obtain ⟨s, μ, Q, hQ, hsum, hμ, hgQ⟩ := exists_spectral_of_unitary (hu _ hg) hgs'
  have hg1 : g.1 = τ.1 * star τ'.1 := rfl
  have heig : ∀ j, g.1 * (Q j).1 = μ j • (Q j).1 := fun j => by
    have := congrArg Prod.fst (mul_spectral hQ hgQ j)
    simpa using this
  -- two eigenvalues of the first factor
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, (Q a).1 ≠ 0 ∧ (Q b).1 ≠ 0 ∧ μ a ≠ μ b := by
    by_contra hcon
    push Not at hcon
    have h1 : (∑ j, Q j).1 = 1 := by rw [hsum]; rfl
    rw [Prod.fst_sum] at h1
    obtain ⟨a, ha⟩ : ∃ a, (Q a).1 ≠ 0 := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero fun j _ => h j] at h1
      exact zero_ne_one h1
    have hc : g.1 = μ a • 1 := by
      rw [hgQ, ← h1, Prod.fst_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (Q j).1 = 0
      · simp [hj]
      · rw [Prod.smul_fst, hcon j a hj ha]
    refine hinf (μ a) (μ a) ?_ ?_ 1 one_pos rfl
    · rw [← hg1, hc, trace_smul, trace_one, smul_eq_mul, Fintype.card_fin]
      push_cast
      ring
    · rw [← hg1, hc, det_smul, det_one, Fintype.card_fin, mul_one, pow_two]
  have hroot : ∀ j, (Q j).1 ≠ 0 → μ j ^ 2 - g.1.trace * μ j + g.1.det = 0 := by
    intro j hj
    have h := congrArg (· * (Q j).1) (mul_self_eq g.1)
    simp only [mul_assoc, sub_mul, smul_mul_assoc, one_mul, heig, mul_smul_comm, smul_smul] at h
    refine (smul_eq_zero.1 (?_ : _ • (Q j).1 = 0)).resolve_right hj
    linear_combination (norm := module) h
  have hsum' : μ a + μ b = g.1.trace := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hab) ?_
    linear_combination hroot a ha - hroot b hb
  have hprod : μ a * μ b = g.1.det := by linear_combination μ a * hsum' - hroot a ha
  obtain ⟨w, hw, hne⟩ := exists_mem_lieSet_forall_ne_smul_one
    (AlgHom.fst ℂ (Matrix (Fin 2) (Fin 2) ℂ) (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ))
    hcl hQ hsum hμ hgQ hpow ha hb fun m hm =>
      hinf _ _ (hg1 ▸ hsum') (hg1 ▸ hprod) m hm
  refine ⟨_, hw, hne, ?_⟩
  have hc : g * (∑ j, (w j * Complex.I) • Q j) = (∑ j, (w j * Complex.I) • Q j) * g := by
    rw [hgQ, ← idempotentHom_apply hQ hsum, ← idempotentHom_apply hQ hsum, ← map_mul, ← map_mul,
      mul_comm]
  simpa [← hg1] using congrArg Prod.fst hc

/-- Each traceless matrix of the first factor is the first factor of an element of the complex
span of the brackets in the Lie algebra. -/
lemma exists_mem_span_bracket_fst (hcl : IsClosed H) (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hu : ∀ u ∈ H, star u * u = 1) (hτ : τ ∈ H) (hτs : star τ ∈ H) (hτ' : τ' ∈ H)
    (hτs' : star τ' ∈ H) (hne : τ.1 * τ'.1 ≠ τ'.1 * τ.1) (hs : τ.1.trace ≠ 0)
    (hinf : ∀ μ ν : ℂ, μ + ν = (τ.1 * star τ'.1).trace → μ * ν = (τ.1 * star τ'.1).det →
      ∀ k : ℕ, 0 < k → μ ^ k ≠ ν ^ k)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) :
    ∃ Y ∈ Submodule.span ℂ (Set.image2 (fun P Q => P * Q - Q * P) (lieSet H) (lieSet H)),
      Y.1 = M := by
  obtain ⟨Z, hZ, hZne, hZg⟩ := exists_mem_lieSet_fst hcl hmul hu hτ hτs hτ' hτs' hinf
  have hskew : ∀ X ∈ lieSet H, (X.1)ᴴ = -X.1 := fun X hX => by
    have := congrArg Prod.fst (star_eq_neg_of_mem_lieSet hu hX)
    simpa [star_eq_conjTranspose] using this
  have hconj : τ * Z * star τ ∈ lieSet H := by
    have h := hu _ hτs
    rw [star_star] at h
    exact lieSet_conj_mem hmul hτ hτs h (hu _ hτ) hZ
  have hZZ : Z.1 * (τ * Z * star τ).1 ≠ (τ * Z * star τ).1 * Z.1 :=
    mul_conj_ne (congrArg Prod.fst (hu _ hτ)) (congrArg Prod.fst (hu _ hτ')) hne hs
      (hskew Z hZ) hZne hZg
  -- all traceless skew-Hermitian matrices occur
  have hN : ∀ P : Matrix (Fin 2) (Fin 2) ℂ, Pᴴ = -P → P.trace = 0 →
      P ∈ Prod.fst '' lieSet H := fun P hP hPt =>
    mem_of_bracket_mem_of_card_eq_two (by simp)
      (N := Prod.fst '' lieSet H)
      (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨a + b, lieSet_add_mem hcl hmul ha hb, rfl⟩)
      (by rintro c _ ⟨a, ha, rfl⟩; exact ⟨c • a, lieSet_smul_mem c ha, rfl⟩)
      (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          exact ⟨a * b - b * a, lieSet_bracket_mem hcl hmul ha hb, rfl⟩)
      ⟨Z, hZ, rfl⟩ ⟨_, hconj, rfl⟩ (hskew Z hZ) (hskew _ hconj) hZZ hP hPt
  -- the brackets of three of them span the traceless matrices
  set S := Submodule.span ℂ (Set.image2 (fun P Q => P * Q - Q * P) (lieSet H) (lieSet H))
  have hbr : ∀ P Q : Matrix (Fin 2) (Fin 2) ℂ, Pᴴ = -P → P.trace = 0 → Qᴴ = -Q →
      Q.trace = 0 → P * Q - Q * P ∈ S.map (LinearMap.fst ℂ (Matrix (Fin 2) (Fin 2) ℂ)
        (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)) := fun P Q hP hPt hQ hQt => by
    obtain ⟨a, ha, rfl⟩ := hN P hP hPt
    obtain ⟨b, hb, rfl⟩ := hN Q hQ hQt
    exact ⟨a * b - b * a, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, rfl⟩
  set A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I] with hA
  set B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0] with hB
  set C : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0] with hC
  have As : Aᴴ = -A := by ext i j; fin_cases i <;> fin_cases j <;> simp [hA]
  have Bs : Bᴴ = -B := by ext i j; fin_cases i <;> fin_cases j <;> simp [hB]
  have Cs : Cᴴ = -C := by ext i j; fin_cases i <;> fin_cases j <;> simp [hC]
  have At : A.trace = 0 := by simp [hA, trace_fin_two]
  have Bt : B.trace = 0 := by simp [hB, trace_fin_two]
  have Ct : C.trace = 0 := by simp [hC, trace_fin_two]
  have hdec : M = (-Complex.I * M 0 0 / 2) • (B * C - C * B) +
      ((M 0 1 - M 1 0) / 4) • (C * A - A * C) +
      (-Complex.I * (M 0 1 + M 1 0) / 4) • (A * B - B * A) := by
    have h11 : M 1 1 = -M 0 0 := by rw [trace_fin_two] at hM; linear_combination hM
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA, hB, hC, h11] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  have hmem : M ∈ S.map (LinearMap.fst ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)) := by
    rw [hdec]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (hbr B C Bs Bt Cs Ct))
      (Submodule.smul_mem _ _ (hbr C A Cs Ct As At))) (Submodule.smul_mem _ _ (hbr A B As At Bs Bt))
  obtain ⟨Y, hY, e⟩ := hmem
  exact ⟨Y, hY, e⟩

/-- An element of a product of matrix algebras whose trace against its adjoint vanishes in the sum
over the factors is zero. -/
lemma eq_zero_of_sum_trace_mul_star {Y : Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ}
    (h : ∑ e, (Y e * star (Y e)).trace = 0) : Y = 0 := by
  funext e
  have h' := congrArg Complex.re h
  rw [Complex.re_sum, Complex.zero_re] at h'
  have h0 : ∀ e, 0 ≤ (Y e * star (Y e)).trace.re := fun e => by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [star_eq_conjTranspose, conjTranspose_apply, Complex.star_def, Complex.mul_conj]
    exact Complex.normSq_nonneg _
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => h0 e).1 h' e (Finset.mem_univ e)
  ext i j
  rw [Matrix.trace, Complex.re_sum] at h1
  have h2 : ∀ i, (diag (Y e * star (Y e)) i).re = ∑ k, Complex.normSq (Y e i k) := fun i => by
    rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_eq_conjTranspose, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re]
  simp only [h2] at h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _).1 h1 i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).1 h3 j
      (Finset.mem_univ j))

/-- The traceless matrices of the first factor, extended by zero, lie in the complex span of the
Lie algebra, if no traceless matrix of another factor can follow the conjugations by `τ` and `τ'`
as the traceless matrices of size two do. -/
theorem inl_mem_span_lieSet (hcl : IsClosed H) (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hu : ∀ u ∈ H, star u * u = 1) (hτ : τ ∈ H) (hτs : star τ ∈ H) (hτ' : τ' ∈ H)
    (hτs' : star τ' ∈ H) (hne : τ.1 * τ'.1 ≠ τ'.1 * τ.1)
    {a b : ℂ} (hτ1 : τ.1 = diagonal ![a, b]) (hab : a + b ≠ 0)
    {z : ∀ e, Fin (L e) → ℂ} (hτ2 : ∀ e, τ.2 e = diagonal (z e))
    (hω : (a / b) ^ 2 ≠ 1)
    (hinf : ∀ μ ν : ℂ, μ + ν = (τ.1 * star τ'.1).trace → μ * ν = (τ.1 * star τ'.1).det →
      ∀ k : ℕ, 0 < k → μ ^ k ≠ ν ^ k)
    (hkill : ∀ e, ∀ M : Matrix (Fin (L e)) (Fin (L e)) ℂ, M.trace = 0 →
      M * τ'.2 e = τ'.2 e * M → (∀ i j, M i j ≠ 0 →
        z e i / z e j = 1 ∨ z e i / z e j = a / b ∨ z e i / z e j = b / a) → M = 0)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) :
    ((M, 0) : Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)) ∈
      Submodule.span ℂ (lieSet H) := by
  have htr : τ.1.trace ≠ 0 := by rw [hτ1, trace_diagonal, Fin.sum_univ_two]; simpa using hab
  set S := Submodule.span ℂ (Set.image2 (fun P Q => P * Q - Q * P) (lieSet H) (lieSet H))
  have hskew : ∀ X ∈ lieSet H, star X = -X := fun X hX => star_eq_neg_of_mem_lieSet hu hX
  have hunit : ∀ u ∈ H, star u ∈ H → u * star u = 1 := fun u _ hus => by
    have h := hu _ hus
    rwa [star_star] at h
  have hSstar : ∀ X ∈ S, star X ∈ S := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨P, hP, Q, hQ, rfl⟩ := hx
      refine Submodule.subset_span ⟨Q, hQ, P, hP, ?_⟩
      rw [star_sub, star_mul, star_mul, hskew P hP, hskew Q hQ, neg_mul_neg, neg_mul_neg]
    | zero => rw [star_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [star_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [star_smul]; exact S.smul_mem _ hx
  have hSconj : ∀ u ∈ H, star u ∈ H → ∀ X ∈ S, u * X * star u ∈ S := fun u hu' hus X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨P, hP, Q, hQ, rfl⟩ := hx
      refine Submodule.subset_span ⟨_, lieSet_conj_mem hmul hu' hus (hunit u hu' hus) (hu u hu') hP,
        _, lieSet_conj_mem hmul hu' hus (hunit u hu' hus) (hu u hu') hQ, ?_⟩
      have h : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ),
          u * x * star u * (u * y * star u) = u * (x * y) * star u := fun x y => by
        calc u * x * star u * (u * y * star u) = u * x * (star u * u) * (y * star u) := by
              simp only [mul_assoc]
          _ = u * (x * y) * star u := by rw [hu u hu', mul_one]; simp only [mul_assoc]
      simp only [h, mul_sub, sub_mul]
    | zero => rw [mul_zero, zero_mul]; exact S.zero_mem
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact S.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc]; exact S.smul_mem _ hx
  have hSspan : ∀ X ∈ S, X ∈ Submodule.span ℂ (lieSet H) := fun X hX =>
    Submodule.span_le.2 (fun x hx => by
      obtain ⟨P, hP, Q, hQ, rfl⟩ := hx
      exact Submodule.subset_span (lieSet_bracket_mem hcl hmul hP hQ)) hX
  have hStr : ∀ X ∈ S, ∀ e, (X.2 e).trace = 0 := fun X hX e => by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨P, -, Q, -, rfl⟩ := hx
      show (P.2 e * Q.2 e - Q.2 e * P.2 e).trace = 0
      rw [trace_sub, trace_mul_comm, sub_self]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  -- the kernel of the first factor and its complement for the trace form
  set N := S ⊓ LinearMap.ker (LinearMap.fst ℂ (Matrix (Fin 2) (Fin 2) ℂ)
    (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)) with hN
  let T : (Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)) →ₗ[ℂ]
      Module.Dual ℂ N :=
    LinearMap.mk₂ ℂ (fun Y Z => ∑ e, (Y.2 e * Z.1.2 e).trace)
      (fun x y z => by simp [add_mul, Finset.sum_add_distrib])
      (fun c x z => by simp [Finset.mul_sum])
      (fun x y z => by simp [mul_add, Finset.sum_add_distrib])
      (fun c x z => by simp [Finset.mul_sum])
  have hNmem : ∀ X, X ∈ N ↔ X ∈ S ∧ X.1 = 0 := fun X => Iff.rfl
  have hTinj : ∀ X ∈ N, T X = 0 → X = 0 := fun X hX h => by
    obtain ⟨hXS, hX1⟩ := (hNmem X).1 hX
    have hs : star X ∈ N := (hNmem _).2 ⟨hSstar X hXS, by simp [Prod.fst_star, hX1]⟩
    have h2 := LinearMap.congr_fun h ⟨star X, hs⟩
    exact Prod.ext hX1 (eq_zero_of_sum_trace_mul_star h2)
  have hTsurj : Function.Surjective (T.comp N.subtype) :=
    ((T.comp N.subtype).injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1
      (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx =>
        Subtype.ext (hTinj x x.2 hx)))
  have huniq : ∀ Y ∈ S, ∀ Y' ∈ S, T Y = 0 → T Y' = 0 → Y.1 = Y'.1 → Y = Y' :=
    fun Y hY Y' hY' h h' h1 => sub_eq_zero.1 (hTinj _
      ((hNmem _).2 ⟨S.sub_mem hY hY', by simp [h1]⟩) (by rw [map_sub, h, h', sub_zero]))
  have hlift : ∀ P : Matrix (Fin 2) (Fin 2) ℂ, P.trace = 0 → ∃ Y ∈ S, T Y = 0 ∧ Y.1 = P :=
    fun P hP => by
    obtain ⟨Y, hY, hY1⟩ := exists_mem_span_bracket_fst hcl hmul hu hτ hτs hτ' hτs' hne htr hinf hP
    obtain ⟨X, hX⟩ := hTsurj (T Y)
    obtain ⟨hXS, hX1⟩ := (hNmem _).1 X.2
    refine ⟨Y - X, S.sub_mem hY hXS, ?_, by simp [hX1, hY1]⟩
    rw [map_sub, sub_eq_zero]
    exact hX.symm
  have hconj : ∀ u ∈ H, star u ∈ H → ∀ Y ∈ S, T Y = 0 → T (u * Y * star u) = 0 :=
    fun u hu' hus Y hY h => by
    ext ⟨X, hX⟩
    obtain ⟨hXS, hX1⟩ := (hNmem X).1 hX
    have hXc : star u * X * u ∈ N := (hNmem _).2
      ⟨by simpa using hSconj (star u) hus (by rwa [star_star]) X hXS, by simp [hX1]⟩
    refine Eq.trans ?_ (LinearMap.congr_fun h ⟨star u * X * u, hXc⟩)
    show ∑ e, ((u * Y * star u).2 e * X.2 e).trace = ∑ e, (Y.2 e * (star u * X * u).2 e).trace
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Prod.snd_mul, Prod.snd_star, Pi.mul_apply, Pi.star_apply]
    rw [mul_assoc, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  -- the three eigenvectors of the conjugation by `τ`
  have hb : b ≠ 0 := fun h => by
    have h' : (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℂ).det = 0 := by simp [det_diagonal, h]
    have h2 := congrArg Matrix.det (congrArg Prod.fst (hu _ hτ))
    rw [Prod.fst_mul, det_mul, hτ1, h', mul_zero] at h2
    simp at h2
  have ha : a ≠ 0 := fun h => by
    have h' : (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℂ).det = 0 := by simp [det_diagonal, h]
    have h2 := congrArg Matrix.det (congrArg Prod.fst (hu _ hτ))
    rw [Prod.fst_mul, det_mul, hτ1, h', mul_zero] at h2
    simp at h2
  have hinv : ∀ i, ![star a, star b] i * ![a, b] i = 1 := fun i => by
    have h := congrFun (congrFun (congrArg Prod.fst (hu _ hτ)) i) i
    rw [Prod.fst_mul, Prod.fst_star, hτ1, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, diagonal_apply_eq] at h
    fin_cases i <;> simpa using h
  have hzinv : ∀ e i, star (z e i) * z e i = 1 := fun e i => by
    have h := congrFun (congrFun (congrFun (congrArg Prod.snd (hu _ hτ)) e) i) i
    rw [Prod.snd_mul, Prod.snd_star, Pi.mul_apply, Pi.star_apply, hτ2, star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq] at h
    simpa using h
  have heigen : ∀ (P : Matrix (Fin 2) (Fin 2) ℂ) (ρ : ℂ), τ.1 * P * star τ.1 = ρ • P →
      ∀ Y ∈ S, T Y = 0 → Y.1 = P → ∀ e i j, Y.2 e i j ≠ 0 → z e i / z e j = ρ := by
    intro P ρ hP Y hY hTY hY1 e i j hij
    have h := huniq (τ * Y * star τ) (hSconj τ hτ hτs Y hY) (ρ • Y) (S.smul_mem _ hY)
      (hconj τ hτ hτs Y hY hTY) (by rw [map_smul, hTY, smul_zero])
      (by simp [hY1, hP])
    have h' := congrFun (congrFun (congrFun (congrArg Prod.snd h) e) i) j
    rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_star, Pi.mul_apply, Pi.mul_apply, Pi.star_apply,
      hτ2, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul] at h'
    simp only [Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply] at h'
    rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_left (hzinv e j)]
    exact mul_right_cancel₀ hij (by linear_combination h')
  obtain ⟨Hh, hHS, hHT, hH1⟩ := hlift !![1, 0; 0, -1] (by simp [trace_fin_two])
  obtain ⟨E, hES, hET, hE1⟩ := hlift !![0, 1; 0, 0] (by simp [trace_fin_two])
  obtain ⟨F, hFS, hFT, hF1⟩ := hlift !![0, 0; 1, 0] (by simp [trace_fin_two])
  have hHr := heigen _ 1 (by
    have h0 := hinv 0
    have h1 := hinv 1
    simp at h0 h1
    rw [hτ1, star_eq_conjTranspose, diagonal_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_diagonal, diagonal_mul]
    · linear_combination h0
    · linear_combination h1) Hh hHS hHT hH1
  have hEr := heigen _ (a / b) (by
    have h1 := hinv 1
    simp at h1
    rw [hτ1, star_eq_conjTranspose, diagonal_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_diagonal, diagonal_mul]
    rw [eq_div_iff hb]
    linear_combination a * h1) E hES hET hE1
  have hFr := heigen _ (b / a) (by
    have h0 := hinv 0
    simp at h0
    rw [hτ1, star_eq_conjTranspose, diagonal_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_diagonal, diagonal_mul]
    rw [eq_div_iff ha]
    linear_combination b * h0) F hFS hFT hF1
  -- the element fixed by `τ'`
  set u := τ'.1 0 1 with hu01
  set v := τ'.1 1 0 with hv10
  set c := (τ'.1 0 0 - τ'.1 1 1) / 2 with hc
  set Y := c • Hh + u • E + v • F with hYdef
  have hYS : Y ∈ S := S.add_mem (S.add_mem (S.smul_mem _ hHS) (S.smul_mem _ hES))
    (S.smul_mem _ hFS)
  have hYT : T Y = 0 := by simp [hYdef, hHT, hET, hFT]
  have hY1 : Y.1 = τ'.1 - ((τ'.1 0 0 + τ'.1 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hYdef, hH1, hE1, hF1, hc, hu01, hv10] <;> ring
  have hττ' : τ' * star τ' = 1 := hunit τ' hτ' hτs'
  have hfix : τ' * Y * star τ' = Y := huniq _ (hSconj τ' hτ' hτs' Y hYS) Y hYS
    (hconj τ' hτ' hτs' Y hYS hYT) hYT (by
      have h := congrArg Prod.fst hττ'
      simp only [Prod.fst_mul, Prod.fst_star, Prod.fst_one] at h ⊢
      rw [hY1, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, h, mul_assoc, h, mul_one])
  have hzero : Y.2 = 0 := by
    funext e
    refine hkill e _ (hStr Y hYS e) ?_ fun i j hij => ?_
    · have h := congrArg (fun w => (w * τ').2 e) hfix
      have h1 : τ' * Y * star τ' * τ' = τ' * Y := by rw [mul_assoc, hu τ' hτ', mul_one]
      rw [h1] at h
      exact h.symm
    · rcases (show Hh.2 e i j ≠ 0 ∨ E.2 e i j ≠ 0 ∨ F.2 e i j ≠ 0 by
        by_contra hall
        simp only [not_or, not_not] at hall
        exact hij (by simp [hYdef, hall])) with h | h | h
      exacts [Or.inl (hHr e i j h), Or.inr (Or.inl (hEr e i j h)), Or.inr (Or.inr (hFr e i j h))]
  -- one of the off-diagonal entries of `τ'` is not zero, so both are
  have hn : u ≠ 0 ∧ v ≠ 0 := by
    have hor : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hall
      simp only [not_or, not_not] at hall
      refine hne ?_
      rw [hτ1]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mul_diagonal, diagonal_mul, ← hu01, ← hv10, hall, mul_comm]
    have hτ'1 : star τ'.1 * τ'.1 = 1 := congrArg Prod.fst (hu _ hτ')
    have h1 := congrFun (congrFun hτ'1 0) 0
    have hτ'2 : τ'.1 * star τ'.1 = 1 := mul_eq_one_comm.1 hτ'1
    have h2 := congrFun (congrFun hτ'2 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    simp only [star_eq_conjTranspose, conjTranspose_apply, Complex.star_def, one_apply_eq,
      ← hu01, ← hv10] at h1 h2
    rw [mul_comm ((starRingEnd ℂ) _), mul_comm ((starRingEnd ℂ) v), Complex.mul_conj,
      Complex.mul_conj] at h1
    rw [Complex.mul_conj, Complex.mul_conj] at h2
    have h3 : (Complex.normSq u : ℂ) = Complex.normSq v := by linear_combination h2 - h1
    rw [Complex.ofReal_inj] at h3
    have hiff : u = 0 ↔ v = 0 := by
      rw [← Complex.normSq_eq_zero (z := u), ← Complex.normSq_eq_zero (z := v), h3]
    tauto
  -- the eigenvectors for `ω` and `ω⁻¹` vanish outside the first factor
  have hba : b / a = (a / b)⁻¹ := (inv_div a b).symm
  have hne1 : a / b ≠ 1 := fun h => hω (by rw [h, one_pow])
  have hne2 : a / b ≠ b / a := fun h => hω (by
    rw [pow_two]
    nth_rewrite 2 [h]
    field_simp)
  have hne3 : b / a ≠ 1 := fun h => hne1 (by rw [hba, inv_eq_one] at h; exact h)
  have hY2 : ∀ e i j, c * Hh.2 e i j + u * E.2 e i j + v * F.2 e i j = 0 := fun e i j => by
    have h := congrFun (congrFun (congrFun hzero e) i) j
    simpa [hYdef] using h
  have hE2 : E.2 = 0 := by
    funext e; ext i j
    by_contra h
    have h' := hY2 e i j
    have hH0 : Hh.2 e i j = 0 := by_contra fun h0 => hne1 ((hEr e i j h).symm.trans (hHr e i j h0))
    have hF0 : F.2 e i j = 0 := by_contra fun h0 => hne2 ((hEr e i j h).symm.trans (hFr e i j h0))
    rw [hH0, hF0, mul_zero, mul_zero, zero_add, add_zero] at h'
    exact h ((mul_eq_zero.1 h').resolve_left hn.1)
  have hF2 : F.2 = 0 := by
    funext e; ext i j
    by_contra h
    have h' := hY2 e i j
    have hH0 : Hh.2 e i j = 0 := by_contra fun h0 => hne3 ((hFr e i j h).symm.trans (hHr e i j h0))
    have hE0 : E.2 e i j = 0 := by_contra fun h0 => hne2 ((hEr e i j h0).symm.trans (hFr e i j h))
    rw [hH0, hE0, mul_zero, mul_zero, zero_add, zero_add] at h'
    exact h ((mul_eq_zero.1 h').resolve_left hn.2)
  have hEL := hSspan E hES
  have hFL := hSspan F hFS
  have hbrk : E * F - F * E ∈ Submodule.span ℂ (lieSet H) := by
    refine Submodule.span_induction (p := fun x _ => x * F - F * x ∈ Submodule.span ℂ (lieSet H))
      (fun x hx => ?_) (by simp) (fun x y _ _ hx hy => ?_) (fun r x _ hx => ?_) hEL
    · refine Submodule.span_induction (p := fun y _ => x * y - y * x ∈ Submodule.span ℂ (lieSet H))
        (fun y hy => Submodule.subset_span (lieSet_bracket_mem hcl hmul hx hy)) (by simp)
        (fun y y' _ _ h h' => ?_) (fun r y _ h => ?_) hFL
      · convert add_mem h h' using 1; noncomm_ring
      · convert Submodule.smul_mem _ r h using 1
        rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    · convert add_mem hx hy using 1; noncomm_ring
    · convert Submodule.smul_mem _ r hx using 1
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  have hdec : ((M, 0) : Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)) =
      M 0 0 • (E * F - F * E) + M 0 1 • E + M 1 0 • F := by
    refine Prod.ext ?_ ?_
    · have h11 : M 1 1 = -M 0 0 := by rw [trace_fin_two] at hM; linear_combination hM
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hE1, hF1, h11]
    · simp [hE2, hF2]
  rw [hdec]
  exact add_mem (add_mem (Submodule.smul_mem _ _ hbrk) (Submodule.smul_mem _ _ hEL))
    (Submodule.smul_mem _ _ hFL)

end WRT.LarsenWang
