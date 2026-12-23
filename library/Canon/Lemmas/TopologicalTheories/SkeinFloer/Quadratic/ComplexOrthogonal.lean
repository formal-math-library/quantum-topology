/-
The two path components of the complex orthogonal group.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Separation.Connected

/-!
# Components of the complex orthogonal group

The changes of coordinates that keep a sum of squares on `ℂⁿ` are the matrices `P` with
`Pᵀ * P = 1`. Those of determinant one are joined to the identity by Cayley's transform, after a
diagonal sign matrix has moved the eigenvalue `-1` away; those of determinant minus one are joined
to any one reflection.

## Main results

* `FarTopology.SkeinFloer.exists_sign_det_add_ne_zero`: a sign matrix avoiding the eigenvalue.
* `FarTopology.SkeinFloer.joinedIn_one_of_det_eq_one`: the identity component.
* `FarTopology.SkeinFloer.joinedIn_reflection_of_det_eq_neg_one`: the other component.
-/

open Matrix Set

open scoped Matrix

namespace FarTopology.SkeinFloer

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complex matrices that preserve the sum of squares. -/
def complexOrthogonalSet (n : Type*) [Fintype n] [DecidableEq n] : Set (Matrix n n ℂ) :=
  {P | Pᵀ * P = 1}

/-- Products of orthogonal matrices are orthogonal. -/
theorem mul_mem_complexOrthogonalSet {P Q : Matrix n n ℂ} (hP : P ∈ complexOrthogonalSet n)
    (hQ : Q ∈ complexOrthogonalSet n) : P * Q ∈ complexOrthogonalSet n := by
  change (P * Q)ᵀ * (P * Q) = 1
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, show Pᵀ * P = 1 from hP,
    Matrix.one_mul]
  exact hQ

/-- The identity is orthogonal. -/
theorem one_mem_complexOrthogonalSet : (1 : Matrix n n ℂ) ∈ complexOrthogonalSet n := by
  simp [complexOrthogonalSet]

/-- Joins multiply. -/
theorem joinedIn_complexOrthogonalSet_mul {P P' Q Q' : Matrix n n ℂ}
    (h : JoinedIn (complexOrthogonalSet n) P P') (h' : JoinedIn (complexOrthogonalSet n) Q Q') :
    JoinedIn (complexOrthogonalSet n) (P * Q) (P' * Q') :=
  ⟨{  toFun := fun t => h.somePath t * h'.somePath t
      continuous_toFun := h.somePath.continuous.mul h'.somePath.continuous
      source' := by simp
      target' := by simp },
    fun t => mul_mem_complexOrthogonalSet (h.somePath_mem t) (h'.somePath_mem t)⟩

/-- For every matrix some diagonal sign matrix keeps the sum nonsingular. -/
theorem exists_sign_det_add_ne_zero (A : Matrix n n ℂ) :
    ∃ s : n → ℂ, (∀ i, s i = 1 ∨ s i = -1) ∧ (diagonal s + A).det ≠ 0 := by
  by_contra h
  push Not at h
  -- rows may be replaced one at a time by rows of the identity
  have key : ∀ (T : Finset n) (B : Matrix n n ℂ), (∀ s : n → ℂ, (∀ i, s i = 1 ∨ s i = -1) →
      (diagonal (fun i => if i ∈ T then s i else 0) + B).det = 0) →
      (Matrix.of fun i => if i ∈ T then (1 : Matrix n n ℂ) i else B i).det = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro B hB
      have h0 := hB (fun _ => 1) fun _ => Or.inl rfl
      simp only [Finset.notMem_empty, if_false, diagonal_zero, zero_add] at h0 ⊢
      exact h0
    | insert a T ha ih =>
      intro B hB
      have hrow : ∀ s : n → ℂ, (∀ i, s i = 1 ∨ s i = -1) →
          (diagonal (fun i => if i ∈ T then s i else 0) +
            B.updateRow a ((1 : Matrix n n ℂ) a)).det = 0 := by
        intro s hs
        set C := diagonal (fun i => if i ∈ T then s i else 0) + B with hC
        have h1 : ∀ e : ℂ, (e = 1 ∨ e = -1) →
            (C.updateRow a (B a + e • (1 : Matrix n n ℂ) a)).det = 0 := by
          intro e he
          rw [← hB (Function.update s a e) fun i => by
            rcases eq_or_ne i a with rfl | hi
            · simpa using he
            · rw [Function.update_of_ne hi]; exact hs i]
          congr 1
          ext i j
          rcases eq_or_ne i a with rfl | hi
          · simp [C, ha, Matrix.one_apply, diagonal_apply]
            ring
          · simp [C, hi, diagonal_apply]
        have hp := h1 1 (Or.inl rfl)
        have hm := h1 (-1) (Or.inr rfl)
        rw [det_updateRow_add, det_updateRow_smul] at hp hm
        have hz : (C.updateRow a ((1 : Matrix n n ℂ) a)).det = 0 := by
          linear_combination hp / 2 - hm / 2
        refine (congrArg Matrix.det ?_).trans hz
        ext i j
        rcases eq_or_ne i a with rfl | hi
        · simp [C, ha, diagonal_apply]
        · simp [C, hi]
      rw [← ih _ hrow]
      congr 1
      ext i j
      rcases eq_or_ne i a with rfl | hi
      · simp [ha]
      · simp [hi]
  have h1 := key Finset.univ A fun s hs => by simpa using h s hs
  simp [show (Matrix.of fun i => (1 : Matrix n n ℂ) i) = 1 from rfl] at h1

/-- An orthogonal matrix without eigenvalue `-1` is joined to the identity. -/
theorem joinedIn_one_of_det_one_add_ne_zero {Q : Matrix n n ℂ} (hQ : Q ∈ complexOrthogonalSet n)
    (hdet : (1 + Q).det ≠ 0) : JoinedIn (complexOrthogonalSet n) 1 Q := by
  have hQ' : Qᵀ * Q = 1 := hQ
  have hu : IsUnit (1 + Q).det := isUnit_iff_ne_zero.2 hdet
  set K := (1 - Q) * (1 + Q)⁻¹ with hK
  have hKT : Kᵀ = -K := by
    have h1 : (1 + Qᵀ) * (1 - Q) = -((1 - Qᵀ) * (1 + Q)) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, hQ']
      abel
    have huT : IsUnit (1 + Qᵀ).det := by
      rwa [← transpose_one, ← transpose_add, det_transpose]
    rw [hK, transpose_mul, transpose_nonsing_inv, transpose_add, transpose_sub, transpose_one]
    calc (1 + Qᵀ)⁻¹ * (1 - Qᵀ)
        = (1 + Qᵀ)⁻¹ * ((1 - Qᵀ) * (1 + Q)) * (1 + Q)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc (1 - Qᵀ), mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = (1 + Qᵀ)⁻¹ * (-((1 + Qᵀ) * (1 - Q))) * (1 + Q)⁻¹ := by rw [h1, neg_neg]
      _ = -((1 - Q) * (1 + Q)⁻¹) := by
          rw [Matrix.mul_neg, ← Matrix.mul_assoc, nonsing_inv_mul _ huT, Matrix.one_mul,
            Matrix.neg_mul]
  let p : Polynomial ℂ := (1 + (Polynomial.X : Polynomial ℂ) • K.map Polynomial.C).det
  have hp : ∀ t, p.eval t = (1 + t • K).det := fun t => by
    change Polynomial.evalRingHom t p = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite (Polynomial.eval t)]
    ring
  have hp0 : p.eval 0 = 1 := by rw [hp]; simp
  have hT : {t : ℂ | (1 + t • K).det ≠ 0} = {t | p.IsRoot t}ᶜ := by
    ext t
    simp [Polynomial.IsRoot, hp]
  have hconn : IsPathConnected {t : ℂ | (1 + t • K).det ≠ 0} := by
    rw [hT]
    refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_ ?_
    · rw [Complex.rank_real_complex]
      exact_mod_cast one_lt_two
    · exact (Polynomial.finite_setOfPred_isRoot fun h0 => by simp [h0] at hp0).countable
  have h1K : (1 + K) = (2 : ℂ) • (1 + Q)⁻¹ := by
    calc 1 + K = (1 + Q) * (1 + Q)⁻¹ + (1 - Q) * (1 + Q)⁻¹ := by rw [mul_nonsing_inv _ hu, hK]
      _ = _ := by
        rw [← Matrix.add_mul, show (1 + Q) + (1 - Q) = (2 : ℂ) • (1 : Matrix n n ℂ) by
          rw [two_smul]; abel, Matrix.smul_mul, Matrix.one_mul]
  have h2K : (1 - K) = Q * (1 + K) := by
    calc 1 - K = (1 + Q) * (1 + Q)⁻¹ - (1 - Q) * (1 + Q)⁻¹ := by rw [mul_nonsing_inv _ hu, hK]
      _ = _ := by
        rw [← Matrix.sub_mul, h1K, show (1 + Q) - (1 - Q) = Q + Q by abel, Matrix.mul_smul,
          ← Matrix.smul_mul, two_smul]
  have huK : IsUnit (1 + K).det := by
    rw [h1K, det_smul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.2 (by simp [hdet])
  let γ : ℂ → Matrix n n ℂ := fun t => (1 - t • K) * (1 + t • K)⁻¹
  have hγ : ContinuousOn γ {t : ℂ | (1 + t • K).det ≠ 0} := by
    refine (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn.mul ?_
    refine continuousOn_of_forall_continuousAt fun t ht => ?_
    refine (continuousAt_matrix_inv _ ?_).comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ht
  have hmem : γ '' {t : ℂ | (1 + t • K).det ≠ 0} ⊆ complexOrthogonalSet n := by
    rintro _ ⟨t, ht, rfl⟩
    have hut : IsUnit (1 + t • K).det := isUnit_iff_ne_zero.2 ht
    have hut' : IsUnit (1 - t • K).det := by
      rw [show (1 - t • K) = (1 + t • K)ᵀ by
        rw [transpose_add, transpose_one, transpose_smul, hKT, smul_neg, sub_eq_add_neg],
        det_transpose]
      exact hut
    have hc : (1 + t • K) * (1 - t • K) = (1 - t • K) * (1 + t • K) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one]
      abel
    change ((1 - t • K) * (1 + t • K)⁻¹)ᵀ * ((1 - t • K) * (1 + t • K)⁻¹) = 1
    rw [transpose_mul, transpose_nonsing_inv, transpose_add, transpose_sub, transpose_one,
      transpose_smul, hKT, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    calc (1 - t • K)⁻¹ * (1 + t • K) * ((1 - t • K) * (1 + t • K)⁻¹)
        = (1 - t • K)⁻¹ * ((1 + t • K) * (1 - t • K)) * (1 + t • K)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hc, ← Matrix.mul_assoc, nonsing_inv_mul _ hut', Matrix.one_mul,
            mul_nonsing_inv _ hut]
  have h0 : γ 0 = 1 := by simp [γ]
  have h1 : γ 1 = Q := by
    simp only [γ, one_smul, h2K, Matrix.mul_assoc, mul_nonsing_inv _ huK, Matrix.mul_one]
  have hj := ((hconn.image' hγ).joinedIn _ ⟨0, by simp, h0⟩ _
    ⟨1, by simpa using huK.ne_zero, h1⟩).mono hmem
  exact hj

/-- A diagonal sign matrix with two signs changed is joined to the identity. -/
theorem joinedIn_one_pairSign {a b : n} (hab : a ≠ b) :
    JoinedIn (complexOrthogonalSet n) 1
      (diagonal fun i => if i = a ∨ i = b then -1 else 1) := by
  set E₀ : Matrix n n ℂ := single a a 1 + single b b 1 with hPi
  set K : Matrix n n ℂ := single b a 1 - single a b 1 with hK
  have hKK : K * K = -E₀ := by
    simp [hK, hPi, Matrix.sub_mul, Matrix.mul_sub, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hab, single_mul_single_of_ne _ _ _ _ hab.symm]
    abel
  have hKP : K * E₀ = K := by
    simp [hK, hPi, Matrix.sub_mul, Matrix.mul_add, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hab, single_mul_single_of_ne _ _ _ _ hab.symm]
    abel
  have hPK : E₀ * K = K := by
    simp [hK, hPi, Matrix.add_mul, Matrix.mul_sub, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hab, single_mul_single_of_ne _ _ _ _ hab.symm]
  have hPP : E₀ * E₀ = E₀ := by
    simp [hPi, Matrix.add_mul, Matrix.mul_add, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hab, single_mul_single_of_ne _ _ _ _ hab.symm]
  set J : Matrix n n ℂ := 1 - E₀ + K with hJ
  have hJT : Jᵀ = 1 - E₀ - K := by
    simp [hJ, hK, hPi, transpose_single]
    abel
  have hJmem : J ∈ complexOrthogonalSet n := by
    change Jᵀ * J = 1
    rw [hJT, hJ]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      hKK, hKP, hPK, hPP]
    abel
  have hinv : (1 + J) * ((1 / 2 : ℂ) • (1 - K)) = 1 := by
    rw [Matrix.mul_smul, hJ]
    have : (1 + (1 - E₀ + K)) * (1 - K) = (2 : ℂ) • (1 : Matrix n n ℂ) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        hKK, hPK]
      rw [two_smul]
      abel
    rw [this, smul_smul]
    norm_num
  have hj := joinedIn_one_of_det_one_add_ne_zero hJmem
    (Matrix.isUnit_det_of_right_inverse hinv).ne_zero
  have hjj := joinedIn_complexOrthogonalSet_mul hj hj
  rw [Matrix.one_mul] at hjj
  have hD : J * J = diagonal fun i => if i = a ∨ i = b then -1 else 1 := by
    have h2 : J * J = 1 - E₀ - E₀ := by
      rw [hJ]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, hKK, hKP, hPK, hPP]
      abel
    rw [h2, hPi]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne i a with rfl | hia
      · simp [hab, hab.symm, single]
      · rcases eq_or_ne i b with rfl | hib
        · simp [hab, hab.symm, single]
        · simp [hia, hib, Ne.symm hia, Ne.symm hib]
    · simp [hij, single]
      grind
  rwa [hD] at hjj

/-- A diagonal sign matrix of determinant one is joined to the identity. -/
theorem joinedIn_one_diagonal_sign (s : n → ℂ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hprod : ∏ i, s i = 1) : JoinedIn (complexOrthogonalSet n) 1 (diagonal s) := by
  induction hk : (Finset.univ.filter fun i => s i = -1).card using Nat.strong_induction_on
    generalizing s with
  | _ k ih =>
    by_cases h0 : ∀ i, s i = 1
    · rw [show s = fun _ => 1 from funext h0, diagonal_one]
      exact JoinedIn.refl one_mem_complexOrthogonalSet
    push Not at h0
    obtain ⟨a, ha⟩ := h0
    have ha' : s a = -1 := (hs a).resolve_left ha
    obtain ⟨b, hb, hb'⟩ : ∃ b, b ≠ a ∧ s b = -1 := by
      by_contra hb
      push Not at hb
      rw [Fintype.prod_eq_single a fun i hi => (hs i).resolve_right (hb i hi), ha'] at hprod
      norm_num at hprod
    set p : n → ℂ := fun i => if i = a ∨ i = b then -1 else 1 with hp
    have hps : ∀ i, p i * s i = 1 ∨ p i * s i = -1 := fun i => by
      rcases hs i with h | h <;> by_cases hi : i = a ∨ i = b <;> simp [hp, h, hi]
    have hprod' : ∏ i, p i * s i = 1 := by
      rw [Finset.prod_mul_distrib, hprod, mul_one,
        Fintype.prod_eq_mul a b hb.symm fun i hi => by simp [hp, hi.1, hi.2]]
      simp [hp]
    have hlt : (Finset.univ.filter fun i => p i * s i = -1).card < k := by
      rw [← hk]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨a, ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_cases h : i = a ∨ i = b
        · rcases h with rfl | rfl <;> assumption
        · simpa [hp, h] using hi
      · simpa using ha'
      · simp [hp, ha']
        norm_num
    have h := joinedIn_complexOrthogonalSet_mul (joinedIn_one_pairSign hb.symm)
      (ih _ hlt (fun i => p i * s i) hps hprod' rfl)
    rw [Matrix.one_mul, diagonal_mul_diagonal] at h
    have hss : (fun i => p i * (p i * s i)) = s := funext fun i => by
      rw [← mul_assoc, show p i * p i = 1 by simp only [hp]; split_ifs <;> norm_num, one_mul]
    rwa [hss] at h

/-- **The identity component.** An orthogonal matrix of determinant one is joined to the
identity. -/
theorem joinedIn_one_of_det_eq_one {P : Matrix n n ℂ} (hP : P ∈ complexOrthogonalSet n)
    (hdet : P.det = 1) : JoinedIn (complexOrthogonalSet n) 1 P := by
  obtain ⟨s, hs, hne⟩ := exists_sign_det_add_ne_zero P
  have hss : ∀ i, s i * s i = 1 := fun i => by rcases hs i with h | h <;> rw [h] <;> norm_num
  have hD : diagonal s * diagonal s = (1 : Matrix n n ℂ) := by
    rw [diagonal_mul_diagonal, funext hss, diagonal_one]
  have hDmem : diagonal s ∈ complexOrthogonalSet n := by
    change (diagonal s)ᵀ * diagonal s = 1
    rw [diagonal_transpose, hD]
  set Q := diagonal s * P with hQ
  have hQdet : (1 + Q).det ≠ 0 := by
    rw [hQ, ← hD, ← Matrix.mul_add, det_mul]
    refine mul_ne_zero ?_ hne
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ h => by simpa [h] using hss i
  have hj := joinedIn_one_of_det_one_add_ne_zero (mul_mem_complexOrthogonalSet hDmem hP) hQdet
  have hQ1 : Q.det = 1 := by
    -- the determinant is locally constant along the join
    have hsq : ∀ R ∈ complexOrthogonalSet n, R.det = 1 ∨ R.det = -1 := fun R hR => by
      have h := congrArg Matrix.det (show Rᵀ * R = 1 from hR)
      rw [det_mul, det_transpose, det_one] at h
      exact mul_self_eq_one_iff.1 h
    have hpre : IsPreconnected (range fun t => (hj.somePath t).det) :=
      isPreconnected_range hj.somePath.continuous.matrix_det
    have hfin : (range fun t => (hj.somePath t).det).Finite :=
      ((Set.finite_singleton (-1 : ℂ)).insert 1).subset (by
        rintro _ ⟨t, rfl⟩
        rcases hsq _ (hj.somePath_mem t) with h | h <;> simp [h])
    have hsub := Set.not_nontrivial_iff.1 fun h => IsPreconnected.infinite_of_nontrivial hpre h hfin
    simpa [hQ] using (hsub ⟨1, rfl⟩ ⟨0, rfl⟩)
  have hprod : ∏ i, s i = 1 := by
    rw [hQ, det_mul, det_diagonal, hdet, mul_one] at hQ1
    exact hQ1
  have h := joinedIn_complexOrthogonalSet_mul (joinedIn_one_diagonal_sign s hs hprod) hj
  rwa [Matrix.one_mul, ← Matrix.mul_assoc, hD, Matrix.one_mul] at h

/-- **The other component.** An orthogonal matrix of determinant minus one is joined to any
orthogonal matrix of determinant minus one whose square is the identity. -/
theorem joinedIn_reflection_of_det_eq_neg_one {P R : Matrix n n ℂ}
    (hP : P ∈ complexOrthogonalSet n) (hR : R ∈ complexOrthogonalSet n) (hR2 : R * R = 1)
    (hdetR : R.det = -1) (hdet : P.det = -1) : JoinedIn (complexOrthogonalSet n) R P := by
  have h := joinedIn_complexOrthogonalSet_mul (JoinedIn.refl hR)
    (joinedIn_one_of_det_eq_one (mul_mem_complexOrthogonalSet hR hP)
      (by rw [det_mul, hdetR, hdet]; norm_num))
  rwa [Matrix.mul_one, ← Matrix.mul_assoc, hR2, Matrix.one_mul] at h

end FarTopology.SkeinFloer
