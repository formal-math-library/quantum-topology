/-
The block generators of the two-coloured Fuss–Catalan algebras satisfy the relations that the
homomorphisms onto the algebras of Jones projections need.
-/
import Canon.Lemmas.Subfactor.Intermediate.FussCatalanHom
import Canon.Lemmas.TemperleyLieb.FussCatalan.BlockGenerators

/-!
# The relations of the block generators

With loop values `b` and `a` the normalised diagrams `normE`, `normF` form a Fuss–Catalan family,
the normalised closure trace is a Markov trace for it, and the reflection and the inclusions fix
it. All of this is read off from the colour matrices of the diagrams.

## Main results

* `Subfactor.Intermediate.blockRelations_of_generate`: the relations, for generating families.
-/

namespace Subfactor

namespace Intermediate

open TemperleyLiebB TemperleyLiebB.FussCatalan TemperleyLiebB.ArcMatrix
  TemperleyLiebB.FussCatalan.ColourModel

variable {a b : ℝ} {n : ℕ}

/-- The colour of the one-arc generator of index `j`. -/
theorem isInvolved_one_iff (j : ℕ) (i : Fin 2) :
    IsInvolved (j + 1) 1 i ↔ i = if Even j then 1 else 0 := by
  have h : colour 2 ((j + 1) * 2) = if Even j then 1 else 0 := by
    apply Fin.ext
    by_cases hj : Even j
    · rw [if_pos hj, colour_of_odd 2
          (by rw [Nat.mul_div_cancel _ two_pos]; simp [parity_simps, hj]),
        Nat.mul_mod_left]
      rfl
    · rw [if_neg hj, colour_of_even 2
          (by rw [Nat.mul_div_cancel _ two_pos]; simp [parity_simps, hj]),
        Nat.mul_mod_left]
      rfl
  constructor
  · rintro ⟨s, hs, hc⟩
    obtain rfl : s = 0 := by omega
    rwa [add_zero, h, eq_comm] at hc
  · intro hi
    exact ⟨0, one_pos, by rw [add_zero, h, hi]⟩

/-- Both colours take part in the two-arc generators. -/
theorem isInvolved_two (j : ℕ) (i : Fin 2) : IsInvolved (j + 1) 2 i :=
  exists_colour_eq i (j + 1)

/-- The matrix of a two-arc generator. -/
theorem genMat_two (n j : ℕ) (i : Fin 2) : genMat n (j + 1) 2 i = arcMat n j := by
  unfold genMat
  rw [if_pos (isInvolved_two j i)]
  rfl

/-- The matrix of a one-arc generator. -/
theorem genMat_one (n j : ℕ) (i : Fin 2) :
    genMat n (j + 1) 1 i = if i = (if Even j then 1 else 0) then arcMat n j else 1 := by
  classical
  unfold genMat
  exact if_congr (isInvolved_one_iff j i) rfl rfl

/-- The loop value of the colour that the one-arc generator `j` has, and of the other colour. -/
theorem prod_pow_indicator (j : ℕ) :
    (∏ i, (![(b : ℂ), (a : ℂ)] i) ^ (if i = (if Even j then 1 else 0) then 1 else 0)) =
        ((if Odd (j + 1) then a else b : ℝ) : ℂ) ∧
      (∏ i, (![(b : ℂ), (a : ℂ)] i) ^ (if i = (if Even j then 1 else 0) then 0 else 1)) =
        ((if Odd (j + 1) then b else a : ℝ) : ℂ) := by
  by_cases hj : Even j <;> simp [hj, Fin.prod_univ_two, parity_simps]

/-- The product of the loop values. -/
theorem prod_loop : (∏ i, ![(b : ℂ), (a : ℂ)] i) = ((a * b : ℝ) : ℂ) := by
  rw [Fin.prod_univ_two, Complex.ofReal_mul, mul_comm]
  rfl

/-- The diagrams behind the normalised generators. -/
theorem exists_normGen_eq (a b : ℝ) {n j : ℕ} (hj : j + 1 < n) :
    ∃ GE GF : ColouredDiagram (colour 2) (n * 2) (n * 2),
      normE a b n j = ((a * b : ℝ) : ℂ)⁻¹ • FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n GE ∧
      normF a b n j = ((if Odd (j + 1) then a else b : ℝ) : ℂ)⁻¹ •
        FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n GF ∧
      GE.1.flip = GE.1 ∧ GF.1.flip = GF.1 ∧
      (∀ i : Fin 2, mat i n n GE.1 = arcMat n j) ∧
      ∀ i : Fin 2, mat i n n GF.1 = if i = (if Even j then 1 else 0) then arcMat n j else 1 := by
  obtain ⟨GE, h1, h2, h3⟩ := exists_blockGen_eq_basis ![(b : ℂ), (a : ℂ)] j.succ_pos hj (le_refl 2)
  obtain ⟨GF, g1, g2, g3⟩ := exists_blockGen_eq_basis ![(b : ℂ), (a : ℂ)] j.succ_pos hj one_le_two
  exact ⟨GE, GF, by rw [normE, dif_pos hj, h1], by rw [normF, dif_pos hj, g1], h2, g2,
    fun i => (h3 i).trans (genMat_two n j i), fun i => (g3 i).trans (genMat_one n j i)⟩

/-- Scalars that relate the loop values of the two one-arc generators next to each other. -/
theorem loop_succ (j : ℕ) :
    (if Odd (j + 1 + 1) then a else b) = if Odd (j + 1) then b else a := by
  by_cases hj : Even j <;> simp [parity_simps, hj]

/-- The constant of the one-arc generator is its loop value squared inverse. -/
theorem blockRho_eq (j : ℕ) :
    blockRho a b j = (((if Odd (j + 1) then a else b : ℝ) : ℂ) ^ 2)⁻¹ := by
  by_cases hj : Even j <;> simp [blockRho, hj, parity_simps]

variable (ha : 0 < a) (hb : 0 < b)
include ha hb

/-- The loop values are not zero. -/
theorem loop_ne_zero (j : ℕ) :
    ((if Odd (j + 1) then a else b : ℝ) : ℂ) ≠ 0 ∧ ((if Odd (j + 1) then b else a : ℝ) : ℂ) ≠ 0 ∧
      ((a * b : ℝ) : ℂ) = ((if Odd (j + 1) then a else b : ℝ) : ℂ) *
        ((if Odd (j + 1) then b else a : ℝ) : ℂ) := by
  refine ⟨Complex.ofReal_ne_zero.2 ?_, Complex.ofReal_ne_zero.2 ?_, ?_⟩
  · split_ifs <;> positivity
  · split_ifs <;> positivity
  · split_ifs <;> push_cast <;> ring

/-- **The family.** The normalised generators satisfy the relations. -/
theorem isFamily_norm (n : ℕ) :
    FussCatalanWords.IsFamily ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) (blockRho a b) (n - 1)
      (normE a b n) (normF a b n) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun i j hij hj g hg => ?_⟩
  all_goals
    obtain ⟨GE, GF, hE, hF, -, -, mE, mF⟩ := exists_normGen_eq a b (n := n) (j := j) (by omega)
    obtain ⟨hc, hc', hδ⟩ := loop_ne_zero ha hb j
  · rw [hE, smul_mul_smul_comm, basis_mul_basis_of_mat (e := fun _ => 1) (D := GE) fun i => by
      rw [mE i, pow_one, arcMat_mul_self (by omega : j + 1 < n)]; norm_num]
    simp only [pow_one, prod_loop, smul_smul, hδ]
    congr 1
    field_simp
  · rw [hF, smul_mul_smul_comm, basis_mul_basis_of_mat
      (e := fun i => if i = (if Even j then 1 else 0) then 1 else 0) (D := GF) fun i => by
      rw [mF i]; by_cases hi : i = (if Even j then 1 else 0)
      · rw [if_pos hi, if_pos hi, pow_one, arcMat_mul_self (by omega : j + 1 < n)]; norm_num
      · rw [if_neg hi, if_neg hi, pow_zero, one_smul, mul_one]]
    rw [(prod_pow_indicator j).1, smul_smul]
    congr 1
    field_simp
  · rw [hE, hF, smul_mul_smul_comm, basis_mul_basis_of_mat
      (e := fun i => if i = (if Even j then 1 else 0) then 1 else 0) (D := GE) fun i => by
      rw [mE i, mF i]; by_cases hi : i = (if Even j then 1 else 0)
      · rw [if_pos hi, if_pos hi, pow_one, arcMat_mul_self (by omega : j + 1 < n)]; norm_num
      · rw [if_neg hi, if_neg hi, pow_zero, one_smul, mul_one]]
    rw [(prod_pow_indicator j).1, smul_smul]
    congr 1
    field_simp
  · rw [hE, hF, smul_mul_smul_comm, basis_mul_basis_of_mat
      (e := fun i => if i = (if Even j then 1 else 0) then 1 else 0) (D := GE) fun i => by
      rw [mE i, mF i]; by_cases hi : i = (if Even j then 1 else 0)
      · rw [if_pos hi, if_pos hi, pow_one, arcMat_mul_self (by omega : j + 1 < n)]; norm_num
      · rw [if_neg hi, if_neg hi, pow_zero, one_smul, one_mul]]
    rw [(prod_pow_indicator j).1, smul_smul]
    congr 1
    field_simp
  · obtain ⟨GE', GF', hE', -, -, -, mE', -⟩ :=
      exists_normGen_eq a b (n := n) (j := j + 1) (by omega)
    rw [hE, hE', smul_mul_smul_comm, smul_mul_smul_comm, basis_mul_basis_mul_basis_of_mat
      (e := fun _ => 0) (D := GE') fun i => by
      rw [mE i, mE' i, pow_zero, one_smul, arcMat_braid (by omega : j + 2 < n)]]
    simp only [pow_zero, Finset.prod_const_one, smul_smul, mul_one, hδ]
    congr 1
    push_cast [hδ]
    field_simp
  · obtain ⟨GE', GF', hE', -, -, -, mE', -⟩ :=
      exists_normGen_eq a b (n := n) (j := j + 1) (by omega)
    rw [hF, hE', smul_mul_smul_comm, smul_mul_smul_comm, basis_mul_basis_mul_basis_of_mat
      (e := fun i => if i = (if Even j then 1 else 0) then 0 else 1) (D := GE') fun i => by
      rw [mF i, mE' i]; by_cases hi : i = (if Even j then 1 else 0)
      · rw [if_pos hi, if_pos hi, pow_zero, one_smul, arcMat_braid (by omega : j + 2 < n)]
      · rw [if_neg hi, if_neg hi, pow_one, mul_one, arcMat_mul_self (by omega : j + 1 + 1 < n)]
        norm_num]
    rw [(prod_pow_indicator j).2, smul_smul, smul_smul, blockRho_eq, hδ]
    congr 1
    field_simp
  · obtain ⟨GE', GF', -, hF', -, -, -, mF'⟩ :=
      exists_normGen_eq a b (n := n) (j := j + 1) (by omega)
    rw [hE, hF, hF', smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      basis_mul_basis_mul_basis_congr _ (e := fun _ => 0) (p := GF) (q := GF') fun i => by
      rw [mE i, mF i, mF' i, pow_zero, one_smul]
      by_cases hj' : Even j <;> fin_cases i <;>
        simp [hj', parity_simps, arcMat_braid (by omega : j + 2 < n)]]
    simp only [pow_zero, Finset.prod_const_one, smul_smul, mul_one, blockRho_eq, loop_succ, hδ]
    congr 1
    field_simp
  · obtain ⟨GE', GF', -, hF', -, -, -, mF'⟩ :=
      exists_normGen_eq a b (n := n) (j := j + 1) (by omega)
    rw [commute_iff_eq, hF, hF', smul_mul_smul_comm, smul_mul_smul_comm, mul_comm
      (((if Odd (j + 1 + 1) then a else b : ℝ) : ℂ))⁻¹]
    refine congrArg _ (basis_mul_basis_congr fun i => ?_)
    rw [mF i, mF' i]
    by_cases hj' : Even j <;> fin_cases i <;> simp [hj', parity_simps]
  · obtain ⟨GEi, GFi, hEi, hFi, -, -, mEi, mFi⟩ :=
      exists_normGen_eq a b (n := n) (j := i) (by omega)
    have hU := arcMat_comm (n := n) hij (by omega)
    have key : ∀ (G G' : ColouredDiagram (colour 2) (n * 2) (n * 2)) (c c' : ℂ),
        (∀ l, mat l n n G.1 = arcMat n i ∨ mat l n n G.1 = 1) →
        (∀ l, mat l n n G'.1 = arcMat n j ∨ mat l n n G'.1 = 1) →
        Commute (c • FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n G)
          (c' • FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n G') := fun G G' c c' hG hG' => by
      refine ((Commute.smul_left ?_ c).smul_right c')
      refine basis_mul_basis_congr fun l => ?_
      rcases hG l with h | h <;> rcases hG' l with h' | h' <;> rw [h, h'] <;> simp [hU]
    have mF₂ : ∀ l, mat l n n GFi.1 = arcMat n i ∨ mat l n n GFi.1 = 1 := fun l => by
      rw [mFi l]; split_ifs <;> simp
    have mF₃ : ∀ l, mat l n n GF.1 = arcMat n j ∨ mat l n n GF.1 = 1 := fun l => by
      rw [mF l]; split_ifs <;> simp
    rw [hE, hF]
    rcases hg with rfl | rfl
    · rw [hEi]
      exact ⟨key _ _ _ _ (fun l => Or.inl (mEi l)) (fun l => Or.inl (mE l)),
        key _ _ _ _ (fun l => Or.inl (mEi l)) mF₃⟩
    · rw [hFi]
      exact ⟨key _ _ _ _ mF₂ (fun l => Or.inl (mE l)), key _ _ _ _ mF₂ mF₃⟩

/-- The relations of a generator between two copies of the generator before it. -/
theorem norm_braid_left {j : ℕ} (hj : j + 2 < n) :
    normE a b n j * normE a b n (j + 1) * normE a b n j =
        ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) • normE a b n j ∧
      normE a b n j * normF a b n (j + 1) * normE a b n j =
        blockRho a b (j + 1) • normE a b n j ∧
      normF a b n j * normE a b n (j + 1) * normF a b n j =
        blockRho a b j • (normF a b n j * normF a b n (j + 1)) := by
  obtain ⟨GE, GF, hE, hF, -, -, mE, mF⟩ := exists_normGen_eq a b (n := n) (j := j) (by omega)
  obtain ⟨GE', GF', hE', hF', -, -, mE', mF'⟩ :=
    exists_normGen_eq a b (n := n) (j := j + 1) (by omega)
  obtain ⟨hc, hc', hδ⟩ := loop_ne_zero ha hb j
  refine ⟨?_, ?_, ?_⟩
  · rw [hE, hE', smul_mul_smul_comm, smul_mul_smul_comm, basis_mul_basis_mul_basis_of_mat
      (e := fun _ => 0) (D := GE) fun i => by
      rw [mE i, mE' i, pow_zero, one_smul, arcMat_braid_left hj]]
    simp only [pow_zero, Finset.prod_const_one, smul_smul, mul_one]
    congr 1
    push_cast [hδ]
    field_simp
  · rw [hE, hF', smul_mul_smul_comm, smul_mul_smul_comm, basis_mul_basis_mul_basis_of_mat
      (e := fun i => if i = (if Even j then 1 else 0) then 1 else 0) (D := GE) fun i => by
      rw [mE i, mF' i]
      by_cases hj' : Even j <;> fin_cases i <;>
        simp [hj', parity_simps, arcMat_braid_left hj, arcMat_mul_self (by omega : j + 1 < n)]]
    rw [(prod_pow_indicator j).1, smul_smul, smul_smul, blockRho_eq, loop_succ, hδ]
    congr 1
    field_simp
  · rw [hE', hF, hF', smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      basis_mul_basis_mul_basis_congr _ (e := fun _ => 0) (p := GF) (q := GF') fun i => by
      rw [mE' i, mF i, mF' i, pow_zero, one_smul]
      by_cases hj' : Even j <;> fin_cases i <;>
        simp [hj', parity_simps, arcMat_braid_left hj]]
    simp only [pow_zero, Finset.prod_const_one, smul_smul, mul_one, blockRho_eq, loop_succ, hδ]
    congr 1
    field_simp

omit ha hb in
/-- The words of level `j` are combinations of diagrams that do not touch the blocks after `j`. -/
theorem mem_span_free_of_mem_wordAlg {j : ℕ} (hj : j < n) {x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n}
    (hx : x ∈ FussCatalanWords.wordAlg ℂ (normE a b n) (normF a b n) j) :
    x ∈ Submodule.span ℂ {y | ∃ D : ColouredDiagram (colour 2) (n * 2) (n * 2),
      y = FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n D ∧
        ∀ (i : Fin 2) (t : Fin n), j < (t : ℕ) → IsFreeAt t (mat i n n D.1)} := by
  set S := {y | ∃ D : ColouredDiagram (colour 2) (n * 2) (n * 2),
      y = FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n D ∧
        ∀ (i : Fin 2) (t : Fin n), j < (t : ℕ) → IsFreeAt t (mat i n n D.1)}
  have h1 : (1 : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n) ∈ Submodule.span ℂ S := by
    refine Submodule.subset_span ⟨ColouredDiagram.id _ _, (basis_id).symm, fun i t _ => ?_⟩
    rw [show (ColouredDiagram.id (colour 2) (n * 2)).1 = Diagram.id (n * 2) from rfl, mat_id]
    exact isFreeAt_one t
  have hmul : ∀ p ∈ Submodule.span ℂ S, ∀ q ∈ Submodule.span ℂ S,
      p * q ∈ Submodule.span ℂ S := by
    intro p hp q hq
    have h := Submodule.mul_mem_mul hp hq
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨D, rfl, hD⟩, _, ⟨D', rfl, hD'⟩, rfl⟩
    show FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n D *
      FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n D' ∈ Submodule.span ℂ S
    rw [basis_mul_basis]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, fun i t ht => ?_⟩)
    have h2 := (hD i t ht).mul (hD' i t ht)
    rw [mat_comp i D'.2 D.2] at h2
    exact h2.of_smul (pow_ne_zero _ two_ne_zero)
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨l, hl, hg⟩ := hg
    obtain ⟨GE, GF, hE, hF, -, -, mE, mF⟩ := exists_normGen_eq a b (n := n) (j := l) (by omega)
    have hfree : ∀ t : Fin n, j < (t : ℕ) → IsFreeAt t (arcMat n l) := fun t ht =>
      isFreeAt_arcMat (by omega) (by omega)
    rcases hg with rfl | rfl
    · rw [hE]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, fun i t ht =>
        (mE i).symm ▸ hfree t ht⟩)
    · rw [hF]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, fun i t ht => ?_⟩)
      rw [mF i]
      split_ifs
      exacts [hfree t ht, isFreeAt_one t, hfree t ht, isFreeAt_one t]
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1
  | add _ _ _ _ hp hq => exact add_mem hp hq
  | mul _ _ _ _ hp hq => exact hmul _ hp _ hq

/-- **The Markov trace.** The normalised closure trace is a Markov trace for the family. -/
theorem isMarkovTrace_norm (n : ℕ) :
    FussCatalanWords.IsMarkovTrace ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) (blockRho a b) (n - 1)
      (normE a b n) (normF a b n)
      ((((a * b : ℝ) : ℂ) ^ n)⁻¹ • FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n) := by
  refine ⟨fun x _ y _ => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, FussCatalan.markovTrace_mul_comm],
    fun j hj x hx => ?_, fun j hj x hx => ?_⟩
  all_goals
    obtain ⟨hc, hc', hδ⟩ := loop_ne_zero ha hb j
    have hj' : j + 1 < n := by omega
    have hx' := mem_span_free_of_mem_wordAlg (by omega) hx
    clear hx
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    refine congrArg _ ?_
  · obtain ⟨G, hG, -, hGm⟩ := exists_blockGen_eq_basis ![(b : ℂ), (a : ℂ)] j.succ_pos hj' (le_refl 2)
    have key : ((a * b : ℝ) : ℂ) *
        FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n
          (x * FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n G) =
        FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n x := by
      induction hx' using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨D, rfl, hD⟩ := hy
        have h := prod_mul_markovTrace_mul_basis ![(b : ℂ), (a : ℂ)] j.succ_pos hj' hGm
          fun i => hD i ⟨j + 1, hj'⟩ (Nat.lt_succ_self j)
        simp only [isInvolved_two, if_true, pow_one, prod_loop] at h
        exact h
      | zero => simp
      | add _ _ _ _ hp hq => rw [add_mul, map_add, mul_add, hp, hq, map_add]
      | smul r _ _ hp => rw [smul_mul_assoc, map_smul, map_smul, smul_eq_mul, mul_left_comm, hp,
          smul_eq_mul]
    rw [normE, dif_pos hj', hG, mul_smul_comm, map_smul, smul_eq_mul, ← key]
    push_cast
    field_simp
  · obtain ⟨G, hG, -, hGm⟩ := exists_blockGen_eq_basis ![(b : ℂ), (a : ℂ)] j.succ_pos hj' one_le_two
    have key : ((if Odd (j + 1) then a else b : ℝ) : ℂ) *
        FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n
          (x * FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n G) =
        FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n x := by
      induction hx' using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨D, rfl, hD⟩ := hy
        have h := prod_mul_markovTrace_mul_basis ![(b : ℂ), (a : ℂ)] j.succ_pos hj' hGm
          fun i => hD i ⟨j + 1, hj'⟩ (Nat.lt_succ_self j)
        simp only [isInvolved_one_iff, (prod_pow_indicator j).1] at h
        exact h
      | zero => simp
      | add _ _ _ _ hp hq => rw [add_mul, map_add, mul_add, hp, hq, map_add]
      | smul r _ _ hp => rw [smul_mul_assoc, map_smul, map_smul, smul_eq_mul, mul_left_comm, hp,
          smul_eq_mul]
    rw [normF, dif_pos hj', hG, mul_smul_comm, map_smul, smul_eq_mul, ← key, blockRho_eq]
    field_simp

omit ha hb in
/-- The reflection fixes the normalised generators. -/
theorem adjoint_normGen {j : ℕ} (hj : j < n - 1) :
    FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n (normE a b n j) = normE a b n j ∧
      FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n (normF a b n j) = normF a b n j := by
  obtain ⟨GE, GF, hE, hF, fE, fF, -, -⟩ := exists_normGen_eq a b (n := n) (j := j) (by omega)
  rw [hE, hF, adjoint_smul_basis_apply, adjoint_smul_basis_apply,
    show ColouredDiagram.flip GE = GE from Subtype.ext fE,
    show ColouredDiagram.flip GF = GF from Subtype.ext fF]
  simp [star_inv₀]

omit ha hb in
/-- The inclusion carries the normalised generators to those of the next level. -/
theorem incl_normGen {j : ℕ} (hj : j < n - 1) :
    FussCatalan.incl ![(b : ℂ), (a : ℂ)] n (normE a b n j) = normE a b (n + 1) j ∧
      FussCatalan.incl ![(b : ℂ), (a : ℂ)] n (normF a b n j) = normF a b (n + 1) j := by
  obtain ⟨GE, GF, hE, hF, -, -, mE, mF⟩ := exists_normGen_eq a b (n := n) (j := j) (by omega)
  obtain ⟨GE', GF', hE', hF', -, -, mE', mF'⟩ :=
    exists_normGen_eq a b (n := n + 1) (j := j) (by omega)
  obtain ⟨DE, hDE, mDE⟩ := incl_basis (a := ![(b : ℂ), (a : ℂ)]) GE
  obtain ⟨DF, hDF, mDF⟩ := incl_basis (a := ![(b : ℂ), (a : ℂ)]) GF
  rw [hE, hF, hE', hF', map_smul, map_smul, hDE, hDF]
  refine ⟨congrArg _ (congrArg _ (eq_of_forall_mat (e := 0) (e' := 0) fun i => ?_).1),
    congrArg _ (congrArg _ (eq_of_forall_mat (e := 0) (e' := 0) fun i => ?_).1)⟩ <;>
    simp only [Pi.zero_apply, pow_zero, one_smul] <;> ext α β
  · rw [mDE i α β, mE i, mE' i, ← genMat_two n j i, ← genMat_two (n + 1) j i,
      genMat_succ_apply j.succ_pos (by omega) i α β]
  · rw [mDF i α β, mF i, mF' i, ← genMat_one n j i, ← genMat_one (n + 1) j i,
      genMat_succ_apply j.succ_pos (by omega) i α β]

/-- **The block relations** of the Fuss–Catalan algebras with loop values `b`, `a`, for
generators that generate. -/
theorem blockRelations_of_generate
    (hgen : ∀ n, FussCatalanWords.wordAlg ℂ (normE a b n) (normF a b n) (n - 1) = ⊤) :
    BlockRelations a b where
  family := isFamily_norm ha hb
  markov := isMarkovTrace_norm ha hb
  trace_one n := by rw [FussCatalan.markovTrace_one, prod_loop]
  generate := hgen
  adjoint_adjoint _ := FussCatalan.adjoint_adjoint
  adjoint_mul _ := FussCatalan.adjoint_mul fun i => by fin_cases i <;> simp
  adjoint_gen _ _ := adjoint_normGen
  incl_mul _ := FussCatalan.incl_mul
  incl_one _ := FussCatalan.incl_one
  incl_gen _ _ := incl_normGen

end Intermediate

end Subfactor
