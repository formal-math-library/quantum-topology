/-
The block generators generate the two-coloured Fuss–Catalan algebras.
-/
import Canon.Lemmas.Subfactor.Intermediate.BlockRelations
import Canon.Lemmas.TemperleyLieb.FussCatalan.ArcAbsorption

/-!
# The block generators generate

A diagram with two nested arcs or two neighbouring single arcs on its top edge is absorbed by a
generator, and so is, after reflection, one with such arcs on its bottom edge. A diagram without
them comes from one block less by a generator at the last boundary or by none. Nested arcs at an
earlier boundary are slid to the last one with the braid relation.

## Main results

* `Subfactor.Intermediate.wordAlg_normGen_eq_top`: the generators generate.
* `Subfactor.Intermediate.blockRelations`: the relations of the block generators.
-/

namespace Subfactor

namespace Intermediate

open TemperleyLiebB TemperleyLiebB.FussCatalan TemperleyLiebB.ArcMatrix
  TemperleyLiebB.FussCatalan.ColourModel

variable {a b : ℝ} {n : ℕ}

/-- The reflection keeps the words in the generators. -/
theorem adjoint_mem_wordAlg {x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n}
    (hx : x ∈ FussCatalanWords.wordAlg ℂ (normE a b n) (normF a b n) (n - 1)) :
    FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n x ∈
      FussCatalanWords.wordAlg ℂ (normE a b n) (normF a b n) (n - 1) := by
  have hmul := FussCatalan.adjoint_mul (a := ![(b : ℂ), (a : ℂ)]) (n := n)
    fun i => by fin_cases i <;> simp
  have h1 : FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n 1 = 1 := by
    have h := congrArg (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n)
      (one_mul (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n 1))
    rwa [hmul, FussCatalan.adjoint_adjoint, one_mul] at h
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨j, hj, rfl | rfl⟩ := hg
    · rw [(adjoint_normGen hj).1]
      exact (FussCatalanWords.mem_wordAlg hj).1
    · rw [(adjoint_normGen hj).2]
      exact (FussCatalanWords.mem_wordAlg hj).2
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, h1, ← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_mem _ _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul _ _ _ _ hx hy => rw [hmul]; exact mul_mem hy hx

/-- The inclusion carries words to words. -/
theorem incl_mem_wordAlg {x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n}
    (hx : x ∈ FussCatalanWords.wordAlg ℂ (normE a b n) (normF a b n) (n - 1)) :
    FussCatalan.incl ![(b : ℂ), (a : ℂ)] n x ∈
      FussCatalanWords.wordAlg ℂ (normE a b (n + 1)) (normF a b (n + 1)) n := by
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨j, hj, rfl | rfl⟩ := hg
    · rw [(incl_normGen hj).1]
      exact (FussCatalanWords.mem_wordAlg (by omega)).1
    · rw [(incl_normGen hj).2]
      exact (FussCatalanWords.mem_wordAlg (by omega)).2
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, FussCatalan.incl_one,
      ← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_mem _ _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul _ _ _ _ hx hy => rw [FussCatalan.incl_mul]; exact mul_mem hx hy

variable (ha : 0 < a) (hb : 0 < b)
include ha hb

/-- A diagram with nested arcs absorbs the projection with two arcs there. -/
theorem normE_mul_basis {j : ℕ} (hj : j + 1 < n)
    {D : ColouredDiagram (colour 2) (n * 2) (n * 2)} (h : HasTopArcs D.1 (j + 1) 2) :
    normE a b n j * FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n D =
      FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n D := by
  classical
  obtain ⟨GE, GF, hE, -, -, -, mE, -⟩ := exists_normGen_eq a b (n := n) (j := j) hj
  obtain ⟨-, -, hδ⟩ := loop_ne_zero ha hb j
  have hab : ((a * b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [hE, smul_mul_assoc, basis_mul_basis_of_mat (e := fun _ => 1) (D := D) fun i => by
    rw [mE i, ← genMat_two n j i, h.genMat_mul_mat j.succ_pos le_rfl i,
      if_pos (isInvolved_two j i)]]
  simp only [pow_one, prod_loop, smul_smul]
  rw [inv_mul_cancel₀ hab, one_smul]

/-- A diagram with a single arc absorbs the projection with one arc there. -/
theorem normF_mul_basis {j : ℕ} (hj : j + 1 < n)
    {D : ColouredDiagram (colour 2) (n * 2) (n * 2)} (h : HasTopArcs D.1 (j + 1) 1) :
    normF a b n j * FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n D =
      FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n D := by
  classical
  obtain ⟨GE, GF, -, hF, -, -, -, mF⟩ := exists_normGen_eq a b (n := n) (j := j) hj
  rw [hF, smul_mul_assoc, basis_mul_basis_of_mat
    (e := fun i => if i = (if Even j then 1 else 0) then 1 else 0) (D := D) fun i => by
    rw [mF i, ← genMat_one n j i, h.genMat_mul_mat j.succ_pos one_le_two i]
    simp only [isInvolved_one_iff]]
  rw [(prod_pow_indicator j).1, smul_smul, inv_mul_cancel₀ (loop_ne_zero ha hb j).1, one_smul]

omit ha hb in
/-- A projection with two arcs times a diagram is a multiple of a diagram with those arcs. -/
theorem exists_normE_mul_basis {j : ℕ} (hj : j + 1 < n)
    (Z : ColouredDiagram (colour 2) (n * 2) (n * 2)) :
    ∃ (c : ℂ) (D : ColouredDiagram (colour 2) (n * 2) (n * 2)), HasTopArcs D.1 (j + 1) 2 ∧
      normE a b n j * FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n Z =
        c • FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n D := by
  classical
  obtain ⟨GE, GF, hE, -, -, -, mE, -⟩ := exists_normGen_eq a b (n := n) (j := j) hj
  refine ⟨_, Z.comp GE, hasTopArcs_of_genMat_mul j.succ_pos hj le_rfl fun i => ?_,
    by rw [hE, smul_mul_assoc, basis_mul_basis, smul_smul]⟩
  have h := mat_comp i Z.2 GE.2
  rw [mE i] at h
  have h' := congrArg (arcMat n j * ·) h
  simp only [← Matrix.mul_assoc, arcMat_mul_self hj, Matrix.smul_mul, Matrix.mul_smul] at h'
  rw [h, smul_comm] at h'
  rw [genMat_two, if_pos (isInvolved_two j i), pow_one]
  exact (smul_right_injective _ (pow_ne_zero _ (two_ne_zero : (2 : ℤ) ≠ 0)) h').symm.trans
    (two_smul ℕ _ |>.trans (two_smul ℤ _).symm)

omit ha hb in
/-- Arcs and strands at the last boundary of a diagram make it a word, when the algebra of one
block less consists of words. -/
theorem basis_mem_of_last {m r : ℕ} (hr : r ≤ 2) (ha' : a ≠ 0) (hb' : b ≠ 0)
    (ih : FussCatalanWords.wordAlg ℂ (normE a b (m + 1)) (normF a b (m + 1)) m = ⊤)
    {D : ColouredDiagram (colour 2) ((m + 2) * 2) ((m + 2) * 2)}
    (harc : HasTopArcs D.1 (m + 1) r)
    (hvert : ∀ t (ht : t < (m + 2) * 2), (m + 1) * 2 + r ≤ t →
      D.1.1 (Sum.inr ⟨t, ht⟩) = Sum.inl ⟨t, ht⟩) :
    FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] (m + 2) D ∈
      FussCatalanWords.wordAlg ℂ (normE a b (m + 2)) (normF a b (m + 2)) (m + 1) := by
  classical
  obtain ⟨D', hD'⟩ := exists_mat_eq_genMat_mul hr D harc hvert
  obtain ⟨D₁, hD₁, hm₁⟩ := incl_basis (a := ![(b : ℂ), (a : ℂ)]) D'
  have hmat := hD' D₁ hm₁
  have hincl : FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] (m + 2) D₁ ∈
      FussCatalanWords.wordAlg ℂ (normE a b (m + 2)) (normF a b (m + 2)) (m + 1) :=
    hD₁ ▸ incl_mem_wordAlg (n := m + 1) (by rw [Nat.add_sub_cancel, ih]; exact Algebra.mem_top)
  obtain ⟨G, hG, -, mG⟩ := exists_blockGen_eq_basis ![(b : ℂ), (a : ℂ)] (n := m + 2)
    (j := m + 1) m.succ_pos (Nat.lt_succ_self _) hr
  have hGmem : FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] (m + 2) G ∈
      FussCatalanWords.wordAlg ℂ (normE a b (m + 2)) (normF a b (m + 2)) (m + 1) := by
    rw [← hG]
    match r, hr with
    | 2, _ =>
      have h := (FussCatalanWords.mem_wordAlg (K := ℂ) (e := normE a b (m + 2))
        (f := normF a b (m + 2)) (Nat.lt_succ_self m)).1
      rw [normE, dif_pos (Nat.lt_succ_self _)] at h
      have hne : ((a * b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_ne_zero ha' hb')
      have h2 := Subalgebra.smul_mem _ h ((a * b : ℝ) : ℂ)
      rwa [smul_inv_smul₀ hne] at h2
    | 1, _ =>
      have h := (FussCatalanWords.mem_wordAlg (K := ℂ) (e := normE a b (m + 2))
        (f := normF a b (m + 2)) (Nat.lt_succ_self m)).2
      rw [normF, dif_pos (Nat.lt_succ_self _)] at h
      have hne : ((if Odd (m + 1) then a else b : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (by split_ifs <;> assumption)
      have h2 := Subalgebra.smul_mem _ h ((if Odd (m + 1) then a else b : ℝ) : ℂ)
      rwa [smul_inv_smul₀ hne] at h2
    | 0, h0 =>
      have hid : G = ColouredDiagram.id (colour 2) ((m + 2) * 2) :=
        (eq_of_forall_mat (e := 0) (e' := 0) fun i => by
          rw [mG i, genMat, if_neg fun ⟨s, hs, _⟩ => Nat.not_lt_zero s hs]
          exact congrArg _ (mat_id i (m + 2)).symm).1
      rw [hG, hid, basis_id]
      exact one_mem _
  have h := mul_mem hGmem hincl
  rw [basis_mul_basis_of_mat (e := 0) (D := D) fun i => by
    rw [mG i, ← hmat i, Pi.zero_apply, pow_zero, one_smul]] at h
  simpa only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_smul] using h

/-- **The generators generate.** -/
theorem wordAlg_normGen_eq_top :
    ∀ n, FussCatalanWords.wordAlg ℂ (normE a b n) (normF a b n) (n - 1) = ⊤ := by
  have span : ∀ n, (∀ D : ColouredDiagram (colour 2) (n * 2) (n * 2),
      FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n D ∈
        FussCatalanWords.wordAlg ℂ (normE a b n) (normF a b n) (n - 1)) →
      FussCatalanWords.wordAlg ℂ (normE a b n) (normF a b n) (n - 1) = ⊤ := fun n h => by
    refine Algebra.eq_top_iff.2 fun x => ?_
    have hx : x ∈ Submodule.span ℂ (Set.range (FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n)) := by
      rw [(FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n).span_eq]
      exact Submodule.mem_top
    exact (Submodule.span_le (p := Subalgebra.toSubmodule
      (FussCatalanWords.wordAlg ℂ (normE a b n) (normF a b n) (n - 1)))).2
      (Set.range_subset_iff.2 h) hx
  intro n
  induction n with
  | zero =>
    refine span 0 fun D => ?_
    rw [show D = ColouredDiagram.id (colour 2) (0 * 2) from Subtype.ext (Subtype.ext (funext
      fun w => by rcases w with x | x <;> exact absurd x.2 (by omega))), basis_id]
    exact one_mem _
  | succ n ih =>
    rcases n with _ | m
    · refine span 1 fun D => ?_
      rw [FussCatalan.eq_id_of_one D, basis_id]
      exact one_mem _
    refine span (m + 2) fun D => ?_
    set W := FussCatalanWords.wordAlg ℂ (normE a b (m + 2)) (normF a b (m + 2)) (m + 1) with hW
    have hfam := isFamily_norm ha hb (m + 2)
    -- the left ideals of the projections with two arcs consist of words
    have hE : ∀ d j, j + d = m → ∀ x, normE a b (m + 2) j * x ∈ W := by
      intro d
      induction d with
      | zero =>
        intro j hj x
        obtain rfl : j = m := by omega
        have hx : x ∈ Submodule.span ℂ
            (Set.range (FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] (j + 2))) := by
          rw [(FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] (j + 2)).span_eq]
          exact Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨Z, rfl⟩ := hy
          obtain ⟨c, D, hD, hc⟩ := exists_normE_mul_basis (a := a) (b := b) (n := j + 2)
            (Nat.lt_succ_self _) Z
          rw [hc]
          exact Subalgebra.smul_mem _ (basis_mem_of_last le_rfl ha.ne' hb.ne' ih hD
            fun t ht h => absurd ht (by omega)) c
        | zero => rw [mul_zero]; exact zero_mem _
        | add _ _ _ _ hp hq => rw [mul_add]; exact add_mem hp hq
        | smul c _ _ hp => rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hp c
      | succ d ihd =>
        intro j hj x
        have hτ : ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
        have key : normE a b (m + 2) j * x = ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ)⁻¹ •
            (normE a b (m + 2) j * (normE a b (m + 2) (j + 1) * (normE a b (m + 2) j * x))) := by
          rw [← mul_assoc, ← mul_assoc, (norm_braid_left ha hb (n := m + 2) (by omega)).1,
            smul_mul_assoc, smul_smul, inv_mul_cancel₀ hτ, one_smul]
        rw [key]
        exact Subalgebra.smul_mem _ (mul_mem (FussCatalanWords.mem_wordAlg (by omega)).1
          (ihd (j + 1) (by omega) _)) _
    -- a diagram with nested or neighbouring arcs on the top
    have top : ∀ D : ColouredDiagram (colour 2) ((m + 2) * 2) ((m + 2) * 2),
        FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] (m + 2) D ∈ W ∨ IsSimpleTop D.1 := by
      intro D
      rcases exists_nest_or_adjacent_or_simple D with ⟨j, h1, h2, h⟩ | ⟨j, h1, h2, h, h'⟩ | h
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
        refine Or.inl ?_
        rw [← normE_mul_basis ha hb h2 h]
        exact hE (m - i) i (by omega) _
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
        refine Or.inl ?_
        have hf := normF_mul_basis ha hb (n := m + 2) (j := i) (by omega) h
        have hf' := normF_mul_basis ha hb (n := m + 2) (j := i + 1) h2 h'
        have hρ : blockRho a b (i + 1) ≠ 0 := by
          rw [blockRho_eq]
          exact inv_ne_zero (pow_ne_zero _ (loop_ne_zero ha hb (i + 1)).1)
        have key : normF a b (m + 2) (i + 1) * (normE a b (m + 2) i *
            FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] (m + 2) D) =
            blockRho a b (i + 1) • FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] (m + 2) D := by
          conv_lhs => rw [← hf']
          rw [← mul_assoc, ← mul_assoc, hfam.f_e_f i (by omega), smul_mul_assoc, mul_assoc, hf',
            hf]
        rw [← inv_smul_smul₀ hρ (FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] (m + 2) D), ← key]
        exact Subalgebra.smul_mem _ (mul_mem (FussCatalanWords.mem_wordAlg (by omega)).2
          (hE (m - i) i (by omega) _)) _
      · exact Or.inr h
    rcases top D with hmem | hT
    · exact hmem
    rcases top (ColouredDiagram.flip D) with hmem | hB
    · have h := adjoint_mem_wordAlg (n := m + 2) hmem
      rwa [← FussCatalan.adjoint_basis, FussCatalan.adjoint_adjoint] at h
    -- both edges are simple
    obtain ⟨hlast, hpen | ⟨hm, hcap, -⟩⟩ := last_block_of_simple D hT hB
    · refine basis_mem_of_last (r := 0) (by omega) ha.ne' hb.ne' ih
        (fun s hs => absurd hs (by omega)) fun t ht h => ?_
      rcases (show t = (m + 1) * 2 ∨ t = (m + 1) * 2 + 1 by omega) with rfl | rfl
      exacts [hpen, hlast]
    · refine basis_mem_of_last (r := 1) (by omega) ha.ne' hb.ne' ih
        (fun s hs => ⟨by omega, by omega, ?_⟩) fun t ht h => ?_
      · obtain rfl : s = 0 := by omega
        exact hcap
      · obtain rfl : t = (m + 1) * 2 + 1 := by omega
        exact hlast

/-- **The block relations** of the Fuss–Catalan algebras with loop values `b`, `a`. -/
theorem blockRelations : BlockRelations a b :=
  blockRelations_of_generate ha hb (wordAlg_normGen_eq_top ha hb)

end Intermediate

end Subfactor
