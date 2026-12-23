import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Averaging
import Canon.Lemmas.QuantumGroup.Haar.Cancellation
import Canon.Lemmas.QuantumGroup.Haar.Irreducible
import Canon.QuantumGroup.CompactMatrix.Isomorphism

/-!
# Coefficients of the corepresentations of a compact matrix quantum group

The fundamental matrix and a unitarisation of its matrix of adjoints form a unitary corepresentation
matrix whose entries generate the coefficient algebra.  As this algebra is dense, averaging with an
invariant state makes the tensor powers of that matrix generate every finite-dimensional unitary
corepresentation, so all their entries lie in the coefficient algebra.

## Main results

* `CompactMatrixQuantumGroup.exists_invariantState`: an invariant state.
* `CompactMatrixQuantumGroup.mem_coefficientAlgebra_of_isCorepMat`: the entries of every unitary
  corepresentation matrix lie in the coefficient algebra.
-/

noncomputable section

universe u

namespace FreeOrth

open Matrix
open scoped Kronecker

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n}

/-- The tensor powers of a corepresentation matrix are corepresentation matrices. -/
theorem IsCorepMat.wordPow_of {w : Matrix (Fin m) (Fin m) G.carrier} (hw : IsCorepMat G w)
    (k : ℕ) : IsCorepMat G (FreeOrth.wordPow w k) := by
  induction k with
  | zero => rw [wordPow_zero]; exact .one
  | succ k ih =>
    rw [wordPow_add]
    refine (ih.kronecker ?_).submatrix _
    have e : FreeOrth.wordPow w 1 = w.submatrix (Equiv.funUnique (Fin 1) (Fin m))
        (Equiv.funUnique (Fin 1) (Fin m)) := by
      ext I J
      exact wordPow_one_apply _ I J
    rw [e]
    exact hw.submatrix _

/-- If intertwiners out of a family cover the identity, the entries lie in a subspace that holds
those of the family. -/
theorem entry_mem_of_intertwiners {A J ι : Type*} [Ring A] [Algebra ℂ A] [Fintype ι]
    [DecidableEq ι] {σ : J → Type*} [∀ j, Fintype (σ j)] {w : ∀ j, Matrix (σ j) (σ j) A}
    {v : Matrix ι ι A} {o : Type*} [Fintype o] (f : o → J) (T : ∀ c, Matrix ι (σ (f c)) ℂ)
    (S : ∀ c, Matrix (σ (f c)) ι ℂ) (hT : ∀ c, T c ∈ intertwiners (w (f c)) v)
    (h1 : ∑ c, T c * S c = 1) {M : Submodule ℂ A} (hM : ∀ j p q, w j p q ∈ M) (a b : ι) :
    v a b ∈ M := by
  have e : v = ∑ c, scalarMat A (T c) * w (f c) * scalarMat A (S c) := by
    calc v = v * scalarMat A (∑ c, T c * S c) := by rw [h1, scalarMat_one, Matrix.mul_one]
      _ = ∑ c, v * scalarMat A (T c * S c) := by
          rw [← Matrix.mul_sum]
          congr 1
          exact map_sum (algebraMap ℂ A).toAddMonoidHom.mapMatrix _ _
      _ = _ := Finset.sum_congr rfl fun c _ => by
          rw [scalarMat_mul, ← Matrix.mul_assoc, ← mem_intertwiners.1 (hT c)]
  rw [e, Matrix.sum_apply]
  refine sum_mem fun c _ => ?_
  simp only [Matrix.mul_apply, scalarMat_apply, ← Algebra.commutes, ← Algebra.smul_def]
  exact sum_mem fun i _ => M.smul_mem _ (sum_mem fun j _ => M.smul_mem _ (hM _ _ _))

/-- The entries of a generated matrix lie in a subspace that holds those of the family. -/
theorem IsGenerated.entry_mem {A J ι : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Fintype ι] [DecidableEq ι] {σ : J → Type*} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]
    {w : ∀ j, Matrix (σ j) (σ j) A} {v : Matrix ι ι A} (h : IsGenerated w v) {M : Submodule ℂ A}
    (hM : ∀ j p q, w j p q ∈ M) (a b : ι) : v a b ∈ M := by
  obtain ⟨o, f, T, hT, h1⟩ := h
  exact entry_mem_of_intertwiners f T (fun c => (T c)ᴴ) hT h1 hM a b

end FreeOrth

namespace CompactMatrixQuantumGroup

open Matrix FreeOrth QuantumHaar CStarAlgebra

variable {n : ℕ} (G : CompactMatrixQuantumGroup.{u} n)

/-- The fundamental matrix of adjoints is invertible. -/
theorem isUnit_fund_map_star : IsUnit (G.fund.map star) :=
  isUnit_map_star_of_transpose G.isUnit_transpose

/-- A compact matrix quantum group has a left invariant state. -/
theorem exists_invariantState : ∃ h : StrongDual ℂ G.carrier,
    IsState h.toLinearMap ∧ ∀ a, leftConv G.comul h a = h a • 1 := by
  have hu : IsUnit G.fund := Unitary.isUnit_coe (U := ⟨_, G.fund_mem_unitary⟩)
  obtain ⟨h, hh, -, hl⟩ := exists_haar (dense_coeffSpan G.comul_fund G.dense_adjoin)
    (dense_span_inl_mul_comul G.comul_fund hu G.isUnit_fund_map_star G.dense_adjoin)
    (dense_span_inr_mul_comul G.comul_fund hu G.isUnit_fund_map_star G.dense_adjoin)
  exact ⟨h, hh, hl⟩

/-- The entries of the fundamental matrix lie in the coefficient algebra. -/
theorem fund_mem_coefficientAlgebra (i j : Fin n) : G.fund i j ∈ G.coefficientAlgebra :=
  StarAlgebra.subset_adjoin ℂ _ ⟨(i, j), rfl⟩

variable {G}

/-- **Every coefficient is in the coefficient algebra.** -/
theorem mem_coefficientAlgebra_of_isCorepMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι G.carrier} (hv : IsCorepMat G v) (a b : ι) :
    v a b ∈ G.coefficientAlgebra := by
  set S := G.coefficientAlgebra
  obtain ⟨h, hh, hl⟩ := G.exists_invariantState
  obtain ⟨R, T, hRT, -, hc, hm⟩ := exists_unitarise hh hl
    (IsComulMat.map_star (v := G.fund) G.comul_fund) G.isUnit_fund_map_star
  set M := scalarMat G.carrier T * G.fund.map star * scalarMat G.carrier R
  have hMS : ∀ i j, M i j ∈ S := fun i j =>
    scalarMat_mul_mul_mem (M := S.toSubalgebra.toSubmodule)
      (fun p q => (star_mem (G.fund_mem_coefficientAlgebra p q) : star (G.fund p q) ∈ S)) T R i j
  let e := (Fintype.equivFin (Bool × Fin n)).symm.trans (Equiv.sigmaEquivProd Bool (Fin n)).symm
  set d := (Matrix.blockDiagonal' fun c : Bool => if c then G.fund else M).submatrix e e
  have hd : IsCorepMat G d := (IsCorepMat.blockDiagonal' fun c => by
    cases c
    · exact .of_comul hm hc
    · exact IsCorepMat.fund).submatrix e
  have hdS : ∀ p q, d p q ∈ S := fun p q => by
    simp only [d, submatrix_apply]
    obtain ⟨c, i⟩ := e p
    obtain ⟨c', j⟩ := e q
    rcases eq_or_ne c c' with rfl | hcc
    · rw [blockDiagonal'_apply_eq]
      cases c
      · exact hMS i j
      · exact G.fund_mem_coefficientAlgebra i j
    · rw [blockDiagonal'_apply_ne _ _ _ hcc]
      exact zero_mem S
  set W := Submodule.span ℂ (Set.range fun p : Σ k, (Fin k → Fin _) × (Fin k → Fin _) =>
    wordPow d p.1 p.2.1 p.2.2)
  have hW : ∀ {k} I J, wordPow d k I J ∈ W := fun I J => Submodule.subset_span ⟨⟨_, I, J⟩, rfl⟩
  have hblock : ∀ (c : Bool) i j, (if c then G.fund else M) i j ∈ W := fun c i j => by
    have := hW (k := 1) (fun _ => e.symm ⟨c, i⟩) fun _ => e.symm ⟨c, j⟩
    simpa [wordPow_one_apply, d, blockDiagonal'_apply_eq] using this
  have hfund : ∀ i j, G.fund i j ∈ W ∧ star (G.fund i j) ∈ W := fun i j => by
    refine ⟨hblock true i j, ?_⟩
    have hback : G.fund.map star = scalarMat G.carrier R * M * scalarMat G.carrier T := by
      simp only [M, Matrix.mul_assoc, ← scalarMat_mul, hRT, scalarMat_one, Matrix.mul_one]
      rw [← Matrix.mul_assoc, ← scalarMat_mul, hRT, scalarMat_one, Matrix.one_mul]
    have := scalarMat_mul_mul_mem (M := W) (hblock false) R T i j
    simpa only [Bool.false_eq_true, if_false, ← hback, Matrix.map_apply] using this
  have hone : (1 : G.carrier) ∈ W := by
    simpa [wordPow_apply] using hW (k := 0) Fin.elim0 Fin.elim0
  have hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := fun x hx y hy => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨p, rfl⟩ := hx
        obtain ⟨q, rfl⟩ := hy
        rw [← wordPow_append]
        exact hW _ _
      | zero => simp
      | add s t _ _ hs ht => rw [mul_add]; exact add_mem hs ht
      | smul r s _ hs => rw [mul_smul_comm]; exact W.smul_mem r hs
    | zero => simp
    | add s t _ _ hs ht => rw [add_mul]; exact add_mem hs ht
    | smul r s _ hs => rw [smul_mul_assoc]; exact W.smul_mem r hs
  have halg : ∀ r : ℂ, algebraMap ℂ G.carrier r ∈ W := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact W.smul_mem r hone
  have hSW : ∀ x ∈ S, x ∈ W := fun x hx =>
    (StarAlgebra.adjoin_induction (p := fun x _ => x ∈ W ∧ star x ∈ W)
      (by rintro _ ⟨p, rfl⟩; exact hfund _ _)
      (fun r => ⟨halg r, by rw [← algebraMap_star_comm]; exact halg _⟩)
      (fun x y _ _ hx hy => ⟨add_mem hx.1 hy.1, by rw [star_add]; exact add_mem hx.2 hy.2⟩)
      (fun x y _ _ hx hy => ⟨hmul _ hx.1 _ hy.1, by rw [star_mul]; exact hmul _ hy.2 _ hx.2⟩)
      (fun x _ hx => ⟨hx.2, by rw [star_star]; exact hx.1⟩) hx).1
  have hgen : IsGenerated (fun k => wordPow d k) v := by
    refine isGenerated_of_average h.toLinearMap hh.map_one
      (fun k => wordPow_mem_unitary _ hd.unitary k) (fun x hx => ?_) hv.unitary
      fun k c i p j => sum_smul_star_mul hh hl (hd.wordPow_of k).comul_apply hv.comul_apply c p i j
    have h0 : ∀ y ∈ W, h (star y * x) = 0 := fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨p, rfl⟩ := hy; exact hx _ _ _
      | zero => simp
      | add s t _ _ hs ht => simp [star_add, add_mul, hs, ht]
      | smul r s _ hs => simp [star_smul, hs]
    exact G.dense_adjoin.induction (P := fun y => h (star y * x) = 0) (fun y hy => h0 y (hSW y hy))
      (isClosed_eq (h.continuous.comp (continuous_star.mul continuous_const)) continuous_const) x
  refine hgen.entry_mem (M := S.toSubalgebra.toSubmodule) (fun k I J => ?_) a b
  change wordPow d k I J ∈ S
  rw [wordPow_apply]
  exact list_prod_mem fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hdS _ _

end CompactMatrixQuantumGroup
