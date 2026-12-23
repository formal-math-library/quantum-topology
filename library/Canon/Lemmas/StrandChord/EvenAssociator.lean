/-
An associator of chord diagrams that is group-like and has no part of odd degree.
-/
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.GroupLikeSeries
import Canon.Lemmas.StrandChord.PullComp
import Canon.Lemmas.StrandChord.PrimitiveProjection
import Canon.Lemmas.StrandChord.TwistInduction

/-!
# Associators without part of odd degree

From an associator whose coproduct is its square one gets, by twisting degree by degree, one
that moreover has no part of odd degree.  Let `Φ` have no odd part below the odd degree `n`; the
associator `Φ'` with the signs of the odd terms changed differs from `Φ` first in degree `n`, so
the difference there is a coboundary `d f` of a symmetric `f`, which may be taken primitive as
the difference is.  The twist by `exp (-f / 2)` removes the term of degree `n`.

## Main results

* `StrandChord.exists_isAssociator_even`: the associator without odd part.
* `StrandChord.IsAssociator.hexagon_double_zero`: the hexagon relation that doubles the first
  strand follows from the axioms of an associator.
-/

open scoped TensorProduct

namespace StrandChord

noncomputable section

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

namespace ChordAlgebra

/-- The sign change of the diagrams with an odd number of chords. -/
def parity (ι : Type*) [DecidableEq ι] : ChordAlgebra R ι →ₐ[R] ChordAlgebra R ι :=
  lift R ι
    { toFun := fun D => (-1 : R) ^ D.degree • of R ι D
      map_one' := by rw [Diagram.degree_one, pow_zero, one_smul, map_one]
      map_mul' := fun D E => by
        rw [Diagram.degree_mul, pow_add, map_mul, smul_mul_smul_comm] }
    (lift_rel R _ fun D p q r h => by
      show (-1 : R) ^ _ • of R ι _ + (-1 : R) ^ _ • of R ι _ =
        (-1 : R) ^ _ • of R ι _ + (-1 : R) ^ _ • of R ι _
      simp only [Diagram.degree_fourTerm, ← smul_add]
      exact congrArg _ (((map_add _ _ _).symm.trans (RingQuot.mkAlgHom_rel R ⟨D, p, q, r, h, rfl, rfl⟩)).trans (map_add _ _ _)))

/-- The sign change multiplies the terms of degree `d` by `(-1) ^ d`. -/
theorem parity_of_mem {d : ℕ} {x : ChordAlgebra R ι} (hx : x ∈ degreePart R ι d) :
    parity R ι x = (-1 : R) ^ d • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [parity, lift_of, ← show D.degree = d from hD]
    rfl
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [map_smul, hx, smul_comm]

end ChordAlgebra

namespace CompletedChordAlgebra

/-- The sign change of the terms of odd degree. -/
def parity (ι : Type*) [DecidableEq ι] :
    CompletedChordAlgebra R ι →ₐ[R] CompletedChordAlgebra R ι :=
  GradedCompletion.map (ChordAlgebra.parity R ι) fun _ _ hx =>
    (ChordAlgebra.parity_of_mem R hx).symm ▸ Submodule.smul_mem _ _ hx

/-- The terms of the series with changed signs. -/
theorem component_parity (d : ℕ) (X : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d (parity R ι X) =
      (-1 : R) ^ d • GradedCompletion.component (ChordAlgebra.degreePart R ι) d X := by
  rw [parity, GradedCompletion.component_map]
  exact ChordAlgebra.parity_of_mem R (GradedCompletion.component_mem d X)

/-- The sign change commutes with cabling. -/
theorem parity_pull [Fintype κ] (f : κ → Option ι) (X : CompletedChordAlgebra R ι) :
    parity R κ (pull R f X) = pull R f (parity R ι X) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_parity]
  simp only [pull, GradedCompletion.component_map]
  rw [component_parity, map_smul]

/-- Changing the signs twice changes nothing. -/
theorem parity_parity (X : CompletedChordAlgebra R ι) : parity R ι (parity R ι X) = X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_parity, component_parity, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul]

variable [Algebra ℚ R]

/-- The sign change inverts `R_ij`. -/
theorem parity_rMatrix (i j : ι) :
    parity R ι (rMatrix R i j).val = (rMatrix R i j)⁻¹.val := by
  show parity R ι (GradedCompletion.exp (halfChord R i j)) =
    GradedCompletion.exp (-halfChord R i j)
  rw [parity, GradedCompletion.map_exp]
  congr 1
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_map, component_halfChord, map_neg, component_halfChord]
  split_ifs with h
  · rw [map_smul, ChordAlgebra.parity_of_mem R (ChordAlgebra.of_chord_mem_degreePart R i j),
      pow_one, neg_one_smul, smul_neg]
  · rw [map_zero, neg_zero]

end CompletedChordAlgebra

open CompletedChordAlgebra

variable [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- An associator with the signs of its odd terms changed is an associator. -/
theorem IsAssociator.parity (h : IsAssociator R Φ) :
    IsAssociator R (CompletedChordAlgebra.parity R (Fin 3) Φ) where
  delete_zero := by
    rw [delete, ← parity_pull]
    exact (congrArg _ h.delete_zero).trans (map_one _)
  delete_one := by
    rw [delete, ← parity_pull]
    exact (congrArg _ h.delete_one).trans (map_one _)
  delete_two := by
    rw [delete, ← parity_pull]
    exact (congrArg _ h.delete_two).trans (map_one _)
  mul_permute := by
    rw [permute, ← parity_pull, ← map_mul]
    exact (congrArg _ h.mul_permute).trans (map_one _)
  permute_mul := by
    rw [permute, ← parity_pull, ← map_mul]
    exact (congrArg _ h.permute_mul).trans (map_one _)
  pentagon := by
    simp only [addStrand, double, ← parity_pull, ← map_mul]
    exact congrArg _ h.pentagon
  hexagon := by
    have e := congrArg (CompletedChordAlgebra.parity R (Fin 3)) (h.hexagon_inv R)
    have hi : ∀ {n : ℕ} (i j : Fin n),
        CompletedChordAlgebra.parity R (Fin n) (rMatrix R i j)⁻¹.val = (rMatrix R i j).val := by
      intro n i j
      rw [← parity_rMatrix, parity_parity]
    simp only [permute, double, map_mul, parity_pull, hi] at e
    exact e

/-- A permutation of the strands moves `R_ij`. -/
theorem permute_rMatrix_val {ι : Type*} [DecidableEq ι] [Fintype ι] (σ : Equiv.Perm ι) {i j : ι}
    (h : i ≠ j) : permute R σ (rMatrix R i j).val = (rMatrix R (σ i) (σ j)).val := by
  show pull R _ _ = _
  rw [pull_rMatrix]
  exact congrArg GradedCompletion.exp (permute_halfChord R σ h)

/-- Every associator satisfies the hexagon relation that doubles the first strand. -/
theorem IsAssociator.hexagon_double_zero {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) :
    double R 0 (rMatrix R (0 : Fin 2) 1).val =
      permute R (finRotate 3).symm Φ * (rMatrix R (0 : Fin 3) 2).val *
        Ring.inverse (permute R (Equiv.swap 1 2) Φ) * (rMatrix R (1 : Fin 3) 2).val * Φ := by
  have hu : IsUnit (permute R (Equiv.swap 1 2) Φ) :=
    ⟨⟨permute R (Equiv.swap 1 2) Φ, permute R (Equiv.swap 1 2) (permute R (Equiv.swap 0 2) Φ),
      by rw [← map_mul, h.mul_permute, map_one], by rw [← map_mul, h.permute_mul, map_one]⟩, rfl⟩
  have hinv : Ring.inverse (permute R (Equiv.swap 1 2) Φ) = permute R (finRotate 3) Φ := by
    apply hu.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hu]
    conv_rhs => rw [show finRotate 3 = Equiv.swap 1 2 * Equiv.swap 0 2 by decide]
    rw [← permute_permute, ← map_mul, h.mul_permute, map_one]
  have hx := congrArg (permute R (Equiv.swap (0 : Fin 3) 2)) h.hexagon
  have hd : permute R (Equiv.swap (0 : Fin 3) 2) (double R 1 (rMatrix R (0 : Fin 2) 1).val) =
      double R 0 (rMatrix R (0 : Fin 2) 1).val := by
    have c2 : (rMatrix R (0 : Fin 2) 1).val = (rMatrix R (1 : Fin 2) 0).val :=
      congrArg Units.val (rMatrix_comm (R := R) (by decide))
    rw [c2]
    conv_lhs => rw [show (rMatrix R (1 : Fin 2) 0).val =
      permute R (Equiv.swap 0 1) (rMatrix R (0 : Fin 2) 1).val by
        rw [permute_rMatrix_val R _ (by decide)]; rfl]
    conv_rhs => rw [← c2]
    unfold permute double
    rw [pull_pull, pull_pull]
    exact congrArg (fun f => pull R f _) (by decide)
  simp only [map_mul, hd, permute_permute] at hx
  rw [permute_rMatrix_val R _ (by decide), permute_rMatrix_val R _ (by decide)] at hx
  rw [show Equiv.swap (0 : Fin 3) 2 * finRotate 3 = Equiv.swap 0 1 by decide,
    show Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = finRotate 3 by decide,
    show (Equiv.swap (0 : Fin 3) 2) 0 = 2 from rfl,
    show (Equiv.swap (0 : Fin 3) 2) 2 = 0 from rfl,
    show (Equiv.swap (0 : Fin 3) 2) 1 = 1 from rfl] at hx
  rw [rMatrix_comm (R := R) (show (2 : Fin 3) ≠ 0 by decide),
    rMatrix_comm (R := R) (show (2 : Fin 3) ≠ 1 by decide)] at hx
  rw [hinv]
  have hL : permute R (finRotate 3).symm Φ * permute R (Equiv.swap 0 1) Φ = 1 := by
    conv_lhs => rw [show (finRotate 3).symm = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 by decide]
    rw [← permute_permute, ← map_mul, h.permute_mul, map_one]
  generalize double R 0 (rMatrix R (0 : Fin 2) 1).val = X at hx ⊢
  have hx' := congrArg (fun z => permute R (finRotate 3).symm Φ * z * Φ) hx
  rw [show permute R (finRotate 3).symm Φ *
      (permute R (Equiv.swap 0 1) Φ * X * permute R (Equiv.swap 0 2) Φ) * Φ =
      permute R (finRotate 3).symm Φ * permute R (Equiv.swap 0 1) Φ * X *
        (permute R (Equiv.swap 0 2) Φ * Φ) by simp only [mul_assoc], hL, h.permute_mul, one_mul,
    mul_one] at hx'
  rw [hx']
  simp only [mul_assoc]

/-- An element that is an associator below every degree is an associator. -/
theorem IsAssociatorBelow.isAssociator
    (h : ∀ n, IsAssociatorBelow R (n + 1) Φ) : IsAssociator R Φ :=
  ⟨GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h n).delete_zero,
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h n).delete_one,
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h n).delete_two,
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h n).mul_permute,
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h n).permute_mul,
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h n).pentagon,
    GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun n => (h n).hexagon⟩

omit [Algebra ℚ R] in
/-- The first term of a twist: by an element `1 - f` plus higher terms it adds the coboundary
of `f`. -/
theorem component_twist_sub {n : ℕ}
    (G : (CompletedChordAlgebra R (Fin 2))ˣ) (f : ChordAlgebra R (Fin 2))
    (hG0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0 G.val = 1)
    (hG : G.val - 1 ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) n)
    (hGc : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) n (G.val - 1) = -f)
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    twist R G Φ - Φ ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n ∧
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) n (twist R G Φ - Φ) =
        ChordAlgebra.pull R (Fin.insertNth (0 : Fin 3) none (fun a => some a)) f
          - ChordAlgebra.pull R (fun a => some ((0 : Fin 2).predAbove a)) f
          + ChordAlgebra.pull R (fun a => some ((1 : Fin 2).predAbove a)) f
          - ChordAlgebra.pull R (Fin.insertNth (2 : Fin 3) none (fun a => some a)) f := by
  have hGi0 := GradedCompletion.component_zero_inv (u := G) hG0
  have hGi1 : G⁻¹.val - 1 = -(G⁻¹.val * (G.val - 1)) := by
    rw [mul_sub, Units.inv_mul, mul_one]
    abel
  have hGi : G⁻¹.val - 1 ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) n := by
    rw [hGi1]
    exact Submodule.neg_mem _ (GradedCompletion.mul_mem_degreeGE_of_mem_right _ hG)
  have hGic : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) n
      (G⁻¹.val - 1) = f := by
    rw [hGi1, map_neg, GradedCompletion.component_mul_of_mem_degreeGE_right _ hG, hGi0, one_mul,
      hGc, neg_neg]
  have hp : ∀ (X : CompletedChordAlgebra R (Fin 2)),
      X - 1 ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) n →
      ∀ p : Fin 3 → Option (Fin 2),
        pull R p X - 1 ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n ∧
          GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) n (pull R p X - 1) =
            ChordAlgebra.pull R p
              (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) n (X - 1)) := by
    intro X hX p
    have h1 := pull_sub_pull_mem_degreeGE R p (x := 1) (x' := X) hX
    have h2 := component_pull_sub_pull R p n 1 X
    rw [map_one] at h1 h2
    exact ⟨h1, h2⟩
  have hΦΦ : Φ - Φ ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := by
    rw [sub_self]
    exact Submodule.zero_mem _
  have h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0
      (1 : CompletedChordAlgebra R (Fin 3)) = 1 := GradedCompletion.component_zero_one
  have a := hp _ hGi (Fin.insertNth (0 : Fin 3) none (fun a => some a))
  have b := hp _ hGi (fun a => some ((1 : Fin 2).predAbove a))
  have c := hp _ hG (fun a => some ((0 : Fin 2).predAbove a))
  have e := hp _ hG (Fin.insertNth (2 : Fin 3) none (fun a => some a))
  have s1m := GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem a.1 b.1
  have s1c := GradedCompletion.component_mul_sub_mul_of_sub_mem a.1 b.1 h1
    (component_zero_pull_eq_one R _ hGi0)
  have s2m := GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem s1m hΦΦ
  have s2c := GradedCompletion.component_mul_sub_mul_of_sub_mem s1m hΦΦ
    (by rw [one_mul]; exact h1) hΦ
  have s3m := GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem s2m c.1
  have s3c := GradedCompletion.component_mul_sub_mul_of_sub_mem s2m c.1
    (by rw [one_mul, one_mul]; exact hΦ) (component_zero_pull_eq_one R _ hG0)
  have s4m := GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem s3m e.1
  have s4c := GradedCompletion.component_mul_sub_mul_of_sub_mem s3m e.1
    (by rw [one_mul, one_mul, mul_one]; exact hΦ) (component_zero_pull_eq_one R _ hG0)
  rw [s3c, s2c, s1c, a.2, b.2, c.2, e.2, hGic, hGc, map_neg, map_neg, sub_self, map_zero,
    add_zero] at s4c
  simp only [one_mul, mul_one] at s4m s4c
  unfold twist addStrand double
  exact ⟨s4m, s4c.trans (by abel)⟩

/-- Twisting removes the term in an odd degree of an associator without odd part below. -/
theorem exists_twist_even_succ {n : ℕ} (h : IsAssociator R Φ) (hsq : IsComulSquare R Φ)
    (hodd : ∀ d < n + 1, Odd d →
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Φ = 0) :
    ∃ Ψ : CompletedChordAlgebra R (Fin 3), IsAssociator R Ψ ∧ IsComulSquare R Ψ ∧
      (∀ d < n + 1 + 1, Odd d →
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Ψ = 0) ∧
      Ψ - Φ ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) := by
  rcases Nat.even_or_odd (n + 1) with he | ho
  · refine ⟨Φ, h, hsq, fun d hd hd' => ?_, by rw [sub_self]; exact Submodule.zero_mem _⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
    · exact hodd d hlt hd'
    · exact absurd hd' (Nat.not_odd_iff_even.mpr he)
  obtain ⟨δ, hδ⟩ : ∃ δ,
      δ = GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) (n + 1) Φ := ⟨_, rfl⟩
  have hprim : ChordAlgebra.comul R (Fin 3) δ = δ ⊗ₜ[R] 1 + 1 ⊗ₜ[R] δ := by
    rw [hδ, hsq (n + 1), Finset.sum_eq_add (n + 1, 0) (0, n + 1) (by simp)]
    · simp only [h.component_zero]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨h1, h2⟩ := hne
      have hp1 : p.1 ≠ 0 := fun h' => h2 (Prod.ext h' (by simp only; omega))
      have hp2 : p.2 ≠ 0 := fun h' => h1 (Prod.ext (by simp only; omega) h')
      rcases Nat.even_or_odd p.1 with he1 | ho1
      · have ho2 : Odd p.2 := by
          rw [← hp] at ho
          exact (Nat.odd_add'.mp ho).mpr he1
        rw [hodd p.2 (by omega) ho2, TensorProduct.tmul_zero]
      · rw [hodd p.1 (by omega) ho1, TensorProduct.zero_tmul]
    · exact fun h' => absurd (by simp) h'
    · exact fun h' => absurd (by simp) h'
  have hΦ' : CompletedChordAlgebra.parity R (Fin 3) Φ - Φ ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) := by
    rw [GradedCompletion.mem_degreeGE]
    intro d hd
    rw [map_sub, component_parity]
    rcases Nat.even_or_odd d with h' | h'
    · rw [h'.neg_one_pow, one_smul, sub_self]
    · rw [hodd d hd h', smul_zero, sub_zero]
  obtain ⟨ha, hb, hc, hd⟩ := (h.isAssociatorBelow R (n + 1 + 1)).linearised R
    ((h.parity R).isAssociatorBelow R (n + 1 + 1)) hΦ' _ rfl
  obtain ⟨f, hf, hfsym, hfdel, hfψ⟩ := ChordAlgebra.exists_symmetric_coboundary R
    (Nat.succ_le_succ (Nat.zero_le n)) _ (GradedCompletion.component_mem (n + 1) _) ha hb hc hd
  obtain ⟨g, hg⟩ : ∃ g, g = algebraMap ℚ R 2⁻¹ •
      ChordAlgebra.primitivePart R (Fin 2) (n + 1) f := ⟨_, rfl⟩
  have hgmem : g ∈ ChordAlgebra.degreePart R (Fin 2) (n + 1) :=
    hg ▸ Submodule.smul_mem _ _ (ChordAlgebra.primitivePart_mem_degreePart _ hf)
  have hgprim : ChordAlgebra.comul R (Fin 2) g = g ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g := by
    rw [hg, map_smul, ChordAlgebra.comul_primitivePart _ hf, smul_add, TensorProduct.smul_tmul',
      ← TensorProduct.tmul_smul]
  have hgpull : ∀ {m : ℕ} (p : Fin m → Option (Fin 2)),
      ChordAlgebra.pull R p g = algebraMap ℚ R 2⁻¹ •
        ChordAlgebra.primitivePart R (Fin m) (n + 1) (ChordAlgebra.pull R p f) := fun p => by
    rw [hg, map_smul, ChordAlgebra.primitivePart_pull]
  have hdg : ChordAlgebra.pull R (Fin.insertNth (0 : Fin 3) none (fun a => some a)) g
      - ChordAlgebra.pull R (fun a => some ((0 : Fin 2).predAbove a)) g
      + ChordAlgebra.pull R (fun a => some ((1 : Fin 2).predAbove a)) g
      - ChordAlgebra.pull R (Fin.insertNth (2 : Fin 3) none (fun a => some a)) g = -δ := by
    have hψ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) (n + 1)
        (CompletedChordAlgebra.parity R (Fin 3) Φ - Φ) = -(δ + δ) := by
      rw [map_sub, component_parity, ho.neg_one_pow, neg_one_smul, ← hδ]
      abel
    rw [hgpull, hgpull, hgpull, hgpull, ← smul_sub, ← smul_add, ← smul_sub, ← map_sub,
      ← map_add, ← map_sub, hfψ, hψ, map_neg, map_add,
      ChordAlgebra.primitivePart_of_primitive (Nat.succ_pos n)
        (hδ ▸ GradedCompletion.component_mem (n + 1) Φ) hprim, smul_neg, ← two_smul R δ,
      smul_smul, show (2 : R) = algebraMap ℚ R 2 from (map_ofNat _ 2).symm, ← map_mul,
      inv_mul_cancel₀ two_ne_zero, map_one, one_smul]
  set x : CompletedChordAlgebra R (Fin 2) :=
    GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R (Fin 2)) (n + 1) ⟨-g, neg_mem hgmem⟩
    with hx
  have hx0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0 x = 0 := by
    rw [hx, GradedCompletion.component_ofHomogeneous, if_neg (by omega)]
  have hxm : x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) (n + 1) :=
    GradedCompletion.ofHomogeneous_mem_degreeGE _ _
  let G : (CompletedChordAlgebra R (Fin 2))ˣ :=
    ⟨GradedCompletion.exp x, GradedCompletion.exp (-x), GradedCompletion.exp_mul_exp_neg hx0, by
      have h := GradedCompletion.exp_mul_exp_neg (x := -x) (by rw [map_neg, hx0, neg_zero])
      rwa [neg_neg] at h⟩
  have hGsq : IsComulSquare R G.val := by
    refine isComulSquare_exp hx0 fun d => ?_
    rw [hx, GradedCompletion.component_ofHomogeneous]
    split_ifs
    · rw [map_neg, hgprim, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
      abel
    · rw [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  have hGpull : ∀ {m : ℕ} (p : Fin m → Option (Fin 2)),
      pull R p G.val = GradedCompletion.exp (pull R p x) := fun p =>
    GradedCompletion.map_exp _ (ChordAlgebra.pull_mem_degreePart R _) x
  have hG1 : ∀ i : Fin 2, delete R i G.val = 1 := by
    intro i
    rw [delete, hGpull, show pull R (fun a => some (i.succAbove a)) x = 0 by
      refine GradedCompletion.ext fun d => ?_
      simp only [pull, GradedCompletion.component_map]
      rw [hx, GradedCompletion.component_ofHomogeneous, map_zero]
      split_ifs
      · rw [map_neg, hgpull, hfdel i, map_zero, smul_zero, neg_zero]
      · exact map_zero _, GradedCompletion.exp_zero]
  have hGsym : permute R (Equiv.swap 0 1) G.val = G.val := by
    rw [permute, hGpull]
    congr 1
    refine GradedCompletion.ext fun d => ?_
    simp only [pull, GradedCompletion.component_map]
    rw [hx, GradedCompletion.component_ofHomogeneous]
    split_ifs
    · rw [map_neg, hgpull, hfsym, ← hg]
    · exact map_zero _
  have hG0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0 G.val = 1 :=
    GradedCompletion.component_zero_exp x
  have hGx : G.val - 1 ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) (n + 1) ∧
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) (n + 1) (G.val - 1) = -g := by
    have hexp : ∀ d ≤ n + 1,
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) d (G.val - 1) =
          GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) d x := by
      intro d hd
      have hx2 : ∀ k, 2 ≤ k →
          GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) d (x ^ k) = 0 := by
        intro k hk
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        have hxx : x * x ∈
            GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 2)) (n + 1 + 1) := by
          rw [GradedCompletion.mem_degreeGE]
          intro e he
          rw [GradedCompletion.component_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          by_cases hp1 : p.1 < n + 1
          · rw [GradedCompletion.mem_degreeGE.mp hxm p.1 hp1, zero_mul]
          · rw [GradedCompletion.mem_degreeGE.mp hxm p.2 (by omega), mul_zero]
        rw [pow_add, pow_two]
        exact GradedCompletion.mem_degreeGE.mp
          (GradedCompletion.mul_mem_degreeGE_of_mem_right _ hxx) d (by omega)
      show GradedCompletion.component _ d (GradedCompletion.exp x - 1) = _
      rw [map_sub, GradedCompletion.component_exp]
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · simp [hx0]
      · rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
        · rw [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul, pow_one,
            GradedCompletion.component_one, if_neg hd0.ne', sub_zero]
        · intro k _ hk
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · rw [pow_zero, GradedCompletion.component_one, if_neg hd0.ne', smul_zero]
          · rw [hx2 k (by omega), smul_zero]
    refine ⟨GradedCompletion.mem_degreeGE.mpr fun d hd => ?_, ?_⟩
    · rw [hexp d hd.le, GradedCompletion.mem_degreeGE.mp hxm d hd]
    · rw [hexp (n + 1) le_rfl, hx, GradedCompletion.component_ofHomogeneous_self]
  obtain ⟨htm, htc⟩ := component_twist_sub R G g hG0 hGx.1 hGx.2 h.component_zero
  refine ⟨twist R G Φ,
    isAssociator_twist R h G hGsym ⟨1, by rw [hG1, map_one]⟩ ⟨1, by rw [hG1, map_one]⟩, ?_, ?_,
    htm⟩
  · have hGi : IsComulSquare R G⁻¹.val := hGsq.of_mul_eq_one G.mul_inv G.inv_mul
    exact ((((hGi.pull _).mul (hGi.pull _)).mul hsq).mul (hGsq.pull _)).mul (hGsq.pull _)
  · intro d hd hd'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
    · have e := GradedCompletion.mem_degreeGE.mp htm d hlt
      rw [map_sub, sub_eq_zero] at e
      rw [e, hodd d hlt hd']
    · rw [map_sub, sub_eq_iff_eq_add] at htc
      rw [htc, hdg, ← hδ, neg_add_cancel]

/-- An associator whose coproduct is its square gives one that moreover has no part of odd
degree. -/
theorem exists_isAssociator_even (h : IsAssociator R Φ) (hsq : IsComulSquare R Φ) :
    ∃ Ψ : CompletedChordAlgebra R (Fin 3), IsAssociator R Ψ ∧ IsComulSquare R Ψ ∧
      ∀ d, (-1 : R) ^ d • GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Ψ =
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d Ψ := by
  let P : ℕ → CompletedChordAlgebra R (Fin 3) → Prop := fun n X => IsAssociator R X ∧
    IsComulSquare R X ∧ ∀ d < n + 1, Odd d →
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d X = 0
  have step : ∀ n X, P n X → ∃ Y, P (n + 1) Y ∧
      Y - X ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) := by
    rintro n X ⟨h1, h2, h3⟩
    obtain ⟨Y, y1, y2, y3, y4⟩ := exists_twist_even_succ R h1 h2 h3
    exact ⟨Y, ⟨y1, y2, y3⟩, y4⟩
  choose! next hnext using step
  let S : ℕ → CompletedChordAlgebra R (Fin 3) := fun n => Nat.rec Φ (fun n X => next n X) n
  have hP : ∀ n, P n (S n) := by
    intro n
    induction n with
    | zero => exact ⟨h, hsq, fun d hd hd' => by obtain rfl : d = 0 := (by omega); simp at hd'⟩
    | succ n ih => exact (hnext n (S n) ih).1
  obtain ⟨L, hL⟩ := GradedCompletion.exists_forall_sub_mem_degreeGE S
    fun n => (hnext n (S n) (hP n)).2
  have hc : ∀ {d n : ℕ}, d < n + 1 →
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d L =
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d (S n) := fun {d n} hd =>
    GradedCompletion.component_eq_of_sub_mem_degreeGE (hL n) hd
  refine ⟨L, IsAssociatorBelow.isAssociator R fun n =>
      ((hP n).1.isAssociatorBelow R (n + 1)).congr R (hL n), fun d => ?_, fun d => ?_⟩
  · rw [hc (Nat.lt_succ_self d), (hP d).2.1 d]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [hc (n := d) (by omega), hc (n := d) (by omega)]
  · rcases Nat.even_or_odd d with he | ho
    · rw [he.neg_one_pow, one_smul]
    · rw [hc (Nat.lt_succ_self d), (hP d).2.2 d (Nat.lt_succ_self d) ho, smul_zero]

end

end StrandChord
