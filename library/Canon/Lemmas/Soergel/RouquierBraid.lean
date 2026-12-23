import Canon.Lemmas.Soergel.RightFree
import Canon.Lemmas.Soergel.ExtensionWords
import Canon.Lemmas.Soergel.Trace
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Braid.MarkovWord

/-!
# The Rouquier complex of a braid

Rouquier complexes are defined for braid words, and words of the same braid have homotopy
equivalent complexes. For the calculus with braids it is convenient to have a complex for each
element of the braid group: `Soergel.rouquierBraid k n b` is the Rouquier complex of a chosen word
of the braid `b`. Up to homotopy equivalence it is multiplicative, and identities between braids
can be used by rewriting.

## Main definitions

* `Soergel.rouquierBraid k n b`: the Rouquier complex, in the normalisation of Elias and
  Hogancamp, of a word of the braid `b`.
* `Soergel.commutingBraids M`: the subgroup of the braids whose Rouquier complexes commute with
  the complex `M`, up to homotopy equivalence.

## Main results

* `Soergel.htpyEquiv_rouquierBraid_mk`: for the braid of a word it is the complex of the word.
* `Soergel.htpyEquiv_rouquierBraid_one`, `Soergel.htpyEquiv_rouquierBraid_mul`,
  `Soergel.htpyEquiv_rouquierBraid_mul_inv`, `Soergel.htpyEquiv_rouquierBraid_inv_mul`: the
  complex of `1` is `R`, the complex of a product is the tensor product, and the complexes of a
  braid and of its inverse are inverse to each other.
* `Soergel.htpyEquiv_rouquierBraid_inclSucc`: adding a strand to the braid adds a variable to
  the complex.
* `Soergel.HHH.nonempty_linearEquiv_tensor_comm`: the trace property of triply graded homology,
  for complexes with models that are free on the right.
* `Soergel.HHH.nonempty_linearEquiv_conj`: triply graded homology is invariant under
  conjugation by the Rouquier complex of a braid.
-/

namespace Soergel

open BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ)

/-- Every braid is the braid of a word, given by the list of its letters. -/
theorem exists_mk_mk_eq (b : Braid.BraidGroup n) :
    ∃ w : List (Fin (n - 1) × Bool), Braid.BraidGroup.mk n (FreeGroup.mk w) = b := by
  obtain ⟨W, rfl⟩ := Braid.BraidGroup.mk_surjective n b
  obtain ⟨u, rfl⟩ := Quot.exists_rep W
  exact ⟨u, rfl⟩

/-- A Rouquier complex of a braid `b` on `n` strands, in the normalisation of Elias and
Hogancamp: the Rouquier complex of a chosen word of `b`. Another word gives a homotopy
equivalent complex (`Soergel.htpyEquiv_rouquierBraid_of_mk_eq`). -/
noncomputable def rouquierBraid (b : Braid.BraidGroup n) : BimoduleComplex k n :=
  rouquierEH k n (Classical.choose (exists_mk_mk_eq n b))

variable {k n}

/-- The Rouquier complex of a braid is homotopy equivalent to the Rouquier complex of each of
its words. -/
theorem htpyEquiv_rouquierBraid_of_mk_eq {b : Braid.BraidGroup n} {w : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = b) :
    HtpyEquiv (rouquierBraid k n b) (rouquierEH k n w) :=
  rouquierEH_htpyEquiv_of_mk_eq k n _ _
    ((Classical.choose_spec (exists_mk_mk_eq n b)).trans h.symm)

variable (k n)

/-- The Rouquier complex of the braid of a word is homotopy equivalent to the Rouquier complex
of the word. -/
theorem htpyEquiv_rouquierBraid_mk (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (rouquierBraid k n (Braid.BraidGroup.mk n (FreeGroup.mk w))) (rouquierEH k n w) :=
  htpyEquiv_rouquierBraid_of_mk_eq rfl

/-- The Rouquier complex of the trivial braid is the regular bimodule. -/
theorem htpyEquiv_rouquierBraid_one : HtpyEquiv (rouquierBraid k n 1) (regular k n) :=
  htpyEquiv_rouquierBraid_of_mk_eq (w := []) (map_one _)

/-- The Rouquier complex of a product of braids is the tensor product of their Rouquier
complexes. -/
theorem htpyEquiv_rouquierBraid_mul (a b : Braid.BraidGroup n) :
    HtpyEquiv (rouquierBraid k n (a * b)) ((rouquierBraid k n a).tensor (rouquierBraid k n b)) := by
  obtain ⟨wa, rfl⟩ := exists_mk_mk_eq n a
  obtain ⟨wb, rfl⟩ := exists_mk_mk_eq n b
  have h : Braid.BraidGroup.mk n (FreeGroup.mk (wa ++ wb)) =
      Braid.BraidGroup.mk n (FreeGroup.mk wa) * Braid.BraidGroup.mk n (FreeGroup.mk wb) := by
    rw [← map_mul, FreeGroup.mul_mk]
  exact ((htpyEquiv_rouquierBraid_of_mk_eq h).trans (htpyEquiv_rouquierEH_append wa wb)).trans
    ((htpyEquiv_rouquierBraid_mk k n wa).tensor (htpyEquiv_rouquierBraid_mk k n wb)).symm

/-- The Rouquier complex of an Artin generator is the complex of a positive crossing. -/
theorem htpyEquiv_rouquierBraid_σ (i : Fin (n - 1)) :
    HtpyEquiv (rouquierBraid k n (Braid.BraidGroup.σ i)) (positiveEH k n i) :=
  (htpyEquiv_rouquierBraid_of_mk_eq (w := [(i, true)]) rfl).trans
    (HtpyEquiv.rightUnit (positiveEH k n i))

/-- The Rouquier complex of the inverse of an Artin generator is the complex of a negative
crossing. -/
theorem htpyEquiv_rouquierBraid_σ_inv (i : Fin (n - 1)) :
    HtpyEquiv (rouquierBraid k n (Braid.BraidGroup.σ i)⁻¹) (negativeEH k n i) :=
  (htpyEquiv_rouquierBraid_of_mk_eq (w := [(i, false)])
    (by rw [← Braid.BraidGroup.mk_of, ← map_inv]; rfl)).trans
    (HtpyEquiv.rightUnit (negativeEH k n i))

/-- The Rouquier complexes of a braid and of its inverse are inverse to each other. -/
theorem htpyEquiv_rouquierBraid_mul_inv (b : Braid.BraidGroup n) :
    HtpyEquiv ((rouquierBraid k n b).tensor (rouquierBraid k n b⁻¹)) (regular k n) := by
  have h := htpyEquiv_rouquierBraid_mul k n b b⁻¹
  rw [mul_inv_cancel] at h
  exact h.symm.trans (htpyEquiv_rouquierBraid_one k n)

/-- The Rouquier complexes of a braid and of its inverse are inverse to each other. -/
theorem htpyEquiv_rouquierBraid_inv_mul (b : Braid.BraidGroup n) :
    HtpyEquiv ((rouquierBraid k n b⁻¹).tensor (rouquierBraid k n b)) (regular k n) := by
  have h := htpyEquiv_rouquierBraid_mul k n b⁻¹ b
  rw [inv_mul_cancel] at h
  exact h.symm.trans (htpyEquiv_rouquierBraid_one k n)

/-- **Adding a strand.** The Rouquier complex of a braid on `n` strands, read on `n + 1` strands
with a straight last strand, is the Rouquier complex of the braid with a variable added. -/
theorem htpyEquiv_rouquierBraid_inclSucc (b : Braid.BraidGroup n) :
    HtpyEquiv (rouquierBraid k (n + 1) (Braid.BraidGroup.inclSucc n b))
      (rouquierBraid k n b).extend := by
  obtain ⟨w, rfl⟩ := exists_mk_mk_eq n b
  exact ((htpyEquiv_rouquierBraid_of_mk_eq (Braid.BraidGroup.inclSucc_mk_mk n w).symm).trans
    (htpyEquiv_rouquierEH_map_extend k n w)).trans (htpyEquiv_rouquierBraid_mk k n w).symm.extend

/-! ### Models that are free on the right -/

variable {k n}

/-- The tensor product of the Rouquier complex of a braid word with a complex that has a model
free on the right has a model free on the right. -/
theorem exists_rightFree_htpyEquiv_rouquierEH_tensor (w : List (Fin (n - 1) × Bool))
    {X : BimoduleComplex k n} (hX : ∃ X' : BimoduleComplex k n, X'.RightFree ∧ HtpyEquiv X X') :
    ∃ Y : BimoduleComplex k n, Y.RightFree ∧ HtpyEquiv ((rouquierEH k n w).tensor X) Y := by
  induction w with
  | nil =>
    obtain ⟨X', hX', h⟩ := hX
    exact ⟨X', hX', (HtpyEquiv.leftUnit X).trans h⟩
  | cons x w ih =>
    obtain ⟨Y, hY, h⟩ := ih
    obtain ⟨i, b⟩ := x
    cases b
    · exact ⟨Fm (lo n i) (hi n i) Y, hY.Fm _ _,
        (HtpyEquiv.assoc _ _ _).trans (htpyEquiv_negativeEH_tensor_of i h)⟩
    · exact ⟨Fp (lo n i) (hi n i) Y, hY.Fp _ _,
        (HtpyEquiv.assoc _ _ _).trans (htpyEquiv_positiveEH_tensor_of i h)⟩

/-- The Rouquier complex of a braid has a model that is free on the right. -/
theorem exists_rightFree_htpyEquiv_rouquierBraid (b : Braid.BraidGroup n) :
    ∃ Y : BimoduleComplex k n, Y.RightFree ∧ HtpyEquiv (rouquierBraid k n b) Y :=
  exists_rightFree_htpyEquiv_rouquierEH _

/-- The tensor product of the Rouquier complex of a braid with a complex that has a model free
on the right has a model free on the right. -/
theorem exists_rightFree_htpyEquiv_rouquierBraid_tensor (b : Braid.BraidGroup n)
    {X : BimoduleComplex k n} (hX : ∃ X' : BimoduleComplex k n, X'.RightFree ∧ HtpyEquiv X X') :
    ∃ Y : BimoduleComplex k n, Y.RightFree ∧ HtpyEquiv ((rouquierBraid k n b).tensor X) Y :=
  exists_rightFree_htpyEquiv_rouquierEH_tensor _ hX

/-! ### The trace property and conjugation -/

/-- **The trace property.** For two complexes of graded bimodules that have models free on the
right, the triply graded homology of the tensor product does not depend on the order of the
factors. -/
theorem HHH.nonempty_linearEquiv_tensor_comm {M N : BimoduleComplex k n}
    (hM : ∃ M' : BimoduleComplex k n, M'.RightFree ∧ HtpyEquiv M M')
    (hN : ∃ N' : BimoduleComplex k n, N'.RightFree ∧ HtpyEquiv N N') (a j b : ℤ) :
    Nonempty (HHH (M.tensor N) a j b ≃ₗ[k] HHH (N.tensor M) a j b) := by
  obtain ⟨M', hM', hMM'⟩ := hM
  obtain ⟨N', hN', hNN'⟩ := hN
  obtain ⟨e₁⟩ := (hMM'.tensor hNN').homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₂⟩ := tripleHomology_tensor_comm M' N' hM' hN' ((n : ℤ) - j) (a + 2 * j) b
  obtain ⟨e₃⟩ := (hNN'.tensor hMM').homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  exact ⟨e₁.trans ((HHH.equivTripleHomology (M'.tensor N') a j b).trans
    (e₂.trans ((HHH.equivTripleHomology (N'.tensor M') a j b).symm.trans e₃.symm)))⟩

/-- **Invariance under conjugation.** For a complex `X` with a model free on the right and a
braid `b`, the triply graded homology of `F(b) ⊗ X ⊗ F(b⁻¹)` is that of `X`. -/
theorem HHH.nonempty_linearEquiv_conj (b : Braid.BraidGroup n) {X : BimoduleComplex k n}
    (hX : ∃ X' : BimoduleComplex k n, X'.RightFree ∧ HtpyEquiv X X') (a j l : ℤ) :
    Nonempty (HHH (((rouquierBraid k n b).tensor X).tensor (rouquierBraid k n b⁻¹)) a j l ≃ₗ[k]
      HHH X a j l) := by
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_tensor_comm
    (exists_rightFree_htpyEquiv_rouquierBraid_tensor b hX)
    (exists_rightFree_htpyEquiv_rouquierBraid b⁻¹) a j l
  have h : HtpyEquiv ((rouquierBraid k n b⁻¹).tensor ((rouquierBraid k n b).tensor X)) X :=
    ((HtpyEquiv.assoc _ _ _).symm.trans
      ((htpyEquiv_rouquierBraid_inv_mul k n b).tensor (HtpyEquiv.refl X))).trans
      (HtpyEquiv.leftUnit X)
  obtain ⟨e₂⟩ := h.homotopyEquivalent.nonempty_linearEquiv_HHH a j l
  exact ⟨e₁.trans e₂⟩

/-! ### Braids that commute with a complex -/

/-- The braids whose Rouquier complexes commute with a complex of graded bimodules `M` up to
homotopy equivalence, `F(b) ⊗ M ≃ M ⊗ F(b)`: a subgroup of the braid group. -/
def commutingBraids (M : BimoduleComplex k n) : Subgroup (Braid.BraidGroup n) where
  carrier := {b | HtpyEquiv ((rouquierBraid k n b).tensor M) (M.tensor (rouquierBraid k n b))}
  one_mem' :=
    (((htpyEquiv_rouquierBraid_one k n).tensor (HtpyEquiv.refl M)).trans
      (HtpyEquiv.leftUnit M)).trans
      (((HtpyEquiv.refl M).tensor (htpyEquiv_rouquierBraid_one k n)).trans
        (HtpyEquiv.rightUnit M)).symm
  mul_mem' {a b} ha hb := by
    have ha' : HtpyEquiv ((rouquierBraid k n a).tensor M) (M.tensor (rouquierBraid k n a)) := ha
    have hb' : HtpyEquiv ((rouquierBraid k n b).tensor M) (M.tensor (rouquierBraid k n b)) := hb
    have h1 : HtpyEquiv ((rouquierBraid k n (a * b)).tensor M)
        ((rouquierBraid k n a).tensor ((rouquierBraid k n b).tensor M)) :=
      ((htpyEquiv_rouquierBraid_mul k n a b).tensor (HtpyEquiv.refl M)).trans
        (HtpyEquiv.assoc _ _ _)
    have h2 : HtpyEquiv ((rouquierBraid k n a).tensor ((rouquierBraid k n b).tensor M))
        ((M.tensor (rouquierBraid k n a)).tensor (rouquierBraid k n b)) :=
      (((HtpyEquiv.refl _).tensor hb').trans (HtpyEquiv.assoc _ _ _).symm).trans
        (ha'.tensor (HtpyEquiv.refl _))
    have h3 : HtpyEquiv ((M.tensor (rouquierBraid k n a)).tensor (rouquierBraid k n b))
        (M.tensor (rouquierBraid k n (a * b))) :=
      (HtpyEquiv.assoc _ _ _).trans
        ((HtpyEquiv.refl M).tensor (htpyEquiv_rouquierBraid_mul k n a b).symm)
    exact (h1.trans h2).trans h3
  inv_mem' {b} hb := by
    have hb' : HtpyEquiv ((rouquierBraid k n b).tensor M) (M.tensor (rouquierBraid k n b)) := hb
    have h1 : HtpyEquiv ((rouquierBraid k n b⁻¹).tensor M)
        (((rouquierBraid k n b⁻¹).tensor (M.tensor (rouquierBraid k n b))).tensor
          (rouquierBraid k n b⁻¹)) :=
      (((HtpyEquiv.refl _).tensor (((HtpyEquiv.refl M).tensor
        (htpyEquiv_rouquierBraid_mul_inv k n b)).trans (HtpyEquiv.rightUnit M)).symm).trans
        ((HtpyEquiv.refl _).tensor (HtpyEquiv.assoc _ _ _).symm)).trans
        (HtpyEquiv.assoc _ _ _).symm
    have h2 : HtpyEquiv (((rouquierBraid k n b⁻¹).tensor
        ((rouquierBraid k n b).tensor M)).tensor (rouquierBraid k n b⁻¹))
        (M.tensor (rouquierBraid k n b⁻¹)) :=
      (((HtpyEquiv.assoc _ _ _).symm.trans
        ((htpyEquiv_rouquierBraid_inv_mul k n b).tensor (HtpyEquiv.refl M))).trans
        (HtpyEquiv.leftUnit M)).tensor (HtpyEquiv.refl _)
    exact (h1.trans (((HtpyEquiv.refl _).tensor hb'.symm).tensor (HtpyEquiv.refl _))).trans h2

theorem mem_commutingBraids {M : BimoduleComplex k n} {b : Braid.BraidGroup n} :
    b ∈ commutingBraids M ↔
      HtpyEquiv ((rouquierBraid k n b).tensor M) (M.tensor (rouquierBraid k n b)) :=
  Iff.rfl

end Soergel
