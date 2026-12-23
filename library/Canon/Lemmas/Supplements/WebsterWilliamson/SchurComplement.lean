import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Schur complements

Where a square block of a square matrix is invertible, the determinant of the matrix is, up to
units, that of the Schur complement of the block. Over a field the rows and columns can be chosen
such that the Schur complement is zero.

## Main definitions and results

* `Supplements.schur M`: the Schur complement, multiplied by the determinant of the block.
* `Supplements.associated_det_schur`: its determinant.
* `Supplements.exists_lift_schur`: a matrix lifts along an ideal with square zero, with any lift
  of its Schur complement.
* `Supplements.exists_schur_eq_zero`: the choice of the block over a field.
-/

open Matrix

namespace Supplements

section Schur

variable {α β : Type*} [Fintype α] [DecidableEq α] {A B : Type*} [CommRing A] [CommRing B]

/-- The Schur complement of the upper left block of a matrix, multiplied by the determinant of this
block. -/
def schur (M : Matrix (α ⊕ β) (α ⊕ β) A) : Matrix β β A :=
  M.toBlocks₁₁.det • M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁.adjugate * M.toBlocks₁₂

/-- Homomorphisms of rings preserve Schur complements. -/
theorem map_schur (f : A →+* B) (M : Matrix (α ⊕ β) (α ⊕ β) A) :
    (schur M).map f = schur (M.map f) := by
  have h₁ : (M.map f).toBlocks₁₁ = f.mapMatrix M.toBlocks₁₁ := rfl
  rw [schur, schur, Matrix.map_sub _ (map_sub f), Matrix.map_smul' _ _ _ (map_mul f),
    Matrix.map_mul, Matrix.map_mul, h₁, ← RingHom.map_det, ← RingHom.map_adjugate]
  rfl

/-- The determinant of the Schur complement of an invertible block is the determinant of the matrix,
up to units. -/
theorem associated_det_schur [Fintype β] [DecidableEq β] {M : Matrix (α ⊕ β) (α ⊕ β) A}
    (hM : IsUnit M.toBlocks₁₁.det) : Associated (schur M).det M.det := by
  let := invertibleOfIsUnitDet _ hM
  have h : schur M = M.toBlocks₁₁.det •
      (M.toBlocks₂₂ - M.toBlocks₂₁ * ⅟M.toBlocks₁₁ * M.toBlocks₁₂) := by
    rw [schur, smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, invOf_eq_nonsing_inv, inv_def,
      smul_smul, Ring.mul_inverse_cancel _ hM, one_smul]
  have h' := det_fromBlocks₁₁ M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
  rw [fromBlocks_toBlocks] at h'
  rw [h, det_smul, h']
  exact (associated_unit_mul_left _ _ (hM.pow _)).trans (associated_unit_mul_right _ _ hM)

/-- If a block of a matrix is invertible, then the matrix lifts along an ideal with square zero,
with any lift of the Schur complement. The matrix can have other rows and columns. -/
theorem exists_lift_schur {n m : Type*} {I : Ideal B} (hI : I ^ 2 = ⊥) (e : α ⊕ β ↪ n)
    (e' : α ⊕ β ↪ m) {M : Matrix n m (B ⧸ I)} (hM : IsUnit (M.submatrix e e').toBlocks₁₁.det)
    {w : Matrix β β B} (hw : w.map (Ideal.Quotient.mk I) = schur (M.submatrix e e')) :
    ∃ M' : Matrix n m B, M'.map (Ideal.Quotient.mk I) = M ∧ schur (M'.submatrix e e') = w := by
  let π := Ideal.Quotient.mk I
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : Matrix n m B, M₀.map π = M :=
    ⟨.of fun i j ↦ (Ideal.Quotient.mk_surjective (M i j)).choose,
      Matrix.ext fun i j ↦ (Ideal.Quotient.mk_surjective (M i j)).choose_spec⟩
  let N := M₀.submatrix e e'
  have hN : N.map π = M.submatrix e e' := by rw [← hM₀]; rfl
  have hN' : IsUnit N.toBlocks₁₁.det := by
    refine (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1 ?_
    have h := π.map_det N.toBlocks₁₁
    change IsUnit (π _)
    rw [h]
    change IsUnit (N.map π).toBlocks₁₁.det
    rwa [hN]
  let d : Matrix β β B := Ring.inverse N.toBlocks₁₁.det •
    (w + N.toBlocks₂₁ * N.toBlocks₁₁.adjugate * N.toBlocks₁₂)
  let i : β → n := fun b ↦ e (.inr b)
  let i' : β → m := fun b ↦ e' (.inr b)
  have hi : Function.Injective (Prod.map i i') :=
    (e.injective.comp Sum.inr_injective).prodMap (e'.injective.comp Sum.inr_injective)
  let M' : Matrix n m B := .of (Function.curry (Function.extend (Prod.map i i')
    (Function.uncurry d) (Function.uncurry M₀)))
  have h₂₂ (b b' : β) : M' (i b) (i' b') = d b b' := hi.extend_apply _ _ (b, b')
  have h {x : n} {y : m} (h : (x, y) ∉ Set.range (Prod.map i i')) : M' x y = M₀ x y :=
    Function.extend_apply' _ _ _ h
  have h₁₁ : (M'.submatrix e e').toBlocks₁₁ = N.toBlocks₁₁ := by
    ext a a'
    refine h ?_
    rintro ⟨⟨b, b'⟩, h⟩
    exact Sum.inr_ne_inl (e.injective congr(($h).1))
  have h₁₂ : (M'.submatrix e e').toBlocks₁₂ = N.toBlocks₁₂ := by
    ext a a'
    refine h ?_
    rintro ⟨⟨b, b'⟩, h⟩
    exact Sum.inr_ne_inl (e.injective congr(($h).1))
  have h₂₁ : (M'.submatrix e e').toBlocks₂₁ = N.toBlocks₂₁ := by
    ext a a'
    refine h ?_
    rintro ⟨⟨b, b'⟩, h⟩
    exact Sum.inr_ne_inl (e'.injective congr(($h).2))
  have h₂₂' : (M'.submatrix e e').toBlocks₂₂ = d := by
    ext b b'
    exact h₂₂ b b'
  have hd : N.toBlocks₁₁.det • d = w + N.toBlocks₂₁ * N.toBlocks₁₁.adjugate * N.toBlocks₁₂ := by
    rw [smul_smul, Ring.mul_inverse_cancel _ hN', one_smul]
  have hd' : d.map π = (M.submatrix e e').toBlocks₂₂ := by
    refine hM.smul_left_cancel.1 ?_
    have h₁ : π N.toBlocks₁₁.det = (M.submatrix e e').toBlocks₁₁.det := by
      rw [← hN]
      exact π.map_det _
    have h₂ := congr_arg (Matrix.map · π) hd
    rw [Matrix.map_smul' _ _ _ (map_mul π), Matrix.map_add _ (map_add π), hw, h₁] at h₂
    rw [h₂, schur, ← hN, Matrix.map_mul, Matrix.map_mul]
    exact (congr_arg (_ - _ * · * _ + _) (π.map_adjugate N.toBlocks₁₁).symm).trans
      (sub_add_cancel _ _)
  refine ⟨M', ?_, ?_⟩
  · ext x y
    by_cases hxy : (x, y) ∈ Set.range (Prod.map i i')
    · obtain ⟨⟨b, b'⟩, h⟩ := hxy
      obtain rfl : i b = x := congr(($h).1)
      obtain rfl : i' b' = y := congr(($h).2)
      rw [map_apply, h₂₂]
      exact congr($hd' b b')
    · rw [map_apply, h hxy, ← hM₀]
      rfl
  · rw [schur, h₁₁, h₁₂, h₂₁, h₂₂', hd, add_sub_cancel_right]

end Schur

/-- Some of the first `j` numbers come first in an enumeration of all of them. -/
theorem exists_equiv_sum {m j : ℕ} (f : Fin m ↪ Fin j) :
    ∃ e : Fin m ⊕ Fin (j - m) ≃ Fin j, ∀ a, e (.inl a) = f a := by
  have h : Fintype.card {x // x ∉ Set.range f} = j - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      ← Fintype.card_congr (Equiv.ofInjective f f.injective), Fintype.card_fin]
  exact ⟨((Equiv.ofInjective f f.injective).sumCongr (Fintype.equivFinOfCardEq h).symm).trans
    (Equiv.Set.sumCompl (Set.range f)), fun a ↦ rfl⟩

/-- Over a field a square matrix has a square block with nonzero determinant whose Schur complement
is zero: the rows and columns of a nonzero minor of maximal size. -/
theorem exists_schur_eq_zero {K : Type*} [Field K] {j : ℕ} (N : Matrix (Fin j) (Fin j) K) :
    ∃ (m r : ℕ) (e e' : Fin m ⊕ Fin r ≃ Fin j), (N.submatrix e e').toBlocks₁₁.det ≠ 0 ∧
      schur (N.submatrix e e') = 0 := by
  classical
  let P (m : ℕ) : Prop := ∃ f g : Fin m ↪ Fin j, (N.submatrix f g).det ≠ 0
  have h₀ : P 0 := ⟨Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty, by simp⟩
  obtain ⟨m, ⟨f, g, hfg⟩, hm⟩ : ∃ m, P m ∧ ¬ P (m + 1) := by
    by_contra! h
    obtain ⟨f, -⟩ : P (j + 1) := Nat.rec h₀ h (j + 1)
    simpa using Fintype.card_le_of_embedding f
  obtain ⟨e, he⟩ := exists_equiv_sum f
  obtain ⟨e', he'⟩ := exists_equiv_sum g
  have h₁₁ : (N.submatrix e e').toBlocks₁₁ = N.submatrix f g :=
    Matrix.ext fun a b ↦ congr_arg₂ N (he a) (he' b)
  refine ⟨m, j - m, e, e', h₁₁ ▸ hfg, Matrix.ext fun p q ↦ by_contra fun hpq ↦ ?_⟩
  let i (p : Fin (j - m)) : Fin m ⊕ Fin 1 ↪ Fin m ⊕ Fin (j - m) :=
    .sumMap (.refl _) ⟨fun _ ↦ p, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let M := (N.submatrix e e').submatrix (i p) (i q)
  have hM : M.det ≠ 0 := by
    have h := associated_det_schur (M := M) (h₁₁ ▸ hfg : M.toBlocks₁₁.det ≠ 0).isUnit
    rw [det_fin_one] at h
    exact fun h' ↦ hpq (associated_zero_iff_eq_zero _ |>.1 (h' ▸ h))
  let s : Fin (m + 1) ≃ Fin m ⊕ Fin 1 := finSumFinEquiv.symm
  exact hm ⟨(s.toEmbedding.trans (i p)).trans e.toEmbedding,
    (s.toEmbedding.trans (i q)).trans e'.toEmbedding, by
      rwa [← det_submatrix_equiv_self s] at hM⟩

end Supplements
