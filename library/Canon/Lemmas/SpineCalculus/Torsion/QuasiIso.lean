/-
The torsion of the cone of a quasi-isomorphism.
-/
import Canon.Lemmas.SpineCalculus.Torsion.Cone

/-!
# Cones of quasi-isomorphisms

A chain map of complexes of matrices over a commutative ring that is bijective on the homology,
in the elementary sense, has a contractible cone, so that over a field the torsion of the cone is
the image of a unit (`exists_unit_matTorsion_coneMat_map`): it is not zero
(`matTorsion_coneMat_ne_zero`), and it is a sign for integral matrices
(`exists_matTorsion_coneMat_intCast`).
-/

open Matrix

namespace SpineCalculus.Torsion

section Exact

variable {R : Type} [CommRing R] {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]

/-- An exact complex of matrices has a contraction. -/
theorem exists_contraction {M : ∀ n, Matrix (ι n) (ι (n + 1)) R}
    (hM : ∀ n, M n * M (n + 1) = 0) (h0 : ∀ x : ι 0 → R, ∃ y, M 0 *ᵥ y = x)
    (h1 : ∀ i (x : ι (i + 1) → R), M i *ᵥ x = 0 → ∃ y, M (i + 1) *ᵥ y = x) :
    ∃ S : ∀ n, Matrix (ι (n + 1)) (ι n) R,
      M 0 * S 0 = 1 ∧ ∀ i, M (i + 1) * S (i + 1) + S i * M i = 1 := by
  let E : ∀ n, ι n ≃ Fin (Fintype.card (ι n)) := fun n => Fintype.equivFin (ι n)
  obtain ⟨S, hS0, hS⟩ := _root_.Torsion.exists_contraction_of_exact
    (fun n => (M n).submatrix (E n).symm (E (n + 1)).symm)
    (fun n => by rw [submatrix_mul_equiv, hM n, submatrix_zero, Pi.zero_apply, Pi.zero_apply])
    (fun x => by
      obtain ⟨y, hy⟩ := h0 (x ∘ E 0)
      refine ⟨y ∘ (E 1).symm, ?_⟩
      rw [submatrix_mulVec_equiv, Equiv.symm_symm]
      funext j
      simp [Function.comp_def, hy])
    (fun i x hx => by
      rw [submatrix_mulVec_equiv, Equiv.symm_symm] at hx
      obtain ⟨y, hy⟩ := h1 i (x ∘ E (i + 1)) (funext fun j => by
        simpa using congrFun hx (E i j))
      refine ⟨y ∘ (E (i + 1 + 1)).symm, ?_⟩
      rw [submatrix_mulVec_equiv, Equiv.symm_symm]
      funext j
      simp [Function.comp_def, hy])
  refine ⟨fun n => (S n).submatrix (E (n + 1)) (E n), ?_, fun i => ?_⟩
  · have h := congrArg (fun A => A.submatrix (E 0) (E 0)) hS0
    simp only [submatrix_one_equiv] at h
    rw [← h, ← submatrix_mul_equiv _ _ _ (E 1), submatrix_submatrix]
    simp
  · have h := congrArg (fun A => A.submatrix (E (i + 1)) (E (i + 1))) (hS i)
    simp only [submatrix_one_equiv, submatrix_add] at h
    rw [← h, Pi.add_apply, Pi.add_apply, ← submatrix_mul_equiv _ _ _ (E (i + 1 + 1)),
      ← submatrix_mul_equiv _ _ _ (E i), submatrix_submatrix, submatrix_submatrix]
    simp

end Exact

section Cone

variable {R : Type} [CommRing R] {ι ι' : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Fintype (ι' n)]
  {M : ∀ n, Matrix (ι n) (ι (n + 1)) R} {M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) R}
  {f : ∀ n, Matrix (ι n) (ι' n) R}

/-- The differential of the cone on a pair of vectors. -/
theorem coneMat_mulVec_sumElim (n : ℕ) (x : ι (n + 1) → R) (y : shiftIdx ι' (n + 1) → R) :
    coneMat M M' f n *ᵥ Sum.elim x y =
      Sum.elim (M n *ᵥ x + (-1 : R) ^ n • (f n *ᵥ y)) (shiftMat M' n *ᵥ y) := by
  unfold coneMat
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add,
    smul_mulVec]

/-- The cone of a chain map onto on the homology of degree `0` is onto in degree `0`. -/
theorem exists_coneMat_mulVec_eq_zero
    (hsurj₀ : ∀ x : ι 0 → R, ∃ y w, x = f 0 *ᵥ y + M 0 *ᵥ w)
    (x : ι 0 ⊕ shiftIdx ι' 0 → R) : ∃ y, coneMat M M' f 0 *ᵥ y = x := by
  obtain ⟨y, w, h⟩ := hsurj₀ (x ∘ Sum.inl)
  refine ⟨Sum.elim w y, ?_⟩
  rw [coneMat_mulVec_sumElim, pow_zero, one_smul, add_comm, ← h]
  funext p
  rcases p with p | p
  · rfl
  · exact (p : Empty).elim

/-- The cone of a quasi-isomorphism is exact in positive degrees. -/
theorem exists_coneMat_mulVec_eq (hf : ∀ n, M n * f (n + 1) = f n * M' n)
    (hinj₀ : ∀ y : ι' 0 → R, (∃ w, f 0 *ᵥ y = M 0 *ᵥ w) → ∃ v, y = M' 0 *ᵥ v)
    (hsurj : ∀ i (x : ι (i + 1) → R), M i *ᵥ x = 0 →
      ∃ y w, M' i *ᵥ y = 0 ∧ x = f (i + 1) *ᵥ y + M (i + 1) *ᵥ w)
    (hinj : ∀ i (y : ι' (i + 1) → R), M' i *ᵥ y = 0 →
      (∃ w, f (i + 1) *ᵥ y = M (i + 1) *ᵥ w) → ∃ v, y = M' (i + 1) *ᵥ v)
    (i : ℕ) (x : ι (i + 1) ⊕ shiftIdx ι' (i + 1) → R) (hx : coneMat M M' f i *ᵥ x = 0) :
    ∃ y, coneMat M M' f (i + 1) *ᵥ y = x := by
  obtain ⟨x₁, x₂, rfl⟩ : ∃ (x₁ : ι (i + 1) → R) (x₂ : ι' i → R), x = Sum.elim x₁ x₂ :=
    ⟨x ∘ Sum.inl, x ∘ Sum.inr, (Sum.elim_comp_inl_inr x).symm⟩
  rw [coneMat_mulVec_sumElim] at hx
  have hl : M i *ᵥ x₁ + (-1 : R) ^ i • (f i *ᵥ x₂) = 0 := funext fun p => congrFun hx (Sum.inl p)
  have hr : shiftMat M' i *ᵥ x₂ = 0 := funext fun p => congrFun hx (Sum.inr p)
  have hsq : (-1 : R) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  have hb : f i *ᵥ x₂ = M i *ᵥ (-(-1 : R) ^ i • x₁) := by
    rw [mulVec_smul, eq_neg_of_add_eq_zero_left hl, smul_neg, neg_smul, neg_neg, smul_smul, hsq,
      one_smul]
  obtain ⟨v, hv⟩ : ∃ v, x₂ = M' i *ᵥ v := by
    cases i with
    | zero => exact hinj₀ x₂ ⟨_, hb⟩
    | succ i => exact hinj i x₂ hr ⟨_, hb⟩
  obtain ⟨y, w, hy, hx₁⟩ := hsurj i (x₁ + (-1 : R) ^ i • (f (i + 1) *ᵥ v)) (by
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, hf i, ← mulVec_mulVec, ← hv, hl])
  refine ⟨Sum.elim w (v + (-(-1 : R) ^ i) • y), ?_⟩
  rw [coneMat_mulVec_sumElim]
  congr 1
  · rw [pow_succ, mul_neg_one, mulVec_add, mulVec_smul, smul_add, smul_smul, neg_mul_neg, hsq,
      one_smul, neg_smul]
    rw [eq_sub_of_add_eq hx₁]
    abel
  · show M' i *ᵥ (v + (-(-1 : R) ^ i) • y) = x₂
    rw [mulVec_add, mulVec_smul, hy, smul_zero, add_zero, ← hv]

variable [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (ι' n)]

/-- **Cones of quasi-isomorphisms.**  Over a field, the torsion of the cone of a chain map over a
ring that is bijective on the homology is the image of a unit of the ring. -/
theorem exists_unit_matTorsion_coneMat_map {F : Type} [Field F] (φ : R →+* F)
    (hM : ∀ n, M n * M (n + 1) = 0) (hM' : ∀ n, M' n * M' (n + 1) = 0)
    (hf : ∀ n, M n * f (n + 1) = f n * M' n)
    (hsurj₀ : ∀ x : ι 0 → R, ∃ y w, x = f 0 *ᵥ y + M 0 *ᵥ w)
    (hinj₀ : ∀ y : ι' 0 → R, (∃ w, f 0 *ᵥ y = M 0 *ᵥ w) → ∃ v, y = M' 0 *ᵥ v)
    (hsurj : ∀ i (x : ι (i + 1) → R), M i *ᵥ x = 0 →
      ∃ y w, M' i *ᵥ y = 0 ∧ x = f (i + 1) *ᵥ y + M (i + 1) *ᵥ w)
    (hinj : ∀ i (y : ι' (i + 1) → R), M' i *ᵥ y = 0 →
      (∃ w, f (i + 1) *ᵥ y = M (i + 1) *ᵥ w) → ∃ v, y = M' (i + 1) *ᵥ v)
    {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i)) (hι' : ∀ i, m < i → IsEmpty (ι' i)) :
    ∃ u : Rˣ, matTorsion (coneMat (fun n => (M n).map φ) (fun n => (M' n).map φ)
      fun n => (f n).map φ) = φ u := by
  have hc := coneMat_mul_eq_zero M M' f hM hM' hf
  obtain ⟨S, hS0, hS⟩ := exists_contraction hc (exists_coneMat_mulVec_eq_zero hsurj₀)
    (exists_coneMat_mulVec_eq hf hinj₀ hsurj hinj)
  obtain ⟨-, u, hu⟩ := _root_.Torsion.exists_unit_acyclicTorsion_matrixComplex_of_contraction φ
    (coneMat M M' f) hc S hS0 hS (m + 1) (isEmpty_sum_shiftIdx hι hι')
    (fun n => Fintype.equivFin (ι n ⊕ shiftIdx ι' n))
  refine ⟨u, ?_⟩
  rw [← show (fun n => (coneMat M M' f n).map φ) = _ from funext fun n => coneMat_map M M' f φ n,
    matTorsion_eq (_root_.Torsion.map_mul_map_eq_zero φ hc), hu]

/-- The cone of a quasi-isomorphism of complexes over a field has non-zero torsion. -/
theorem matTorsion_coneMat_ne_zero {F : Type} [Field F] {M : ∀ n, Matrix (ι n) (ι (n + 1)) F}
    {M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F} {f : ∀ n, Matrix (ι n) (ι' n) F}
    (hM : ∀ n, M n * M (n + 1) = 0) (hM' : ∀ n, M' n * M' (n + 1) = 0)
    (hf : ∀ n, M n * f (n + 1) = f n * M' n)
    (hsurj₀ : ∀ x : ι 0 → F, ∃ y w, x = f 0 *ᵥ y + M 0 *ᵥ w)
    (hinj₀ : ∀ y : ι' 0 → F, (∃ w, f 0 *ᵥ y = M 0 *ᵥ w) → ∃ v, y = M' 0 *ᵥ v)
    (hsurj : ∀ i (x : ι (i + 1) → F), M i *ᵥ x = 0 →
      ∃ y w, M' i *ᵥ y = 0 ∧ x = f (i + 1) *ᵥ y + M (i + 1) *ᵥ w)
    (hinj : ∀ i (y : ι' (i + 1) → F), M' i *ᵥ y = 0 →
      (∃ w, f (i + 1) *ᵥ y = M (i + 1) *ᵥ w) → ∃ v, y = M' (i + 1) *ᵥ v)
    {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i)) (hι' : ∀ i, m < i → IsEmpty (ι' i)) :
    matTorsion (coneMat M M' f) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_unit_matTorsion_coneMat_map (RingHom.id F) hM hM' hf hsurj₀ hinj₀
    hsurj hinj hι hι'
  simp only [RingHom.coe_id, Matrix.map_id, id_eq] at hu
  rw [hu]
  exact u.ne_zero

/-- The cone of an integral quasi-isomorphism has torsion a sign. -/
theorem exists_matTorsion_coneMat_intCast {F : Type} [Field F]
    {M : ∀ n, Matrix (ι n) (ι (n + 1)) ℤ} {M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) ℤ}
    {f : ∀ n, Matrix (ι n) (ι' n) ℤ} (hM : ∀ n, M n * M (n + 1) = 0)
    (hM' : ∀ n, M' n * M' (n + 1) = 0) (hf : ∀ n, M n * f (n + 1) = f n * M' n)
    (hsurj₀ : ∀ x : ι 0 → ℤ, ∃ y w, x = f 0 *ᵥ y + M 0 *ᵥ w)
    (hinj₀ : ∀ y : ι' 0 → ℤ, (∃ w, f 0 *ᵥ y = M 0 *ᵥ w) → ∃ v, y = M' 0 *ᵥ v)
    (hsurj : ∀ i (x : ι (i + 1) → ℤ), M i *ᵥ x = 0 →
      ∃ y w, M' i *ᵥ y = 0 ∧ x = f (i + 1) *ᵥ y + M (i + 1) *ᵥ w)
    (hinj : ∀ i (y : ι' (i + 1) → ℤ), M' i *ᵥ y = 0 →
      (∃ w, f (i + 1) *ᵥ y = M (i + 1) *ᵥ w) → ∃ v, y = M' (i + 1) *ᵥ v)
    {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i)) (hι' : ∀ i, m < i → IsEmpty (ι' i)) :
    ∃ s : ℤˣ, matTorsion (coneMat (fun n => (M n).map ((↑) : ℤ → F))
      (fun n => (M' n).map ((↑) : ℤ → F)) fun n => (f n).map ((↑) : ℤ → F)) = ((s : ℤ) : F) :=
  exists_unit_matTorsion_coneMat_map (Int.castRingHom F) hM hM' hf hsurj₀ hinj₀ hsurj hinj hι hι'

end Cone

end SpineCalculus.Torsion
