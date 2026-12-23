/-
The torsion of block upper triangular complexes of matrices.
-/
import Canon.Lemmas.SpineCalculus.Torsion.MatTorsion
import Canon.Lemmas.Torsion.QuasiIso

/-!
# Block triangular complexes of matrices

The torsion of a block upper triangular complex of matrices whose first diagonal block is
acyclic is the product of the torsions of the diagonal blocks, up to a sign that only depends on
the index types (`exists_matTorsion_fromBlocks`).  Block complexes with an invertible sign as
the only entry (`exists_matTorsion_elementary`) have torsion a sign.
-/

open CategoryTheory Matrix

namespace SpineCalculus.Torsion

open _root_.Torsion (matrixComplex matrixBasis matrixComplexHom)

variable {F : Type} [Field F] {ι κ : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]

/-- The inclusion of the first block of coordinates. -/
def blockInl (F : Type) [Field F] (α β : Type) : (α → F) →ₗ[F] (α ⊕ β → F) where
  toFun x := Sum.elim x 0
  map_add' x y := by funext p; cases p <;> simp
  map_smul' c x := by funext p; cases p <;> simp

/-- The inclusion of the first block of coordinates adds zeros. -/
theorem blockInl_apply {α β : Type} (x : α → F) : blockInl F α β x = Sum.elim x 0 :=
  rfl

section Fintype

variable {A : ∀ n, Matrix (ι n) (ι (n + 1)) F} {B : ∀ n, Matrix (κ n) (κ (n + 1)) F}
  {C : ∀ n, Matrix (ι n) (κ (n + 1)) F}

/-- The diagonal blocks of a block triangular complex are complexes. -/
theorem diag_mul_eq_zero_of_fromBlocks
    (h : ∀ n, fromBlocks (A n) (C n) 0 (B n) * fromBlocks (A (n + 1)) (C (n + 1)) 0 (B (n + 1))
      = 0) : (∀ n, A n * A (n + 1) = 0) ∧ ∀ n, B n * B (n + 1) = 0 := by
  refine ⟨fun n => ?_, fun n => ?_⟩ <;> have h' := h n <;>
    rw [fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at h'
  · simpa using h'.1
  · simpa using h'.2.2.2

/-- An extension of acyclic complexes of matrices is acyclic. -/
theorem acyclic_fromBlocks
    (h : ∀ n, fromBlocks (A n) (C n) 0 (B n) * fromBlocks (A (n + 1)) (C (n + 1)) 0 (B (n + 1))
      = 0)
    (hA : (matrixComplex A (diag_mul_eq_zero_of_fromBlocks h).1).Acyclic)
    (hB : (matrixComplex B (diag_mul_eq_zero_of_fromBlocks h).2).Acyclic) :
    (matrixComplex (fun n => fromBlocks (A n) (C n) 0 (B n)) h).Acyclic := by
  rw [_root_.Torsion.acyclic_matrixComplex_iff_forall_exists] at hA hB ⊢
  obtain ⟨a0, a1⟩ := hA
  obtain ⟨b0, b1⟩ := hB
  refine ⟨fun x => ?_, fun i x hx => ?_⟩
  · obtain ⟨y, hy⟩ := b0 (x ∘ Sum.inr)
    obtain ⟨w, hw⟩ := a0 (x ∘ Sum.inl - C 0 *ᵥ y)
    refine ⟨Sum.elim w y, ?_⟩
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hw, hy, zero_mulVec,
      zero_add, sub_add_cancel, Sum.elim_comp_inl_inr]
  · have hinl : A i *ᵥ (x ∘ Sum.inl) + C i *ᵥ (x ∘ Sum.inr) = 0 := by
      have h2 := congrArg (· ∘ Sum.inl) hx
      simpa [fromBlocks_mulVec, Sum.elim_comp_inl] using h2
    have hinr : B i *ᵥ (x ∘ Sum.inr) = 0 := by
      have h2 := congrArg (· ∘ Sum.inr) hx
      simpa [fromBlocks_mulVec, Sum.elim_comp_inr] using h2
    obtain ⟨y, hy⟩ := b1 i _ hinr
    have hc : A i * C (i + 1) + C i * B (i + 1) = 0 := by
      have h' := h i
      rw [fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at h'
      exact h'.2.1
    obtain ⟨w, hw⟩ := a1 i (x ∘ Sum.inl - C (i + 1) *ᵥ y) (by
      rw [mulVec_sub, mulVec_mulVec, eq_neg_of_add_eq_zero_left hc, neg_mulVec,
        ← mulVec_mulVec, hy, sub_neg_eq_add, hinl])
    refine ⟨Sum.elim w y, ?_⟩
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hw, hy, zero_mulVec,
      zero_add, sub_add_cancel, Sum.elim_comp_inl_inr]

end Fintype

/-- The inclusion of the first block and the projection onto the second block of a block
triangular complex. -/
theorem exists_blockHom {A : ∀ n, Matrix (ι n) (ι (n + 1)) F}
    {B : ∀ n, Matrix (κ n) (κ (n + 1)) F} {C : ∀ n, Matrix (ι n) (κ (n + 1)) F}
    (h : ∀ n, fromBlocks (A n) (C n) 0 (B n) * fromBlocks (A (n + 1)) (C (n + 1)) 0 (B (n + 1))
      = 0) (hMA : ∀ n, A n * A (n + 1) = 0) (hMB : ∀ n, B n * B (n + 1) = 0) :
    ∃ (f : matrixComplex A hMA ⟶ matrixComplex (fun n => fromBlocks (A n) (C n) 0 (B n)) h)
      (g : matrixComplex (fun n => fromBlocks (A n) (C n) 0 (B n)) h ⟶ matrixComplex B hMB),
      (∀ i (x : ι i → F), (f.f i).hom x = Sum.elim x 0) ∧
        ∀ i (v : ι i ⊕ κ i → F), (g.f i).hom v = v ∘ Sum.inr :=
  ⟨matrixComplexHom _ _ _ _ (fun n => blockInl F (ι n) (κ n)) fun n x => by
      rw [blockInl_apply, blockInl_apply, fromBlocks_mulVec, Sum.elim_comp_inl,
        Sum.elim_comp_inr, mulVec_zero, mulVec_zero, zero_mulVec, add_zero, add_zero],
    matrixComplexHom _ _ _ _ (fun n => LinearMap.funLeft F F Sum.inr) fun n x => funext fun p =>
      (congrFun (fromBlocks_mulVec (A n) (C n) 0 (B n) x) (Sum.inr p)).trans (by
        rw [Sum.elim_inr, zero_mulVec, zero_add]
        rfl),
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- A standard basis vector of the second block, read in that block. -/
theorem single_inr_comp_inr {α β : Type} [DecidableEq α] [DecidableEq β] (j : β) :
    (Pi.single (Sum.inr j) (1 : F) : α ⊕ β → F) ∘ Sum.inr = Pi.single j 1 := by
  funext p
  rw [Function.comp_apply, Pi.single_apply, Pi.single_apply]
  exact if_congr Sum.inr_injective.eq_iff rfl rfl

variable [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)]

/-- **Block triangular complexes.**  The torsion of a block upper triangular complex of
matrices with acyclic first diagonal block is the product of the torsions of the diagonal
blocks, up to a sign that only depends on the index types. -/
theorem exists_matTorsion_fromBlocks {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i))
    (hκ : ∀ i, m < i → IsEmpty (κ i)) :
    ∃ s : ℤˣ, ∀ (A : ∀ n, Matrix (ι n) (ι (n + 1)) F) (B : ∀ n, Matrix (κ n) (κ (n + 1)) F)
      (C : ∀ n, Matrix (ι n) (κ (n + 1)) F),
      (∀ n, fromBlocks (A n) (C n) 0 (B n) *
        fromBlocks (A (n + 1)) (C (n + 1)) 0 (B (n + 1)) = 0) → matTorsion A ≠ 0 →
      matTorsion (fun n => fromBlocks (A n) (C n) 0 (B n)) =
        ((s : ℤ) : F) * (matTorsion A * matTorsion B) := by
  have hm : ∀ i, m < i → IsEmpty (ι i ⊕ κ i) := fun i hi =>
    ⟨fun p => p.elim (hι i hi).elim (hκ i hi).elim⟩
  let E : ∀ n, ι n ⊕ κ n ≃ Fin (Fintype.card (ι n) + Fintype.card (κ n)) := fun n =>
    (Equiv.sumCongr (Fintype.equivFin (ι n)) (Fintype.equivFin (κ n))).trans finSumFinEquiv
  obtain ⟨s₀, hs₀⟩ := exists_acyclicTorsion_eq_mul_matTorsion (F := F) E hm
  refine ⟨s₀ * (-1 : ℤˣ) ^ (∑ i ∈ Finset.range (m + 1),
    (∑ j ∈ Finset.range (i + 1), Fintype.card (κ j)) *
      ∑ j ∈ Finset.range i, Fintype.card (ι j)), fun A B C h hA => ?_⟩
  obtain ⟨hMA, hMB⟩ := diag_mul_eq_zero_of_fromBlocks h
  have hAac := (matTorsion_ne_zero_iff hMA hι).1 hA
  obtain ⟨f, g, hfapp, hgapp⟩ := exists_blockHom h hMA hMB
  have hf : ∀ i, Function.Injective (f.f i).hom := fun i x y hxy =>
    funext fun p => congrFun ((hfapp i x).symm.trans (hxy.trans (hfapp i y))) (Sum.inl p)
  have hg : ∀ i, Function.Surjective (g.f i).hom := fun i y =>
    ⟨(Sum.elim 0 y : ι i ⊕ κ i → F), (hgapp i _).trans rfl⟩
  have hex : ∀ i, LinearMap.range (f.f i).hom = LinearMap.ker (g.f i).hom := by
    intro i
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact (hgapp i _).trans (congrArg (· ∘ Sum.inr) (hfapp i x))
    · intro hv
      refine ⟨(v : ι i ⊕ κ i → F) ∘ Sum.inl, (hfapp i _).trans (funext fun p => ?_)⟩
      cases p with
      | inl p => rfl
      | inr p => exact (congrFun ((hgapp i v).symm.trans hv) p).symm
  by_cases hBac : (matrixComplex B hMB).Acyclic
  · have hTac := acyclic_fromBlocks h hAac hBac
    have hmn : ∀ i, m < i → Fintype.card (ι i) + Fintype.card (κ i) = 0 := fun i hi => by
      rw [card_eq_zero_of_isEmpty hι i hi, card_eq_zero_of_isEmpty hκ i hi]
    have key := _root_.Torsion.torsion_eq_mul_of_exact f g hf hg hex
      (matrixBasis A hMA fun n => Fintype.equivFin (ι n))
      (matrixBasis B hMB fun n => Fintype.equivFin (κ n))
      (matrixBasis _ h E)
      (fun i j => (Pi.single (Sum.inr ((Fintype.equivFin (κ i)).symm j)) (1 : F) :
        ι i ⊕ κ i → F))
      (fun i j => ?_) (fun i => ?_) (_root_.Torsion.emptyHomologyBasis _ hAac)
      (_root_.Torsion.emptyHomologyBasis _ hTac) (_root_.Torsion.emptyHomologyBasis _ hBac) m
      hmn
    · rw [← _root_.Torsion.acyclicTorsion_eq_torsion, ← _root_.Torsion.acyclicTorsion_eq_torsion,
        ← _root_.Torsion.acyclicTorsion_eq_torsion, hs₀ _ h, ← matTorsion_eq hMA,
        ← matTorsion_eq hMB] at key
      rw [eq_intUnit_cast_mul key.symm, intUnit_cast_mul, mul_assoc]
      congr 2
      simp
    · exact ((hgapp i _).trans (single_inr_comp_inr _)).trans
        (_root_.Torsion.matrixBasis_apply B hMB (fun n => Fintype.equivFin (κ n)) i j).symm
    · have hseq : Fin.append
          (fun j => (f.f i).hom (matrixBasis A hMA (fun n => Fintype.equivFin (ι n)) i j))
          (fun j => (Pi.single (Sum.inr ((Fintype.equivFin (κ i)).symm j)) (1 : F) :
            ι i ⊕ κ i → F)) = ⇑(matrixBasis _ h E i) := by
        funext p
        refine Eq.trans ?_ (_root_.Torsion.matrixBasis_apply _ h E i p).symm
        induction p using Fin.addCases with
        | left j =>
          refine (Fin.append_left _ _ j).trans ((hfapp i _).trans
              ((congrArg (fun x : ι i → F => Sum.elim x (0 : κ i → F))
            (_root_.Torsion.matrixBasis_apply A hMA (fun n => Fintype.equivFin (ι n)) i
                j)).trans ?_))
          rw [show (E i).symm (Fin.castAdd _ j) = Sum.inl ((Fintype.equivFin (ι i)).symm j) by
            simp [E]]
          funext q
          cases q <;> simp [Pi.single_apply]
        | right j =>
          refine (Fin.append_right _ _ j).trans ?_
          rw [show (E i).symm (Fin.natAdd _ j) = Sum.inr ((Fintype.equivFin (κ i)).symm j) by
            simp [E]]
      rw [hseq]
      unfold _root_.Torsion.bracket
      rw [dif_pos rfl]
      exact Module.Basis.det_self _
  · have hB0 : matTorsion B = 0 := not_not.1 fun hne => hBac ((matTorsion_ne_zero_iff hMB hκ).1 hne)
    rw [hB0, mul_zero, mul_zero]
    refine not_not.1 fun hne => hBac ?_
    exact _root_.Torsion.acyclic_of_exact f g hf hg hex hAac
      ((matTorsion_ne_zero_iff h hm).1 hne)

/-- A block complex over a field whose only entries are the signs `c n` on the identity has
torsion a sign that only depends on the index types and on `c`. -/
theorem exists_matTorsion_elementary (c : ℕ → ℤˣ) {m : ℕ}
    (hκ : ∀ i, m < i → IsEmpty (κ i)) (e₀ : IsEmpty (ι 0)) (e : ∀ n, κ n ≃ ι (n + 1)) :
    ∃ s : ℤˣ, matTorsion (F := F) (ι := fun n => κ n ⊕ ι n)
      (fun n => fromBlocks 0 (((c n : ℤ) : F) • (1 : Matrix (κ n) (κ n) F).submatrix id (e n).symm)
        0 0) = ((s : ℤ) : F) := by
  let M : ∀ n, Matrix (κ n ⊕ ι n) (κ (n + 1) ⊕ ι (n + 1)) ℤ := fun n =>
    fromBlocks 0 ((c n : ℤ) • (1 : Matrix (κ n) (κ n) ℤ).submatrix id (e n).symm) 0 0
  let S : ∀ n, Matrix (κ (n + 1) ⊕ ι (n + 1)) (κ n ⊕ ι n) ℤ := fun n =>
    fromBlocks 0 0 ((c n : ℤ) • (1 : Matrix (κ n) (κ n) ℤ).submatrix (e n).symm id) 0
  have hM : ∀ n, M n * M (n + 1) = 0 := fun n => by simp [M, fromBlocks_multiply]
  have hc : ∀ n, (c n : ℤ) * (c n : ℤ) = 1 := fun n => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have h1 : ∀ n, M n * S n = fromBlocks 1 0 0 0 := fun n => by
    simp only [M, S, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul, smul_zero]
    rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  have h2 : ∀ n, S n * M n = fromBlocks 0 0 0 1 := fun n => by
    simp only [M, S, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul, smul_zero]
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul,
      submatrix_one_equiv]
  have hm : ∀ i, m + 1 < i → IsEmpty (κ i ⊕ ι i) := by
    intro i hi
    cases i with
    | zero => omega
    | succ i => exact ⟨fun p => p.elim (hκ _ (by omega)).elim
        fun q => (hκ i (by omega)).elim ((e i).symm q)⟩
  obtain ⟨-, u, hu⟩ := _root_.Torsion.exists_unit_acyclicTorsion_matrixComplex_of_contraction
    (Int.castRingHom F) M hM S
    (by
      rw [h1, ← fromBlocks_one]
      congr 1
      exact Subsingleton.elim _ _)
    (fun i => by rw [h1, h2, fromBlocks_add, add_zero, add_zero, zero_add, zero_add,
        fromBlocks_one])
    (m + 1) hm (fun n => Fintype.equivFin (κ n ⊕ ι n))
  refine ⟨u, ?_⟩
  have hmap : (fun n => (M n).map (Int.castRingHom F)) = fun n => fromBlocks 0
      (((c n : ℤ) : F) • (1 : Matrix (κ n) (κ n) F).submatrix id (e n).symm) 0 0 := by
    funext n
    ext (i | i) (j | j) <;> simp [M, one_apply]
  rw [← hmap, matTorsion_eq (_root_.Torsion.map_mul_map_eq_zero _ hM), hu]
  rfl

end SpineCalculus.Torsion
