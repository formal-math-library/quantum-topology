import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ChangeOfBases
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ShortComplex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The torsion of a transposed complex

The transpose of a based complex, its degrees counted down from `m` and its coefficients moved by
a homomorphism of fields `σ`, is acyclic when the complex is. The rows of the inverse transpose of
the adapted bases of the complex are adapted bases of the transpose, so for odd `m` the torsion of
the transpose is, up to sign, the image under `σ` of the torsion of the complex.

## Main definitions

* `Canon.BasedChainComplex.dual`: the transposed complex in complementary degrees.
* `Canon.BasedChainComplex.dualitySign`: the sign in the duality of torsions, which only depends
  on the ranks and on the matching of the bases.

## Main results

* `Canon.BasedChainComplex.torsion_of_transpose`: the duality with this sign.
* `Canon.BasedChainComplex.isAcyclic_baseChange_dual` and `isAcyclic_of_baseChange_dual`
* `Canon.BasedChainComplex.torsion_baseChange_dual`: one sign for all extensions of scalars.
-/

noncomputable section

open Matrix Finset Module

namespace Canon

namespace BasedChainComplex

section CommRing

variable {R : Type*} [CommRing R]

/-- The transposed complex in complementary degrees, the coefficients moved by `σ`. -/
def dual (C : BasedChainComplex R) (σ : R →+* R) (m : ℕ) : BasedChainComplex R where
  length := m
  rank j := if j ≤ m then C.rank (m - j) else 0
  rank_eq_zero _ hj := if_neg (not_le.2 hj)
  differential j :=
    if h : j + 1 ≤ m then
      ((C.differential (m - (j + 1))).map σ)ᵀ.submatrix
        (Fin.cast (by rw [if_pos (show j ≤ m by omega)]; congr 1; omega))
        (Fin.cast (by rw [if_pos h]))
    else 0
  differential_mul j := by
    by_cases h : j + 2 ≤ m
    · obtain ⟨i, rfl⟩ : ∃ i, m = i + (j + 2) := ⟨m - (j + 2), by omega⟩
      rw [dif_pos (by omega), dif_pos (by omega)]
      have key : ∀ a b (hb : b = i) (ha : a = b + 1) (p : C.rank (b + 1) = C.rank a),
          ((C.differential a).map σ)ᵀ *
            (((C.differential b).map σ)ᵀ.submatrix (Fin.cast p.symm) id) = 0 := by
        rintro _ b - rfl p
        rw [Fin.cast_refl, submatrix_id_id, ← transpose_mul, ← Matrix.map_mul,
          C.differential_mul b, Matrix.map_zero _ (map_zero σ), transpose_zero]
      ext a b
      have := congr_fun₂ (key (i + (j + 2) - (j + 1)) (i + (j + 2) - (j + 1 + 1)) (by omega)
        (by omega) (congrArg C.rank (by omega)))
        (Fin.cast (by rw [if_pos (by omega)]; congr 1; omega) a)
        (Fin.cast (by rw [if_pos (by omega)]) b)
      refine Eq.trans ?_ this
      simp only [mul_apply, submatrix_apply, id_eq]
      exact Fintype.sum_equiv (finCongr (by rw [if_pos (by omega)])) _ _ fun c => by
        simp
    · rw [dif_neg (show ¬j + 1 + 1 ≤ m by omega), Matrix.mul_zero]

/-- The index sets of the transposed complex. -/
def dualIndexEquiv (C : BasedChainComplex R) (σ : R →+* R) {m : ℕ} (i j : ℕ) (h : i + j = m) :
    Fin ((C.dual σ m).rank j) ≃ Fin (C.rank i) :=
  finCongr <| (if_pos (by omega)).trans (congrArg C.rank (by omega))

theorem dual_differential (C : BasedChainComplex R) (σ : R →+* R) {m : ℕ} (i j : ℕ)
    (h : i + 1 + j = m) :
    (C.dual σ m).differential j = ((C.differential i).map σ)ᵀ.submatrix
      (C.dualIndexEquiv σ (i + 1) j h) (C.dualIndexEquiv σ i (j + 1) (by omega)) := by
  obtain rfl : i = m - (j + 1) := by omega
  ext a b
  simp only [dual, dif_pos (show j + 1 ≤ m by omega)]
  rfl

end CommRing

section Field

variable {F : Type*} [Field F] {C D : BasedChainComplex F} {hb : C.HomologyBasis}

/-- The position of a boundary in the adapted basis of degree `i`. -/
def boundaryIndex (C : BasedChainComplex F) (i : ℕ) (a : Fin (C.boundaryRank i)) :
    Fin (C.rank i) :=
  (C.blockEquiv i).symm (.inl (.inl a))

/-- The position of a lift in the adapted basis of degree `i + 1`. -/
def liftIndex (C : BasedChainComplex F) (i : ℕ) (a : Fin (C.boundaryRank i)) :
    Fin (C.rank (i + 1)) :=
  (C.blockEquiv (i + 1)).symm (.inr a)

theorem val_blockEquiv_symm (C : BasedChainComplex F) (i : ℕ)
    (x : (Fin (C.boundaryRank i) ⊕ Fin (C.betti i)) ⊕ Fin (C.prevRank i)) :
    ((C.blockEquiv i).symm x : ℕ) = Sum.elim (Sum.elim (fun a : Fin (C.boundaryRank i) => (a : ℕ))
      fun a : Fin (C.betti i) => C.boundaryRank i + a)
      (fun a : Fin (C.prevRank i) => C.boundaryRank i + C.betti i + a) x := by
  rcases x with (a | a) | a <;> simp [blockEquiv]

theorem boundaryIndex_injective (C : BasedChainComplex F) (i : ℕ) :
    Function.Injective (C.boundaryIndex i) :=
  (C.blockEquiv i).symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)

theorem liftIndex_injective (C : BasedChainComplex F) (i : ℕ) :
    Function.Injective (C.liftIndex i) :=
  (C.blockEquiv (i + 1)).symm.injective.comp Sum.inr_injective

/-- The rows dual, after moving the coefficients by `σ`, to the adapted basis of degree `i`. -/
def AdaptedLifts.dualRows (A : C.AdaptedLifts hb) (σ : F →+* F) (i : ℕ) :
    Matrix (Fin (C.rank i)) (Fin (C.rank i)) F :=
  (((A.matrix i).map σ)⁻¹)ᵀ

namespace AdaptedLifts

variable (A : C.AdaptedLifts hb) (σ : F →+* F)

theorem det_map_matrix_ne_zero (i : ℕ) : ((A.matrix i).map σ).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero σ).2 (A.det_matrix_ne_zero i)

theorem det_dualRows (i : ℕ) : (A.dualRows σ i).det = (σ (A.matrix i).det)⁻¹ := by
  rw [dualRows, det_transpose, det_nonsing_inv, RingHom.map_det, RingHom.mapMatrix_apply,
    Ring.inverse_eq_inv']

theorem map_matrix_mulVec_dualRows (i : ℕ) (k : Fin (C.rank i)) :
    (A.matrix i).map σ *ᵥ A.dualRows σ i k = Pi.single k 1 := by
  ext l
  have := congr_fun₂ (mul_nonsing_inv ((A.matrix i).map σ)
    (isUnit_iff_ne_zero.2 (A.det_map_matrix_ne_zero σ i))) l k
  simpa [mulVec, dotProduct, dualRows, mul_apply, one_apply, Pi.single_apply] using this

theorem eq_of_map_matrix_mulVec {i : ℕ} {u v : C.Chains i}
    (h : (A.matrix i).map σ *ᵥ u = (A.matrix i).map σ *ᵥ v) : u = v :=
  mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (A.det_map_matrix_ne_zero σ i))) h

variable (hC : C.IsAcyclic)
include A hC

theorem differential_mulVec_matrix (i : ℕ) (k : Fin (C.rank (i + 1))) :
    C.differential i *ᵥ A.matrix (i + 1) k =
      match C.blockEquiv (i + 1) k with
      | .inl _ => 0
      | .inr a => A.matrix i (C.boundaryIndex i a) := by
  change C.d i (A.vec (i + 1) (C.blockEquiv (i + 1) k)) = _
  rcases C.blockEquiv (i + 1) k with (a | a) | a
  · simp [AdaptedLifts.vec, d, mulVec_mulVec, C.differential_mul i]
  · have := betti_eq_zero hC (i + 1)
    exact (Fin.cast this a).elim0
  · exact (congrArg (A.vec i) ((C.blockEquiv i).apply_symm_apply (.inl (.inl a)))).symm

/-- The pairing of the moved transposed differential of a row with the adapted basis. -/
theorem map_matrix_mulVec_transpose (i : ℕ) (u : C.Chains i) (k : Fin (C.rank (i + 1))) :
    ((A.matrix (i + 1)).map σ *ᵥ (((C.differential i).map σ)ᵀ *ᵥ u)) k =
      match C.blockEquiv (i + 1) k with
      | .inl _ => 0
      | .inr a => ((A.matrix i).map σ *ᵥ u) (C.boundaryIndex i a) := by
  have hk : ((C.differential i).map σ) *ᵥ (fun l => σ (A.matrix (i + 1) k l)) =
      fun l => σ ((C.differential i *ᵥ A.matrix (i + 1) k) l) := funext fun l => by
    simp [mulVec, dotProduct]
  have e : ((A.matrix (i + 1)).map σ *ᵥ (((C.differential i).map σ)ᵀ *ᵥ u)) k =
      (fun l => σ ((C.differential i *ᵥ A.matrix (i + 1) k) l)) ⬝ᵥ u := by
    rw [← hk, dotProduct_comm (v := _ *ᵥ _), dotProduct_mulVec, dotProduct_comm,
      ← mulVec_transpose]
    rfl
  rw [e, A.differential_mulVec_matrix hC i k]
  rcases C.blockEquiv (i + 1) k with a | a <;> simp [mulVec, dotProduct]

/-- The moved transposed differential takes the row of a boundary to that of its lift. -/
theorem transpose_mulVec_dualRows_boundary (i : ℕ) (a : Fin (C.boundaryRank i)) :
    ((C.differential i).map σ)ᵀ *ᵥ A.dualRows σ i (C.boundaryIndex i a) =
      A.dualRows σ (i + 1) (C.liftIndex i a) := by
  refine A.eq_of_map_matrix_mulVec σ (funext fun k => ?_)
  rw [A.map_matrix_mulVec_transpose σ hC, map_matrix_mulVec_dualRows,
    map_matrix_mulVec_dualRows]
  obtain ⟨x, rfl⟩ := (C.blockEquiv (i + 1)).symm.surjective k
  rw [Equiv.apply_symm_apply]
  rcases x with x | x
  · simp [liftIndex]
  · have key : ∀ b : Fin (C.boundaryRank i),
        (Pi.single (C.boundaryIndex i a) 1 : C.Chains i) (C.boundaryIndex i b) =
          (Pi.single (C.liftIndex i a) 1 : C.Chains (i + 1)) (C.liftIndex i b) := fun b => by
      simp only [Pi.single_apply, (C.boundaryIndex_injective i).eq_iff,
        (C.liftIndex_injective i).eq_iff]
    exact key x

theorem map_matrix_mulVec_eq_zero_of_mem_ker {i : ℕ} {u : C.Chains i}
    (hu : ((C.differential i).map σ)ᵀ *ᵥ u = 0) (a : Fin (C.boundaryRank i)) :
    ((A.matrix i).map σ *ᵥ u) (C.boundaryIndex i a) = 0 := by
  have h := A.map_matrix_mulVec_transpose σ hC i u (C.liftIndex i a)
  rw [hu, mulVec_zero, liftIndex, Equiv.apply_symm_apply] at h
  simpa using h.symm

/-- In the kernel of the moved transposed differential lie only its images. -/
theorem eq_transpose_mulVec_of_mem_ker {i : ℕ} {u : C.Chains (i + 1)}
    (hu : ((C.differential (i + 1)).map σ)ᵀ *ᵥ u = 0) :
    u = ((C.differential i).map σ)ᵀ *ᵥ
      ∑ a, ((A.matrix (i + 1)).map σ *ᵥ u) (C.liftIndex i a) •
        A.dualRows σ i (C.boundaryIndex i a) := by
  simp only [mulVec_sum, mulVec_smul, A.transpose_mulVec_dualRows_boundary σ hC]
  refine A.eq_of_map_matrix_mulVec σ (funext fun k => ?_)
  simp only [mulVec_sum, mulVec_smul, map_matrix_mulVec_dualRows, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  obtain ⟨x, rfl⟩ := (C.blockEquiv (i + 1)).symm.surjective k
  rcases x with (x | x) | x
  · refine (A.map_matrix_mulVec_eq_zero_of_mem_ker σ hC hu x).trans ?_
    simp [liftIndex]
  · exact (Fin.cast (betti_eq_zero hC (i + 1)) x).elim0
  · have key : ∀ (v : C.Chains (i + 1)) (b : Fin (C.boundaryRank i)), v (C.liftIndex i b) =
        ∑ c, if C.liftIndex i b = C.liftIndex i c then v (C.liftIndex i c) else 0 := fun v b => by
      simp [(C.liftIndex_injective i).eq_iff]
    exact key _ x

theorem eq_zero_of_mem_ker {u : C.Chains 0}
    (hu : ((C.differential 0).map σ)ᵀ *ᵥ u = 0) : u = 0 := by
  refine A.eq_of_map_matrix_mulVec σ (funext fun k => ?_)
  obtain ⟨x, rfl⟩ := (C.blockEquiv 0).symm.surjective k
  rcases x with (x | x) | x
  · simpa [boundaryIndex] using A.map_matrix_mulVec_eq_zero_of_mem_ker σ hC hu x
  · exact (Fin.cast (betti_eq_zero hC 0) x).elim0
  · exact x.elim0

omit hC in
theorem linearIndependent_dualRows (i : ℕ) : LinearIndependent F (A.dualRows σ i) :=
  linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (by
    show (A.dualRows σ i).det ≠ 0
    rw [A.det_dualRows]
    exact inv_ne_zero ((map_ne_zero σ).2 (A.det_matrix_ne_zero i)))))

end AdaptedLifts

/-- A power of the rotation adds that many modulo the number of indices. -/
theorem val_finRotate_pow (n b : ℕ) (x : Fin n) :
    ((finRotate n ^ b) x : ℕ) = (x + b) % n := by
  induction b with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ b ih =>
    have : NeZero n := ⟨x.pos.ne'⟩
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one',
      ← Nat.add_mod, Nat.add_assoc]

/-- The ranks of the boundaries of an acyclic complex, read from its ranks. -/
def acyclicBoundaryRank (n : ℕ → ℕ) : ℕ → ℕ
  | 0 => n 0
  | i + 1 => n (i + 1) - acyclicBoundaryRank n i

theorem IsAcyclic.boundaryRank_eq (hC : C.IsAcyclic) (i : ℕ) :
    C.boundaryRank i = acyclicBoundaryRank C.rank i := by
  induction i with
  | zero =>
    have h := C.rank_eq 0
    simp only [prevRank, betti_eq_zero hC] at h
    rw [acyclicBoundaryRank]
    omega
  | succ i ih =>
    have h := C.rank_eq (i + 1)
    simp only [prevRank, betti_eq_zero hC] at h
    rw [acyclicBoundaryRank, ← ih]
    omega

theorem boundaryRank_eq_zero_of_length_le {i : ℕ} (hi : C.length ≤ i) : C.boundaryRank i = 0 := by
  have h := C.rank_eq (i + 1)
  rw [C.rank_eq_zero (i + 1) (Nat.lt_succ_of_le hi)] at h
  simp only [prevRank] at h
  omega

/-- The sign of the passage from one basis to the other with the two blocks swapped, when the
first block has `b` vectors and `q` matches the indices. -/
def transposeSign {n n' : ℕ} (q : Fin n' ≃ Fin n) (b : ℕ) : ℤˣ :=
  Equiv.Perm.sign (q.symm.trans
    ((finCongr (Fin.equiv_iff_eq.1 ⟨q⟩)).trans (finRotate n ^ b)))

/-- The sign in the duality of torsions for the ranks `n` and the matchings `e` of the bases. -/
def dualitySign {m : ℕ} (n : ℕ → ℕ) {n' : ℕ → ℕ}
    (e : ∀ i j, i + j = m → Fin (n' j) ≃ Fin (n i)) : ℤˣ :=
  ∏ j ∈ range (m + 1), if h : j ≤ m then
    transposeSign (e (m - j) j (by omega)) (acyclicBoundaryRank n (m - j)) ^ ((-1 : ℤ) ^ (j + 1))
  else 1

section Transpose

variable {m : ℕ} {σ : F →+* F} (e : ∀ i j, i + j = m → Fin (D.rank j) ≃ Fin (C.rank i))
  (hd : ∀ i j (h : i + 1 + j = m), D.differential j =
    ((C.differential i).map σ)ᵀ.submatrix (e (i + 1) j h) (e i (j + 1) (by omega)))
include hd

theorem d_comp_equiv {i j : ℕ} (h : i + 1 + j = m) (u : C.Chains i) :
    D.d j (u ∘ e i (j + 1) (by omega)) =
      (((C.differential i).map σ)ᵀ *ᵥ u) ∘ e (i + 1) j h := by
  rw [d, mulVecLin_apply, hd i j h, submatrix_mulVec_equiv]
  simp [Function.comp_assoc]

variable (hm : C.length ≤ m) (hDm : D.length ≤ m) (A : C.AdaptedLifts hb) (hC : C.IsAcyclic)
include hm hDm A hC

theorem isAcyclic_of_transpose : D.IsAcyclic := fun j => by
  rw [finrank_homology_eq_zero_iff]
  intro v hv
  rcases le_or_gt j m with hj | hj
  swap
  · have : IsEmpty (Fin (D.rank j)) := by
      rw [D.rank_eq_zero j (hDm.trans_lt hj)]; infer_instance
    rw [Subsingleton.elim v 0]
    exact zero_mem _
  obtain ⟨i, hij⟩ : ∃ i, i + j = m := ⟨m - j, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u : C.Chains i, u ∘ e i j hij = v :=
    ⟨v ∘ (e i j hij).symm, by simp [Function.comp_assoc]⟩
  have hu : ((C.differential i).map σ)ᵀ *ᵥ u = 0 := by
    cases j with
    | zero =>
      have : IsEmpty (Fin (C.rank (i + 1))) := by
        rw [C.rank_eq_zero (i + 1) (by omega)]; infer_instance
      exact Subsingleton.elim _ _
    | succ j =>
      have h := d_comp_equiv e hd (i := i) (j := j) (by omega) u
      rw [show D.d j (u ∘ e i (j + 1) hij) = 0 from hv] at h
      funext k
      simpa using (congrFun h ((e (i + 1) j (by omega)).symm k)).symm
  cases i with
  | zero =>
    rw [A.eq_zero_of_mem_ker σ hC hu]
    exact zero_mem _
  | succ i =>
    exact ⟨_, (d_comp_equiv e hd hij _).trans
      (congrArg (fun w => w ∘ e (i + 1) j hij) (A.eq_transpose_mulVec_of_mem_ker σ hC hu).symm)⟩

omit hm hDm in
theorem boundaries_of_transpose {i j : ℕ} (h : i + 1 + j = m) :
    D.boundaries j = Submodule.span F (Set.range fun a =>
      A.dualRows σ (i + 1) (C.liftIndex i a) ∘ e (i + 1) j h) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨v, rfl⟩
    set w : C.Chains (i + 1) :=
      ((C.differential i).map σ)ᵀ *ᵥ (v ∘ (e i (j + 1) (by omega)).symm)
    have hw : D.d j v = w ∘ e (i + 1) j h := by
      rw [← d_comp_equiv e hd h, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    have hker : ((C.differential (i + 1)).map σ)ᵀ *ᵥ w = 0 := by
      rw [mulVec_mulVec, ← transpose_mul, ← Matrix.map_mul, C.differential_mul,
        Matrix.map_zero _ (map_zero σ), transpose_zero, zero_mulVec]
    rw [hw, A.eq_transpose_mulVec_of_mem_ker σ hC hker]
    simp only [mulVec_sum, mulVec_smul, A.transpose_mulVec_dualRows_boundary σ hC]
    have hs : ∀ (c : Fin (C.boundaryRank i) → F) (n : Fin (C.boundaryRank i) → C.Chains (i + 1)),
        (∑ a, c a • n a) ∘ e (i + 1) j h = ∑ a, c a • (n a ∘ e (i + 1) j h) := fun c n => by
      ext k; simp
    rw [hs]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (d_comp_equiv e hd h _).trans
      (congrArg (fun w => w ∘ e (i + 1) j h) (A.transpose_mulVec_dualRows_boundary σ hC i a))⟩

omit hm hDm in
theorem boundaryRank_of_transpose {i j : ℕ} (h : i + 1 + j = m) :
    D.boundaryRank j = C.boundaryRank i := by
  rw [boundaryRank, boundaries_of_transpose e hd A hC h, finrank_span_eq_card,
    Fintype.card_fin]
  exact ((A.linearIndependent_dualRows σ (i + 1)).comp _
    ((C.blockEquiv (i + 1)).symm.injective.comp Sum.inr_injective)).map'
      (LinearEquiv.funCongrLeft F F (e (i + 1) j h)).toLinearMap (LinearEquiv.ker _)

/-- **Duality of torsions.** In odd top degree the transposed complex has, up to sign, the moved
torsion. -/
theorem torsion_of_transpose (hodd : Odd m) (hb' : D.HomologyBasis) :
    D.torsion hb' = ((dualitySign C.rank e : ℤ) : F) * σ A.value := by
  classical
  have hD := isAcyclic_of_transpose e hd hm hDm A hC
  have hlift : ∀ j, ∃ f : Fin (D.boundaryRank j) → D.Chains (j + 1),
      Submodule.span F (Set.range fun a => D.d j (f a)) = D.boundaries j ∧
      ∀ i (h : i + 1 + j = m) (a : Fin (D.boundaryRank j)),
        ∃ b : Fin (C.boundaryRank i), (b : ℕ) = a ∧
          f a = A.dualRows σ i (C.boundaryIndex i b) ∘ e i (j + 1) (by omega) := by
    intro j
    rcases le_or_gt (j + 1) m with hj | hj
    · obtain ⟨i, h⟩ : ∃ i, i + 1 + j = m := ⟨m - (j + 1), by omega⟩
      have hr := boundaryRank_of_transpose e hd A hC h
      refine ⟨fun a => A.dualRows σ i (C.boundaryIndex i (Fin.cast hr a)) ∘ e i (j + 1) (by omega),
        ?_, fun i' h' a => ?_⟩
      · rw [boundaries_of_transpose e hd A hC h,
          ← (finCongr hr).surjective.range_comp]
        congr 2
        funext a
        rw [d_comp_equiv e hd h, A.transpose_mulVec_dualRows_boundary σ hC]
        rfl
      · obtain rfl : i' = i := by omega
        exact ⟨Fin.cast hr a, rfl, rfl⟩
    · have : IsEmpty (Fin (D.boundaryRank j)) := by
        rw [D.boundaryRank_eq_zero_of_length_le (by omega)]; infer_instance
      refine ⟨isEmptyElim, ?_, fun i h => by omega⟩
      rw [Set.range_eq_empty, Submodule.span_empty, eq_comm, ← Submodule.finrank_eq_zero]
      exact D.boundaryRank_eq_zero_of_length_le (by omega)
  choose f hspan hf using hlift
  have hbetti : ∀ j, IsEmpty (Fin (D.betti j)) := fun j => by
    rw [betti_eq_zero hD j]; infer_instance
  let A' : D.AdaptedLifts hb' :=
    ⟨fun j => (hbetti j).elim, fun j => (hbetti j).elim, f, hspan⟩
  -- each vector of the adapted basis of the transpose is a row, the two blocks swapped
  have hrow : ∀ i j (h : i + j = m) (k : Fin (D.rank j)), ∃ l : Fin (C.rank i),
      (l : ℕ) = (k + C.boundaryRank i) % C.rank i ∧
        A'.matrix j k = A.dualRows σ i l ∘ e i j h := by
    intro i j h k
    obtain ⟨x, rfl⟩ := (D.blockEquiv j).symm.surjective k
    have hvec : A'.matrix j ((D.blockEquiv j).symm x) = A'.vec j x :=
      congrArg (A'.vec j) ((D.blockEquiv j).apply_symm_apply x)
    have hCr := C.rank_eq i
    rw [betti_eq_zero hC] at hCr
    rw [hvec]
    rcases x with (a | a) | a
    · cases i with
      | zero =>
        exact (Fin.cast (D.boundaryRank_eq_zero_of_length_le (by omega)) a).elim0
      | succ i =>
        obtain ⟨b, hba, hb₁⟩ := hf j i h a
        refine ⟨C.liftIndex i b, ?_, ?_⟩
        · have hb' : (b : ℕ) < C.prevRank (i + 1) := b.2
          have hv : (C.liftIndex i b : ℕ) = C.boundaryRank (i + 1) + C.betti (i + 1) + b :=
            C.val_blockEquiv_symm (i + 1) (.inr b)
          rw [betti_eq_zero hC] at hv
          rw [hv, val_blockEquiv_symm, Sum.elim_inl, Sum.elim_inl]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · change D.d j (f j a) = _
          rw [hb₁, d_comp_equiv e hd h, A.transpose_mulVec_dualRows_boundary σ hC]
    · exact (hbetti j).elim a
    · cases j with
      | zero => exact a.elim0
      | succ j =>
        obtain ⟨b, hba, hb₁⟩ := hf j i (by omega) a
        refine ⟨C.boundaryIndex i b, ?_, hb₁⟩
        have hr : D.boundaryRank (j + 1) = C.prevRank i := by
          cases i with
          | zero => exact D.boundaryRank_eq_zero_of_length_le (by omega)
          | succ i => exact boundaryRank_of_transpose e hd A hC h
        have hb' : (b : ℕ) < C.boundaryRank i := b.2
        rw [boundaryIndex, val_blockEquiv_symm, val_blockEquiv_symm, betti_eq_zero hD]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [show D.boundaryRank (j + 1) + 0 + (a : ℕ) + C.boundaryRank i = a + C.rank i by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hba]
  have hdet : ∀ j (hj : j ≤ m), (A'.matrix j).det =
      ((transposeSign (e (m - j) j (by omega)) (acyclicBoundaryRank C.rank (m - j)) : ℤ) : F) *
        (σ (A.matrix (m - j)).det)⁻¹ := by
    intro j hj
    have h : m - j + j = m := by omega
    choose π hπ hM using hrow (m - j) j h
    rw [← IsAcyclic.boundaryRank_eq hC, transposeSign]
    generalize hp : (e (m - j) j h).symm.trans ((finCongr _).trans
      (finRotate _ ^ C.boundaryRank (m - j))) = p
    have hM' : A'.matrix j = ((A.dualRows σ (m - j)).submatrix p id).submatrix
        (e (m - j) j h) (e (m - j) j h) := Matrix.ext fun k l => by
      rw [congrFun (hM k) l, submatrix_apply, submatrix_apply, id_eq, ← hp]
      refine congrArg (fun x => A.dualRows σ (m - j) x _) (Fin.ext ?_)
      simp [hπ, val_finRotate_pow]
    rw [hM', det_submatrix_equiv_self, det_permute, A.det_dualRows]
  have hcast : ((dualitySign C.rank e : ℤ) : F) = ∏ j ∈ range (m + 1),
      if h : j ≤ m then (((transposeSign (e (m - j) j (by omega))
        (acyclicBoundaryRank C.rank (m - j)) : ℤ) : F) ^ ((-1 : ℤ) ^ (j + 1))) else 1 := by
    change ((Units.map (Int.castRingHom F).toMonoidHom (dualitySign C.rank e) : Fˣ) : F) = _
    rw [dualitySign, map_prod, Units.coe_prod]
    refine prod_congr rfl fun j _ => ?_
    split_ifs <;> simp [map_zpow, Units.val_zpow_eq_zpow_val]
  rw [← A'.value_eq_torsion, A'.value_eq_prod_range hDm, A.value_eq_prod_range hm, map_prod, hcast,
    ← prod_range_reflect (fun i => σ ((A.matrix i).det ^ ((-1 : ℤ) ^ (i + 1)))) (m + 1),
    ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [dif_pos hj, hdet j hj, mul_zpow, inv_zpow', map_zpow₀,
    show m + 1 - 1 - j = m - j by omega]
  congr 2
  have hp : (-1 : ℤ) ^ (m - j + 1) * (-1) ^ (j + 1) = -1 := by
    rw [← pow_add, show m - j + 1 + (j + 1) = m + 2 by omega, pow_add, hodd.neg_one_pow]
    norm_num
  rcases neg_one_pow_eq_or ℤ (j + 1) with hs | hs <;> rw [hs] at hp ⊢ <;> omega

end Transpose

section Dual

variable {R : Type*} [CommRing R] {C : BasedChainComplex R} {τ : R →+* R} {m : ℕ} {ψ : R →+* F}
  {σ : F →+* F}

theorem baseChange_dual_differential (hσ : σ.comp ψ = ψ.comp τ) (i j : ℕ) (h : i + 1 + j = m) :
    ((C.dual τ m).baseChange ψ).differential j =
      (((C.baseChange ψ).differential i).map σ)ᵀ.submatrix (C.dualIndexEquiv τ (i + 1) j h)
        (C.dualIndexEquiv τ i (j + 1) (by omega)) := by
  ext a b
  change ψ ((C.dual τ m).differential j a b) = σ (ψ _)
  rw [C.dual_differential τ i j h]
  exact (RingHom.congr_fun hσ _).symm

/-- Extended to a field with a compatible `σ`, the transposed complex is acyclic when the complex
is. -/
theorem isAcyclic_baseChange_dual (hσ : σ.comp ψ = ψ.comp τ) (hm : C.length ≤ m)
    (hC : (C.baseChange ψ).IsAcyclic) : ((C.dual τ m).baseChange ψ).IsAcyclic :=
  isAcyclic_of_transpose (C := C.baseChange ψ) (D := (C.dual τ m).baseChange ψ)
    (fun i j h => C.dualIndexEquiv τ (m := m) i j h)
    (baseChange_dual_differential hσ) hm le_rfl
    ((C.baseChange ψ).nonempty_adaptedLifts hC.homologyBasis).some hC

/-- For an involution `σ` the complex is acyclic when its transpose is. -/
theorem isAcyclic_of_baseChange_dual (hσ : σ.comp ψ = ψ.comp τ) (hσσ : σ.comp σ = RingHom.id F)
    (hm : C.length ≤ m) (hD : ((C.dual τ m).baseChange ψ).IsAcyclic) :
    (C.baseChange ψ).IsAcyclic := by
  refine isAcyclic_of_transpose (C := (C.dual τ m).baseChange ψ) (σ := σ) (m := m)
    (fun i j h => (C.dualIndexEquiv τ j i (by omega)).symm) (fun i j h => ?_) le_rfl hm
    (((C.dual τ m).baseChange ψ).nonempty_adaptedLifts hD.homologyBasis).some hD
  ext a b
  rw [baseChange_dual_differential hσ j i (by omega)]
  simp only [submatrix_apply, transpose_apply]
  exact (RingHom.congr_fun hσσ _).symm

/-- **Duality of torsions.** In odd length the torsion of the transpose is the moved torsion, up
to one sign for all extensions of scalars. -/
theorem torsion_baseChange_dual (hσ : σ.comp ψ = ψ.comp τ) (hm : C.length ≤ m) (hodd : Odd m)
    (hC : (C.baseChange ψ).IsAcyclic) (hD : ((C.dual τ m).baseChange ψ).IsAcyclic) :
    hD.torsion =
      ((dualitySign C.rank (fun i j (h : i + j = m) => C.dualIndexEquiv τ i j h) : ℤ) : F) *
        σ hC.torsion := by
  refine (torsion_of_transpose (C := C.baseChange ψ) (D := (C.dual τ m).baseChange ψ)
    (fun i j h => C.dualIndexEquiv τ (m := m) i j h) (baseChange_dual_differential hσ) hm le_rfl
    ((C.baseChange ψ).nonempty_adaptedLifts hC.homologyBasis).some hC hodd
    hD.homologyBasis).trans ?_
  rw [AdaptedLifts.value_eq_torsion]
  rfl

end Dual

end Field

end BasedChainComplex

end Canon
