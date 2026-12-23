import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TriangularTransfer
import Mathlib.Data.Fintype.Sort

/-!
# The torsion of a based complex cut along a subcomplex

A based complex whose differentials are block triangular, with diagonal blocks those of a
subcomplex and of the quotient, is acyclic when both are, and any two of the three decide the
third. When one of the two is acyclic, the sign-refined torsion of the complex is the product of
the other's with the torsion of the acyclic one, up to a sign that only depends on the ranks and
on the order of the basis vectors.

## Main definitions

* `Canon.BasedChainComplex.extensionSign`

## Main results

* `Canon.BasedChainComplex.isAcyclic_iff_of_quotient`
* `Canon.BasedChainComplex.isAcyclic_iff_of_sub`
* `Canon.BasedChainComplex.signRefinedTorsion_of_quotient`
* `Canon.BasedChainComplex.torsion_eq_extensionSign_mul`
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

/-- The comparison of a division of the indices into two groups with the standard one, the first
group first. -/
def splitPerm {a b c : ℕ} (π : Fin c ≃ Fin a ⊕ Fin b) : Equiv.Perm (Fin c) :=
  (π.trans finSumFinEquiv).trans
    (finCongr (Fin.equiv_iff_eq.1 ⟨π.trans finSumFinEquiv⟩).symm)

/-- The sign of a based extension: that of the orders of the basis vectors, times that of the
rearrangement of pairs, which only depends on the ranks `a` and `b`. -/
def extensionSign {a b c : ℕ → ℕ} (π : ∀ i, Fin (c i) ≃ Fin (a i) ⊕ Fin (b i)) (L : ℕ) : ℤˣ :=
  (∏ i ∈ range (L + 1), Equiv.Perm.sign (splitPerm (π i))) *
    (-1) ^ ∑ i ∈ range (L + 1), (∑ j ∈ range (i + 1), b j) * ∑ j ∈ range i, a j

section CommRing

variable {R : Type*} [CommRing R] {C A B : BasedChainComplex R}
  (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (B.rank i))
  {X : ∀ i, Matrix (Fin (A.rank i)) (Fin (B.rank (i + 1))) R}
  (hπ : ∀ i, (C.differential i).submatrix (π i).symm (π (i + 1)).symm =
    fromBlocks (A.differential i) (X i) 0 (B.differential i))

/-- The chain with given components in the subcomplex and in the quotient. -/
def joinChain (i : ℕ) : (A.Chains i × B.Chains i) →ₗ[R] C.Chains i where
  toFun p := Sum.elim p.1 p.2 ∘ π i
  map_add' p q := funext fun k => by
    simp only [Function.comp_apply, Pi.add_apply]
    rcases π i k with j | j <;> rfl
  map_smul' m p := funext fun k => by
    simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply]
    rcases π i k with j | j <;> rfl

theorem joinChain_apply (i : ℕ) (x : A.Chains i) (y : B.Chains i) (k : Fin (C.rank i)) :
    joinChain π i (x, y) k = Sum.elim x y (π i k) :=
  rfl

theorem exists_joinChain_eq (i : ℕ) (z : C.Chains i) :
    ∃ x y, joinChain π i (x, y) = z := by
  refine ⟨fun j => z ((π i).symm (.inl j)), fun j => z ((π i).symm (.inr j)), funext fun k => ?_⟩
  rw [joinChain_apply]
  obtain ⟨j | j, rfl⟩ := (π i).symm.surjective k <;> simp

theorem joinChain_inj {i : ℕ} {x x' : A.Chains i} {y y' : B.Chains i}
    (h : joinChain π i (x, y) = joinChain π i (x', y')) : x = x' ∧ y = y' :=
  ⟨funext fun j => by simpa [joinChain_apply] using congrFun h ((π i).symm (.inl j)),
    funext fun j => by simpa [joinChain_apply] using congrFun h ((π i).symm (.inr j))⟩

include hπ in
theorem d_joinChain (i : ℕ) (x : A.Chains (i + 1)) (y : B.Chains (i + 1)) :
    C.d i (joinChain π (i + 1) (x, y)) = joinChain π i (A.d i x + X i *ᵥ y, B.d i y) := by
  funext k
  obtain ⟨s, rfl⟩ := (π i).symm.surjective k
  have h := congrFun (congrArg (· *ᵥ Sum.elim x y) (hπ i)) s
  rw [submatrix_mulVec_equiv, fromBlocks_mulVec] at h
  simp only [Equiv.symm_symm, zero_mulVec, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr] at h
  rw [joinChain_apply, Equiv.apply_symm_apply]
  exact h

include hπ in
/-- Two successive triangular differentials: the block off the diagonal anticommutes. -/
theorem mulVec_offBlock (i : ℕ) (y : B.Chains (i + 2)) :
    A.d i (X (i + 1) *ᵥ y) + X i *ᵥ B.d (i + 1) y = 0 := by
  have h : C.d i (C.d (i + 1) (joinChain π (i + 2) (0, y))) = 0 := by
    simp only [d, mulVecLin_apply, mulVec_mulVec, C.differential_mul, zero_mulVec]
  rw [d_joinChain π hπ, map_zero, zero_add, d_joinChain π hπ, ← map_zero (joinChain π i)] at h
  exact (joinChain_inj π h).1

include hπ in
/-- The triangular form is kept by an extension of scalars. -/
theorem blockForm_baseChange {S : Type*} [CommRing S] (f : R →+* S) (i : ℕ) :
    ((C.baseChange f).differential i).submatrix (π i).symm (π (i + 1)).symm =
      fromBlocks ((A.baseChange f).differential i) ((X i).map f) 0
        ((B.baseChange f).differential i) := by
  show ((C.differential i).submatrix (π i).symm (π (i + 1)).symm).map f = _
  rw [hπ i, fromBlocks_map, Matrix.map_zero _ (map_zero f)]
  rfl

end CommRing

section Field

variable {F : Type*} [Field F] {C A B : BasedChainComplex F}
  (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (B.rank i))
  {X : ∀ i, Matrix (Fin (A.rank i)) (Fin (B.rank (i + 1))) F}
  (hπ : ∀ i, (C.differential i).submatrix (π i).symm (π (i + 1)).symm =
    fromBlocks (A.differential i) (X i) 0 (B.differential i))

theorem intCast_units_zpow (u : ℤˣ) (i : ℕ) :
    ((u : ℤ) : F) ^ ((-1 : ℤ) ^ i) = ((u : ℤ) : F) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ i with h | h <;>
    simp [h]

theorem intCast_units_prod (s : Finset ℕ) (f : ℕ → ℤˣ) :
    (((∏ i ∈ s, f i : ℤˣ) : ℤ) : F) = ∏ i ∈ s, ((f i : ℤ) : F) := by
  rw [Units.coe_prod, Int.cast_prod]

/-- An acyclic complex has ranks that split into boundary ranks. -/
theorem IsAcyclic.rank_eq' (hB : B.IsAcyclic) (i : ℕ) :
    B.rank i = B.boundaryRank i + B.prevRank i := by
  rw [B.rank_eq i, betti_eq_zero hB, add_zero]

/-- The boundary ranks of an acyclic complex have the parity of the cumulative ranks. -/
theorem IsAcyclic.neg_one_pow_boundaryRank (hB : B.IsAcyclic) (i n : ℕ) :
    (-1 : ℤˣ) ^ (B.boundaryRank i * n) = (-1) ^ ((∑ j ∈ range (i + 1), B.rank j) * n) := by
  obtain ⟨q, hq⟩ := even_boundaryRank_add B i
  simp only [betti_eq_zero hB, sum_const_zero, add_zero] at hq
  rw [pow_mul, pow_mul]
  congr 1
  have h : (-1 : ℤˣ) ^ B.boundaryRank i * (-1) ^ ∑ j ∈ range (i + 1), B.rank j = 1 := by
    rw [← pow_add, hq, pow_add, Int.units_mul_self]
  rw [mul_eq_one_iff_eq_inv.1 h, Int.units_inv_eq_self]

theorem pairTops_boundaryRank (i : ℕ) : pairTops B.boundaryRank i = B.prevRank i := by
  cases i <;> rfl

/-- The ranks of a complex split in two. -/
theorem rank_eq_add (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (B.rank i)) (i : ℕ) :
    C.rank i = A.rank i + B.rank i :=
  Fin.equiv_iff_eq.1 ⟨(π i).trans finSumFinEquiv⟩

/-- The inclusion of a subcomplex. -/
def subIncl (i : ℕ) : A.Chains i →ₗ[F] C.Chains i :=
  joinChain π i ∘ₗ LinearMap.inl F _ _

include hπ in
theorem d_subIncl (i : ℕ) (x : A.Chains (i + 1)) :
    C.d i (subIncl π (i + 1) x) = subIncl π i (A.d i x) :=
  (d_joinChain π hπ i x 0).trans (by simp [subIncl, map_zero])

/-- The sign of the permutation that exchanges two adjacent blocks and fixes the other indices. -/
theorem sign_of_adjacentSwap {N o m n : ℕ} (P : Equiv.Perm (Fin N)) (h : o + (m + n) ≤ N)
    (h₀ : ∀ k : Fin N, (k : ℕ) < o → (P k : ℕ) = k)
    (h₁ : ∀ k : Fin N, o ≤ (k : ℕ) → (k : ℕ) < o + m → (P k : ℕ) = k + n)
    (h₂ : ∀ k : Fin N, o + m ≤ (k : ℕ) → (k : ℕ) < o + (m + n) → (P k : ℕ) = k - m)
    (h₃ : ∀ k : Fin N, o + (m + n) ≤ (k : ℕ) → (P k : ℕ) = k) :
    Equiv.Perm.sign P = (-1) ^ (m * n) := by
  obtain ⟨s, rfl⟩ : ∃ s, N = o + (m + n) + s := ⟨N - (o + (m + n)), by omega⟩
  let σ : Equiv.Perm (Fin (m + n)) := finAddFlip.trans (finCongr (Nat.add_comm _ _))
  let e : (Fin o ⊕ Fin (m + n)) ⊕ Fin s ≃ Fin (o + (m + n) + s) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  have hP : P = e.permCongr ((Equiv.sumCongr (Equiv.refl _) σ).sumCongr (Equiv.refl _)) := by
    refine Equiv.ext fun k => Fin.ext ?_
    obtain ⟨(x | x) | x, rfl⟩ := e.surjective k
    · rw [h₀ _ (by simp [e])]
      simp [e, Equiv.permCongr_apply]
    · rcases lt_or_ge (x : ℕ) m with hx | hx
      · rw [h₁ _ (by simp [e]) (by simpa [e] using hx)]
        simp [e, σ, Equiv.permCongr_apply]
        rw [show x = ⟨x, x.2⟩ from rfl, finAddFlip_apply_mk_left hx]
        simp
        omega
      · rw [h₂ _ (by simpa [e] using hx) (by simp [e])]
        simp [e, σ, Equiv.permCongr_apply]
        rw [show x = ⟨x, x.2⟩ from rfl, finAddFlip_apply_mk_right hx x.2]
        simp
        omega
    · rw [h₃ _ (by simp [e])]
      simp [e, Equiv.permCongr_apply]
  rw [hP, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr]
  simp [σ, sign_finAddFlip]

/-- The determinant of a matrix whose rows are divided by `π` and whose columns by `e`. -/
theorem det_of_columns {a b c n : ℕ} (π : Fin c ≃ Fin a ⊕ Fin b) (h : c = n)
    (e : Fin n ≃ Fin a ⊕ Fin b) (M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) F)
    (N : Matrix (Fin n) (Fin n) F) (hN : ∀ l k, N (Fin.cast h l) k = M (π l) (e k)) :
    N.det = (((Equiv.Perm.sign (splitPerm π) * Equiv.Perm.sign (splitPerm e) : ℤˣ) : ℤ) : F) *
      M.det := by
  subst h
  have hN' : N = (M.submatrix e e).submatrix (π.trans e.symm) id :=
    Matrix.ext fun l k => by simpa using hN l k
  rw [hN', det_permute, det_submatrix_equiv_self]
  congr 3
  rw [show π.trans e.symm = (splitPerm π).trans (splitPerm e).symm from
    Equiv.ext fun l => by simp [splitPerm], Equiv.Perm.sign_trans, Equiv.Perm.sign_symm, mul_comm]

variable (L : ℕ) {hbB : B.HomologyBasis}

include hπ in
/-- With an acyclic quotient, the inclusion of the subcomplex and the lifts of the quotient
complete to bases, with the determinants of the quotient up to explicit signs. -/
theorem exists_completion_of_quotient (AB : B.AdaptedLifts hbB) (hB : B.IsAcyclic) :
    ∃ hrank : ∀ i, C.rank i = A.expandRank B.boundaryRank i, ∀ i,
      (completedMatrix (subIncl π) (fun i j => joinChain π (i + 1) (0, AB.lift i j)) hrank i).det =
        ((((-1) ^ (B.boundaryRank i * A.rank i) * Equiv.Perm.sign (splitPerm (π i)) : ℤˣ) : ℤ) :
          F) * (AB.matrix i).det := by
  have hrank : ∀ i, C.rank i = A.expandRank B.boundaryRank i := fun i => by
    rw [rank_eq_add π, expandRank, pairTops_boundaryRank, hB.rank_eq' i]
    omega
  refine ⟨hrank, fun i => ?_⟩
  have h0 := betti_eq_zero hB i
  have hp := pairTops_boundaryRank (B := B) i
  let e : Fin (A.expandRank B.boundaryRank i) ≃ Fin (A.rank i) ⊕ Fin (B.rank i) :=
    (A.expandPart B.boundaryRank i).trans
      { toFun := Sum.elim
          (Sum.elim (fun j => .inr ((B.blockEquiv i).symm (.inl (.inl j)))) Sum.inl)
          fun j => .inr ((B.blockEquiv i).symm (.inr (Fin.cast hp j)))
        invFun := Sum.elim (fun k => .inl (.inr k)) fun k =>
          Sum.elim (Sum.elim (fun j => .inl (.inl j)) fun j => (Fin.cast h0 j).elim0)
            (fun j => .inr (Fin.cast hp.symm j)) (B.blockEquiv i k)
        left_inv := by rintro ((j | j) | j) <;> simp
        right_inv := by
          rintro (k | k)
          · simp
          · obtain ⟨(j | j) | j, rfl⟩ := (B.blockEquiv i).symm.surjective k
            · simp
            · exact (Fin.cast h0 j).elim0
            · simp }
  let Y : Matrix (Fin (A.rank i)) (Fin (B.rank i)) F := Matrix.of fun q k =>
    Sum.elim (Sum.elim (fun j => (X i *ᵥ AB.lift i j) q) fun j => (Fin.cast h0 j).elim0) 0
      (B.blockEquiv i k)
  rw [det_of_columns (π i) (hrank i) e (fromBlocks 1 Y 0 (AB.matrix i)ᵀ) _ fun l k => ?_,
    det_fromBlocks_zero₂₁, det_one, one_mul, det_transpose]
  · congr 3
    rw [mul_comm]
    congr 1
    rw [sign_of_adjacentSwap (o := 0) (m := B.boundaryRank i) (n := A.rank i) (splitPerm e)
      (by simp [expandRank])]
    all_goals intro k
    all_goals obtain ⟨(j | j) | j, rfl⟩ := (A.expandPart B.boundaryRank i).symm.surjective k
    all_goals simp [splitPerm, e, expandPart, blockEquiv, h0]
    all_goals omega
  · obtain ⟨s, rfl⟩ := (π i).symm.surjective l
    obtain ⟨t, rfl⟩ := (A.expandPart B.boundaryRank i).symm.surjective k
    simp only [completedMatrix, Matrix.of_apply, Fin.cast_cast, Fin.cast_eq_self,
      Equiv.apply_symm_apply, e, Equiv.trans_apply, Equiv.coe_fn_mk]
    rcases t with (j | j) | j
    · simp only [completedFamily, Sum.elim_inl]
      rw [d_joinChain π hπ, map_zero, zero_add, joinChain_apply, Equiv.apply_symm_apply]
      rcases s with q | q <;>
        simp [Y, AdaptedLifts.matrix, AdaptedLifts.vec]
    · simp only [completedFamily, Sum.elim_inl, Sum.elim_inr, subIncl, LinearMap.comp_apply,
        LinearMap.inl_apply, joinChain_apply, Equiv.apply_symm_apply]
      rcases s with q | q <;> simp [Matrix.one_apply, Pi.single_apply]
    · simp only [completedFamily, Sum.elim_inr]
      rcases i with _ | i
      · exact j.elim0
      rcases s with q | q <;>
        simp [Y, addedTops, joinChain_apply, AdaptedLifts.matrix, AdaptedLifts.vec,
          AdaptedLifts.prevLift]
      rfl

/-- The ranks below the length bound are those of complexes of at most that length. -/
theorem boundaryRank_eq_zero (B : BasedChainComplex F) (hL : B.length ≤ L) {i : ℕ} (hi : L ≤ i) :
    B.boundaryRank i = 0 := by
  have h := B.rank_eq (i + 1)
  rw [B.rank_eq_zero (i + 1) (by omega)] at h
  simp only [prevRank] at h
  omega

include hπ in
/-- With an acyclic quotient the complex is acyclic exactly when the subcomplex is. -/
theorem isAcyclic_iff_of_quotient (hB : B.IsAcyclic) : C.IsAcyclic ↔ A.IsAcyclic := by
  obtain ⟨AB⟩ := B.nonempty_adaptedLifts hB.homologyBasis
  obtain ⟨hrank, hdet⟩ := exists_completion_of_quotient π hπ AB hB
  refine isAcyclic_iff_completed (subIncl π) (fun i j => joinChain π (i + 1) (0, AB.lift i j))
    hrank (fun i => ?_) (le_max_left A.length B.length)
    (fun i hi => boundaryRank_eq_zero _ B (le_max_right A.length B.length) hi) (d_subIncl π hπ)
  rw [hdet]
  exact mul_ne_zero (intCast_units_ne_zero _) (AB.det_matrix_ne_zero i)

include hπ in
/-- With an acyclic quotient the sign-refined torsion is the product of that of the subcomplex and
the torsion of the quotient, up to the sign of the extension, for bases of the homology carried by
the inclusion. -/
theorem signRefinedTorsion_of_quotient (hB : B.IsAcyclic) (hCL : C.length ≤ L)
    (hAL : A.length ≤ L) (hBL : B.length ≤ L)
    (hev : Even (∑ i ∈ range (A.length + 1), A.rank i)) (hbA : A.HomologyBasis)
    (hbC : C.HomologyBasis)
    (hcarry : ∀ i (j : Fin (C.betti i)) (k : Fin (A.betti i)), (j : ℕ) = k →
      ∃ (z : A.cycles i) (w : C.cycles i), A.homologyMk i z = hbA i k ∧
        C.homologyMk i w = hbC i j ∧ (w : C.Chains i) = joinChain π i (z, 0)) :
    C.signRefinedTorsion hbC =
      ((extensionSign π L : ℤ) : F) * A.signRefinedTorsion hbA * hB.torsion := by
  obtain ⟨AB⟩ := B.nonempty_adaptedLifts hB.homologyBasis
  obtain ⟨hrank, hdet⟩ := exists_completion_of_quotient π hπ AB hB
  have hr : ∀ i, L ≤ i → B.boundaryRank i = 0 := fun i hi => boundaryRank_eq_zero _ B hBL hi
  have hne : ∀ i, (completedMatrix (subIncl π)
      (fun i j => joinChain π (i + 1) (0, AB.lift i j)) hrank i).det ≠ 0 := fun i => by
    rw [hdet]
    exact mul_ne_zero (intCast_units_ne_zero _) (AB.det_matrix_ne_zero i)
  have key : hbC = completedBasis _ _ hrank hne hAL hr (d_subIncl π hπ) hbA := by
    funext i
    refine Basis.eq_of_apply_eq fun j => ?_
    set k := Fin.cast (betti_completed _ _ hrank hne hAL hr (d_subIncl π hπ) i) j
    obtain ⟨z, w, hz, hw, hzw⟩ := hcarry i j k rfl
    rw [← hw, show j = Fin.cast (betti_completed _ _ hrank hne hAL hr (d_subIncl π hπ) i).symm k
      from Fin.ext rfl, completedBasis_apply _ _ hrank hne hAL hr (d_subIncl π hπ) hbA hz]
    exact congrArg _ (Subtype.ext hzw)
  rw [key, signRefinedTorsion_completed _ _ hrank hne hAL hr (d_subIncl π hπ) hCL hev hbA,
    IsAcyclic.torsion, ← AB.value_eq_torsion, AB.value_eq_prod_range hBL, extensionSign]
  simp only [hdet, mul_zpow, prod_mul_distrib, intCast_units_zpow]
  rw [← intCast_units_prod]
  have hsign : (∏ i ∈ range (L + 1),
      ((-1) ^ (B.boundaryRank i * A.rank i) * Equiv.Perm.sign (splitPerm (π i)) : ℤˣ)) *
        (-1) ^ (∑ i ∈ range (L + 1), B.boundaryRank i * ∑ j ∈ range (i + 1), A.rank j) =
      (∏ i ∈ range (L + 1), Equiv.Perm.sign (splitPerm (π i))) *
        (-1) ^ ∑ i ∈ range (L + 1), (∑ j ∈ range (i + 1), B.rank j) * ∑ j ∈ range i, A.rank j := by
    simp only [← prod_pow_eq_pow_sum]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← hB.neg_one_pow_boundaryRank i, sum_range_succ, mul_add, pow_add,
      mul_comm ((-1) ^ (B.boundaryRank i * A.rank i)), mul_assoc, mul_left_comm _ _
        ((-1) ^ (B.boundaryRank i * A.rank i)), Int.units_mul_self, mul_one]
  rw [← hsign]
  push_cast
  ring

include hπ in
/-- With an acyclic subcomplex the quotient maps into the complex: there is a homotopy that
corrects the section. -/
theorem exists_section (hA : A.IsAcyclic) :
    ∃ h : ∀ i, B.Chains i →ₗ[F] A.Chains i,
      ∀ i (x : B.Chains (i + 1)), A.d i (h (i + 1) x) + X i *ᵥ x = h i (B.d i x) := by
  have hlift : ∀ i (g : B.Chains (i + 1) →ₗ[F] A.Chains i), (∀ x, g x ∈ A.cycles i) →
      ∃ g' : B.Chains (i + 1) →ₗ[F] A.Chains (i + 1), ∀ x, A.d i (g' x) = g x := fun i g hg => by
    have hb : ∀ x, g x ∈ A.boundaries i := fun x => by
      have := hA i
      exact (Submodule.Quotient.mk_eq_zero ((A.boundaries i).comap (A.cycles i).subtype)
        (x := ⟨g x, hg x⟩)).1 (Subsingleton.elim _ _)
    choose v hv using fun k => LinearMap.mem_range.1 (hb (Pi.single k 1))
    refine ⟨(Pi.basisFun F (Fin (B.rank (i + 1)))).constr F v, LinearMap.congr_fun (?_ :
      A.d i ∘ₗ (Pi.basisFun F (Fin (B.rank (i + 1)))).constr F v = g)⟩
    refine (Pi.basisFun F (Fin (B.rank (i + 1)))).ext fun k => ?_
    rw [LinearMap.comp_apply, Basis.constr_basis, hv, Pi.basisFun_apply]
  choose g' hg' using hlift
  let P : ∀ i, (B.Chains i →ₗ[F] A.Chains i) → Prop := fun i h =>
    ∀ x : B.Chains (i + 1), (h ∘ₗ B.d i - (X i).mulVecLin) x ∈ A.cycles i
  have step : ∀ i h, P i h → ∃ h' : B.Chains (i + 1) →ₗ[F] A.Chains (i + 1),
      P (i + 1) h' ∧ ∀ x, A.d i (h' x) + X i *ᵥ x = h (B.d i x) := fun i h hP => by
    refine ⟨g' i (h ∘ₗ B.d i - (X i).mulVecLin) hP, fun x => ?_, fun x => ?_⟩
    · have hdd : B.d i (B.d (i + 1) x) = 0 := by
        simp [d, mulVec_mulVec, B.differential_mul]
      change A.d i _ = 0
      rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hg', LinearMap.sub_apply,
        LinearMap.comp_apply, hdd, map_zero, zero_sub,
        Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        eq_neg_of_add_eq_zero_left (mulVec_offBlock π hπ i x), sub_self]
    · rw [hg']
      exact sub_add_cancel _ _
  choose next hnext using step
  let h : ∀ i, { h : B.Chains i →ₗ[F] A.Chains i // P i h } := fun i =>
    Nat.rec ⟨0, fun x => trivial⟩ (fun i h => ⟨next i h.1 h.2, (hnext i h.1 h.2).1⟩) i
  exact ⟨fun i => (h i).1, fun i => (hnext i (h i).1 (h i).2).2⟩

/-- The chain map from the quotient given by a homotopy. -/
def sectionMap (h : ∀ i, B.Chains i →ₗ[F] A.Chains i) (i : ℕ) : B.Chains i →ₗ[F] C.Chains i :=
  joinChain π i ∘ₗ LinearMap.prod (h i) LinearMap.id

include hπ in
theorem d_sectionMap {h : ∀ i, B.Chains i →ₗ[F] A.Chains i}
    (hh : ∀ i (x : B.Chains (i + 1)), A.d i (h (i + 1) x) + X i *ᵥ x = h i (B.d i x))
    (i : ℕ) (x : B.Chains (i + 1)) :
    C.d i (sectionMap π h (i + 1) x) = sectionMap π h i (B.d i x) := by
  change C.d i (joinChain π (i + 1) (h (i + 1) x, x)) = joinChain π i (h i (B.d i x), B.d i x)
  rw [d_joinChain π hπ, hh]

include hπ in
/-- With an acyclic subcomplex, a section and the lifts of the subcomplex complete to bases, with
the determinants of the subcomplex up to explicit signs. -/
theorem exists_completion_of_sub {hbA : A.HomologyBasis} (AA : A.AdaptedLifts hbA)
    (hA : A.IsAcyclic) (h : ∀ i, B.Chains i →ₗ[F] A.Chains i) :
    ∃ hrank : ∀ i, C.rank i = B.expandRank A.boundaryRank i, ∀ i,
      (completedMatrix (sectionMap π h) (fun i j => joinChain π (i + 1) (AA.lift i j, 0))
        hrank i).det =
        ((((-1) ^ (A.prevRank i * B.rank i) * Equiv.Perm.sign (splitPerm (π i)) : ℤˣ) : ℤ) :
          F) * (AA.matrix i).det := by
  have hrank : ∀ i, C.rank i = B.expandRank A.boundaryRank i := fun i => by
    rw [rank_eq_add π, expandRank, pairTops_boundaryRank, hA.rank_eq' i]
    omega
  refine ⟨hrank, fun i => ?_⟩
  have h0 := betti_eq_zero hA i
  have hp := pairTops_boundaryRank (B := A) i
  let e : Fin (B.expandRank A.boundaryRank i) ≃ Fin (A.rank i) ⊕ Fin (B.rank i) :=
    (B.expandPart A.boundaryRank i).trans
      { toFun := Sum.elim
          (Sum.elim (fun j => .inl ((A.blockEquiv i).symm (.inl (.inl j)))) Sum.inr)
          fun j => .inl ((A.blockEquiv i).symm (.inr (Fin.cast hp j)))
        invFun := Sum.elim (fun k => Sum.elim (Sum.elim (fun j => .inl (.inl j))
            fun j => (Fin.cast h0 j).elim0) (fun j => .inr (Fin.cast hp.symm j)) (A.blockEquiv i k))
          fun k => .inl (.inr k)
        left_inv := by rintro ((j | j) | j) <;> simp
        right_inv := by
          rintro (k | k)
          · obtain ⟨(j | j) | j, rfl⟩ := (A.blockEquiv i).symm.surjective k
            · simp
            · exact (Fin.cast h0 j).elim0
            · simp
          · simp }
  rw [det_of_columns (π i) (hrank i) e
    (fromBlocks (AA.matrix i)ᵀ (LinearMap.toMatrix' (h i)) 0 1) _ fun l k => ?_,
    det_fromBlocks_zero₂₁, det_one, mul_one, det_transpose]
  · congr 3
    rw [mul_comm]
    congr 1
    rw [sign_of_adjacentSwap (o := A.boundaryRank i) (m := B.rank i) (n := A.prevRank i)
        (splitPerm e)
      (by simp [expandRank, hp]; omega), mul_comm]
    all_goals intro k
    all_goals obtain ⟨(j | j) | j, rfl⟩ := (B.expandPart A.boundaryRank i).symm.surjective k
    all_goals simp [splitPerm, e, expandPart, blockEquiv, h0, hA.rank_eq' i]
    all_goals omega
  · obtain ⟨s, rfl⟩ := (π i).symm.surjective l
    obtain ⟨t, rfl⟩ := (B.expandPart A.boundaryRank i).symm.surjective k
    simp only [completedMatrix, Matrix.of_apply, Fin.cast_cast, Fin.cast_eq_self,
      Equiv.apply_symm_apply, e, Equiv.trans_apply, Equiv.coe_fn_mk]
    rcases t with (j | j) | j
    · simp only [completedFamily, Sum.elim_inl]
      rw [d_joinChain π hπ, mulVec_zero, add_zero, map_zero, joinChain_apply,
        Equiv.apply_symm_apply]
      rcases s with q | q <;> simp [AdaptedLifts.matrix, AdaptedLifts.vec]
    · simp only [completedFamily, Sum.elim_inl, Sum.elim_inr, sectionMap, LinearMap.comp_apply,
        LinearMap.prod_apply, Function.prod_apply, LinearMap.id_apply, joinChain_apply,
        Equiv.apply_symm_apply]
      rcases s with q | q <;>
        simp [Matrix.one_apply, Pi.single_apply, LinearMap.toMatrix'_apply]
    · simp only [completedFamily, Sum.elim_inr]
      rcases i with _ | i
      · exact j.elim0
      rcases s with q | q <;>
        simp [addedTops, joinChain_apply, AdaptedLifts.matrix, AdaptedLifts.vec,
          AdaptedLifts.prevLift]
      rfl

include hπ in
/-- With an acyclic subcomplex the complex is acyclic exactly when the quotient is. -/
theorem isAcyclic_iff_of_sub (hA : A.IsAcyclic) : C.IsAcyclic ↔ B.IsAcyclic := by
  obtain ⟨AA⟩ := A.nonempty_adaptedLifts hA.homologyBasis
  obtain ⟨h, hh⟩ := exists_section π hπ hA
  obtain ⟨hrank, hdet⟩ := exists_completion_of_sub π hπ AA hA h
  refine isAcyclic_iff_completed (sectionMap π h) (fun i j => joinChain π (i + 1) (AA.lift i j, 0))
    hrank (fun i => ?_) (le_max_right A.length B.length)
    (fun i hi => boundaryRank_eq_zero _ A (le_max_left A.length B.length) hi)
    (d_sectionMap π hπ hh)
  rw [hdet]
  exact mul_ne_zero (intCast_units_ne_zero _) (AA.det_matrix_ne_zero i)

include hπ in
/-- The torsion of an acyclic complex cut along an acyclic subcomplex is the product of the two,
up to the sign of the extension. -/
theorem torsion_eq_extensionSign_mul (hC : C.IsAcyclic) (hA : A.IsAcyclic) (hB : B.IsAcyclic)
    (hCL : C.length ≤ L) (hAL : A.length ≤ L) (hBL : B.length ≤ L) :
    hC.torsion = ((extensionSign π L : ℤ) : F) * hA.torsion * hB.torsion := by
  have key := signRefinedTorsion_of_quotient π hπ L hB hCL hAL hBL ?_ hA.homologyBasis
    hC.homologyBasis fun i _ k _ => (Fin.cast (betti_eq_zero hA i) k).elim0
  · have hs : ∀ (E : BasedChainComplex F) (hE : E.IsAcyclic),
        E.signRefinedTorsion hE.homologyBasis = hE.torsion := fun E hE => by
      simp [signRefinedTorsion, signExponent, betti_eq_zero hE, IsAcyclic.torsion]
    rwa [hs, hs] at key
  · obtain ⟨q, hq⟩ := even_boundaryRank_add A A.length
    simp only [boundaryRank_eq_zero _ A le_rfl le_rfl, betti_eq_zero hA, sum_const_zero,
      zero_add] at hq
    exact ⟨q, hq⟩

end Field

/-- The division of indices by a set, its complement first. -/
def subsetSplit {c : ℕ} (S : Finset (Fin c)) : Fin c ≃ Fin Sᶜ.card ⊕ Fin S.card :=
  (finSumEquivOfFinset (s := Sᶜ) rfl (by rw [compl_compl])).symm

theorem subsetSplit_symm_inl {c : ℕ} (S : Finset (Fin c)) (k : Fin Sᶜ.card) :
    (subsetSplit S).symm (.inl k) = Sᶜ.orderEmbOfFin rfl k := by
  simp [subsetSplit]

theorem subsetSplit_symm_inr {c : ℕ} (S : Finset (Fin c)) (k : Fin S.card) :
    (subsetSplit S).symm (.inr k) = S.orderEmbOfFin rfl k := by
  rw [subsetSplit, Equiv.symm_symm, finSumEquivOfFinset_inr]
  simp only [compl_compl]

end Canon.BasedChainComplex
