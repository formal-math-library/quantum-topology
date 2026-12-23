import Canon.Other.Proofs.Manifold.Torsion.ChainComplex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Ideal.Span

/-!
# The torsion of a complex of length three

For a based complex `C₃ → C₂ → C₁ → C₀` over a commutative ring the torsion, times a maximal
minor of the last and one of the first differential, is up to a fixed sign a minor of the middle
one, over every field over which the outer differentials have full rank.
-/

noncomputable section

open Matrix Module Finset

namespace Canon.BasedChainComplex

section Minors

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- The ideal of the maximal minors of a matrix with at most as many rows as columns. -/
def minorsIdeal (N : Matrix (Fin n) (Fin m) R) : Ideal R :=
  Ideal.span {r | ∃ f : Fin n → Fin m, Function.Injective f ∧ r = (N.submatrix id f).det}

/-- Cauchy–Binet in ideal form: the determinant of a product lies in the ideal of the maximal
minors of the left factor. -/
theorem det_mul_mem_minorsIdeal (N : Matrix (Fin n) (Fin m) R) (X : Matrix (Fin m) (Fin n) R) :
    (N * X).det ∈ minorsIdeal N := by
  rw [← det_transpose]
  have h : (N * X)ᵀ = Matrix.of fun j => ∑ k, X k j • fun i => N i k := by
    ext j i; simp [Matrix.mul_apply, mul_comm]
  rw [h]
  show Matrix.detRowAlternating (fun j => ∑ k, X k j • fun i => N i k) ∈ _
  rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine Submodule.sum_mem _ fun f _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  refine Ideal.mul_mem_left _ _ ?_
  by_cases hf : Function.Injective f
  · exact Ideal.subset_span ⟨f, hf, by rw [← det_transpose]; rfl⟩
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hf
    rw [AlternatingMap.coe_multilinearMap,
      AlternatingMap.map_eq_zero_of_eq _ _ (by simp [hij]) hne]
    exact zero_mem _

/-- An injection of `Fin n` is the right half of a splitting of the larger index set. -/
theorem exists_equiv_sum_of_injective {k : ℕ} (h : m = k + n) {f : Fin n → Fin m}
    (hf : Function.Injective f) :
    ∃ e : Fin m ≃ Fin k ⊕ Fin n, ∀ j, e.symm (Sum.inr j) = f j := by
  classical
  have hc : Fintype.card {i : Fin m // i ∉ Set.range f} = k := by
    have hr : Fintype.card {i : Fin m // i ∈ Set.range f} = n := by
      rw [← Fintype.card_congr (Equiv.ofInjective f hf), Fintype.card_fin]
    rw [Fintype.card_subtype_compl, hr, Fintype.card_fin]
    omega
  refine ⟨((Equiv.sumCongr (Fintype.equivFinOfCardEq hc).symm (Equiv.ofInjective f hf)).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl fun i => i ∈ Set.range f))).symm, fun j => rfl⟩

end Minors

section Field

variable {F : Type*} [Field F] (D : BasedChainComplex F)

theorem finrank_homology_eq_zero_iff (i : ℕ) :
    Subsingleton (D.Homology i) ↔ D.cycles i ≤ D.boundaries i := by
  rw [← Submodule.comap_subtype_eq_top, Submodule.Quotient.subsingleton_iff]

theorem val_blockEquiv_symm_inl (i : ℕ) (j : Fin (D.boundaryRank i)) :
    ((D.blockEquiv i).symm (Sum.inl (Sum.inl j)) : ℕ) = j := by
  simp [blockEquiv]

theorem val_blockEquiv_symm_inr (i : ℕ) (j : Fin (D.prevRank i)) :
    ((D.blockEquiv i).symm (Sum.inr j) : ℕ) = D.boundaryRank i + D.betti i + j := by
  simp [blockEquiv]

variable {k : ℕ}

/-- The splitting of an index set into a left and a right part in increasing order. -/
def standardSplit {m n : ℕ} (h : m = k + n) : Fin m ≃ Fin k ⊕ Fin n :=
  (finCongr h).trans finSumFinEquiv.symm

variable (e₁ : Fin (D.rank 1) ≃ Fin k ⊕ Fin (D.rank 0))
  (e₂ : Fin (D.rank 2) ≃ Fin (D.rank 3) ⊕ Fin k)

/-- The minor of the last differential on the right half of the split `1`-chains. -/
def lastMinor : Matrix (Fin (D.rank 0)) (Fin (D.rank 0)) F :=
  (D.differential 0).submatrix id fun j => e₁.symm (Sum.inr j)

/-- The minor of the middle differential from the right half of the split `2`-chains to the left
half of the split `1`-chains. -/
def middleMinor : Matrix (Fin k) (Fin k) F :=
  (D.differential 1).submatrix (fun j => e₁.symm (Sum.inl j)) fun j => e₂.symm (Sum.inr j)

/-- The minor of the first differential on the left half of the split `2`-chains. -/
def firstMinor : Matrix (Fin (D.rank 3)) (Fin (D.rank 3)) F :=
  (D.differential 2).submatrix (fun j => e₂.symm (Sum.inl j)) id

/-- A vector supported in the right half of a splitting. -/
def rightVec {m a b : ℕ} (e : Fin m ≃ Fin a ⊕ Fin b) : (Fin b → F) →ₗ[F] (Fin m → F) where
  toFun v i := Sum.elim 0 v (e i)
  map_add' v w := by ext i; simp only [Pi.add_apply]; rcases e i with j | j <;> simp
  map_smul' c v := by ext i; simp only [Pi.smul_apply]; rcases e i with j | j <;> simp

theorem rightVec_apply_inl {m a b : ℕ} (e : Fin m ≃ Fin a ⊕ Fin b) (v : Fin b → F) (j : Fin a) :
    rightVec e v (e.symm (Sum.inl j)) = 0 := by
  simp [rightVec]

theorem mulVec_rightVec {l m a b : ℕ} (e : Fin m ≃ Fin a ⊕ Fin b)
    (N : Matrix (Fin l) (Fin m) F) (v : Fin b → F) :
    N *ᵥ rightVec e v = N.submatrix id (fun j => e.symm (Sum.inr j)) *ᵥ v := by
  ext i
  simp only [mulVec, dotProduct, submatrix_apply, id]
  rw [← e.symm.sum_comp, Fintype.sum_sum_type]
  simp [rightVec]

theorem eq_rightVec {m a b : ℕ} (e : Fin m ≃ Fin a ⊕ Fin b) {x : Fin m → F}
    (hx : ∀ j, x (e.symm (Sum.inl j)) = 0) : x = rightVec e (fun j => x (e.symm (Sum.inr j))) := by
  ext i
  obtain ⟨j, rfl⟩ := e.symm.surjective i
  rcases j with j | j
  · simpa [rightVec] using hx j
  · simp [rightVec]

theorem d_d (i : ℕ) (x : D.Chains (i + 2)) : D.d i (D.d (i + 1) x) = 0 := by
  simp [d, mulVec_mulVec, D.differential_mul i]

theorem d_rightVec (v : Fin (D.rank 0) → F) : D.d 0 (rightVec e₁ v) = D.lastMinor e₁ *ᵥ v :=
  mulVec_rightVec e₁ _ v

theorem d_rightVec_inl (y : Fin k → F) (j : Fin k) :
    D.d 1 (rightVec e₂ y) (e₁.symm (Sum.inl j)) = (D.middleMinor e₁ e₂ *ᵥ y) j := by
  exact congrFun (mulVec_rightVec e₂ (D.differential 1) y) _

theorem d_two_inl (x : Fin (D.rank 3) → F) (j : Fin (D.rank 3)) :
    D.d 2 x (e₂.symm (Sum.inl j)) = (D.firstMinor e₂ *ᵥ x) j := rfl

/-- If the middle minor is non-zero and the last differential is onto, its minor is non-zero. -/
theorem det_A_ne_zero (h₀ : Function.Surjective (D.d 0))
    (hB : (D.middleMinor e₁ e₂).det ≠ 0) : (D.lastMinor e₁).det ≠ 0 := by
  intro hA
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.2 hA
  let g : (Fin k → F) →ₗ[F] LinearMap.ker (D.d 0) :=
    ((D.d 1).comp (rightVec e₂)).codRestrict _ fun y => D.d_d 0 _
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun y hy =>
    eq_zero_of_mulVec_eq_zero hB (funext fun j => by
      rw [← D.d_rightVec_inl e₁ e₂ y j]
      exact congrFun (congrArg Subtype.val hy) _)
  have hdim : finrank F (LinearMap.ker (D.d 0)) = finrank F (Fin k → F) := by
    have h := (D.d 0).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 h₀, finrank_top, finrank_fin_fun, finrank_fin_fun] at h
    have h' := Fintype.card_congr e₁
    simp only [Fintype.card_fin, Fintype.card_sum] at h'
    change _ + _ = D.rank 1 at h
    rw [finrank_fin_fun]
    omega
  obtain ⟨y, hy⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).1 hg)
    ⟨rightVec e₁ v, (D.d_rightVec e₁ v).trans hAv⟩
  have hy' : D.d 1 (rightVec e₂ y) = rightVec e₁ v := congrArg Subtype.val hy
  have : y = 0 := eq_zero_of_mulVec_eq_zero hB (funext fun j => by
    rw [← D.d_rightVec_inl e₁ e₂ y j, hy', rightVec_apply_inl]; rfl)
  rw [this, map_zero, map_zero] at hy'
  refine hv (funext fun j => ?_)
  have := congrFun hy'.symm (e₁.symm (Sum.inr j))
  simpa [rightVec] using this

/-- If the middle minor is non-zero and the first differential is injective, its minor is
non-zero. -/
theorem det_C_ne_zero (h₂ : Function.Injective (D.d 2))
    (hB : (D.middleMinor e₁ e₂).det ≠ 0) : (D.firstMinor e₂).det ≠ 0 := by
  intro hC
  obtain ⟨x, hx, hCx⟩ := exists_mulVec_eq_zero_iff.2 hC
  have h := eq_rightVec e₂ (x := D.d 2 x) fun j => by rw [D.d_two_inl e₂, hCx]; rfl
  have hy := D.d_d 1 x
  have : (fun j => D.d 2 x (e₂.symm (Sum.inr j))) = 0 :=
    eq_zero_of_mulVec_eq_zero hB (funext fun j => by
      rw [← D.d_rightVec_inl e₁ e₂ _ j, ← h, hy]; rfl)
  rw [this, map_zero] at h
  exact hx ((injective_iff_map_eq_zero (D.d 2)).1 h₂ x h)

/-- With non-zero outer minors an acyclic complex has a non-zero middle minor. -/
theorem det_B_ne_zero (hac : D.IsAcyclic) (hA : (D.lastMinor e₁).det ≠ 0)
    (hC : (D.firstMinor e₂).det ≠ 0) :
    (D.middleMinor e₁ e₂).det ≠ 0 := by
  intro hB
  obtain ⟨y, hy, hBy⟩ := exists_mulVec_eq_zero_iff.2 hB
  have h := eq_rightVec e₁ (x := D.d 1 (rightVec e₂ y)) fun j => by
    rw [D.d_rightVec_inl e₁ e₂, hBy]; rfl
  have h0 := D.d_d 0 (rightVec e₂ y)
  have : (fun j => D.d 1 (rightVec e₂ y) (e₁.symm (Sum.inr j))) = 0 :=
    eq_zero_of_mulVec_eq_zero hA (by rw [← D.d_rightVec e₁, ← h, h0])
  rw [this, map_zero] at h
  obtain ⟨x, hx⟩ : rightVec e₂ y ∈ D.boundaries 2 :=
    (D.finrank_homology_eq_zero_iff 2).1 (hac 2) h
  have : x = 0 := eq_zero_of_mulVec_eq_zero hC (funext fun j => by
    rw [← D.d_two_inl e₂, hx, rightVec_apply_inl]; rfl)
  rw [this, map_zero] at hx
  refine hy (funext fun j => ?_)
  have := congrFun hx.symm (e₂.symm (Sum.inr j))
  simpa [rightVec] using this

/-- Three non-zero minors make the complex acyclic. -/
theorem isAcyclic_of_det_ne_zero (h4 : ∀ i, 3 < i → D.rank i = 0) (hA : (D.lastMinor e₁).det ≠ 0)
    (hB : (D.middleMinor e₁ e₂).det ≠ 0) (hC : (D.firstMinor e₂).det ≠ 0) : D.IsAcyclic := by
  intro i
  rw [D.finrank_homology_eq_zero_iff]
  intro x hx
  have solve : ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) F}, M.det ≠ 0 → ∀ b, ∃ y, M *ᵥ y = b :=
    fun {n M} hM b => ⟨M⁻¹ *ᵥ b, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), one_mulVec]⟩
  match i with
  | 0 =>
    obtain ⟨v, hv⟩ := solve hA x
    exact ⟨rightVec e₁ v, (D.d_rightVec e₁ v).trans hv⟩
  | 1 =>
    obtain ⟨y, hy⟩ := solve hB (fun j => x (e₁.symm (Sum.inl j)))
    refine ⟨rightVec e₂ y, (sub_eq_zero.1 ?_).symm⟩
    have h := eq_rightVec e₁ (x := x - D.d 1 (rightVec e₂ y)) fun j => by
      rw [Pi.sub_apply, D.d_rightVec_inl e₁ e₂, congrFun hy j]; exact sub_self _
    rw [h, show (fun j => (x - D.d 1 (rightVec e₂ y)) (e₁.symm (Sum.inr j))) = 0 from
      eq_zero_of_mulVec_eq_zero hA (by
        rw [← D.d_rightVec e₁, ← h, map_sub, D.d_d, sub_zero]; exact hx), map_zero]
  | 2 =>
    obtain ⟨w, hw⟩ := solve hC (fun j => x (e₂.symm (Sum.inl j)))
    refine ⟨w, (sub_eq_zero.1 ?_).symm⟩
    have h := eq_rightVec e₂ (x := x - D.d 2 w) fun j => by
      rw [Pi.sub_apply, D.d_two_inl e₂, congrFun hw j]; exact sub_self _
    rw [h, show (fun j => (x - D.d 2 w) (e₂.symm (Sum.inr j))) = 0 from
      eq_zero_of_mulVec_eq_zero hB (funext fun j => by
        rw [← D.d_rightVec_inl e₁ e₂ _ j, ← h, map_sub, D.d_d, sub_zero]
        exact congrFun hx _), map_zero]
  | 3 =>
    have : x = 0 := eq_zero_of_mulVec_eq_zero hC (funext fun j => by
      rw [← D.d_two_inl e₂, show D.d 2 x = 0 from hx]; rfl)
    rw [this]; exact zero_mem _
  | i + 4 =>
    have : IsEmpty (Fin (D.rank (i + 4))) := by rw [h4 _ (by omega)]; infer_instance
    rw [Subsingleton.elim x 0]; exact zero_mem _

/-- The torsion of an acyclic complex of length three with three non-zero minors: the last minor
times the first times the torsion is the middle minor, up to the signs of the two splittings. -/
theorem det_mul_det_mul_torsion (h4 : ∀ i, 3 < i → D.rank i = 0) (hac : D.IsAcyclic)
    (h₁ : D.rank 1 = k + D.rank 0) (h₂ : D.rank 2 = D.rank 3 + k)
    (hA : (D.lastMinor e₁).det ≠ 0) (hB : (D.middleMinor e₁ e₂).det ≠ 0)
    (hC : (D.firstMinor e₂).det ≠ 0) :
    (D.lastMinor e₁).det * (D.firstMinor e₂).det * hac.torsion
      = ((Equiv.Perm.sign ((standardSplit h₁).trans e₁.symm) : ℤ) : F)
        * ((Equiv.Perm.sign ((standardSplit h₂).trans e₂.symm) : ℤ) : F)
        * (D.middleMinor e₁ e₂).det := by
  have hb : ∀ i, D.betti i = 0 := betti_eq_zero hac
  have hr := D.rank_eq
  have hr0 : D.boundaryRank 0 = D.rank 0 := by
    have := hr 0; simp only [prevRank, hb] at this; omega
  have hr1 : D.boundaryRank 1 = k := by
    have := hr 1; simp only [prevRank, hb] at this; omega
  have hr2 : D.boundaryRank 2 = D.rank 3 := by
    have := hr 2; simp only [prevRank, hb] at this; omega
  have hr3 : ∀ i, D.boundaryRank (i + 3) = 0 := fun i => by
    have := hr (i + 4); rw [h4 _ (by omega)] at this; simp only [prevRank] at this; omega
  let lift : ∀ i, Fin (D.boundaryRank i) → D.Chains (i + 1)
    | 0, j => Pi.single (e₁.symm (Sum.inr (Fin.cast hr0 j))) 1
    | 1, j => Pi.single (e₂.symm (Sum.inr (Fin.cast hr1 j))) 1
    | 2, j => Pi.single (Fin.cast hr2 j) 1
    | i + 3, _ => 0
  have hd : ∀ (i : ℕ) (j : Fin (D.rank (i + 1))), D.d i (Pi.single j 1)
      = fun l => D.differential i l j := fun i j => by
    ext l; simp [d]
  have hspan : ∀ i, Submodule.span F (Set.range fun j => D.d i (lift i j)) = D.boundaries i := by
    intro i
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩; exact LinearMap.mem_range_self _ _)) ?_
    rw [finrank_span_eq_card, Fintype.card_fin]
    · rfl
    rw [Fintype.linearIndependent_iff]
    match i with
    | 0 =>
      intro g hg j
      have : D.lastMinor e₁ *ᵥ (fun l => g (Fin.cast hr0.symm l)) = 0 := by
        ext l
        have h := congrFun hg l
        simp only [lift, hd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
        rw [Pi.zero_apply, ← h]
        exact Fintype.sum_equiv (finCongr hr0.symm) _ _ fun x => by
          simp [lastMinor, mul_comm]
      simpa using congrFun (eq_zero_of_mulVec_eq_zero hA this) (Fin.cast hr0 j)
    | 1 =>
      intro g hg j
      have : D.middleMinor e₁ e₂ *ᵥ (fun l => g (Fin.cast hr1.symm l)) = 0 := by
        ext l
        have h := congrFun hg (e₁.symm (Sum.inl l))
        simp only [lift, hd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
        rw [Pi.zero_apply, ← h]
        exact Fintype.sum_equiv (finCongr hr1.symm) _ _ fun x => by
          simp [middleMinor, mul_comm]
      simpa using congrFun (eq_zero_of_mulVec_eq_zero hB this) (Fin.cast hr1 j)
    | 2 =>
      intro g hg j
      have : D.firstMinor e₂ *ᵥ (fun l => g (Fin.cast hr2.symm l)) = 0 := by
        ext l
        have h := congrFun hg (e₂.symm (Sum.inl l))
        simp only [lift, hd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
        rw [Pi.zero_apply, ← h]
        exact Fintype.sum_equiv (finCongr hr2.symm) _ _ fun x => by
          simp [firstMinor, mul_comm]
      simpa using congrFun (eq_zero_of_mulVec_eq_zero hC this) (Fin.cast hr2 j)
    | i + 3 => intro g _ j; exact (Fin.cast (hr3 i) j).elim0
  have hempty : ∀ i, IsEmpty (Fin (D.betti i)) := fun i => by rw [hb i]; infer_instance
  let A : D.AdaptedLifts hac.homologyBasis :=
    ⟨fun i j => (hempty i).elim j, fun i j => (hempty i).elim j, lift, hspan⟩
  rw [IsAcyclic.torsion, ← A.value_eq_torsion]
  have hvl : ∀ (i : ℕ) (a : Fin (D.rank i)) (j : Fin (D.boundaryRank i)), (a : ℕ) = j →
      D.blockEquiv i a = Sum.inl (Sum.inl j) := fun i a j h => by
    rw [← Equiv.eq_symm_apply]
    exact Fin.ext (by rw [val_blockEquiv_symm_inl, h])
  have hvr : ∀ (i : ℕ) (a : Fin (D.rank i)) (j : Fin (D.prevRank i)),
      (a : ℕ) = D.boundaryRank i + j → D.blockEquiv i a = Sum.inr j := fun i a j h => by
    rw [← Equiv.eq_symm_apply]
    exact Fin.ext (by rw [val_blockEquiv_symm_inr, hb, h, add_zero])
  have hvec : ∀ (i : ℕ) (j : Fin (D.boundaryRank i)) (j' : Fin (D.prevRank (i + 1))),
      (j' : ℕ) = j → A.vec (i + 1) (Sum.inr j') = lift i j := fun i j j' h => by
    rw [show j = j' from Fin.ext h.symm]; rfl
  have hm0 : (A.matrix 0).det = (D.lastMinor e₁).det := by
    rw [← det_transpose (D.lastMinor e₁)]
    congr 1
    ext a b
    simp [AdaptedLifts.matrix, hvl 0 a (Fin.cast hr0.symm a) rfl, AdaptedLifts.vec, A, lift, hd,
      lastMinor]
  have hm1 : (A.matrix 1).det = ((Equiv.Perm.sign ((standardSplit h₁).trans e₁.symm) : ℤ) : F)
      * (D.middleMinor e₁ e₂).det := by
    let N : Matrix (Fin k ⊕ Fin (D.rank 0)) (Fin k ⊕ Fin (D.rank 0)) F :=
      fromBlocks (D.middleMinor e₁ e₂)ᵀ
        (Matrix.of fun a b => D.differential 1 (e₁.symm (Sum.inr b)) (e₂.symm (Sum.inr a))) 0 1
    have : A.matrix 1
        = (N.submatrix e₁ e₁).submatrix ((standardSplit h₁).trans e₁.symm) id := by
      ext a b
      obtain ⟨c, rfl⟩ := (standardSplit h₁).symm.surjective a
      obtain ⟨b, rfl⟩ := e₁.symm.surjective b
      rcases c with c | c
      · rw [AdaptedLifts.matrix, Matrix.of_apply, hvl 1 _ (Fin.cast hr1.symm c)
          (by simp [standardSplit])]
        rcases b with b | b <;> simp [AdaptedLifts.vec, A, lift, hd, N, middleMinor]
      · rw [AdaptedLifts.matrix, Matrix.of_apply, hvr 1 _ (Fin.cast hr0.symm c)
          (by simp [standardSplit, hr1]; rfl)]
        refine (congrFun (hvec 0 (Fin.cast hr0.symm c) _ rfl) _).trans ?_
        rcases b with b | b <;>
          simp [lift, N, Matrix.one_apply, Pi.single_apply, @eq_comm _ c]
    rw [this, det_permute, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_transpose,
      det_one, mul_one]
  have hm2 : (A.matrix 2).det = ((Equiv.Perm.sign ((standardSplit h₂).trans e₂.symm) : ℤ) : F)
      * (D.firstMinor e₂).det := by
    let N : Matrix (Fin (D.rank 3) ⊕ Fin k) (Fin (D.rank 3) ⊕ Fin k) F :=
      fromBlocks (D.firstMinor e₂)ᵀ
        (Matrix.of fun a b => D.differential 2 (e₂.symm (Sum.inr b)) a) 0 1
    have : A.matrix 2
        = (N.submatrix e₂ e₂).submatrix ((standardSplit h₂).trans e₂.symm) id := by
      ext a b
      obtain ⟨c, rfl⟩ := (standardSplit h₂).symm.surjective a
      obtain ⟨b, rfl⟩ := e₂.symm.surjective b
      rcases c with c | c
      · rw [AdaptedLifts.matrix, Matrix.of_apply, hvl 2 _ (Fin.cast hr2.symm c)
          (by simp [standardSplit])]
        rcases b with b | b <;> simp [AdaptedLifts.vec, A, lift, hd, N, firstMinor]
      · rw [AdaptedLifts.matrix, Matrix.of_apply, hvr 2 _ (Fin.cast hr1.symm c)
          (by simp [standardSplit, hr2]; rfl)]
        refine (congrFun (hvec 1 (Fin.cast hr1.symm c) _ rfl) _).trans ?_
        rcases b with b | b <;>
          simp [lift, N, Matrix.one_apply, Pi.single_apply, @eq_comm _ c]
    rw [this, det_permute, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_transpose,
      det_one, mul_one]
  have hm3 : (A.matrix 3).det = 1 := by
    rw [show A.matrix 3 = 1 from ?_, det_one]
    ext a b
    rw [AdaptedLifts.matrix, Matrix.of_apply, hvr 3 a (Fin.cast hr2.symm a)
      (by simp [hr3 0]; rfl)]
    refine (congrFun (hvec 2 (Fin.cast hr2.symm a) _ rfl) _).trans ?_
    simp [lift, Matrix.one_apply, Pi.single_apply, @eq_comm _ a]
  have hval : A.value = ∏ i ∈ Finset.range 4, (A.matrix i).det ^ ((-1 : ℤ) ^ (i + 1)) := by
    have key : ∀ i, i ∉ Finset.range (D.length + 1) ∨ i ∉ Finset.range 4 →
        (A.matrix i).det = 1 := fun i hi => by
      have : D.rank i = 0 := by
        simp only [Finset.mem_range, not_lt] at hi
        rcases hi with hi | hi
        · exact D.rank_eq_zero i (by omega)
        · exact h4 i (by omega)
      have : IsEmpty (Fin (D.rank i)) := by rw [this]; infer_instance
      exact det_isEmpty
    rw [AdaptedLifts.value, Finset.prod_subset (s₂ := Finset.range (D.length + 5))
      (Finset.range_mono (by omega)) fun i _ hi => by rw [key i (Or.inl hi), _root_.one_zpow],
      eq_comm]
    exact Finset.prod_subset (Finset.range_mono (by omega))
      fun i _ hi => by rw [key i (Or.inr hi), _root_.one_zpow]
  rw [hval]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, hm0, hm1, hm2, hm3]
  rcases Int.units_eq_one_or (Equiv.Perm.sign ((standardSplit h₂).trans e₂.symm)) with h | h <;>
    rw [h] <;> simp <;> field_simp

end Field

section BaseChange

universe u

variable {R : Type*} [CommRing R] (C : BasedChainComplex R)

/-- For every element of the ideals of maximal minors of the outer differentials there is one
element of the ring that represents their product with the torsion over every field over which
the outer differentials have full rank, the torsion of a complex that is not acyclic read as
`0`. -/
theorem exists_mul_mul_torsion_eq {k : ℕ} (h4 : ∀ i, 3 < i → C.rank i = 0)
    (h₁ : C.rank 1 = k + C.rank 0) (h₂ : C.rank 2 = C.rank 3 + k) {a b : R}
    (ha : a ∈ minorsIdeal (C.differential 0)) (hb : b ∈ minorsIdeal (C.differential 2)ᵀ) :
    ∃ c, ∀ (F : Type u) [Field F] (φ : R →+* F),
      Function.Surjective ((C.baseChange φ).d 0) → Function.Injective ((C.baseChange φ).d 2) →
      (¬ (C.baseChange φ).IsAcyclic → φ c = 0) ∧
        ∀ h : (C.baseChange φ).IsAcyclic, φ a * φ b * h.torsion = φ c := by
  refine Submodule.span_induction (fun a ⟨f, hf, hfa⟩ => ?_) ⟨0, by simp⟩ ?_ ?_ ha
  · refine Submodule.span_induction (fun b ⟨g, hg, hgb⟩ => ?_) ⟨0, by simp⟩ ?_ ?_ hb
    · obtain ⟨e₁, he₁⟩ := exists_equiv_sum_of_injective h₁ hf
      obtain ⟨e, he⟩ := exists_equiv_sum_of_injective (h₂.trans (add_comm _ _)) hg
      let e₂ : Fin (C.rank 2) ≃ Fin (C.rank 3) ⊕ Fin k := e.trans (Equiv.sumComm _ _)
      refine ⟨((Equiv.Perm.sign ((standardSplit h₁).trans e₁.symm) : ℤ) : R)
          * ((Equiv.Perm.sign ((standardSplit h₂).trans e₂.symm) : ℤ) : R)
          * ((C.differential 1).submatrix (fun j => e₁.symm (Sum.inl j))
              fun j => e₂.symm (Sum.inr j)).det, fun F _ φ h₀ hi => ?_⟩
      let D := C.baseChange φ
      have hA : φ a = (D.lastMinor e₁).det := by
        rw [hfa, RingHom.map_det]
        congr 1
        ext i j
        simp [lastMinor, D, baseChange]
        exact congrArg (fun l => φ (C.differential 0 i l)) (he₁ j).symm
      have hC : φ b = (D.firstMinor e₂).det := by
        rw [hgb, RingHom.map_det, ← det_transpose (D.firstMinor e₂)]
        congr 1
        ext i j
        simp [firstMinor, D, baseChange, e₂]
        exact congrArg (fun l => φ (C.differential 2 l i)) (he j).symm
      have hB : φ ((C.differential 1).submatrix (fun j => e₁.symm (Sum.inl j))
          fun j => e₂.symm (Sum.inr j)).det = (D.middleMinor e₁ e₂).det := by
        rw [RingHom.map_det]; rfl
      simp only [map_mul, map_intCast, hA, hB, hC]
      refine ⟨fun hn => ?_, fun h => ?_⟩
      · by_contra hne
        have hB0 := right_ne_zero_of_mul hne
        exact hn (D.isAcyclic_of_det_ne_zero e₁ e₂ h4 (D.det_A_ne_zero e₁ e₂ h₀ hB0) hB0
          (D.det_C_ne_zero e₁ e₂ hi hB0))
      · by_cases hB0 : (D.middleMinor e₁ e₂).det = 0
        · rw [hB0, mul_zero]
          rcases eq_or_ne (D.lastMinor e₁).det 0 with hA0 | hA0
          · simp [hA0]
          · rcases eq_or_ne (D.firstMinor e₂).det 0 with hC0 | hC0
            · simp [hC0]
            · exact absurd hB0 (D.det_B_ne_zero e₁ e₂ h hA0 hC0)
        · exact D.det_mul_det_mul_torsion e₁ e₂ h4 h h₁ h₂ (D.det_A_ne_zero e₁ e₂ h₀ hB0) hB0
            (D.det_C_ne_zero e₁ e₂ hi hB0)
    · rintro b b' - - ⟨c, hc⟩ ⟨c', hc'⟩
      refine ⟨c + c', fun F _ φ h₀ hi => ⟨fun hn => ?_, fun h => ?_⟩⟩
      · simp [(hc F φ h₀ hi).1 hn, (hc' F φ h₀ hi).1 hn]
      · simp [← (hc F φ h₀ hi).2 h, ← (hc' F φ h₀ hi).2 h]; ring
    · rintro r b - ⟨c, hc⟩
      refine ⟨r * c, fun F _ φ h₀ hi => ⟨fun hn => ?_, fun h => ?_⟩⟩
      · simp [(hc F φ h₀ hi).1 hn]
      · simp [← (hc F φ h₀ hi).2 h]; ring
  · rintro a a' - - ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c + c', fun F _ φ h₀ hi => ⟨fun hn => ?_, fun h => ?_⟩⟩
    · simp [(hc F φ h₀ hi).1 hn, (hc' F φ h₀ hi).1 hn]
    · simp [← (hc F φ h₀ hi).2 h, ← (hc' F φ h₀ hi).2 h]; ring
  · rintro r a - ⟨c, hc⟩
    refine ⟨r * c, fun F _ φ h₀ hi => ⟨fun hn => ?_, fun h => ?_⟩⟩
    · simp [(hc F φ h₀ hi).1 hn]
    · simp [← (hc F φ h₀ hi).2 h]; ring

/-- A maximal minor that survives in a field makes the matrix onto there. -/
theorem mulVec_surjective_of_mem_minorsIdeal {F : Type*} [Field F] (φ : R →+* F) {n m : ℕ}
    {N : Matrix (Fin n) (Fin m) R} {a : R} (ha : a ∈ minorsIdeal N) (hφ : φ a ≠ 0) :
    Function.Surjective (N.map φ).mulVecLin := by
  classical
  obtain ⟨f, hf, hdet⟩ : ∃ f : Fin n → Fin m, Function.Injective f ∧
      φ (N.submatrix id f).det ≠ 0 := by
    by_contra! h
    exact hφ ((Ideal.span_le (I := RingHom.ker φ)).2 (by
      rintro _ ⟨f, hf, rfl⟩; exact h f hf) ha)
  intro y
  refine ⟨Function.extend f (((N.submatrix id f).map φ)⁻¹ *ᵥ y) 0, ?_⟩
  have hu : IsUnit ((N.submatrix id f).map φ).det := by
    rw [isUnit_iff_ne_zero]; rwa [RingHom.map_det] at hdet
  conv_rhs => rw [← one_mulVec y, ← mul_nonsing_inv _ hu, ← mulVec_mulVec]
  ext i
  simp only [mulVecLin_apply, mulVec, dotProduct]
  refine ((Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun j _ hj => ?_).symm).trans ?_
  · rw [Function.extend_apply' _ _ _ (by simpa using hj)]; simp
  · rw [Finset.sum_image hf.injOn]
    exact Finset.sum_congr rfl fun j _ => by rw [hf.extend_apply]; rfl

/-- A maximal minor of the transpose that survives in a field makes the matrix injective there. -/
theorem mulVec_injective_of_mem_minorsIdeal {F : Type*} [Field F] (φ : R →+* F) {n m : ℕ}
    {N : Matrix (Fin n) (Fin m) R} {b : R} (hb : b ∈ minorsIdeal Nᵀ) (hφ : φ b ≠ 0) :
    Function.Injective (N.map φ).mulVecLin := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => funext fun i => ?_
  obtain ⟨y, hy⟩ := mulVec_surjective_of_mem_minorsIdeal φ hb hφ (Pi.single i 1)
  rw [mulVecLin_apply] at hx hy
  rw [Pi.zero_apply, ← mul_one (x i), ← dotProduct_single, ← hy, transpose_map, mulVec_transpose,
    dotProduct_comm, ← dotProduct_mulVec, hx, dotProduct_zero]

end BaseChange

end Canon.BasedChainComplex

end
