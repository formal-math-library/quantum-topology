import Canon.Lemmas.LanglandsSatake.Graph.LocalProductValues
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TranslationExchange

/-!
# The split windows and the inclusion of the window at the origin

Where `s` is invertible the window of `tᴺ (t - s)ᵃ` splits in those at `0` and at `s`.  A lattice
of level `N` put in it by the inclusion is the sum of the lattice and of the trivial lattice at
`s`, and in the coordinate `t - s` the trivial lattice of the window of `(t - s)ᵃ` is the standard
one.

## Main results

* `LanglandsSatake.rootSplit_mem_iff`, `LanglandsSatake.splitEquations_slotRootSplit_origin`.
* `LanglandsSatake.comap_ker_slotOrigin`.
-/

noncomputable section

open Polynomial Matrix LanglandsStatement

universe u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Windows

variable {R : Type*} [CommRing R] {n N a : ℕ} {s : R} {r q : R[X]}

/-- A class of multiples of `(t - s)ᵃ t²ᴺ` sees the multiplier modulo `(t - s)ᵃ`. -/
theorem windowRemainder_root_congr {v w : Fin n → R[X]}
    (h : ∀ b, (X - C s) ^ a ∣ v b - w b) :
    windowRemainder ((X ^ N * (X - C s) ^ a) ^ 2) n (2 * (N + a))
        (((X - C s) ^ a * (X ^ N) ^ 2) • v) =
      windowRemainder ((X ^ N * (X - C s) ^ a) ^ 2) n (2 * (N + a))
        (((X - C s) ^ a * (X ^ N) ^ 2) • w) := by
  nontriviality R
  refine windowRemainder_congr (((monic_X_pow N).mul ((monic_X_sub_C s).pow a)).pow 2) ?_
    fun b => ?_
  · rw [((monic_X_pow N).mul ((monic_X_sub_C s).pow a)).natDegree_pow,
      (monic_X_pow N).natDegree_mul ((monic_X_sub_C s).pow a), natDegree_X_pow,
      (monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C, mul_one]
  · obtain ⟨c, hc⟩ := h b
    refine ⟨c, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination ((X - C s) ^ a * (X ^ N) ^ 2) * hc

/-- A combination of the rows of the splitting at the two roots. -/
theorem vecMul_rootSplit (x : Fin n × Fin (2 * N) → R) (y : Fin n × Fin (2 * a) → R) :
    Sum.elim x y ᵥ* rootSplit n N a (2 * (N + a)) s r q =
      windowRemainder ((X ^ N * (X - C s) ^ a) ^ 2) n (2 * (N + a))
        ((r * (X - C s) ^ a * ((X - C s) ^ a) ^ 2) • windowLift n (2 * N) x +
          (q * X ^ N * (X ^ N) ^ 2) • fun b => taylor (-s) (windowLift n (2 * a) y b)) := by
  rw [rootSplit, ← Matrix.vecMul_vecMul, Matrix.vecMul_fromBlocks, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  simp only [Matrix.vecMul_one, Matrix.vecMul_zero, add_zero, zero_add]
  rw [windowSplit, Matrix.vecMul_fromRows, Sum.elim_comp_inl, Sum.elim_comp_inr,
    vecMul_windowMatrix, vecMul_windowMatrix, windowLift_vecMul_windowTranslation, map_add]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, mul_pow]

/-- The upper rows at `s` of the splitting. -/
theorem vecMul_origin_rootSplit (z : Fin n × Fin a → R) :
    Sum.elim 0 (z ᵥ* originMatrix n a (X ^ a : R[X])) ᵥ* rootSplit n N a (2 * (N + a)) s r q =
      windowRemainder ((X ^ N * (X - C s) ^ a) ^ 2) n (2 * (N + a))
        (((X - C s) ^ a * (X ^ N) ^ 2) • fun b =>
          q * X ^ N * taylor (-s) (windowLift n a z b)) := by
  nontriviality R
  have hF : ((X ^ a : R[X]) ^ 2).Monic := (monic_X_pow a).pow 2
  have hFd : ((X ^ a : R[X]) ^ 2).natDegree = 2 * a := by
    rw [(monic_X_pow a).natDegree_pow, natDegree_X_pow]
  rw [vecMul_rootSplit, map_zero, smul_zero, zero_add, originMatrix, vecMul_windowMatrix,
    windowLift_windowRemainder hF hFd]
  refine windowRemainder_congr (((monic_X_pow N).mul ((monic_X_sub_C s).pow a)).pow 2) ?_
    fun b => ?_
  · rw [((monic_X_pow N).mul ((monic_X_sub_C s).pow a)).natDegree_pow,
      (monic_X_pow N).natDegree_mul ((monic_X_sub_C s).pow a), natDegree_X_pow,
      (monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    modByMonic_eq_sub_mul_div, map_sub, taylor_mul, taylor_pow, taylor_X, map_neg, ← sub_eq_add_neg]
  exact ⟨-(q * X ^ N) * taylor (-s) (X ^ a * windowLift n a z b /ₘ (X ^ a) ^ 2), by ring⟩

/-- The upper rows of the inclusion. -/
theorem vecMul_upper_windowInclusion (z : Fin n × Fin a → R) :
    Sum.elim 0 z ᵥ* windowInclusion n N a (X ^ N : R[X]) ((X - C s) ^ a) =
      windowRemainder ((X ^ N * (X - C s) ^ a) ^ 2) n (2 * (N + a))
        (((X - C s) ^ a * (X ^ N) ^ 2) • windowLift n a z) := by
  rw [vecMul_windowInclusion, Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero, smul_zero, zero_add,
    mul_comm ((X ^ N : R[X]) ^ 2)]

variable (hq : IsRootMultiplier N a s r q)

include hq

omit hq in
/-- The upper rows at `s` are combinations of those of the inclusion. -/
theorem exists_upper_eq (z : Fin n × Fin a → R) : ∃ z',
    Sum.elim 0 (z ᵥ* originMatrix n a (X ^ a : R[X])) ᵥ* rootSplit n N a (2 * (N + a)) s r q =
      Sum.elim 0 z' ᵥ* windowInclusion n N a (X ^ N : R[X]) ((X - C s) ^ a) := by
  nontriviality R
  have hf : ((X - C s) ^ a).Monic := (monic_X_sub_C s).pow a
  have hfd : ((X - C s) ^ a).natDegree = a := by
    rw [(monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C, mul_one]
  refine ⟨windowRemainder ((X - C s) ^ a) n a fun b =>
    q * X ^ N * taylor (-s) (windowLift n a z b), ?_⟩
  rw [vecMul_origin_rootSplit, vecMul_upper_windowInclusion, windowLift_windowRemainder hf hfd]
  refine windowRemainder_root_congr fun b => ?_
  rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
  exact dvd_mul_right _ _

/-- The upper rows of the inclusion are combinations of those at `s`. -/
theorem exists_origin_eq (z' : Fin n × Fin a → R) : ∃ z,
    Sum.elim 0 (z ᵥ* originMatrix n a (X ^ a : R[X])) ᵥ* rootSplit n N a (2 * (N + a)) s r q =
      Sum.elim 0 z' ᵥ* windowInclusion n N a (X ^ N : R[X]) ((X - C s) ^ a) := by
  nontriviality R
  let g := windowLift n a z'
  refine ⟨windowRemainder (X ^ a) n a fun b => taylor s (X ^ N * g b), ?_⟩
  rw [vecMul_origin_rootSplit, vecMul_upper_windowInclusion,
    windowLift_windowRemainder (monic_X_pow a) (natDegree_X_pow a)]
  refine windowRemainder_root_congr fun b => ?_
  obtain ⟨c, hc⟩ := hq.2
  have e : ∀ u : R[X], taylor (-s) (taylor s u) = u := fun u => by
    rw [taylor_taylor, neg_add_cancel, taylor_zero]
  simp only [modByMonic_eq_sub_mul_div, map_sub, e]
  simp only [taylor_mul, taylor_pow, taylor_X, map_neg, ← sub_eq_add_neg]
  refine ⟨(X - C s) ^ a * c * g b - q * X ^ N *
    taylor (-s) (taylor s (X ^ N * g b) /ₘ X ^ a), ?_⟩
  simp only [taylor_mul, taylor_pow, taylor_X]
  change _ - g b = _
  linear_combination (g b) * hc

/-- The lower rows agree up to the upper ones. -/
theorem exists_lower_eq (x : Fin n × Fin (2 * N) → R) : ∃ z',
    Sum.elim x 0 ᵥ* windowInclusion n N a (X ^ N : R[X]) ((X - C s) ^ a) =
      Sum.elim x 0 ᵥ* rootSplit n N a (2 * (N + a)) s r q +
        Sum.elim 0 z' ᵥ* windowInclusion n N a (X ^ N : R[X]) ((X - C s) ^ a) := by
  nontriviality R
  obtain ⟨w, hw⟩ := hq.1
  have hf : ((X - C s) ^ a).Monic := (monic_X_sub_C s).pow a
  have hfd : ((X - C s) ^ a).natDegree = a := by
    rw [(monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C, mul_one]
  refine ⟨windowRemainder ((X - C s) ^ a) n a fun b => -w * windowLift n (2 * N) x b, ?_⟩
  rw [vecMul_rootSplit, vecMul_upper_windowInclusion, windowLift_windowRemainder hf hfd,
    windowRemainder_root_congr (w := fun b => -w * windowLift n (2 * N) x b) fun b => by
      rw [modByMonic_eq_sub_mul_div, sub_sub_cancel_left]
      exact (dvd_mul_right _ _).neg_right,
    vecMul_windowInclusion, Sum.elim_comp_inl, Sum.elim_comp_inr, ← map_add]
  refine congrArg _ (funext fun b => ?_)
  simp only [map_zero, smul_zero, add_zero, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
    mul_zero]
  linear_combination (-((X - C s) ^ a) * windowLift n (2 * N) x b) * hw

/-- **Split forms and forms on the inclusion.** A form vanishes on a subspace at `0` plus the
trivial lattice at `s` exactly when it does on the image of the subspace under the inclusion. -/
theorem rootSplit_mem_iff (V : Submodule R (Fin n × Fin (2 * N) → R))
    (v : Fin n × Fin (2 * (N + a)) → R) :
    ((rootSplit n N a (2 * (N + a)) s r q *ᵥ v) ∘ Sum.inl ∈ V ∧
        originMatrix n a (X ^ a : R[X]) *ᵥ
          ((rootSplit n N a (2 * (N + a)) s r q *ᵥ v) ∘ Sum.inr) = 0) ↔
      ((windowInclusion n N a (X ^ N : R[X]) ((X - C s) ^ a) *ᵥ v) ∘ Sum.inl ∈ V ∧
        (windowInclusion n N a (X ^ N : R[X]) ((X - C s) ^ a) *ᵥ v) ∘ Sum.inr = 0) := by
  classical
  set P := rootSplit n N a (2 * (N + a)) s r q
  set W := windowInclusion n N a (X ^ N : R[X]) ((X - C s) ^ a)
  set E := originMatrix n a (X ^ a : R[X])
  have hP : ∀ z, z ⬝ᵥ E *ᵥ ((P *ᵥ v) ∘ Sum.inr) = (Sum.elim 0 (z ᵥ* E) ᵥ* P) ⬝ᵥ v := fun z => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec (Sum.elim 0 (z ᵥ* E)) P v]
    simp [dotProduct]
  have hW : ∀ z, z ⬝ᵥ ((W *ᵥ v) ∘ Sum.inr) = (Sum.elim 0 z ᵥ* W) ⬝ᵥ v := fun z => by
    rw [← Matrix.dotProduct_mulVec]
    simp [dotProduct]
  have hiff : E *ᵥ ((P *ᵥ v) ∘ Sum.inr) = 0 ↔ (W *ᵥ v) ∘ Sum.inr = 0 := by
    constructor
    · intro h
      refine funext fun i => ?_
      obtain ⟨z, hz⟩ := exists_origin_eq hq (Pi.single i 1)
      have := hW (Pi.single i 1)
      rw [← hz, ← hP, h, dotProduct_zero, single_one_dotProduct] at this
      exact this
    · intro h
      refine funext fun i => ?_
      obtain ⟨z, hz⟩ := exists_upper_eq (N := N) (s := s) (r := r) (q := q) (Pi.single i 1)
      have := hP (Pi.single i 1)
      rw [hz, ← hW, h, dotProduct_zero, single_one_dotProduct] at this
      exact this
  have hlow : (W *ᵥ v) ∘ Sum.inr = 0 → (W *ᵥ v) ∘ Sum.inl = (P *ᵥ v) ∘ Sum.inl := fun h => by
    refine funext fun i => ?_
    obtain ⟨z, hz⟩ := exists_lower_eq hq (Pi.single i 1)
    have := congrArg (· ⬝ᵥ v) hz
    have h' : ∀ l, (windowInclusion n N a (X ^ N : R[X]) ((X - C s) ^ a) *ᵥ v) (Sum.inr l) = 0 :=
      congrFun h
    simp only [add_dotProduct, ← Matrix.dotProduct_mulVec] at this
    simpa [dotProduct, Pi.single_apply, h'] using this
  exact ⟨fun h => ⟨(hlow (hiff.1 h.2)).symm ▸ h.1, hiff.1 h.2⟩,
    fun h => ⟨hlow h.2 ▸ h.1, hiff.2 h.2⟩⟩

omit hq

/-- The trivial lattice of the window of `(t - s)ᵃ` in the coordinate `t - s`. -/
theorem vecMul_originMatrix_translation (z : Fin n × Fin a → R) :
    (z ᵥ* originMatrix n a ((X - C s) ^ a)) ᵥ* windowTranslation n (2 * a) s =
      (z ᵥ* windowTranslation n a s) ᵥ* originMatrix n a (X ^ a : R[X]) := by
  nontriviality R
  have hF : (((X - C s) ^ a : R[X]) ^ 2).Monic := ((monic_X_sub_C s).pow a).pow 2
  have hFd : (((X - C s) ^ a : R[X]) ^ 2).natDegree = 2 * a := by
    rw [((monic_X_sub_C s).pow a).natDegree_pow, (monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C,
      mul_one]
  rw [originMatrix, originMatrix, vecMul_windowMatrix, vecMul_windowMatrix,
    windowRemainder_vecMul_windowTranslation hF hFd, windowLift_vecMul_windowTranslation]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, taylor_pow, map_sub, taylor_X, taylor_C,
    add_sub_cancel_right]
  refine congrArg _ (funext fun b => ?_)
  simp [taylor_mul, taylor_pow]

/-- In the coordinate `t - s` forms vanish on the trivial lattice as on the standard one. -/
theorem originMatrix_translation_mem_iff (v : Fin n × Fin (2 * a) → R) :
    originMatrix n a ((X - C s) ^ a) *ᵥ (windowTranslation n (2 * a) s *ᵥ v) = 0 ↔
      originMatrix n a (X ^ a : R[X]) *ᵥ v = 0 := by
  have h : originMatrix n a ((X - C s) ^ a) * windowTranslation n (2 * a) s =
      windowTranslation n a s * originMatrix n a (X ^ a : R[X]) :=
    Matrix.ext_iff_vecMul.2 fun z => by
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vecMul_originMatrix_translation]
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]
  refine ⟨fun e => ?_, fun e => by rw [e, Matrix.mulVec_zero]⟩
  have := congrArg (windowTranslation n a (-s) *ᵥ ·) e
  simp only [Matrix.mulVec_mulVec, windowTranslation_mul, ← Matrix.mul_assoc, add_neg_cancel,
    windowTranslation_zero, Matrix.one_mul, Matrix.mulVec_zero] at this
  exact this

end Windows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N a B : ℕ} {A : Type u} [CommRing A] (j : Fin ρ.count)

/-- The standard rows and the unit rows of the non-negative slots have the same kernel. -/
theorem originMatrix_X_pow_mulVec_eq_zero_iff (v : ρ.Slots j a → A) :
    originMatrix (ρ.size j) a (X ^ a : A[X]) *ᵥ (v ∘ Equiv.ulift.symm) = 0 ↔
      originRows ρ a j A *ᵥ v = 0 := by
  have hl : ∀ p : Fin (ρ.size j) × Fin a,
      (originMatrix (ρ.size j) a (X ^ a : A[X]) *ᵥ (v ∘ Equiv.ulift.symm)) p =
        v ⟨(p.1, ⟨a + p.2, by omega⟩)⟩ := fun p => by
    show (originMatrix (ρ.size j) a (X ^ a : A[X])).row p ⬝ᵥ _ = _
    rw [originMatrix_X_pow, single_one_dotProduct]
    rfl
  have hr : ∀ p : NonnegSlot ρ a j, (originRows ρ a j A *ᵥ v) p = v p.1 := fun p => by
    simp [originRows, Matrix.mulVec, dotProduct, Matrix.one_apply]
  constructor
  · intro h
    funext p
    have hp : a ≤ p.1.down.2.1 := p.2
    have h' := congrFun h (p.1.down.1, ⟨p.1.down.2.1 - a, by have := p.1.down.2.2; omega⟩)
    rw [hl] at h'
    rw [hr]
    refine Eq.trans ?_ h'
    refine congrArg v (ULift.ext _ _ (Prod.ext rfl (Fin.ext ?_)))
    show p.1.down.2.1 = a + (p.1.down.2.1 - a)
    omega
  · intro h
    funext p
    rw [hl]
    exact (hr ⟨⟨(p.1, ⟨a + p.2, by omega⟩)⟩, Nat.le_add_right _ _⟩).symm.trans (congrFun h _)

/-- **The trivial lattice of the window of `(t - s)ᵃ` in the coordinate `t - s`.** -/
theorem comap_ker_slotOrigin (s : A) :
    (LinearMap.ker (slotOrigin ρ a ((X - C s) ^ a) j).mulVecLin).comap
        (slotTranslation ρ a s j).mulVecLin =
      LinearMap.ker (originRows ρ a j A).mulVecLin := by
  ext v
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← originMatrix_X_pow_mulVec_eq_zero_iff,
    ← originMatrix_translation_mem_iff (s := s), slotTranslation, Matrix.submatrix_mulVec_equiv]
  rw [show slotOrigin ρ a ((X - C s) ^ a) j =
      (originMatrix (ρ.size j) a ((X - C s) ^ a : A[X])).submatrix id Equiv.ulift from rfl,
    Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- **A lattice at the origin and the trivial lattice at the root** make the included lattice. -/
theorem splitEquations_slotRootSplit_origin (hB : N + a = B) {s : A} {r q : A[X]}
    (hq : IsRootMultiplier N a s r q) (V : Submodule A (ρ.Slots j N → A)) :
    splitEquations (slotRootSplit ρ N a B s r q j) V
        (LinearMap.ker (originRows ρ a j A).mulVecLin) =
      matrixImage (slotWindowInclusion ρ hB (X ^ N : A[X]) ((X - C s) ^ a) j) V := by
  subst hB
  ext v
  have key := rootSplit_mem_iff hq
    (V.comap (LinearMap.funLeft A A (Equiv.ulift : ρ.Slots j N → _)))
    (v ∘ Equiv.ulift.symm)
  rw [mem_splitEquations, mem_matrixImage, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    ← originMatrix_X_pow_mulVec_eq_zero_iff, slotRootSplit, Matrix.submatrix_mulVec_equiv]
  rw [show slotWindowInclusion ρ rfl (X ^ N : A[X]) ((X - C s) ^ a) j =
      (windowInclusion (ρ.size j) N a (X ^ N : A[X]) ((X - C s) ^ a)).submatrix
        (Equiv.sumCongr Equiv.ulift (Equiv.refl _)) Equiv.ulift from rfl]
  have e : ∀ (u : ρ.Slots j (N + a) → A),
      ((windowInclusion (ρ.size j) N a (X ^ N : A[X]) ((X - C s) ^ a)).submatrix
        (Equiv.sumCongr Equiv.ulift (Equiv.refl _)) Equiv.ulift) *ᵥ u =
      (windowInclusion (ρ.size j) N a (X ^ N : A[X]) ((X - C s) ^ a) *ᵥ (u ∘ Equiv.ulift.symm)) ∘
        Equiv.sumCongr Equiv.ulift (Equiv.refl _) := fun u => Matrix.submatrix_mulVec_equiv _ _ _ _
  change _ ↔ ((windowInclusion (ρ.size j) N a (X ^ N : A[X]) ((X - C s) ^ a)).submatrix
        (Equiv.sumCongr Equiv.ulift (Equiv.refl _)) Equiv.ulift *ᵥ v) ∘ Sum.inl ∈ V ∧
    ((windowInclusion (ρ.size j) N a (X ^ N : A[X]) ((X - C s) ^ a)).submatrix
        (Equiv.sumCongr Equiv.ulift (Equiv.refl _)) Equiv.ulift *ᵥ v) ∘ Sum.inr = 0
  rw [e]
  exact key

end SatakePackage.LanglandsSatake

end
