import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.AlgebraicHull
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Parameters of representations of surface relators

A matrix of determinant one has three parameters, two if a nonzero trace form vanishes on it, and
one if it intertwines two given matrices of which the first is not scalar. Hence the solutions of
`x y x⁻¹ y⁻¹ s = 1`, for a word `s` in `m` further variables, depend on at most `3 m + 3`
parameters, and on fewer where `s` is trivial.
-/

open Matrix Set
open scoped MatrixGroups

namespace Canon.CharacterVariety.Relator

universe u v w

variable {k : Type w} [Field k] {K : Type v} [Field K] [Algebra k K]

variable (k) in
/-- All entries of a matrix are algebraic over a set. -/
def EntriesIn (S : Set K) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∀ a b, M a b ∈ algebraicHull k S

theorem EntriesIn.mono {S T : Set K} {M : Matrix (Fin 2) (Fin 2) K} (h : EntriesIn k S M)
    (hST : S ⊆ algebraicHull k T) : EntriesIn k T M :=
  fun a b => algebraicHull_le hST (h a b)

theorem EntriesIn.mul {S : Set K} {M N : Matrix (Fin 2) (Fin 2) K} (hM : EntriesIn k S M)
    (hN : EntriesIn k S N) : EntriesIn k S (M * N) := fun a b => by
  rw [Matrix.mul_apply]
  exact sum_mem fun j _ => mul_mem (hM a j) (hN j b)

theorem EntriesIn.inv {S : Set K} {X : SL(2, K)}
    (h : EntriesIn k S (X : Matrix (Fin 2) (Fin 2) K)) :
    EntriesIn k S ((X⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) := fun a b => by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  fin_cases a <;> fin_cases b <;> simp [h 0 0, h 0 1, h 1 0, h 1 1]

/-- A matrix of nonzero determinant that depends linearly on `m + 1` numbers needs `m` parameters
more than its coefficients. -/
theorem exists_entriesIn_of_linear {S : Finset K} {m : ℕ} (y : Fin (m + 1) → K)
    (L : Fin 2 → Fin 2 → Fin (m + 1) → K) (hL : ∀ a b j, L a b j ∈ algebraicHull k (S : Set K))
    {X : SL(2, K)} (hX : ∀ a b, (X : Matrix (Fin 2) (Fin 2) K) a b = ∑ j, L a b j * y j) :
    ∃ S' : Finset K, S ⊆ S' ∧ S'.card ≤ S.card + m ∧
      EntriesIn k (S' : Set K) (X : Matrix (Fin 2) (Fin 2) K) := by
  classical
  set F := algebraicHull k (S : Set K)
  let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (m + 1)) F) :=
    Matrix.of fun a b => ∑ j, MvPolynomial.C (⟨L a b j, hL a b j⟩ : F) * MvPolynomial.X j
  have hM : MvPolynomial.constantCoeff (M.det - 1) = -1 := by
    simp [M, Matrix.det_fin_two]
  set q := MvPolynomial.map (algebraMap F K) (M.det - 1) with hq
  have hq0 : q ≠ 0 := fun h => by
    have h0 : MvPolynomial.constantCoeff q = algebraMap F K (-1) := by
      rw [hq, MvPolynomial.constantCoeff_map, hM]
    simp [h] at h0
  have he : MvPolynomial.eval y q = 0 := by
    have hdet := X.2
    rw [Matrix.det_fin_two] at hdet
    simp [hq, M, Matrix.det_fin_two, ← hX, IntermediateField.algebraMap_apply, hdet]
  obtain ⟨i, hi⟩ := exists_mem_algebraicHull_of_eval_eq_zero (S := (S : Set K)) y q hq0
    (fun d => by
      rw [hq, MvPolynomial.coeff_map]
      exact SetLike.coe_mem _) he
  refine ⟨S ∪ (Finset.univ.erase i).image y, Finset.subset_union_left, ?_, fun a b => ?_⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact Finset.card_image_le.trans (by simp)
  · rw [hX]
    refine sum_mem fun j _ => mul_mem (algebraicHull_mono (by simp) (hL a b j)) ?_
    by_cases hj : j = i
    · subst hj
      refine algebraicHull_mono ?_ hi
      rintro x (hx | ⟨l, hl, rfl⟩)
      · simp [Finset.mem_coe.1 hx]
      · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem y
          (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)))
    · exact subset_algebraicHull _ (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_image_of_mem y (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))))

/-- A matrix of `SL₂` has three parameters. -/
theorem exists_entriesIn (S : Finset K) (X : SL(2, K)) :
    ∃ S' : Finset K, S ⊆ S' ∧ S'.card ≤ S.card + 3 ∧
      EntriesIn k (S' : Set K) (X : Matrix (Fin 2) (Fin 2) K) := by
  let e : Fin 2 → Fin 2 → Fin 4 := ![![0, 1], ![2, 3]]
  refine exists_entriesIn_of_linear
    ![(X : Matrix (Fin 2) (Fin 2) K) 0 0, (X : Matrix (Fin 2) (Fin 2) K) 0 1,
      (X : Matrix (Fin 2) (Fin 2) K) 1 0, (X : Matrix (Fin 2) (Fin 2) K) 1 1]
    (fun a b j => if e a b = j then 1 else 0) (fun a b j => ?_) fun a b => ?_
  · split <;> simp
  · fin_cases a <;> fin_cases b <;> simp [e]

/-- A matrix of `SL₂` killed by a nonzero trace form has two parameters more than the form. -/
theorem exists_entriesIn_of_trace_eq_zero {S : Finset K} {T : Matrix (Fin 2) (Fin 2) K}
    (hT : EntriesIn k (S : Set K) T) (hT0 : T ≠ 0) {X : SL(2, K)}
    (h : (T * (X : Matrix (Fin 2) (Fin 2) K)).trace = 0) :
    ∃ S' : Finset K, S ⊆ S' ∧ S'.card ≤ S.card + 2 ∧
      EntriesIn k (S' : Set K) (X : Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨c, d, hcd⟩ : ∃ c d, T c d ≠ 0 := by
    by_contra! h0
    exact hT0 (Matrix.ext h0)
  let o : Fin 3 ≃ {p : Fin 2 × Fin 2 // p ≠ (d, c)} :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine exists_entriesIn_of_linear (fun j => (X : Matrix (Fin 2) (Fin 2) K) (o j).1.1 (o j).1.2)
    (fun a b j => if (a, b) = (d, c) then -(T (o j).1.2 (o j).1.1 / T c d)
      else if (o j).1 = (a, b) then 1 else 0) (fun a b j => ?_) fun a b => ?_
  · split
    · exact neg_mem (div_mem (hT _ _) (hT c d))
    · split <;> simp
  · by_cases hab : (a, b) = (d, c)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hab
      simp only [if_true]
      rw [o.sum_comp fun p => -(T p.1.2 p.1.1 / T b a) *
        (X : Matrix (Fin 2) (Fin 2) K) p.1.1 p.1.2]
      have hsum : ∑ p : Fin 2 × Fin 2, T p.2 p.1 * (X : Matrix (Fin 2) (Fin 2) K) p.1 p.2 = 0 := by
        rw [← h, Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
        simp [Matrix.mul_apply]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ (a, b)] at hsum
      rw [Finset.sum_congr rfl fun p _ => show _ = -(T b a)⁻¹ *
        (T p.1.2 p.1.1 * (X : Matrix (Fin 2) (Fin 2) K) p.1.1 p.1.2) by ring, ← Finset.mul_sum,
        eq_neg_of_add_eq_zero_right hsum]
      field_simp
    · simp only [if_neg hab]
      rw [o.sum_comp fun p => (if p.1 = (a, b) then (1 : K) else 0) *
        (X : Matrix (Fin 2) (Fin 2) K) p.1.1 p.1.2, Fintype.sum_eq_single ⟨(a, b), hab⟩]
      · simp
      · intro p hp
        rw [if_neg fun e => hp (Subtype.ext e), zero_mul]

/-- A matrix is scalar, or some vector is moved off its line by it. -/
theorem eq_smul_one_or_exists_det_ne_zero (Y : Matrix (Fin 2) (Fin 2) K) :
    (∃ c : K, Y = c • 1) ∨
      ∃ e : Fin 2 → k,
        (Matrix.of fun a b => ![algebraMap k K (e a),
          (Y *ᵥ fun i => algebraMap k K (e i)) a] b).det ≠ 0 := by
  by_cases h10 : Y 1 0 = 0
  · by_cases h01 : Y 0 1 = 0
    · by_cases hd : Y 0 0 = Y 1 1
      · refine Or.inl ⟨Y 0 0, ?_⟩
        ext a b
        fin_cases a <;> fin_cases b <;> simp [h10, h01, hd]
      · refine Or.inr ⟨![1, 1], ?_⟩
        simpa [Matrix.det_fin_two, Matrix.mulVec, vecHead, vecTail, h10, h01, sub_eq_zero]
          using Ne.symm hd
    · exact Or.inr ⟨![0, 1], by
      simpa [Matrix.det_fin_two, Matrix.mulVec, vecHead, vecTail] using h01⟩
  · exact Or.inr ⟨![1, 0], by simpa [Matrix.det_fin_two, Matrix.mulVec, vecHead, vecTail] using h10⟩

/-- A matrix of `SL₂` intertwining two given matrices, the first not scalar, has one parameter
more than these. -/
theorem exists_entriesIn_of_intertwines {S : Finset K} {Y W : Matrix (Fin 2) (Fin 2) K}
    (hY : EntriesIn k (S : Set K) Y) (hW : EntriesIn k (S : Set K) W)
    (hns : ∀ c : K, Y ≠ c • 1)
    {X : SL(2, K)}
    (h : (X : Matrix (Fin 2) (Fin 2) K) * Y = W * (X : Matrix (Fin 2) (Fin 2) K)) :
    ∃ S' : Finset K, S ⊆ S' ∧ S'.card ≤ S.card + 1 ∧
      EntriesIn k (S' : Set K) (X : Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨c, hc⟩ | ⟨e, he⟩ := eq_smul_one_or_exists_det_ne_zero (k := k) Y
  · exact absurd hc (hns c)
  set e' : Fin 2 → K := fun i => algebraMap k K (e i)
  set M : Matrix (Fin 2) (Fin 2) K := Matrix.of fun a b => ![e' a, (Y *ᵥ e') a] b
  set v : Fin 2 → K := (X : Matrix (Fin 2) (Fin 2) K) *ᵥ e'
  have he' : EntriesIn k (S : Set K) M := fun a b => by
    have hmem : ∀ i, e' i ∈ algebraicHull k (S : Set K) := fun i =>
      IntermediateField.algebraMap_mem _ _
    fin_cases b
    · simpa [M] using hmem a
    · simpa [M, Matrix.mulVec, dotProduct] using
        add_mem (mul_mem (hY a 0) (hmem 0)) (mul_mem (hY a 1) (hmem 1))
  let N : Fin 2 → Matrix (Fin 2) (Fin 2) K := fun j =>
    Matrix.of fun a b => ![(Pi.single j 1 : Fin 2 → K) a, W a j] b
  have hN : ∀ j, EntriesIn k (S : Set K) (N j) := fun j a b => by
    fin_cases b
    · by_cases haj : a = j
      · subst haj; simp [N]
      · simp [N, Pi.single_eq_of_ne haj]
    · simpa [N] using hW a j
  have hXM : (X : Matrix (Fin 2) (Fin 2) K) * M = ∑ j, v j • N j := by
    have hXY : (X : Matrix (Fin 2) (Fin 2) K) *ᵥ (Y *ᵥ e') = W *ᵥ v := by
      rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]
    ext a b
    fin_cases b
    · fin_cases a <;> simp [M, N, v, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · have := congrFun hXY a
      fin_cases a <;>
        simp [M, N, Matrix.mul_apply, Matrix.mulVec, dotProduct] at this ⊢ <;>
          linear_combination this
  have hinv : EntriesIn k (S : Set K) (M.det⁻¹ • M.adjugate) := fun a b => by
    have hd : M.det ∈ algebraicHull k (S : Set K) := by
      rw [Matrix.det_fin_two]
      exact sub_mem (mul_mem (he' 0 0) (he' 1 1)) (mul_mem (he' 0 1) (he' 1 0))
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.smul_apply, smul_eq_mul] <;>
      refine mul_mem (inv_mem hd) ?_ <;>
      simp [he' 0 0, he' 0 1, he' 1 0, he' 1 1]
  refine exists_entriesIn_of_linear v (fun a b j => (N j * (M.det⁻¹ • M.adjugate)) a b)
    (fun a b j => (hN j).mul hinv a b) fun a b => ?_
  have hM1 : M * (M.det⁻¹ • M.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ he, one_smul]
  calc (X : Matrix (Fin 2) (Fin 2) K) a b
      = ((X : Matrix (Fin 2) (Fin 2) K) * M * (M.det⁻¹ • M.adjugate)) a b := by
        rw [Matrix.mul_assoc, hM1, Matrix.mul_one]
    _ = _ := by
        rw [hXM, Matrix.sum_mul, Matrix.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- A scalar matrix of `SL₂` has constant entries. -/
theorem entriesIn_of_eq_smul_one {S : Set K} {X : SL(2, K)} {c : K}
    (h : (X : Matrix (Fin 2) (Fin 2) K) = c • 1) :
    EntriesIn k S (X : Matrix (Fin 2) (Fin 2) K) := by
  have hc : c = 1 ∨ c = -1 := by
    have := X.2
    rw [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
    exact sq_eq_one_iff.1 this
  intro a b
  rw [h]
  by_cases hab : a = b <;> rcases hc with rfl | rfl <;> simp [hab]

/-- A pair of matrices with the first conjugating the second to a function of the second has four
parameters. -/
theorem exists_entriesIn_of_conj (S : Finset K) (X Y : SL(2, K))
    (f : SL(2, K) → SL(2, K))
    (hf : ∀ T : Set K, EntriesIn k T (Y : Matrix (Fin 2) (Fin 2) K) →
      EntriesIn k T (f Y : Matrix (Fin 2) (Fin 2) K))
    (h : X * Y = f Y * X) :
    ∃ S' : Finset K, S ⊆ S' ∧ S'.card ≤ S.card + 4 ∧
      EntriesIn k (S' : Set K) (X : Matrix (Fin 2) (Fin 2) K) ∧
      EntriesIn k (S' : Set K) (Y : Matrix (Fin 2) (Fin 2) K) := by
  by_cases hs : ∃ c : K, (Y : Matrix (Fin 2) (Fin 2) K) = c • 1
  · obtain ⟨c, hc⟩ := hs
    obtain ⟨S', h1, h2, h3⟩ := exists_entriesIn (k := k) S X
    exact ⟨S', h1, by omega, h3, entriesIn_of_eq_smul_one hc⟩
  · push Not at hs
    obtain ⟨S₁, h1, h2, h3⟩ := exists_entriesIn (k := k) S Y
    obtain ⟨S', h1', h2', h3'⟩ := exists_entriesIn_of_intertwines h3 (hf _ h3) hs
      (by rw [← SpecialLinearGroup.coe_mul, h, SpecialLinearGroup.coe_mul])
    exact ⟨S', h1.trans h1', by omega, h3',
      h3.mono ((Finset.coe_subset.2 h1').trans (subset_algebraicHull _))⟩

variable {σ : Type u}

variable (k) in
/-- All entries of all matrices of a tuple are algebraic over a set. -/
def TupleIn (S : Set K) (ρ : σ → SL(2, K)) : Prop :=
  ∀ i, EntriesIn k S (ρ i : Matrix (Fin 2) (Fin 2) K)

/-- The entries of a word in a tuple are algebraic over those of the tuple. -/
theorem TupleIn.lift {S : Set K} {ρ : σ → SL(2, K)} (h : TupleIn k S ρ) (r : FreeGroup σ) :
    EntriesIn k S (FreeGroup.lift ρ r : Matrix (Fin 2) (Fin 2) K) := by
  induction r using FreeGroup.induction_on with
  | C1 =>
    intro a b
    by_cases hab : a = b <;> simp [hab]
  | of x => simpa using h x
  | inv_of x hx => simpa only [map_inv, FreeGroup.lift_apply_of] using (h x).inv
  | mul x y hx hy => simpa only [map_mul, SpecialLinearGroup.coe_mul] using hx.mul hy

/-- A tuple of `m` matrices of `SL₂` has `3 m` parameters. -/
theorem exists_tupleIn [Fintype σ] (S : Finset K) (ρ : σ → SL(2, K)) :
    ∃ S' : Finset K, S ⊆ S' ∧ S'.card ≤ S.card + 3 * Fintype.card σ ∧
      TupleIn k (S' : Set K) ρ := by
  classical
  suffices h : ∀ t : Finset σ, ∃ S' : Finset K, S ⊆ S' ∧ S'.card ≤ S.card + 3 * t.card ∧
      ∀ i ∈ t, EntriesIn k (S' : Set K) (ρ i : Matrix (Fin 2) (Fin 2) K) by
    obtain ⟨S', h1, h2, h3⟩ := h Finset.univ
    exact ⟨S', h1, h2, fun i => h3 i (Finset.mem_univ i)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨S, subset_rfl, by simp, by simp⟩
  | insert i t hi ih =>
    obtain ⟨S₁, h1, h2, h3⟩ := ih
    obtain ⟨S', h1', h2', h3'⟩ := exists_entriesIn (k := k) S₁ (ρ i)
    refine ⟨S', h1.trans h1', by rw [Finset.card_insert_of_notMem hi]; omega, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h3'
    · exact (h3 j hj).mono ((Finset.coe_subset.2 h1').trans (subset_algebraicHull _))

/-- The word `x y x⁻¹ y⁻¹ s` on the variables of `s` and two new ones. -/
def handleWord {τ : Type u} (s : FreeGroup τ) : FreeGroup (Fin 2 ⊕ τ) :=
  FreeGroup.of (Sum.inl 0) * FreeGroup.of (Sum.inl 1) * (FreeGroup.of (Sum.inl 0))⁻¹ *
    (FreeGroup.of (Sum.inl 1))⁻¹ * FreeGroup.map Sum.inr s

theorem lift_handleWord {G : Type*} [Group G] {τ : Type u} (s : FreeGroup τ)
    (ρ : Fin 2 ⊕ τ → G) :
    FreeGroup.lift ρ (handleWord s) = ρ (Sum.inl 0) * ρ (Sum.inl 1) * (ρ (Sum.inl 0))⁻¹ *
      (ρ (Sum.inl 1))⁻¹ * FreeGroup.lift (fun t => ρ (Sum.inr t)) s := by
  have h : (FreeGroup.lift ρ).comp (FreeGroup.map Sum.inr) =
      FreeGroup.lift fun t => ρ (Sum.inr t) := FreeGroup.ext_hom _ _ (fun t => by simp)
  simp only [handleWord, map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [← MonoidHom.comp_apply, h]

variable (k) in
/-- The solutions of the word equation `s = 1` have at most `N` parameters. -/
def HasParameterBound {τ : Type u} (s : FreeGroup τ) (N : ℕ) : Prop :=
  ∀ ⦃K : Type max u w⦄ [Field K] [Algebra k K] (ρ : τ → SL(2, K)), FreeGroup.lift ρ s = 1 →
    ∃ S : Finset K, S.card ≤ N ∧ TupleIn k (S : Set K) ρ

/-- A solution of a handle word has `3 m + 3` parameters, and at most four more than the bound of
the rest where the rest is trivial. -/
theorem exists_tupleIn_handleWord {τ : Type u} [Fintype τ] {s : FreeGroup τ} {N : ℕ}
    {K : Type max u w} [Field K] [Algebra k K] (hs : HasParameterBound k s N)
    {ρ : Fin 2 ⊕ τ → SL(2, K)}
    (h : FreeGroup.lift ρ (handleWord s) = 1) :
    ∃ S : Finset K, TupleIn k (S : Set K) ρ ∧
      ((FreeGroup.lift (fun t => ρ (Sum.inr t)) s = 1 ∧ S.card ≤ N + 4) ∨
        (FreeGroup.lift (fun t => ρ (Sum.inr t)) s ≠ 1 ∧ S.card ≤ 3 * Fintype.card τ + 3)) := by
  set X := ρ (Sum.inl 0)
  set Y := ρ (Sum.inl 1)
  set Z := FreeGroup.lift (fun t => ρ (Sum.inr t)) s with hZ
  rw [lift_handleWord, ← hZ] at h
  have hXY : X * Y = Z⁻¹ * Y * X := by
    calc X * Y = (X * Y * X⁻¹ * Y⁻¹ * Z) * (Z⁻¹ * Y * X) := by group
      _ = Z⁻¹ * Y * X := by rw [h, one_mul]
  have tuple : ∀ {S₀ S' : Finset K}, S₀ ⊆ S' →
      TupleIn k (S₀ : Set K) (fun t => ρ (Sum.inr t)) →
      EntriesIn k (S' : Set K) (X : Matrix (Fin 2) (Fin 2) K) →
      EntriesIn k (S' : Set K) (Y : Matrix (Fin 2) (Fin 2) K) → TupleIn k (S' : Set K) ρ := by
    rintro S₀ S' hle h₀ hX hY (i | t)
    · fin_cases i
      exacts [hX, hY]
    · exact (h₀ t).mono ((Finset.coe_subset.2 hle).trans (subset_algebraicHull _))
  by_cases hZ1 : Z = 1
  · obtain ⟨S₀, h₀, h₀'⟩ := hs (fun t => ρ (Sum.inr t)) hZ1
    obtain ⟨S', h1, h2, hX, hY⟩ := exists_entriesIn_of_conj (k := k) S₀ X Y (fun A => A)
      (fun _ hA => hA)
      (by rw [hXY, hZ1, inv_one, one_mul])
    exact ⟨S', tuple h1 h₀' hX hY, Or.inl ⟨hZ1, by omega⟩⟩
  · obtain ⟨S₀, -, h₀, h₀'⟩ := exists_tupleIn (k := k) (∅ : Finset K) (fun t => ρ (Sum.inr t))
    rw [Finset.card_empty, zero_add] at h₀
    have hW : EntriesIn k (S₀ : Set K) ((Z⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) :=
      (h₀'.lift s).inv
    have htr : ((((Z⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) - 1) *
        (Y : Matrix (Fin 2) (Fin 2) K)).trace = 0 := by
      have e : Z⁻¹ * Y = X * Y * X⁻¹ := by rw [hXY]; group
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, ← SpecialLinearGroup.coe_mul, e,
        SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul,
        ← mul_assoc, inv_mul_cancel, one_mul, sub_self]
    have hT0 : ((Z⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) - 1 ≠ 0 := fun h0 =>
      hZ1 (inv_eq_one.1 (Subtype.ext (sub_eq_zero.1 h0)))
    obtain ⟨S₁, h1, h2, hY⟩ := exists_entriesIn_of_trace_eq_zero
      (T := ((Z⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) - 1)
      (fun a b => sub_mem (hW a b) (by by_cases hab : a = b <;> simp [Matrix.one_apply, hab]))
      hT0 htr
    have hns : ∀ c : K, (Y : Matrix (Fin 2) (Fin 2) K) ≠ c • 1 := fun c hc => by
      have hcomm : X * Y = Y * X := Subtype.ext (by
        rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hc]; simp)
      rw [hcomm, mul_assoc Z⁻¹] at hXY
      exact hZ1 (inv_eq_one.1 (mul_eq_right.1 hXY.symm))
    have hle : (S₀ : Set K) ⊆ algebraicHull k (S₁ : Set K) :=
      (Finset.coe_subset.2 h1).trans (subset_algebraicHull _)
    obtain ⟨S', h1', h2', hX⟩ := exists_entriesIn_of_intertwines hY ((hW.mono hle).mul hY) hns
      (X := X) (by
        rw [← SpecialLinearGroup.coe_mul, hXY, SpecialLinearGroup.coe_mul,
          SpecialLinearGroup.coe_mul])
    exact ⟨S', tuple (h1.trans h1') h₀' hX
      (hY.mono ((Finset.coe_subset.2 h1').trans (subset_algebraicHull _))),
      Or.inr ⟨hZ1, by omega⟩⟩

/-- A bound for the rest gives one for the handle word. -/
theorem HasParameterBound.handleWord {τ : Type u} [Fintype τ] {s : FreeGroup τ} {N : ℕ}
    (hs : HasParameterBound k s N) :
    HasParameterBound k (Relator.handleWord s) (max (N + 4) (3 * Fintype.card τ + 3)) := by
  intro K _ _ ρ h
  classical
  obtain ⟨S, hS, ⟨-, hc⟩ | ⟨-, hc⟩⟩ := exists_tupleIn_handleWord hs h
  · exact ⟨S, hc.trans (le_max_left _ _), hS⟩
  · exact ⟨S, hc.trans (le_max_right _ _), hS⟩

end Canon.CharacterVariety.Relator
