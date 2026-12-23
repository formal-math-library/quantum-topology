import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxRelations
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.MatchingSymmetry
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotLegs

/-!
# Linearity of slot configurations

With no other components, the value of a slot configuration is additive in the row of each
meridian and does not see the diagonal: two boxes that differ in one leg, on two rings whose
meridians link by `t`, are one box on a ring around both, and the rows of the two meridians add,
the framing gaining `2 t`.

## Main results

* `Canon.BraidGroup.slotValue_row_add`
* `Canon.BraidGroup.slotValue_congr_offDiag`
-/

noncomputable section

namespace Canon.BraidGroup

open Matrix

variable {N n : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ]

/-- A pure braid with prescribed linking numbers between differently labelled strands. -/
theorem exists_crossingCount_eq_matrix {κ : Type} [DecidableEq κ] (e : Fin N ≃ κ)
    {A : Matrix κ κ ℤ} (hA : A.IsSymm) :
    ∃ q : pureBraidGroup N, ∀ x y, x ≠ y →
      crossingCount (q : BraidGroup N) e s(x, y) = 2 * A x y := by
  obtain ⟨q, hq⟩ := exists_crossingCount_eq fun z : Sym2 (Fin N) => A (e z.out.1) (e z.out.2)
  refine ⟨q, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  exact crossingCount_of_out e.injective hA hq fun h => hxy (by rw [h])

/-- Boxes on the rings of a link of meridians and rings, the meridians linking the rings by an
invertible matrix, have the value of the form of the meridians at the dual vectors of the legs. -/
theorem boxValue_eq_slotValue_of_pairs (hF : RespectsWeight)
    (q : pureBraidGroup N) (e : Fin N ≃ μ ⊕ μ) {C W : Matrix μ μ ℤ}
    (hC : C.IsSymm) (hW : IsUnit W.det)
    (hcount : ∀ x y, x ≠ y → crossingCount (q : BraidGroup N) e s(x, y) =
      2 * fromBlocks C W Wᵀ 0 x y)
    (ρ : Fin n × Fin 3 → μ) (hρ : ∀ i, Function.Injective fun k => ρ (i, k))
    (V : Matrix μ (Fin n × Fin 3) ℤ)
    (hV : Wᵀ * V = Matrix.of fun j s => if ρ s = j then 1 else 0) :
    boxValue (fun a => fromBlocks C W Wᵀ 0 (e a) (e a)) (q : BraidGroup N)
        (fun i k => e.symm (Sum.inr (ρ (i, k)))) =
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (Vᵀ * C * V)) := by
  set A := fromBlocks C W Wᵀ 0 with hA'
  have hA : A.IsSymm := hC.fromBlocks rfl isSymm_zero
  rw [boxValue_eq_slotValue hF (q : BraidGroup N)
    (isComponentLabelling_of_injective q e.injective) e.surjective
    (fun s => e.symm (Sum.inr (ρ s)))
    (fun i a b h => hρ i (Sum.inr_injective (e.symm.injective h))) hA hcount]
  have hWt : IsUnit Wᵀ.det := by rwa [det_transpose]
  set E : Matrix μ (Fin n × Fin 3) ℤ := Matrix.of fun j s => if ρ s = j then 1 else 0
  have hB : legMatrix e (fun s => e.symm (Sum.inr (ρ s))) = fromRows 0 E := by
    ext (j | j) s <;> simp [legMatrix, E]
  have hinv : A * fromBlocks 0 (Wᵀ)⁻¹ W⁻¹ (-(W⁻¹ * C * (Wᵀ)⁻¹)) = 1 := by
    rw [fromBlocks_multiply]
    simp [Matrix.mul_assoc, mul_nonsing_inv _ hW, mul_nonsing_inv _ hWt,
      mul_nonsing_inv_cancel_left _ _ hW]
  rw [hB, slotValue_eq_schur hF hA (isUnit_det_of_right_inverse hinv) isSymm_zero,
    inv_eq_right_inv hinv]
  have hV' : (Wᵀ)⁻¹ * E = V := by rw [← hV, nonsing_inv_mul_cancel_left _ _ hWt]
  congr 2
  rw [← hV', transpose_mul, transpose_nonsing_inv, transpose_transpose]
  simp [transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_assoc]

/-- Boxes on rings of unit pairs have the form of their meridians. -/
theorem boxValue_eq_slotValue_submatrix (hF : RespectsWeight)
    (q : pureBraidGroup N) (e : Fin N ≃ μ ⊕ μ) {C : Matrix μ μ ℤ}
    (hC : C.IsSymm)
    (hcount : ∀ x y, x ≠ y → crossingCount (q : BraidGroup N) e s(x, y) =
      2 * fromBlocks C (-1) (-1)ᵀ 0 x y)
    (ρ : Fin n × Fin 3 → μ) (hρ : ∀ i, Function.Injective fun k => ρ (i, k)) :
    boxValue (fun a => fromBlocks C (-1) (-1)ᵀ 0 (e a) (e a)) (q : BraidGroup N)
        (fun i k => e.symm (Sum.inr (ρ (i, k)))) =
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (C.submatrix ρ ρ)) := by
  rw [boxValue_eq_slotValue_of_pairs hF q e hC
    (by rw [det_neg, det_one, mul_one]; exact isUnit_one.neg.pow _) hcount ρ hρ
        (-Matrix.of fun j s => if ρ s = j then 1 else 0) (by simp)]
  congr 2
  ext a b
  simp [Matrix.mul_apply]

/-- Boxes that differ in the ring of the first leg of the last box add up to the form at the sum
of the two meridians. -/
theorem slotValue_submatrix_add (hF : RespectsWeight) {C : Matrix μ μ ℤ}
    (hC : C.IsSymm) (ρ : Fin (n + 1) × Fin 3 → μ) (j : μ)
    (hρ : ∀ i, Function.Injective fun k => ρ (i, k)) (hj : ∀ k, j ≠ ρ (Fin.last n, k)) :
    slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (C.submatrix ρ ρ)) +
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0
        (C.submatrix (Function.update ρ (Fin.last n, 0) j)
          (Function.update ρ (Fin.last n, 0) j))) =
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (Matrix.of fun x y => C (ρ x) (ρ y) +
        (if x = (Fin.last n, 0) then C j (ρ y) else 0) +
        (if y = (Fin.last n, 0) then C (ρ x) j else 0) +
        if x = (Fin.last n, 0) ∧ y = (Fin.last n, 0) then C j j else 0)) := by
  set s : Fin (n + 1) × Fin 3 := (Fin.last n, 0) with hs'
  set A : Matrix (μ ⊕ μ) (μ ⊕ μ) ℤ := fromBlocks C (-1) (-1)ᵀ 0 with hA
  obtain ⟨N, e, q, hq⟩ : ∃ (N : ℕ) (e : Fin N ≃ μ ⊕ μ) (q : pureBraidGroup N), ∀ x y, x ≠ y →
      crossingCount (q : BraidGroup N) e s(x, y) = 2 * A x y :=
    ⟨_, (Fintype.equivFin (μ ⊕ μ)).symm,
      exists_crossingCount_eq_matrix _ (hC.fromBlocks rfl isSymm_zero)⟩
  set φ : Fin N → ℤ := fun a => A (e a) (e a) with hφ
  set T : Fin (n + 1) → Fin 3 → Fin N := fun i k => e.symm (Sum.inr (ρ (i, k))) with hT
  have hTi : ∀ i, Function.Injective (T i) := fun i a c h =>
    hρ i (Sum.inr_injective (e.symm.injective h))
  set ρ₂ := Function.update ρ s j with hρ₂
  have hρ₂i : ∀ i, Function.Injective fun k => ρ₂ (i, k) := fun i a c h => by
    by_cases ha : (i, a) = s <;> by_cases hc : (i, c) = s <;>
      simp only [ρ₂, ha, hc, Function.update_self, Function.update_of_ne, ne_eq,
        not_false_eq_true] at h
    · exact congrArg Prod.snd (ha.trans hc.symm)
    · obtain rfl : i = Fin.last n := congrArg Prod.fst ha
      exact absurd h (hj c)
    · obtain rfl : i = Fin.last n := congrArg Prod.fst hc
      exact absurd h.symm (hj a)
    · exact hρ i h
  have h₁ := boxValue_eq_slotValue_submatrix hF q e hC hq ρ hρ
  have h₂ := boxValue_eq_slotValue_submatrix hF q e hC hq ρ₂ hρ₂i
  rw [← h₁, ← h₂, show (fun i k => e.symm (Sum.inr (ρ₂ (i, k)))) = Function.update T (Fin.last n)
      (Function.update (T (Fin.last n)) 0 (e.symm (Sum.inr j))) by
    funext i k
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    · rcases eq_or_ne k 0 with rfl | hk <;> simp [ρ₂, s, T, *]
    · simp [ρ₂, s, T, hi],
    boxValue_add_ring_last hF T hTi
      (fun h => hj 0 (Sum.inr_injective (e.symm.injective h.symm)))
      (fun h => hj 1 (Sum.inr_injective (e.symm.injective h)))
      (fun h => hj 2 (Sum.inr_injective (e.symm.injective h)))]
  -- the bundle ring and its meridian are a new pair
  let ι : μ ⊕ μ → (μ ⊕ Fin 1) ⊕ (μ ⊕ Fin 1) := Sum.map Sum.inl Sum.inl
  have hι : Function.Injective ι := Sum.inl_injective.sumMap Sum.inl_injective
  let f' : Fin (N + 2) → (μ ⊕ Fin 1) ⊕ (μ ⊕ Fin 1) :=
    Fin.snoc (Fin.snoc (ι ∘ e) (Sum.inl (Sum.inr 0))) (Sum.inr (Sum.inr 0))
  have hold : ∀ a : Fin N, f' a.castSucc.castSucc = ι (e a) := fun a => by simp [f']
  have hbij : Function.Bijective f' := by
    refine (Fintype.bijective_iff_surjective_and_card f').2 ⟨?_, ?_⟩
    · rintro ((x | x) | (x | x))
      · exact ⟨(e.symm (Sum.inl x)).castSucc.castSucc, by simp [f', ι]⟩
      · exact ⟨(Fin.last N).castSucc, by simp [f', Subsingleton.elim x 0]⟩
      · exact ⟨(e.symm (Sum.inr x)).castSucc.castSucc, by simp [f', ι]⟩
      · exact ⟨Fin.last (N + 1), by simp [f', Subsingleton.elim x 0]⟩
    · have := Fintype.card_congr e
      simp only [Fintype.card_fin, Fintype.card_sum] at this ⊢
      omega
  let e' := Equiv.ofBijective f' hbij
  let D : Matrix (Fin 1) μ ℤ := Matrix.of fun _ => Pi.single (ρ s) 1 + Pi.single j 1
  let W : Matrix (μ ⊕ Fin 1) (μ ⊕ Fin 1) ℤ := fromBlocks (-1) 0 D (-1)
  let C₂ : Matrix (μ ⊕ Fin 1) (μ ⊕ Fin 1) ℤ := fromBlocks C 0 0 0
  have hW : IsUnit W.det := by
    rw [det_fromBlocks_zero₁₂, det_neg, det_neg, det_one, det_one, mul_one, mul_one]
    exact (isUnit_one.neg.pow _).mul (isUnit_one.neg.pow _)
  set a₁ := T (Fin.last n) 0 with ha₁
  set a₂ := e.symm (Sum.inr j) with ha₂
  have hpure : inclusion (Nat.le_add_right N 2) (q : BraidGroup N) ∈ pureBraidGroup (N + 2) := by
    rw [← inclusion_inclusion N.le_succ (N + 1).le_succ, ← coe_pureInclusion,
      ← coe_pureInclusion]
    exact SetLike.coe_mem _
  let γ : pureBraidGroup (N + 2) := ⟨inclusion (Nat.le_add_right N 2) (q : BraidGroup N) *
    bundleRing a₁ a₂, mul_mem hpure (SetLike.coe_mem _)⟩
  have hcount : ∀ x y, x ≠ y → crossingCount (γ : BraidGroup (N + 2)) e' s(x, y) =
      2 * fromBlocks C₂ W Wᵀ 0 x y := by
    intro x y hxy
    show crossingCount (inclusion (Nat.le_add_right N 2) (q : BraidGroup N) * bundleRing a₁ a₂)
      f' s(x, y) = _
    rw [crossingCount_mul,
        show toPerm (inclusion (Nat.le_add_right N 2) (q : BraidGroup N)) = 1 from
        MonoidHom.mem_ker.1 hpure, Equiv.Perm.coe_one, Function.comp_id, bundleRing,
      crossingCount_coe_mul, crossingCount_coe_mul, crossingCount_coe_inv,
      crossingCount_band_labels (isBand_chosenBand (by simp [Fin.ext_iff]; omega)),
      crossingCount_band_labels (isBand_chosenBand (by simp [Fin.ext_iff]; omega)),
      crossingCount_band_labels (isBand_chosenBand (Fin.castSucc_ne_last _)),
      show f' (Fin.castLE (Nat.le_add_right N 2) a₁) = Sum.inr (Sum.inl (ρ s)) from
        (hold a₁).trans (by simp [ι, a₁, T, s]),
      show f' (Fin.castLE (Nat.le_add_right N 2) a₂) = Sum.inr (Sum.inl j) from
        (hold a₂).trans (by simp [ι, a₂]),
      show f' (Fin.last N).castSucc = Sum.inl (Sum.inr 0) by simp [f'],
      show f' (Fin.last (N + 1)) = Sum.inr (Sum.inr 0) by simp [f'],
      ← inclusion_inclusion N.le_succ (N + 1).le_succ, crossingCount_inclusion,
      crossingCount_inclusion, show (f' ∘ Fin.castSucc) ∘ Fin.castSucc = ι ∘ e from funext hold]
    have hkey : ∀ u v, u ≠ v → crossingCount (q : BraidGroup N) (ι ∘ e) s(ι u, ι v) = 2 * A u v :=
      fun u v h => by rw [← Sym2.map_mk, crossingCount_comp _ _ hι, hq u v h]
    have hnew : ∀ (z : Sym2 _) c, c ∈ z → (∀ u, ι u ≠ c) →
        crossingCount (q : BraidGroup N) (ι ∘ e) z = 0 :=
      fun z c hc h => crossingCount_eq_zero_of_forall_ne _ _ hc fun a => h (e a)
    by_cases hx : ∃ u, ι u = x
    · obtain ⟨u, rfl⟩ := hx
      by_cases hy : ∃ v, ι v = y
      · obtain ⟨v, rfl⟩ := hy
        rw [hkey u v fun h => hxy (by rw [h])]
        rcases u with u | u <;> rcases v with v | v <;>
          simp [pairIndicator, A, C₂, W, ι, Matrix.one_apply, eq_comm]
      · rw [hnew _ _ (Sym2.mem_mk_right _ _) fun v h => hy ⟨v, h⟩]
        rcases y with (v | v) | (v | v)
        · exact absurd ⟨Sum.inl v, rfl⟩ hy
        · obtain rfl : v = 0 := Subsingleton.elim v 0
          rcases u with u | u <;>
            simp [pairIndicator, C₂, W, D, ι, Pi.single_apply, eq_comm] <;> split_ifs <;> rfl
        · exact absurd ⟨Sum.inr v, rfl⟩ hy
        · obtain rfl : v = 0 := Subsingleton.elim v 0
          rcases u with u | u <;> simp [pairIndicator, C₂, W, D, ι, eq_comm]
    · rw [hnew _ _ (Sym2.mem_mk_left _ _) fun u h => hx ⟨u, h⟩]
      rcases x with (u | u) | (u | u)
      · exact absurd ⟨Sum.inl u, rfl⟩ hx
      · obtain rfl : u = 0 := Subsingleton.elim u 0
        rcases y with (v | v) | (v | v) <;>
          simp [pairIndicator, C₂, W, D, Pi.single_apply, eq_comm,
            Subsingleton.elim _ (0 : Fin 1)] at hxy ⊢ <;> split_ifs <;> rfl
      · exact absurd ⟨Sum.inr u, rfl⟩ hx
      · obtain rfl : u = 0 := Subsingleton.elim u 0
        rcases y with (v | v) | (v | v) <;>
          simp [pairIndicator, C₂, W, D, eq_comm,
            Subsingleton.elim _ (0 : Fin 1)] at hxy ⊢
  set ρ₃ : Fin (n + 1) × Fin 3 → μ ⊕ Fin 1 :=
    Function.update (fun x => Sum.inl (ρ x)) s (Sum.inr 0) with hρ₃
  have hρ₃i : ∀ i, Function.Injective fun k => ρ₃ (i, k) := fun i a c h => by
    by_cases ha : (i, a) = s <;> by_cases hc : (i, c) = s <;>
      simp [ρ₃, ha, hc] at h
    · exact congrArg Prod.snd (ha.trans hc.symm)
    · exact hρ i h
  let δ : Matrix (Fin 1) (Fin (n + 1) × Fin 3) ℤ := Matrix.of fun _ => Pi.single s 1
  let E : Matrix μ (Fin (n + 1) × Fin 3) ℤ :=
    Matrix.of fun k x => (if ρ x = k then 1 else 0) + if x = s ∧ j = k then 1 else 0
  have hV : Wᵀ * -(fromRows E δ) = Matrix.of fun k x => if ρ₃ x = k then 1 else 0 := by
    simp only [W, fromBlocks_transpose, transpose_neg, transpose_one, Matrix.mul_neg,
      fromBlocks_mul_fromRows, transpose_zero, Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul,
      zero_add]
    ext (k | k) x
    · by_cases hx : x = s <;>
        simp [D, δ, E, ρ₃, hx, Matrix.mul_apply, Pi.single_apply, eq_comm (a := k)]
      try ring
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      by_cases hx : x = s <;> simp [D, δ, E, ρ₃, hx]
  have hT₃ : Function.update (fun i k => Fin.castLE (Nat.le_add_right N 2) (T i k)) (Fin.last n)
      ![Fin.last (N + 1), Fin.castLE (Nat.le_add_right N 2) (T (Fin.last n) 1),
        Fin.castLE (Nat.le_add_right N 2) (T (Fin.last n) 2)] =
      fun i k => e'.symm (Sum.inr (ρ₃ (i, k))) := by
    funext i k
    rw [Equiv.eq_symm_apply]
    show f' _ = _
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    · fin_cases k
      · simp [f', ρ₃, s]
      · rw [Function.update_self]
        refine (hold (T (Fin.last n) 1)).trans ?_
        simp [ι, ρ₃, s, T]
      · rw [Function.update_self]
        refine (hold (T (Fin.last n) 2)).trans ?_
        simp [ι, ρ₃, s, T]
    · rw [Function.update_of_ne hi]
      exact (hold (T i k)).trans (by simp [ι, ρ₃, s, T, hi])
  have hφ' : (Fin.snoc (Fin.snoc φ 0) 0 : Fin (N + 2) → ℤ) =
      fun a => fromBlocks C₂ W Wᵀ 0 (e' a) (e' a) := by
    funext a
    show _ = fromBlocks C₂ W Wᵀ 0 (f' a) (f' a)
    induction a using Fin.lastCases with
    | last => simp [f']
    | cast a =>
      induction a using Fin.lastCases with
      | last => simp [f', C₂]
      | cast a =>
        rw [hold]
        rcases h : e a with x | x <;> simp [ι, φ, A, C₂, h]
  rw [hT₃, hφ', show inclusion (Nat.le_add_right N 2) (q : BraidGroup N) * bundleRing a₁ a₂ =
      (γ : BraidGroup (N + 2)) from rfl,
    boxValue_eq_slotValue_of_pairs hF γ e'
      (hC.fromBlocks transpose_zero isSymm_zero) hW hcount ρ₃ hρ₃i _ hV]
  congr 2
  simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, transpose_fromRows,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  ext x y
  simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply, E, add_mul,
    mul_add, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hx : x = s <;> by_cases hy : y = s <;> simp [hx, hy] <;> ring

/-- Two configurations differing in the row of the first slot of the last box add up to the one
with the sum of the rows, the diagonal entry moved by any even number. -/
theorem slotValue_row_add_last (hF : RespectsWeight)
    {C : Matrix (Fin (n + 1) × Fin 3) (Fin (n + 1) × Fin 3) ℤ} (hC : C.IsSymm)
    (r r' : Fin (n + 1) × Fin 3 → ℤ) (t : ℤ) :
    slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0
        (updateRowAndCol C (Fin.last n, 0) r)) +
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0
        (updateRowAndCol C (Fin.last n, 0) r')) =
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0
        (updateRowAndCol C (Fin.last n, 0) (r + r' + Pi.single (Fin.last n, 0) (2 * t)))) := by
  set s : Fin (n + 1) × Fin 3 := (Fin.last n, 0) with hs'
  let b : Matrix (Fin (n + 1) × Fin 3) (Fin 1) ℤ :=
    Matrix.of fun k _ => if k = s then t else r' k
  have hC' := isSymm_updateRowAndCol hC s r
  have key := slotValue_submatrix_add hF (μ := (Fin (n + 1) × Fin 3) ⊕ Fin 1)
    (C := fromBlocks (updateRowAndCol C s r) b bᵀ (diagonal fun _ => r' s))
    (hC'.fromBlocks rfl (isSymm_diagonal _)) Sum.inl (Sum.inr 0)
    (fun i a c h => (Prod.ext_iff.1 (Sum.inl_injective h)).2) fun k => Sum.inr_ne_inl
  refine Eq.trans (congrArg₂ (· + ·) (congrArg slotValue ?_) (congrArg slotValue ?_))
    (key.trans (congrArg slotValue ?_))
  all_goals congr 1
  all_goals
    ext x y
    by_cases hx : x = s <;> by_cases hy : y = s <;>
      simp [b, hx, hy, updateRowAndCol, ← hs'] <;> ring

/-- The value is additive in the row of each meridian, the diagonal entry moved by any even
number. -/
theorem slotValue_row_add_shift (hF : RespectsWeight)
    {C : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℤ} (hC : C.IsSymm) (x : Fin n × Fin 3)
    (r r' : Fin n × Fin 3 → ℤ) (t : ℤ) :
    slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (updateRowAndCol C x r)) +
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (updateRowAndCol C x r')) =
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0
        (updateRowAndCol C x (r + r' + Pi.single x (2 * t)))) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := x.1.isLt; omega⟩
  obtain ⟨i, k⟩ := x
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) i
  let ψ : Equiv.Perm (Fin (n + 1) × Fin 3) := σ.prodCongr (Equiv.addRight k)
  have hψ : ∀ j l, ψ (j, l) = (σ j, l + (fun _ => k) j) := fun j l => rfl
  have hx : ψ (Fin.last n, 0) = (i, k) := by simp [ψ, σ]
  have hv : ∀ v : Fin (n + 1) × Fin 3 → ℤ,
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (updateRowAndCol C (i, k) v)) =
        slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0
          (updateRowAndCol (C.submatrix ψ ψ) (Fin.last n, 0) (v ∘ ψ))) := fun v => by
    refine Eq.trans (slotValue_submatrix_turn hF
      (isSymm_zero.fromBlocks transpose_zero (isSymm_updateRowAndCol hC (i, k) v)) ψ σ _ hψ).symm
      (congrArg slotValue ?_)
    ext (a | a) (b | b) <;>
      simp [updateRowAndCol, ← hx, ψ.injective.eq_iff]
  rw [hv, hv, hv, slotValue_row_add_last hF (hC.submatrix ψ) _ _ t]
  congr 4
  funext y
  simp [Pi.single_apply, ← hx, ψ.injective.eq_iff]

/-- With no other components, the value is additive in the row of each meridian. -/
theorem slotValue_row_add (hF : RespectsWeight)
    {C : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℤ} (hC : C.IsSymm) (x : Fin n × Fin 3)
    (r r' : Fin n × Fin 3 → ℤ) :
    slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (updateRowAndCol C x (r + r'))) =
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (updateRowAndCol C x r)) +
        slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (updateRowAndCol C x r')) := by
  rw [slotValue_row_add_shift hF hC x r r' 0]
  simp

/-- With no other components, the value does not see the diagonal. -/
theorem slotValue_congr_offDiag (hF : RespectsWeight)
    {C C' : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℤ} (hC : C.IsSymm)
    (h : ∀ j k, j ≠ k → C j k = C' j k) :
    slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 C) =
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 C') := by
  let g := fun C : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℤ =>
    slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 C)
  have hone : ∀ (D : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℤ), D.IsSymm → ∀ x f,
      g (updateRowAndCol D x (D x + Pi.single x f)) = g D := by
    intro D hD x f
    have hadd := slotValue_row_add hF hD x
    have hzero : g (updateRowAndCol D x 0) = 0 := by
      have := hadd 0 0
      rwa [add_zero, left_eq_add] at this
    have heven : g (updateRowAndCol D x (Pi.single x (2 * f))) = 0 := by
      have := slotValue_row_add_shift hF hD x 0 0 f
      rw [zero_add, zero_add] at this
      exact this.symm.trans (by simp only [g] at hzero; rw [hzero, add_zero])
    have hf : g (updateRowAndCol D x (Pi.single x f)) = 0 := by
      have := hadd (Pi.single x f) (Pi.single x f)
      rw [← Pi.single_add, ← two_mul] at this
      refine (smul_eq_zero.1
          (?_ : (2 : ℚ) • g (updateRowAndCol D x (Pi.single x f)) = 0)).resolve_left
        two_ne_zero
      rw [two_smul]
      exact this.symm.trans heven
    show slotValue _ = _
    rw [hadd]
    simp only [g] at hf
    rw [hf, add_zero]
    congr 2
    ext a c
    by_cases ha : a = x <;> by_cases hc : c = x <;> simp [updateRowAndCol, ha, hc, hD.apply]
  suffices key : ∀ S : Finset (Fin n × Fin 3),
      g (C + diagonal fun x => if x ∈ S then C' x x - C x x else 0) = g C by
    refine (key Finset.univ).symm.trans (congrArg g ?_)
    ext a c
    rcases eq_or_ne a c with rfl | hac <;> simp [*]
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    set D := C + diagonal fun x => if x ∈ S then C' x x - C x x else 0
    have hD : D.IsSymm := hC.add (isSymm_diagonal _)
    rw [← ih, ← hone D hD x (C' x x - C x x)]
    congr 1
    ext a c
    by_cases ha : a = x <;> by_cases hc : c = x
    · subst ha hc
      simp [updateRowAndCol, D, hx]
    all_goals
      simp [updateRowAndCol, D, ha, hc, diagonal_apply, eq_comm, Finset.mem_insert,
        hC.apply]
    all_goals split_ifs <;> simp_all

end Canon.BraidGroup

end
