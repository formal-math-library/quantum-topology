import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClassMoves
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotValue
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitSlide
import Canon.Other.Proofs.Lemmas.LinearAlgebra.StableMatchingSpan

/-!
# Moves of slot configurations

A split strand framed `±1` adds a split entry to the matrix of a slot configuration, and the slide
of the last but one position over the last strand is a congruence by a transvection; neither
touches a ring, so both keep the value. Hence the value depends only on the Schur complement of
the components other than the meridians.

## Main results

* `Canon.BraidGroup.slotValue_blowUp`, `Canon.BraidGroup.slotValue_slide`
* `Canon.BraidGroup.slotValue_eq_schur`
-/

noncomputable section

namespace Canon.BraidGroup

open Matrix

variable {κ : Type*} {N n : ℕ}

/-- Braids with one permutation have one family of component labellings. -/
theorem IsComponentLabelling.of_toPerm_eq {β γ : BraidGroup N} {f : Fin N → κ}
    (h : IsComponentLabelling β f) (e : toPerm γ = toPerm β) : IsComponentLabelling γ f :=
  ⟨by simpa [e] using h.apply_toPerm, by simpa [e] using h.mem_iff⟩

/-- A straight strand with a new label is a component. -/
theorem IsComponentLabelling.inclusion {κ' : Type*} {β : BraidGroup N} {f : Fin N → κ}
    (h : IsComponentLabelling β f) {ι : κ → κ'} (hι : Function.Injective ι) {ν : κ'}
    (hν : ∀ p, ι (f p) ≠ ν) :
    IsComponentLabelling (BraidGroup.inclusion N.le_succ β) (Fin.snoc (ι ∘ f) ν) := by
  refine ⟨fun p => ?_, fun S hS a b hab => ?_⟩
  · induction p using Fin.lastCases with
    | last => rw [toPerm_inclusion_last]
    | cast p => simp [toPerm_inclusion_castSucc, h.apply_toPerm]
  · induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b => exact absurd (by simpa using hab.symm) (hν b)
    | cast a =>
      induction b using Fin.lastCases with
      | last => exact absurd (by simpa using hab) (hν a)
      | cast b =>
        exact h.mem_iff (fun p => S p.castSucc)
          (fun p => by rw [← toPerm_inclusion_castSucc, hS]) a b (hι (by simpa using hab))

/-- A homomorphism to the integers reads off a product of powers of free generators. -/
theorem toAdd_map_prod_zpow (η : FreeGroup (Fin N) →* Multiplicative ℤ) (l : Fin N → ℤ) :
    (η (List.ofFn fun i => FreeGroup.of i ^ l i).prod).toAdd =
      ∑ i, l i * (η (FreeGroup.of i)).toAdd := by
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
  simp [toAdd_zpow]

/-- The entries of a congruence by a transvection. -/
theorem transvection_congruence_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (b a : ι) (c : ℤ) (j k : ι) :
    ((transvection b a c)ᵀ * M * transvection b a c) j k =
      M j k + (if j = a then c * M b k else 0) + (if k = a then c * M j b else 0) +
        if j = a ∧ k = a then c * c * M b b else 0 := by
  rw [show (transvection b a c)ᵀ = transvection a b c by simp [transvection]]
  by_cases hj : j = a <;> by_cases hk : k = a
  · subst hj hk
    simp [transvection_mul_apply_same, mul_transvection_apply_same]
    ring
  · subst hj
    simp [transvection_mul_apply_same, mul_transvection_apply_of_ne, hk]
  · subst hk
    simp [transvection_mul_apply_of_ne, mul_transvection_apply_same, hj]
  · simp [transvection_mul_apply_of_ne, mul_transvection_apply_of_ne, hj, hk]

section Slot

variable {m : Type} [Fintype m] [DecidableEq m]
  {Λ : Matrix (m ⊕ (Fin n × Fin 3)) (m ⊕ (Fin n × Fin 3)) ℤ}

/-- A transvection towards an old component acts on the extended matrix as one. -/
theorem slotExtension_transvection (Λ : Matrix (m ⊕ (Fin n × Fin 3)) (m ⊕ (Fin n × Fin 3)) ℤ)
    (b : m) (a : m ⊕ (Fin n × Fin 3)) (c : ℤ) :
    slotExtension ((transvection (Sum.inl b) a c)ᵀ * Λ * transvection (Sum.inl b) a c) =
      (transvection (Sum.inl (Sum.inl b) : SlotLabel n m) (Sum.inl a) c)ᵀ * slotExtension Λ *
        transvection (Sum.inl (Sum.inl b)) (Sum.inl a) c := by
  ext j k
  rw [transvection_congruence_apply]
  rcases j with (j | j) | j <;> rcases k with (k | k) | k <;>
    simp [slotExtension, transvection_congruence_apply]

/-- A split component framed `±1` keeps the value. -/
theorem slotValue_blowUp (hF : RespectsWeight) {A : Matrix m m ℤ}
    {B : Matrix m (Fin n × Fin 3) ℤ} {C : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℤ}
    (hA : A.IsSymm) (hC : C.IsSymm) {ε : ℤ} (hε : IsUnit ε) :
    slotValue (fromBlocks (fromBlocks A 0 0 (diagonal fun _ : Fin 1 => ε)) (fromRows B 0)
      (fromRows B 0)ᵀ C) = slotValue (fromBlocks A B Bᵀ C) := by
  set Λ' := fromBlocks (fromBlocks A 0 0 (diagonal fun _ : Fin 1 => ε)) (fromRows B 0)
    (fromRows B 0)ᵀ C
  have hΛ : (fromBlocks A B Bᵀ C).IsSymm := hA.fromBlocks rfl hC
  have hΛ' : Λ'.IsSymm :=
    (hA.fromBlocks transpose_zero (isSymm_diagonal _)).fromBlocks rfl hC
  let ι : SlotLabel n m → SlotLabel n (m ⊕ Fin 1) := Sum.map (Sum.map Sum.inl id) id
  let ν : SlotLabel n (m ⊕ Fin 1) := Sum.inl (Sum.inl (Sum.inr 0))
  have hι : Function.Injective ι :=
    ((Sum.inl_injective.sumMap Function.injective_id).sumMap Function.injective_id)
  have hν : ν ∉ Set.range ι := by rintro ⟨(_ | _) | _, h⟩ <;> simp [ι, ν] at h
  have hcover : ∀ j, j = ν ∨ j ∈ Set.range ι := by
    rintro (((j | j) | j) | j)
    · exact Or.inr ⟨Sum.inl (Sum.inl j), rfl⟩
    · exact Or.inl (by simp [ν, Subsingleton.elim j 0])
    · exact Or.inr ⟨Sum.inl (Sum.inr j), rfl⟩
    · exact Or.inr ⟨Sum.inr j, rfl⟩
  have hext : ∀ j k, slotExtension Λ' (ι j) (ι k) = slotExtension (fromBlocks A B Bᵀ C) j k := by
    rintro ((j | j) | j) ((k | k) | k) <;> simp [Λ', ι, slotExtension]
  have hzero : ∀ j, slotExtension Λ' (ι j) ν = 0 ∧ slotExtension Λ' ν (ι j) = 0 := by
    rintro ((j | j) | j) <;> simp [Λ', ι, ν, slotExtension]
  have hνν : slotExtension Λ' ν ν = ε := by simp [Λ', ν, slotExtension]
  have h := isSlotRealisation_slotBraid hΛ
  set β : BraidGroup (Fintype.card (SlotLabel n m)) := ↑(slotBraid (fromBlocks A B Bᵀ C))
  set f := ⇑(Fintype.equivFin (SlotLabel n m)).symm
  set p₀ := fun s => Fintype.equivFin (SlotLabel n m) (Sum.inr s)
  have h' : IsSlotRealisation Λ' (inclusion (Nat.le_succ _) β) (Fin.snoc (ι ∘ f) ν)
      (fun s => (p₀ s).castSucc) := by
    refine ⟨h.labelling.inclusion hι fun p e => hν ⟨_, e⟩, fun j => ?_, fun s => ?_,
        fun s a ha => ?_,
      fun j k hjk => ?_⟩
    · rcases hcover j with rfl | ⟨j, rfl⟩
      · exact ⟨Fin.last _, by simp⟩
      · obtain ⟨p, rfl⟩ := h.surjective j
        exact ⟨p.castSucc, by simp⟩
    · simp [h.apply_pos s, ι]
    · induction a using Fin.lastCases with
      | last => simp [ν] at ha
      | cast a =>
        refine congrArg Fin.castSucc (h.eq_pos s a (hι ?_))
        simpa [ι] using ha
    · rw [crossingCount_inclusion, show (Fin.snoc (ι ∘ f) ν : _ → SlotLabel n (m ⊕ Fin 1)) ∘
        Fin.castSucc = ι ∘ f from Fin.snoc_comp_castSucc]
      rcases hcover j with rfl | ⟨j, rfl⟩
      · rw [crossingCount_eq_zero_of_forall_ne β (ι ∘ f) (a := ν) (Sym2.mem_mk_left _ _)
          fun p e => hν ⟨_, e⟩]
        rcases hcover k with rfl | ⟨k, rfl⟩
        · exact absurd rfl hjk
        · simp [(hzero k).2]
      rcases hcover k with rfl | ⟨k, rfl⟩
      · rw [crossingCount_eq_zero_of_forall_ne β (ι ∘ f) (a := ν) (Sym2.mem_mk_right _ _)
          fun p e => hν ⟨_, e⟩]
        simp [(hzero j).1]
      · rw [← Sym2.map_mk, crossingCount_comp _ _ hι, h.count j k fun e => hjk (by rw [e]), hext]
  rw [← h'.boxValue_eq hF hΛ', ← h.boxValue_eq hF hΛ]
  refine (boxValue_eq_of_hom hF (inclusion (Nat.le_succ _)) (fun y => ?_) fun i => ?_).symm
  · rw [← map_mul, ← closureClass_inclusion (β * y) _ (Int.isUnit_iff.1 hε)]
    congr 1
    funext p
    induction p using Fin.lastCases <;> simp [hext, hνν]
  · exact inclusion_succ_tripleBox_mul_inv_mem
      (fun e => by simp [p₀] at e) (fun e => by simp [p₀] at e)

/-- Any number of split components framed `±1` keeps the value. -/
theorem slotValue_blowUps (hF : RespectsWeight) {A : Matrix m m ℤ}
    {B : Matrix m (Fin n × Fin 3) ℤ} {C : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℤ}
    (hA : A.IsSymm) (hC : C.IsSymm) (k : ℕ) (e : Fin k → ℤ) (he : ∀ i, IsUnit (e i)) :
    slotValue (fromBlocks (fromBlocks A 0 0 (diagonal e)) (fromRows B 0) (fromRows B 0)ᵀ C) =
      slotValue (fromBlocks A B Bᵀ C) := by
  have hΛ : ∀ (k : ℕ) (e : Fin k → ℤ), (fromBlocks (fromBlocks A 0 0 (diagonal e))
      (fromRows B 0) (fromRows B 0)ᵀ C).IsSymm := fun k e =>
    (hA.fromBlocks transpose_zero (isSymm_diagonal _)).fromBlocks rfl hC
  induction k with
  | zero =>
    rw [← slotValue_reindex hF (hΛ 0 e) (Equiv.sumEmpty m (Fin 0))]
    congr 1
    ext (i | i) (j | j) <;> simp
  | succ k ih =>
    set A' := fromBlocks A 0 0 (diagonal fun i => e (Fin.castSucc i))
    have hA' : A'.IsSymm := hA.fromBlocks transpose_zero (isSymm_diagonal _)
    set Λ₁ := fromBlocks (fromBlocks A' 0 0 (diagonal fun _ : Fin 1 => e (Fin.last k)))
      (fromRows (fromRows B 0) 0) (fromRows (fromRows B 0) 0)ᵀ C
    have hΛ₁ : Λ₁.IsSymm := (hA'.fromBlocks transpose_zero (isSymm_diagonal _)).fromBlocks rfl hC
    refine ((congrArg slotValue ?_).trans (slotValue_reindex hF hΛ₁
      ((Equiv.sumAssoc m (Fin k) (Fin 1)).trans
        ((Equiv.refl m).sumCongr finSumFinEquiv)))).trans
      ((slotValue_blowUp hF hA' hC (he (Fin.last k))).trans
        (ih (fun i => e i.castSucc) fun i => he _))
    ext (i | i) (j | j)
    · rcases i with i | i <;> rcases j with j | j
      · simp [Λ₁, A']
      · induction j using Fin.lastCases <;> simp [Λ₁, A', finSumFinEquiv, Fin.addCases]
      · induction i using Fin.lastCases <;> simp [Λ₁, A', finSumFinEquiv, Fin.addCases]
      · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
          simp [Λ₁, A', finSumFinEquiv, Fin.addCases, diagonal_apply, (Fin.castSucc_ne_last _).symm]
    · rcases i with i | i
      · simp [Λ₁]
      · induction i using Fin.lastCases <;> simp [Λ₁, finSumFinEquiv, Fin.addCases]
    · rcases j with j | j
      · simp [Λ₁]
      · induction j using Fin.lastCases <;> simp [Λ₁, finSumFinEquiv, Fin.addCases]
    · simp [Λ₁]

/-- The slide of a component over an old one is a congruence and keeps the value. -/
theorem slotValue_slide_one (hF : RespectsWeight) (hΛ : Λ.IsSymm) (b : m)
    (a : m ⊕ (Fin n × Fin 3)) (hab : a ≠ Sum.inl b) :
    slotValue ((transvection (Sum.inl b) a 1)ᵀ * Λ * transvection (Sum.inl b) a 1) =
      slotValue Λ := by
  set B : SlotLabel n m := Sum.inl (Sum.inl b) with hB
  set A : SlotLabel n m := Sum.inl a with hA
  set Λ' := (transvection (Sum.inl b) a 1)ᵀ * Λ * transvection (Sum.inl b) a 1 with hΛ'
  have hΛ's : Λ'.IsSymm := by simp [hΛ', IsSymm, transpose_mul, Matrix.mul_assoc, hΛ.eq]
  set E := slotExtension Λ
  have hE : E.IsSymm := isSymm_slotExtension hΛ
  have hAB : A ≠ B := fun e => hab (Sum.inl_injective e)
  -- positions for the labels other than `B`, the label `A` last
  obtain ⟨K, e₀, he₀⟩ : ∃ (K : ℕ) (e₀ : Fin (K + 1) ≃ {j : SlotLabel n m // j ≠ B}),
      e₀ (Fin.last K) = ⟨A, hAB⟩ := by
    obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero
      (Fintype.card_pos_iff.2 ⟨⟨A, hAB⟩⟩ : 0 < Fintype.card {j : SlotLabel n m // j ≠ B}).ne'
    let e := (finCongr hK.symm).trans (Fintype.equivFin _).symm
    exact ⟨K, (Equiv.swap (Fin.last K) (e.symm ⟨A, hAB⟩)).trans e, by simp⟩
  let f₀ : Fin (K + 1) → SlotLabel n m := fun i => (e₀ i).1
  have hf₀ : Function.Injective f₀ := Subtype.val_injective.comp e₀.injective
  have hf₀A : f₀ (Fin.last K) = A := by simp [f₀, he₀]
  have hf₀B : ∀ i, f₀ i ≠ B := fun i => (e₀ i).2
  have hcover : ∀ j, j ≠ B → ∃ i, f₀ i = j := fun j hj =>
    ⟨e₀.symm ⟨j, hj⟩, by simp [f₀]⟩
  obtain ⟨q, hq⟩ := exists_crossingCount_eq (n := K + 1)
    fun z => E (f₀ z.out.1) (f₀ z.out.2)
  have hq' : ∀ i i', i ≠ i' → crossingCount (q : BraidGroup (K + 1)) f₀ s(f₀ i, f₀ i') =
      2 * E (f₀ i) (f₀ i') := fun i i' hne => crossingCount_of_out hf₀ hE hq hne
  set X := stabilization K.succ_pos (q : BraidGroup (K + 1)) true
  let f₁ : Fin (K + 2) → SlotLabel n m := Fin.snoc f₀ A
  have hX₁ : IsComponentLabelling X f₁ := by
    have := (isComponentLabelling_stabilization_iff (q : BraidGroup (K + 1)) true f₀).2
      (isComponentLabelling_of_injective q hf₀)
    rwa [hf₀A] at this
  have hf₁B : ∀ i, f₁ i ≠ B := fun i => by
    induction i using Fin.lastCases <;> simp [f₁, hAB, hf₀B]
  let f : Fin (K + 3) → SlotLabel n m := Fin.snoc f₁ B
  have hX₂ : IsComponentLabelling (inclusion (K + 2).le_succ X) f :=
    hX₁.inclusion Function.injective_id hf₁B
  -- loops
  let l : Fin (K + 1) → ℤ := fun i => E B (f₀ i)
  set u := (List.ofFn fun i => FreeGroup.of i ^ l i).prod with hu
  let outer : FreeGroup (Fin (K + 1)) →* pureBraidGroup (K + 3) :=
    FreeGroup.lift fun i => pureLoop (K + 2) (FreeGroup.of i.castSucc)
  let pair : FreeGroup (Fin (K + 1)) →* pureBraidGroup (K + 3) :=
    FreeGroup.lift fun i => pureInclusion (K + 2) (pureLoop (K + 1) (FreeGroup.of i)) *
      pureLoop (K + 2) (FreeGroup.of i.castSucc)
  have houter : (outer u : BraidGroup (K + 3)) = outerLoop (K + 1) u := by
    show ((pureBraidGroup (K + 3)).subtype.comp outer) u = _
    refine DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun i => ?_) u
    simp [outer, outerLoop_of, coe_pureLoop]
  have hpair : (pair u : BraidGroup (K + 3)) = pairLoop (K + 1) u := by
    show ((pureBraidGroup (K + 3)).subtype.comp pair) u = _
    refine DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun i => ?_) u
    simp [pair, pairLoop_of, coe_pureLoop, coe_pureInclusion]
  let T : pureBraidGroup (K + 3) := bandElement 1 ⟨K + 1, by omega⟩
  have hT : (T : BraidGroup (K + 3)) = natGen (K + 3) (K + 1) ^ 2 := by
    simp [T, bandElement, natGen_of_lt (show K + 1 < K + 3 - 1 by omega)]
  have hTband : IsBand (Fin.last (K + 1)).castSucc (Fin.last (K + 2)) T := by
    refine ⟨1, _, rfl, ?_⟩
    simp [left, right, Fin.last]
  set φ : Fin (K + 3) → ℤ := fun p => E (f p) (f p) with hφ
  have hφlast : φ (Fin.last (K + 2)) = E B B := by simp [hφ, f]
  -- counts
  have hf1 : ∀ i : Fin (K + 1), f i.castSucc.castSucc = f₀ i := fun i => by simp [f, f₁]
  have hfA : f (Fin.last (K + 1)).castSucc = A := by simp [f, f₁]
  have hfB : f (Fin.last (K + 2)) = B := by simp [f]
  have hcount : ∀ (η : FreeGroup (Fin (K + 1)) →* pureBraidGroup (K + 3))
      (z : Sym2 (SlotLabel n m)),
      crossingCount (η u : BraidGroup (K + 3)) f z =
        ∑ i, l i * crossingCount (η (FreeGroup.of i) : BraidGroup (K + 3)) f z := fun η z =>
    toAdd_map_prod_zpow ((pureCrossingCount f z).comp η) l
  have hcountOuter : ∀ z, crossingCount (outer u : BraidGroup (K + 3)) f z =
      ∑ i, l i * (2 * pairIndicator z (f₀ i) B) := fun z => by
    rw [hcount]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show outer (FreeGroup.of i) = pureLoop (K + 2) (FreeGroup.of i.castSucc) from
      FreeGroup.lift_apply_of, crossingCount_band_labels (isBand_pureLoop_of i.castSucc), hf1, hfB]
  have hcountPair : ∀ z, crossingCount (pair u : BraidGroup (K + 3)) f z =
      ∑ i, l i * (2 * pairIndicator z (f₀ i) A + 2 * pairIndicator z (f₀ i) B) := fun z => by
    rw [hcount]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show pair (FreeGroup.of i) = pureInclusion (K + 2) (pureLoop (K + 1) (FreeGroup.of i)) *
        pureLoop (K + 2) (FreeGroup.of i.castSucc) from FreeGroup.lift_apply_of,
      crossingCount_coe_mul, crossingCount_band_labels (isBand_pureLoop_of i.castSucc),
      crossingCount_band_labels (isBand_pureLoop_of i).pureInclusion, hf1, hfA, hfB]
  have hXcount : ∀ z : Sym2 (SlotLabel n m), ¬z.IsDiag →
      crossingCount (inclusion (K + 2).le_succ X) f z =
        crossingCount (q : BraidGroup (K + 1)) f₀ z := fun z hz => by
    rw [crossingCount_inclusion, show f ∘ Fin.castSucc = f₁ from Fin.snoc_comp_castSucc]
    have := crossingCount_stabilization (q : BraidGroup (K + 1)) true
      (f := f₀) (fun p => by rw [show toPerm (q : BraidGroup (K + 1)) = 1 from q.2,
        Equiv.Perm.one_apply]) hz
    rwa [hf₀A] at this
  have hsum : ∀ i₀ (c : SlotLabel n m) (j : SlotLabel n m), f₀ i₀ = j → c ≠ j →
      ∀ d, d ≠ j → (∑ i, l i * (2 * pairIndicator s(j, d) (f₀ i) c)) =
        if c = d then 2 * E B j else 0 := by
    intro i₀ c j hi hcj d hdj
    rw [Finset.sum_eq_single i₀ (fun i _ hne => ?_) (by simp)]
    · simp only [l, hi, pairIndicator, Sym2.congr_right]
      split_ifs <;> ring
    · rw [pairIndicator, if_neg fun e => ?_]
      · ring
      rcases Sym2.eq_iff.1 e with ⟨h₁, -⟩ | ⟨-, h₂⟩
      · exact hne (hf₀ (h₁.trans hi.symm))
      · exact hcj h₂
  have hΛ'E : ∀ j k, slotExtension Λ' j k = E j k + (if j = A then E B k else 0) +
      (if k = A then E j B else 0) + if j = A ∧ k = A then E B B else 0 := fun j k => by
    rw [hΛ', slotExtension_transvection, transvection_congruence_apply]
    simp [E, A, B]
  let pos : Fin n × Fin 3 → Fin (K + 3) := fun s =>
    (e₀.symm ⟨Sum.inr s, by simp [hB]⟩).castSucc.castSucc
  have hpos : ∀ s, f (pos s) = Sum.inr s := fun s => by
    rw [hf1]; simp [f₀]
  have heq : ∀ s x, f x = Sum.inr s → x = pos s := by
    intro s x hx
    induction x using Fin.lastCases with
    | last => simp [f, hB] at hx
    | cast x =>
      induction x using Fin.lastCases with
      | last => simp [f, f₁, hA] at hx
      | cast x =>
        refine congrArg (Fin.castSucc ∘ Fin.castSucc) (hf₀ ?_)
        rw [← hf1, hx]
        simp [f₀]
  have hsurj : Function.Surjective f := fun j => by
    rcases eq_or_ne j B with rfl | hj
    · exact ⟨_, hfB⟩
    · obtain ⟨i, rfl⟩ := hcover j hj
      exact ⟨_, hf1 i⟩
  -- the braid before the slide
  have h : IsSlotRealisation Λ (inclusion (K + 2).le_succ X * (outer u : BraidGroup (K + 3))) f
      pos := by
    refine ⟨hX₂.of_toPerm_eq (by rw [map_mul, show toPerm (outer u : BraidGroup (K + 3)) = 1 from
      (outer u).2, mul_one]), hsurj, hpos, heq, fun j k hjk => ?_⟩
    rw [crossingCount_mul, show f ∘ toPerm (inclusion (K + 2).le_succ X) = f from
      funext hX₂.apply_toPerm, hXcount _ (by simpa using hjk), hcountOuter]
    have main : ∀ j k, j ≠ k → j ≠ B →
        crossingCount (q : BraidGroup (K + 1)) f₀ s(j, k) +
          ∑ i, l i * (2 * pairIndicator s(j, k) (f₀ i) B) = 2 * E j k := by
      intro j k hjk hj
      obtain ⟨i, rfl⟩ := hcover j hj
      rw [hsum i B _ rfl (hf₀B i).symm k hjk.symm]
      rcases eq_or_ne k B with rfl | hk
      · rw [crossingCount_eq_zero_of_forall_ne _ _ (Sym2.mem_mk_right _ _) hf₀B, if_pos rfl,
          hE.apply B]
        ring
      · obtain ⟨i', rfl⟩ := hcover k hk
        rw [hq' i i' fun e => hjk (by rw [e]), if_neg hk.symm, add_zero]
    rcases eq_or_ne j B with rfl | hj
    · rw [Sym2.eq_swap, main k B hjk.symm hjk.symm, hE.apply B]
    · exact main j k hjk hj
  -- the braid after the slide
  have h' : IsSlotRealisation Λ'
      (inclusion (K + 2).le_succ X *
        ((pair u * T ^ E B B : pureBraidGroup (K + 3)) : BraidGroup (K + 3))) f pos := by
    refine ⟨hX₂.of_toPerm_eq (by rw [map_mul, show toPerm
      ((pair u * T ^ E B B : pureBraidGroup (K + 3)) : BraidGroup (K + 3)) = 1 from
        (pair u * T ^ E B B).2, mul_one]), hsurj, hpos, heq, fun j k hjk => ?_⟩
    have hTc : crossingCount ((T ^ E B B : pureBraidGroup (K + 3)) : BraidGroup (K + 3)) f s(j, k) =
        E B B * (2 * pairIndicator s(j, k) A B) := by
      refine (congrArg Multiplicative.toAdd
        (map_zpow (pureCrossingCount f s(j, k)) T (E B B))).trans ?_
      rw [toAdd_zpow, smul_eq_mul]
      exact congrArg _ (by
        show crossingCount (T : BraidGroup (K + 3)) f s(j, k) = _
        rw [crossingCount_band_labels hTband, hfA, hfB])
    rw [crossingCount_mul, show f ∘ toPerm (inclusion (K + 2).le_succ X) = f from
      funext hX₂.apply_toPerm, hXcount _ (by simpa using hjk), crossingCount_coe_mul, hcountPair,
      hTc]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hΛ'E, if_neg (c := j = A ∧ k = A) fun h => hjk (h.1.trans h.2.symm), add_zero]
    have main : ∀ j k, j ≠ k → j ≠ B → j ≠ A →
        crossingCount (q : BraidGroup (K + 1)) f₀ s(j, k) +
          ((∑ i, l i * (2 * pairIndicator s(j, k) (f₀ i) A)) +
            (∑ i, l i * (2 * pairIndicator s(j, k) (f₀ i) B)) +
            E B B * (2 * pairIndicator s(j, k) A B)) =
          2 * (E j k + if k = A then E j B else 0) := by
      intro j k hjk hj hjA
      obtain ⟨i, rfl⟩ := hcover j hj
      rw [hsum i B _ rfl (hf₀B i).symm k hjk.symm, hsum i A _ rfl hjA.symm k hjk.symm,
        show pairIndicator s(f₀ i, k) A B = 0 from if_neg fun e => by
          rcases Sym2.eq_iff.1 e with ⟨h₁, -⟩ | ⟨-, h₂⟩
          · exact hjA h₁.symm
          · exact hj h₂.symm]
      rcases eq_or_ne k B with rfl | hk
      · rw [crossingCount_eq_zero_of_forall_ne _ _ (Sym2.mem_mk_right _ _) hf₀B, if_neg hAB,
          if_pos rfl, if_neg hAB.symm, hE.apply (f₀ i) B]
        ring
      · obtain ⟨i', rfl⟩ := hcover k hk
        rw [hq' i i' fun e => hjk (by rw [e]), if_neg hk.symm, hE.apply (f₀ i) B]
        by_cases hkA : f₀ i' = A
        · rw [if_pos hkA.symm, if_pos hkA]; ring
        · rw [if_neg (Ne.symm hkA), if_neg hkA]; ring
    have mainAB : ∀ j k, j = A → k = B →
        crossingCount (q : BraidGroup (K + 1)) f₀ s(j, k) +
          ((∑ i, l i * (2 * pairIndicator s(j, k) (f₀ i) A)) +
            (∑ i, l i * (2 * pairIndicator s(j, k) (f₀ i) B)) +
            E B B * (2 * pairIndicator s(j, k) A B)) = 2 * (E A B + E B B) := by
      rintro j k rfl rfl
      rw [crossingCount_eq_zero_of_forall_ne _ _ (Sym2.mem_mk_right _ _) hf₀B,
        hsum (Fin.last K) B A hf₀A hAB.symm B hAB.symm, if_pos rfl, pairIndicator, if_pos rfl,
        Finset.sum_eq_zero fun i _ => ?_, hE.apply A B]
      · ring
      · rw [pairIndicator, if_neg fun e => ?_]
        · ring
        rcases Sym2.eq_iff.1 e with ⟨-, h₂⟩ | ⟨h₁, -⟩
        · exact hAB h₂
        · exact hf₀B i h₁
    rcases eq_or_ne j A with rfl | hjA
    · rw [if_pos rfl, if_neg hjk.symm, add_zero]
      rcases eq_or_ne k B with rfl | hkB
      · rw [mainAB A B rfl rfl]
      · rw [Sym2.eq_swap, main k A hjk.symm hkB hjk.symm, if_pos rfl, hE.apply A k, hE.apply B k]
    rw [if_neg hjA, add_zero]
    rcases eq_or_ne j B with rfl | hjB
    · rcases eq_or_ne k A with rfl | hkA
      · rw [Sym2.eq_swap, mainAB A B rfl rfl, if_pos rfl, hE.apply A B]
      · rw [Sym2.eq_swap, main k B hjk.symm hjk.symm hkA, if_neg hAB.symm, if_neg hkA, hE.apply B k]
    · rw [main j k hjk hjB hjA]
  -- framings after the slide
  have hw : (loopWinding X u).toAdd = E B A := by
    rw [hu, toAdd_map_prod_zpow, Finset.sum_eq_single (Fin.last K) (fun i _ hne => ?_) (by simp)]
    · rw [loopWinding, FreeGroup.lift_apply_of, if_pos ((hX₁.apply_eq_iff _ _).1 (by
        simp [f₁, hf₀A]))]
      simp [l, hf₀A]
    · rw [loopWinding, FreeGroup.lift_apply_of, if_neg fun h => hne (hf₀ ?_)]
      · simp
      have := (hX₁.apply_eq_iff _ _).2 h
      simp only [f₁, Fin.snoc_last, Fin.snoc_castSucc] at this
      exact this.symm.trans hf₀A.symm
  have hframe : (fun p => slotExtension Λ' (f p) (f p)) = slideFraming X u φ := by
    funext p
    induction p using Fin.lastCases with
    | last => simp [slideFraming, hΛ'E, hfB, hAB.symm, hφ]
    | cast p =>
      rw [slideFraming, Fin.lastCases_castSucc, hφlast, hw, hΛ'E]
      have hp : (toPerm X).SameCycle (Fin.last (K + 1)) p ↔ f p.castSucc = A := by
        rw [← hX₁.apply_eq_iff]
        simp [f, f₁, eq_comm]
      by_cases hpA : f p.castSucc = A
      · rw [if_pos (hp.2 hpA), hpA, if_pos rfl, if_pos (show A = A ∧ A = A from ⟨rfl, rfl⟩), hφ]
        simp only [hpA, hE.apply A B, if_true]
        ring
      · rw [if_neg (mt hp.1 hpA), if_neg hpA, if_neg hpA, if_neg fun h => hpA h.1, hφ]
        ring
  rw [← h'.boxValue_eq hF hΛ's, ← h.boxValue_eq hF hΛ, hframe]
  -- the boxes stay on the rings
  set L := (outer u : BraidGroup (K + 3))
  set M := ((pair u * T ^ E B B : pureBraidGroup (K + 3)) : BraidGroup (K + 3))
  let incl : pureBraidGroup (K + 2) →* BraidGroup (K + 3) :=
    (inclusion (K + 2).le_succ).comp (pureBraidGroup (K + 2)).subtype
  let x : Fin n → pureBraidGroup (K + 2) := fun i => ⟨tripleBox
    (e₀.symm ⟨Sum.inr (i, 0), by simp [hB]⟩).castSucc
    (e₀.symm ⟨Sum.inr (i, 1), by simp [hB]⟩).castSucc
    (e₀.symm ⟨Sum.inr (i, 2), by simp [hB]⟩).castSucc,
    pureSeries_le_pure _ _ (tripleBox_mem _ _ _)⟩
  have hx : ∀ (W : pureBraidGroup (K + 3)) i,
      (W : BraidGroup (K + 3))⁻¹ * incl (x i) * W *
        (tripleBox (pos (i, 0)) (pos (i, 1)) (pos (i, 2)))⁻¹ ∈ pureSeries (K + 3) 2 := fun W i => by
    have h₁ : pos (i, 0) ≠ pos (i, 1) := fun e => by
      simpa using (congrArg f e).symm.trans (hpos (i, 0))
        |>.symm.trans (hpos (i, 1))
    have h₂ : pos (i, 1) ≠ pos (i, 2) := fun e => by
      simpa using (congrArg f e).symm.trans (hpos (i, 1))
        |>.symm.trans (hpos (i, 2))
    have hconj := conj_tripleBox_mul_inv_mem h₁ h₂ (W : BraidGroup (K + 3))⁻¹
    rw [map_inv, show toPerm (W : BraidGroup (K + 3)) = 1 from W.2, inv_one] at hconj
    simp only [Equiv.Perm.one_apply] at hconj
    have hincl := inclusion_succ_tripleBox_mul_inv_mem (m := K + 2)
      (fun e => h₁ (congrArg Fin.castSucc e)) (fun e => h₂ (congrArg Fin.castSucc e))
    have := mul_mem ((normal_pureSeries (K + 3) 2).conj_mem _ hincl (W : BraidGroup (K + 3))⁻¹)
      hconj
    convert this using 1
    simp only [incl, x, MonoidHom.comp_apply, Subgroup.coe_subtype, pos]
    group
  have hconj : ∀ (W : BraidGroup (K + 3)) y,
      ((MulAut.conj W⁻¹).toMonoidHom.comp incl) y = W⁻¹ * incl y * W := fun W y => by
    show W⁻¹ * incl y * W⁻¹⁻¹ = _
    rw [inv_inv]
  refine boxValue_eq_of_homs hF ((MulAut.conj M⁻¹).toMonoidHom.comp incl)
    ((MulAut.conj L⁻¹).toMonoidHom.comp incl) x (fun y => ?_)
    (fun i => by rw [hconj]; exact hx (pair u * T ^ E B B) i)
    (fun i => by rw [hconj]; exact hx (outer u) i)
  have key := closureClass_pairSlide (K + 1) (X * (y : BraidGroup (K + 2))) u φ
  have hperm : toPerm (X * (y : BraidGroup (K + 2))) = toPerm X := by
    rw [map_mul, show toPerm (y : BraidGroup (K + 2)) = 1 from y.2, mul_one]
  rw [show slideFraming (X * (y : BraidGroup (K + 2))) u φ = slideFraming X u φ by
      unfold slideFraming loopWinding
      rw [hperm],
    hφlast, map_mul, ← houter, ← hpair] at key
  rw [hconj, hconj, show inclusion (K + 2).le_succ X * M * (M⁻¹ * incl y * M) =
      inclusion (K + 2).le_succ X * inclusion (K + 2).le_succ (y : BraidGroup (K + 2)) *
        (pair u : BraidGroup (K + 3)) * natGen (K + 3) (K + 1) ^ (2 * E B B) by
      rw [_root_.zpow_mul, zpow_ofNat, ← hT, ← SubgroupClass.coe_zpow, mul_assoc _ _
        ((T ^ E B B : pureBraidGroup (K + 3)) : BraidGroup (K + 3)), ← Subgroup.coe_mul]
      show _ = _ * M
      simp [incl, mul_assoc],
    show inclusion (K + 2).le_succ X * L * (L⁻¹ * incl y * L) =
        inclusion (K + 2).le_succ X * inclusion (K + 2).le_succ (y : BraidGroup (K + 2)) *
          (outer u : BraidGroup (K + 3)) by simp [incl, L, mul_assoc]]
  exact key

/-- The slide of a component over an old one, in either direction, keeps the value. -/
theorem slotValue_slide (hF : RespectsWeight) (hΛ : Λ.IsSymm) (b : m)
    (a : m ⊕ (Fin n × Fin 3)) (hab : a ≠ Sum.inl b) (c : ℤˣ) :
    slotValue ((transvection (Sum.inl b) a (c : ℤ))ᵀ * Λ * transvection (Sum.inl b) a (c : ℤ)) =
      slotValue Λ := by
  rcases Int.units_eq_one_or c with rfl | rfl
  · simpa using slotValue_slide_one hF hΛ b a hab
  · have hs' : ((transvection (Sum.inl b) a (-1 : ℤ))ᵀ * Λ *
        transvection (Sum.inl b) a (-1)).IsSymm := by
      simp [IsSymm, transpose_mul, Matrix.mul_assoc, hΛ.eq]
    rw [Units.val_neg, Units.val_one, ← slotValue_slide_one hF hs' b a hab]
    congr 1
    simp only [← Matrix.mul_assoc, ← transpose_mul]
    rw [transvection_mul_transvection_same _ _ hab.symm, Matrix.mul_assoc _ Λ,
      Matrix.mul_assoc, Matrix.mul_assoc Λ, transvection_mul_transvection_same _ _ hab.symm,
      neg_add_cancel, transvection_zero]
    simp

/-- The value depends only on the Schur complement of the old components. -/
theorem slotValue_eq_schur (hF : RespectsWeight) {A : Matrix m m ℤ}
    {B : Matrix m (Fin n × Fin 3) ℤ} {C : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℤ}
    (hA : A.IsSymm) (hu : IsUnit A.det) (hC : C.IsSymm) :
    slotValue (fromBlocks A B Bᵀ C) =
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (C - Bᵀ * A⁻¹ * B)) := by
  refine apply_eq_schur (g := fun m' _ _ Λ => slotValue Λ) (fun m' _ _ A' B' C' hA' _ hC' k e he =>
    slotValue_blowUps hF hA' hC' k e he) (fun m' _ _ Λ' hΛ' _ b a hab c =>
    slotValue_slide hF hΛ' b a hab c) (fun m₁ m₂ _ _ _ _ e A' C' hA' _ hC' => ?_) hA hu hC
  rw [← slotValue_reindex hF (hA'.fromBlocks transpose_zero hC') e]
  congr 1
  ext (i | i) (j | j) <;> simp

end Slot

end Canon.BraidGroup

end
