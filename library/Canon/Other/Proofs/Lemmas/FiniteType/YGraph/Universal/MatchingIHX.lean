import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxJacobi
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.MatchingBracket
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotLinear

/-!
# The IHX relation for matchings of slots

The Jacobi identity for boxes is read with the slots as positions: a pure braid links the slots as
the matching does, the inner edge is a meridian with its ring, and on clearing the old components
each of the three terms is a matching up to one stray pair, which additivity in a row removes.

## Main results

* `Canon.BraidGroup.slotValue_matching_ihx`
-/

noncomputable section

namespace Canon

open Matrix

variable {σ G : Type*} [DecidableEq σ]

/-- A function additive in each row does not see one pair added to a matching at a slot whose
partner is not in the pair. -/
theorem apply_matchingMatrix_add_pair [AddCommGroup G] {g : Matrix σ σ ℤ → G}
    (hadd : ∀ C : Matrix σ σ ℤ, C.IsSymm → ∀ (i : σ) (r r' : σ → ℤ),
      g (updateRowAndCol C i (r + r')) = g (updateRowAndCol C i r) + g (updateRowAndCol C i r'))
    {τ : Equiv.Perm σ} (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a) {x q : σ} (hq : q ≠ x)
    (hqx : q ≠ τ x) :
    g (matchingMatrix τ + Matrix.of fun a b => BraidGroup.pairIndicator s(a, b) x q) =
      g (matchingMatrix τ) := by
  set P := matchingMatrix τ with hP
  have hPs := isSymm_matchingMatrix hτ
  have h₁ : P + (Matrix.of fun a b => BraidGroup.pairIndicator s(a, b) x q) =
      updateRowAndCol P x (Pi.single (τ x) 1 + Pi.single q 1) := by
    ext a b
    have hx : ∀ {a}, τ a = x → τ x = a := fun {a} h => by rw [← h, hτ]
    have := hτ a
    have := hτ b
    have := hτ x
    simp only [hP, matchingMatrix, updateRowAndCol, Matrix.add_apply, Matrix.of_apply,
      BraidGroup.pairIndicator, Sym2.eq_iff, Pi.add_apply, Pi.single_apply]
    by_cases ha : a = x
    · subst ha
      simp [eq_comm]
      grind
    · by_cases hb : b = x
      · subst hb
        simp [ha]
        grind
      · simp [ha, hb, eq_comm]
        grind
  have h₂ : updateRowAndCol P x (Pi.single (τ x) 1) = P := by
    ext a b
    simp only [hP, matchingMatrix, updateRowAndCol, Matrix.of_apply, Pi.single_apply]
    grind [Function.Involutive]
  set D := updateRowAndCol P x (Pi.single q 1) with hD
  have hDs : D.IsSymm := isSymm_updateRowAndCol hPs x _
  have h₃ : updateRowAndCol D (τ x) 0 = D := by
    ext a b
    simp only [hD, hP, matchingMatrix, updateRowAndCol, Matrix.of_apply, Pi.single_apply,
      Pi.zero_apply]
    have := hne x
    have := hτ x
    have := hτ a
    have := hτ b
    grind
  have h₄ := hadd D hDs (τ x) 0 0
  rw [add_zero, h₃, eq_comm, add_eq_right] at h₄
  rw [h₁, hadd P hPs, h₂, ← hD, h₄, add_zero]

namespace BraidGroup

variable {n : ℕ}

/-- The IHX relation for the values of matchings. -/
theorem slotValue_matching_ihx (hF : RespectsWeight)
        {τ : Equiv.Perm (Fin n × Fin 3)} (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a)
    {u w : Fin n} {i j : Fin 3} (huw : u ≠ w) (he : τ (u, i) = (w, j))
    {c : Equiv.Perm (Fin n × Fin 3)}
    (hc : c = Equiv.swap (u, i + 1) (u, i + 2) * Equiv.swap (u, i + 2) (w, j + 1)) :
    matchingValue τ + matchingValue (c.permCongr τ) + matchingValue ((c * c).permCongr τ) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 :=
    ⟨n - 2, by have := u.isLt; have := w.isLt; have := Fin.val_ne_of_ne huw; omega⟩
  -- the boxes at `u` and `w` are the last two
  obtain ⟨ρ, hρu, hρw⟩ : ∃ ρ : Equiv.Perm (Fin (n + 2)),
      ρ (Fin.last (n + 1)) = u ∧ ρ (Fin.last n).castSucc = w := by
    set ρ₀ := Equiv.swap (Fin.last (n + 1)) u
    refine ⟨ρ₀ * Equiv.swap (Fin.last n).castSucc (ρ₀ w), ?_, by simp [ρ₀]⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm,
      Equiv.swap_apply_left]
    intro e
    apply huw
    calc u = ρ₀ (Fin.last (n + 1)) := (Equiv.swap_apply_left _ _).symm
      _ = ρ₀ (ρ₀ w) := by rw [e]
      _ = w := Equiv.swap_apply_self _ _ _
  set U : Fin (n + 2) × Fin 3 := (u, i)
  set W : Fin (n + 2) × Fin 3 := (w, j)
  have hUW : U ≠ W := fun e => huw (congrArg Prod.fst e)
  set K : Fin (n + 2) × Fin 3 := (w, j + 2)
  have hKU : K ≠ U := fun e => huw (congrArg Prod.fst e).symm
  have hKW : K ≠ W := fun e => by simpa [K, W] using congrArg Prod.snd e
  -- the positions of the slots
  let O := {s : Fin (n + 2) × Fin 3 // s ≠ U ∧ s ≠ W}
  set e := Fintype.equivFin O
  set m := Fintype.card O
  let E : Fin (n + 2) × Fin 3 → Fin (m + 2) := fun s =>
    if hU : s = U then Fin.last (m + 1) else if hW : s = W then (Fin.last m).castSucc
      else (e ⟨s, hU, hW⟩).castSucc.castSucc
  let f : Fin (m + 2) → Fin (n + 2) × Fin 3 :=
    Fin.snoc (Fin.snoc (fun a => (e.symm a).1) W) U
  have hfE : ∀ s, f (E s) = s := fun s => by
    simp only [E]
    split_ifs with hU hW <;> simp [f, *]
  have hEf : ∀ a, E (f a) = a := fun a => by
    induction a using Fin.lastCases with
    | last => simp [E, f]
    | cast a =>
      induction a using Fin.lastCases with
      | last => simp [E, f, hUW.symm]
      | cast a => simp [E, f, (e.symm a).2]
  set P := matchingMatrix τ with hP
  have hPs := isSymm_matchingMatrix hτ
  obtain ⟨β, hβ⟩ := exists_crossingCount_eq (n := m)
    fun z => -P (e.symm z.out.1).1 (e.symm z.out.2).1
  set ek : Fin m := e ⟨K, hKU, hKW⟩
  set γ := inclusion (Nat.le_add_right m 2) (β : BraidGroup m) * meridianRing ek with hγ
  set S : Matrix (Fin (n + 2) × Fin 3) (Fin (n + 2) × Fin 3) ℤ :=
    Matrix.of fun x y => pairIndicator s(x, y) K W with hS
  have hSs : S.IsSymm := IsSymm.ext fun x y => by simp [hS, Sym2.eq_swap (a := x)]
  have hcount : ∀ x y, x ≠ y → crossingCount γ f s(x, y) = 2 * (-P + S) x y := by
    intro x y hxy
    have hβ' : crossingCount (inclusion (Nat.le_add_right m 2) (β : BraidGroup m)) f s(x, y) =
        if x ≠ U ∧ x ≠ W ∧ y ≠ U ∧ y ≠ W then -(2 * P x y) else 0 := by
      rw [← inclusion_inclusion m.le_succ (m + 1).le_succ, crossingCount_inclusion,
        crossingCount_inclusion,
        show (f ∘ Fin.castSucc) ∘ Fin.castSucc = Subtype.val ∘ e.symm by funext a; simp [f]]
      split_ifs with h
      · obtain ⟨hxU, hxW, hyU, hyW⟩ := h
        set a := e ⟨x, hxU, hxW⟩ with ha
        set b := e ⟨y, hyU, hyW⟩ with hb
        rw [show s(x, y) = (s(a, b)).map (Subtype.val ∘ e.symm) by simp [ha, hb]]
        refine (crossingCount_comp (β : BraidGroup m) id
          (Subtype.val_injective.comp e.symm.injective) s(a, b)).trans ?_
        have hab : a ≠ b := fun h => hxy (congrArg Subtype.val (e.injective h))
        rw [hβ _ (by simpa using hab)]
        have hout : s((Quot.out s(a, b)).1, (Quot.out s(a, b)).2) = s(a, b) := Quot.out_eq _
        rcases Sym2.eq_iff.1 hout with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [h₁, h₂]; simp [ha, hb]
        · rw [h₁, h₂]; simp [ha, hb, hP, hPs.apply]
      · simp only [not_and_or, not_not] at h
        rcases h with rfl | rfl | rfl | rfl
        all_goals first
          | exact crossingCount_eq_zero_of_forall_ne _ _ (Sym2.mem_mk_left _ _)
              fun a h => (e.symm a).2.1 h
          | exact crossingCount_eq_zero_of_forall_ne _ _ (Sym2.mem_mk_left _ _)
              fun a h => (e.symm a).2.2 h
          | exact crossingCount_eq_zero_of_forall_ne _ _ (Sym2.mem_mk_right _ _)
              fun a h => (e.symm a).2.1 h
          | exact crossingCount_eq_zero_of_forall_ne _ _ (Sym2.mem_mk_right _ _)
              fun a h => (e.symm a).2.2 h
    have hperm : toPerm (inclusion (Nat.le_add_right m 2) (β : BraidGroup m)) = 1 :=
      toPerm_inclusion _ _ β.2
    rw [hγ, crossingCount_mul, hperm, Equiv.Perm.coe_one, Function.comp_id, hβ', meridianRing,
      crossingCount_coe_mul, crossingCount_coe_inv,
      crossingCount_band_labels (isBand_chosenBand (Fin.castSucc_ne_last _)),
      crossingCount_band_labels (isBand_chosenBand (by simp [Fin.ext_iff]; omega))]
    simp only [show f (Fin.castLE (Nat.le_add_right m 2) ek) = K by
        rw [show Fin.castLE (Nat.le_add_right m 2) ek = ek.castSucc.castSucc from rfl]
        simp [f, ek],
      show f (Fin.last m).castSucc = W by simp [f], show f (Fin.last (m + 1)) = U by simp [f]]
    have hUW' : τ W = U := by rw [show W = τ U from he.symm, hτ]
    simp only [hS, hP, matchingMatrix, pairIndicator, Matrix.add_apply, Matrix.neg_apply,
      Matrix.of_apply, Sym2.eq_iff]
    have := hτ x
    have := hτ y
    have : τ U = W := he
    grind
  -- the inverse of the linking matrix
  set M : Matrix (Fin (n + 2) × Fin 3) (Fin (n + 2) × Fin 3) ℤ := -P + S
  set M' : Matrix (Fin (n + 2) × Fin 3) (Fin (n + 2) × Fin 3) ℤ := -P - P * S * P
  have hPP : P * P = 1 := matchingMatrix_mul_self hτ
  have hPr : ∀ (A : Matrix (Fin (n + 2) × Fin 3) (Fin (n + 2) × Fin 3) ℤ) x y,
      (A * P) x y = A x (τ y) := fun A x y => by
    simp [hP, matchingMatrix, mul_apply, hτ.eq_iff]
  have hSPS : S * P * S = 0 := by
    ext x y
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hPr]
    simp only [hS, Matrix.of_apply, pairIndicator, Sym2.eq_iff]
    have := hne K
    have := hne W
    have := hτ K
    have : τ W = U := by rw [show W = τ U from he.symm, hτ]
    grind
  have hMM' : M * M' = 1 := by
    have : M * M' = P * P + (P * P) * (S * P) - S * P - S * P * S * P := by
      simp only [M, M']
      noncomm_ring
    rw [this, hPP, hSPS]
    simp
  have hMs : M.IsSymm := hPs.neg.add hSs
  have hMu : IsUnit M.det := by
    refine IsUnit.of_mul_eq_one M'.det ?_
    rw [← det_mul, hMM', det_one]
  have hinv : M⁻¹ = M' := inv_eq_right_inv hMM'
  -- each term
  have hterm : ∀ d : Equiv.Perm (Fin (n + 2) × Fin 3), d U = U → d W = W → d K = K →
      boxValue (fun a => M (f a) (f a)) γ (fun i k => E (d (i, k))) =
        matchingValue (d.symm.permCongr τ) := by
    intro d hdU hdW hdK
    have hlab : IsComponentLabelling γ f := by
      have hγp : γ ∈ pureBraidGroup (m + 2) :=
        mul_mem (inclusion_mem_pure _ β.2) (SetLike.coe_mem _)
      exact isComponentLabelling_of_injective ⟨γ, hγp⟩
        (Function.LeftInverse.injective hEf)
    rw [boxValue_eq_slotValue hF γ hlab (fun s => ⟨_, hfE s⟩) (fun s => E (d s))
      (fun i a b h => congrArg Prod.snd
        (d.injective ((Function.LeftInverse.injective hfE) h))) hMs hcount,
      slotValue_eq_schur hF hMs hMu Matrix.isSymm_zero, hinv]
    set B : Matrix (Fin (n + 2) × Fin 3) (Fin (n + 2) × Fin 3) ℤ :=
      legMatrix f fun s => E (d s)
    set π := d.symm.permCongr τ with hπ
    have hπ' : Function.Involutive π := fun s => by simp [hπ, hτ _]
    have hπne : ∀ a, π a ≠ a := fun a h => hne (d a) (by
      simpa [hπ, Equiv.permCongr_apply, Equiv.symm_apply_eq] using h)
    have hC : (0 : Matrix (Fin (n + 2) × Fin 3) (Fin (n + 2) × Fin 3) ℤ) - Bᵀ * M' * B =
        matchingMatrix π + Matrix.of fun a b => pairIndicator s(a, b) (π K) U := by
      have hPSP : ∀ a b, (P * S * P) a b = S (τ a) (τ b) := fun a b => by
        rw [hPr]
        simp [hP, matchingMatrix, mul_apply]
      ext a b
      rw [Matrix.sub_apply, Matrix.zero_apply, show (Bᵀ * M' * B) a b = M' (d a) (d b) by
        simp [B, legMatrix, hfE, mul_apply]]
      simp only [M', Matrix.sub_apply, Matrix.neg_apply, hPSP]
      simp only [Matrix.add_apply, hP, hS, matchingMatrix, Matrix.of_apply, pairIndicator,
          Sym2.eq_iff, hπ, Equiv.permCongr_apply,
        Equiv.symm_symm, Equiv.symm_apply_eq, hdK]
      have hW' : τ W = U := by rw [show W = τ U from he.symm, hτ]
      have hU' : d.symm U = U := by rw [Equiv.symm_apply_eq, hdU]
      have := fun z => (hτ.eq_iff : τ z = W ↔ z = τ W)
      have := fun z => (hτ.eq_iff : τ z = K ↔ z = τ K)
      grind
    rw [hC, matchingValue_eq_slotValue]
    refine apply_matchingMatrix_add_pair (g := fun C =>
      slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 C))
      (fun C hC => slotValue_row_add hF hC) hπ' hπne ?_ ?_
    · intro h
      have := congrArg d h
      rw [hdU] at this
      simp only [hπ, Equiv.permCongr_apply, Equiv.symm_symm, hdK, Equiv.apply_symm_apply] at this
      exact hKW (hτ.injective (this.symm.trans (by rw [show W = τ U from he.symm, hτ])))
    · rw [hπ' K]
      exact hKU.symm
  -- the boxes of the three terms
  set rest : Fin n → Fin 3 → Fin m := fun a k =>
    e ⟨(ρ a.castSucc.castSucc, k), fun h => (Fin.castSucc_ne_last _)
        (ρ.injective ((congrArg Prod.fst h).trans hρu.symm)),
      fun h => (Fin.castSucc_ne_last _) (Fin.castSucc_injective _
        (ρ.injective ((congrArg Prod.fst h).trans hρw.symm)))⟩
  set r : Fin (n + 2) → Fin 3 := Fin.snoc (Fin.snoc 0 (j + 1)) i
  have hboxes : ∀ d : Equiv.Perm (Fin (n + 2) × Fin 3),
      (∀ s, s ≠ (u, i + 1) → s ≠ (u, i + 2) → s ≠ (w, j + 1) → d s = s) →
      ∀ a b a' b' c', (a = (u, i + 2) ∧ b = (u, i + 1)) →
      ∀ (ha' : a' ≠ U ∧ a' ≠ W) (hb' : b' ≠ U ∧ b' ≠ W) (hc' : c' ≠ U ∧ c' ≠ W),
        d a = a' → d b = b' → d (w, j + 1) = c' →
        boxValue (fun a => M (f a) (f a)) γ
          (jacobiBoxes rest ek (e ⟨a', ha'⟩) (e ⟨b', hb'⟩) (e ⟨c', hc'⟩)) =
          matchingValue (d.symm.permCongr τ) := by
    rintro d hd a b a' b' c' ⟨rfl, rfl⟩ ha' hb' hc' rfl rfl rfl
    have hdU : d U = U := hd U (by simp [U]) (by simp [U]) fun h => huw (congrArg Prod.fst h)
    have hdW : d W = W := hd W (fun h => huw (congrArg Prod.fst h).symm)
      (fun h => huw (congrArg Prod.fst h).symm) (by simp [W])
    have hdK : d K = K := hd K (fun h => huw (congrArg Prod.fst h).symm)
      (fun h => huw (congrArg Prod.fst h).symm) (by simp [K])
    rw [← hterm d hdU hdW hdK, ← boxValue_turn hF _ γ (fun a k => E (d (a, k)))
      (fun a k k' h => congrArg Prod.snd (d.injective (Function.LeftInverse.injective hfE h))) ρ r]
    congr 1
    funext l k
    have hcast : ∀ {s} (hs : s ≠ U ∧ s ≠ W), E s =
        Fin.castLE (Nat.le_add_right m 2) (e ⟨s, hs⟩) := fun {s} hs => by
      simp only [E, dif_neg hs.1, dif_neg hs.2]
      rfl
    induction l using Fin.lastCases with
    | last =>
      simp only [jacobiBoxes, Fin.snoc_last, r, hρu]
      fin_cases k
      · simp [hdU, U, E]
      · rw [← hcast hb']; simp [add_comm]
      · rw [← hcast ha']; simp [add_comm]
    | cast l =>
      induction l using Fin.lastCases with
      | last =>
        simp only [jacobiBoxes, Fin.snoc_castSucc, Fin.snoc_last, r, hρw]
        fin_cases k
        · rw [← hcast hc']; simp
        · show _ = E (d (w, 1 + (j + 1)))
          rw [show (1 : Fin 3) + (j + 1) = j + 2 by omega, hdK, hcast ⟨hKU, hKW⟩]
          rfl
        · show _ = E (d (w, 2 + (j + 1)))
          rw [show (2 : Fin 3) + (j + 1) = j by omega, hdW]
          simp [E, W, hUW.symm]
      | cast l =>
        simp only [jacobiBoxes, Fin.snoc_castSucc, r, Pi.zero_apply, add_zero]
        have hne' : ∀ v, v ≠ l.castSucc.castSucc → ρ l.castSucc.castSucc ≠ ρ v :=
          fun v h h' => h (ρ.injective h').symm
        have h₁ : ρ l.castSucc.castSucc ≠ u := hρu ▸ hne' _ (Fin.castSucc_ne_last _).symm
        have h₂ : ρ l.castSucc.castSucc ≠ w := hρw ▸ hne' _ fun h =>
          (Fin.castSucc_ne_last l).symm (Fin.castSucc_injective _ h)
        rw [hd _ (by simp [h₁]) (by simp [h₁]) (by simp [h₂]),
          hcast ⟨by simp [U, h₁], by simp [W, h₂]⟩]
  have hφ : (fun a => M (f a) (f a)) = Fin.snoc (Fin.snoc (0 : Fin m → ℤ) 0) 0 := by
    funext a
    have : M (f a) (f a) = 0 := by
      simp only [M, hP, hS, matchingMatrix, Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply,
        pairIndicator, Sym2.eq_iff]
      have := hne (f a)
      grind
    rw [this]
    induction a using Fin.lastCases with
    | last => simp
    | cast a => induction a using Fin.lastCases <;> simp
  set U₁ : Fin (n + 2) × Fin 3 := (u, i + 1)
  set U₂ : Fin (n + 2) × Fin 3 := (u, i + 2)
  set W₁ : Fin (n + 2) × Fin 3 := (w, j + 1)
  have hU₁ : U₁ ≠ U ∧ U₁ ≠ W := ⟨by simp [U₁, U], by simp [U₁, W, huw]⟩
  have hU₂ : U₂ ≠ U ∧ U₂ ≠ W := ⟨by simp [U₂, U], by simp [U₂, W, huw]⟩
  have hW₁ : W₁ ≠ U ∧ W₁ ≠ W := ⟨by simp [W₁, U, huw.symm], by simp [W₁, W]⟩
  have h12 : U₁ ≠ U₂ := by simp [U₁, U₂]
  have h1W : U₁ ≠ W₁ := by simp [U₁, W₁, huw]
  have h2W : U₂ ≠ W₁ := by simp [U₂, W₁, huw]
  have hk : ∀ {s} (hs : s ≠ U ∧ s ≠ W), s ≠ K → ek ≠ e ⟨s, hs⟩ := fun hs h h' =>
    h (congrArg Subtype.val (e.injective h')).symm
  have hK₁ : U₁ ≠ K := by simp [U₁, K, huw]
  have hK₂ : U₂ ≠ K := by simp [U₂, K, huw]
  have hK₃ : W₁ ≠ K := by simp [W₁, K]
  have hc₁ : c U₂ = W₁ ∧ c W₁ = U₁ ∧ c U₁ = U₂ := by
    subst hc
    simp [U₁, U₂, W₁] at h12 h1W h2W ⊢
    grind
  have hfix : ∀ s, s ≠ U₁ → s ≠ U₂ → s ≠ W₁ → c.symm s = s := fun s h₁ h₂ h₃ => by
    rw [Equiv.symm_apply_eq, hc, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne h₂ h₃, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have key := boxValue_jacobi hF (hasRings m) 0 (β : BraidGroup m) rest
    (fun a => ⟨fun h => by simpa using congrArg (fun x : O => x.1.2) (e.injective h),
      fun h => by simpa using congrArg (fun x : O => x.1.2) (e.injective h)⟩)
    (k := ek) (a := e ⟨U₂, hU₂⟩) (b := e ⟨U₁, hU₁⟩) (c := e ⟨W₁, hW₁⟩)
    (hk hU₂ hK₂) (hk hU₁ hK₁) (hk hW₁ hK₃)
    (fun h => h12.symm (congrArg Subtype.val (e.injective h)))
    (fun h => h2W (congrArg Subtype.val (e.injective h)))
    (fun h => h1W (congrArg Subtype.val (e.injective h)))
  rw [← hφ, ← hγ,
    hboxes 1 (fun _ _ _ _ => rfl) U₂ U₁ _ _ _ ⟨rfl, rfl⟩ hU₂ hU₁ hW₁ rfl rfl rfl,
    hboxes c.symm hfix U₂ U₁ _ _ _ ⟨rfl, rfl⟩ hU₁ hW₁ hU₂
      (c.symm_apply_eq.2 hc₁.2.2.symm) (c.symm_apply_eq.2 hc₁.2.1.symm)
      (c.symm_apply_eq.2 hc₁.1.symm),
    hboxes (c.symm * c.symm)
      (fun s h₁ h₂ h₃ => by rw [Equiv.Perm.mul_apply, hfix s h₁ h₂ h₃, hfix s h₁ h₂ h₃])
      U₂ U₁ _ _ _ ⟨rfl, rfl⟩ hW₁ hU₂ hU₁
      (by rw [Equiv.Perm.mul_apply, c.symm_apply_eq.2 hc₁.2.2.symm, c.symm_apply_eq.2 hc₁.2.1.symm])
      (by rw [Equiv.Perm.mul_apply, c.symm_apply_eq.2 hc₁.2.1.symm, c.symm_apply_eq.2 hc₁.1.symm])
      (by rw [Equiv.Perm.mul_apply, c.symm_apply_eq.2 hc₁.1.symm,
        c.symm_apply_eq.2 hc₁.2.2.symm])] at key
  simpa [← Equiv.Perm.inv_def, _root_.mul_inv_rev] using key

end BraidGroup

end Canon
