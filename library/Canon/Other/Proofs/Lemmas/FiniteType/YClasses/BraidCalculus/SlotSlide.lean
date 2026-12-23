import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.LinkingSlide

/-!
# Slides of a slot over the strands of the block

A free slot of the overlap may be changed by the rows of the linking matrix of the strands beyond
the overlap, and by the combinations of these rows with any integer coefficients.

## Main results

* `Canon.BraidGroup.SurgeryValuation.IsSlotFree.exists_slide`: one slide.
* `Canon.BraidGroup.SurgeryValuation.IsSlotFree.exists_slides`: any combination of slides.
-/

noncomputable section

namespace Canon.BraidGroup

variable {n : ℕ}

/-- The crossings of a conjugate of a pure braid. -/
theorem crossingCount_conj_id (g : BraidGroup n) {β : BraidGroup n} (hβ : toPerm β = 1)
    (x y : Fin n) :
    crossingCount (g * β * g⁻¹) id s(toPerm g x, toPerm g y) = crossingCount β id s(x, y) := by
  rw [show g * β * g⁻¹ = g⁻¹⁻¹ * β * g⁻¹ by group, ← crossingCount_conj β g⁻¹ (f := id)
    (fun p => by simp [hβ]) s(x, y), ← crossingCount_comp (g⁻¹⁻¹ * β * g⁻¹) id
      (e := ⇑(toPerm g⁻¹)) (toPerm g⁻¹).injective s(toPerm g x, toPerm g y)]
  simp only [Sym2.map_mk, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Function.comp_id,
    Function.id_comp]

/-- The crossings of a pure braid between strands other than the last are those of the braid with
the last strand deleted. -/
theorem crossingCount_inclusion_mul_loop {X : BraidGroup n} (hX : toPerm X = 1)
    (u : FreeGroup (Fin n)) (x y : Fin n) :
    crossingCount (inclusion n.le_succ X * FreeGroup.lift (lastLoop n) u) id
        s(x.castSucc, y.castSucc) = crossingCount X id s(x, y) := by
  rw [crossingCount_mul_of_pure (toPerm_inclusion _ X hX), (crossingCount_lift_lastLoop u).2,
    add_zero, crossingCount_inclusion, Function.id_comp]
  exact crossingCount_comp X id (Fin.castSucc_injective n) s(x, y)

/-- The crossings of the last strand of a pure braid are given by its loop. -/
theorem crossingCount_inclusion_mul_loop_last {X : BraidGroup n} (hX : toPerm X = 1)
    (u : FreeGroup (Fin n)) (x : Fin n) :
    crossingCount (inclusion n.le_succ X * FreeGroup.lift (lastLoop n) u) id
        s(Fin.last n, x.castSucc) = 2 * (loopExponent u).toAdd x := by
  rw [crossingCount_mul_of_pure (toPerm_inclusion _ X hX), (crossingCount_lift_lastLoop u).1,
    crossingCount_inclusion_last, zero_add]

/-- The passage of a late position to the last lies above every earlier one. -/
theorem toLast_mem_upperSubgroup {j d : ℕ} (hd : d ≤ j) :
    toLast n j ∈ upperSubgroup (n + 1) d := by
  rcases le_or_gt n j with h | h
  · rw [toLast_of_le _ h]
    exact one_mem _
  · rw [toLast_succ _ h, natGen_of_lt (show j < n + 1 - 1 by omega)]
    exact mul_mem (toLast_mem_upperSubgroup (hd.trans j.le_succ))
      (Subgroup.subset_closure ⟨_, hd, rfl⟩)
termination_by n - j

namespace SurgeryValuation.IsSlotFree

variable {K : ℕ} {Q : Type*} [CommMonoidWithZero Q] {V : SurgeryValuation K Q} {m r : ℕ}
  {R : BraidGroup (m + r)} {ψ : Fin m → ℤ}

variable (hE : V.IsSlotFree R ψ) (hR : toPerm R = 1)

include hE

/-- Loops of a slot with equal exponent sums give values that differ by a unit. -/
theorem associated_mul (h : r ≤ n + 1) (i : Fin (n + 1)) (hi : (i : ℕ) < r)
    {W : BraidGroup (n + 1)} (hW : toPerm W = 1) {z z' : FreeGroup (Fin n)}
    (he : (loopExponent z).toAdd = (loopExponent z').toAdd) (φ : Fin (n + 1) → ℤ) :
    Associated (V.blockVal R ψ h (W * strandLoop i z) φ)
      (V.blockVal R ψ h (W * strandLoop i z') φ) := by
  have := hE h i hi (W * strandLoop i z') (by simp [hW, toPerm_strandLoop]) (z'⁻¹ * z)
    (by rw [map_mul, map_inv, Multiplicative.toAdd.injective he, inv_mul_cancel]) φ
  rwa [mul_assoc, ← map_mul, mul_inv_cancel_left] at this

include hR

/-- A slot slides over a strand beyond the overlap: it gains the linking numbers of that strand,
and the number of that strand with it. -/
theorem exists_slide (h : r ≤ n + 1) (i : Fin (n + 1)) (hi : (i : ℕ) < r) (a : Fin n)
    (ha : r ≤ (i.succAbove a : ℕ)) {W : BraidGroup (n + 1)} (hW : toPerm W = 1)
    (φ : Fin (n + 1) → ℤ) :
    ∃ z : FreeGroup (Fin n),
      (∀ b, 2 * (loopExponent z).toAdd b = if b = a then 2 * φ (i.succAbove a)
        else crossingCount W id s(i.succAbove a, i.succAbove b)) ∧
      Associated
        (V.blockVal R ψ h (W * strandLoop i z) (Function.update φ i
          (φ i + φ (i.succAbove a) + crossingCount W id s(i, i.succAbove a))))
        (V.blockVal R ψ h W φ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := a.2; omega⟩
  have hk : r ≤ k + 1 := by have := (i.succAbove a).2; omega
  obtain ⟨i, rfl⟩ : ∃ i' : Fin (k + 1), i = i'.castSucc := ⟨⟨i, by omega⟩, rfl⟩
  have hra : r - 1 ≤ (a : ℕ) := by
    rcases lt_or_ge (a.castSucc : Fin (k + 2)) i.castSucc with hlt | hge
    · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at ha
      simp at ha
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.val_succ] at ha
      omega
  set t := toLast (k + 1) i.castSucc with ht
  set g := toLast k a with hg
  set G := inclusion (k + 1).le_succ g with hG
  have hti : toPerm t i.castSucc = Fin.last (k + 1) := toPerm_toLast _ _
  have hts : ∀ b, toPerm t (i.castSucc.succAbove b) = b.castSucc := toPerm_toLast_succAbove _
  have hga : toPerm g a = Fin.last k := toPerm_toLast _ _
  have hGb : ∀ b, toPerm G b.castSucc = (toPerm g b).castSucc := toPerm_inclusion_castSucc _ g
  have hGl : toPerm G (Fin.last (k + 1)) = Fin.last (k + 1) := toPerm_inclusion_last _ g
  -- the slot last, the strand to slide over before it
  have hβ : toPerm (t * W * t⁻¹) = 1 := by simp [hW]
  obtain ⟨X, z₁, hX⟩ := exists_eq_inclusion_mul_loop (g := t * W * t⁻¹) (by rw [hβ]; rfl)
  have hXp : toPerm X = 1 := toPerm_eq_one_of_inclusion_mul_loop (by rw [← hX]; exact hβ)
  have hX' : toPerm (g * X * g⁻¹) = 1 := by simp [hXp]
  obtain ⟨Y, u, hY⟩ := exists_eq_inclusion_mul_loop (g := g * X * g⁻¹) (by rw [hX']; rfl)
  have hYp : toPerm Y = 1 := toPerm_eq_one_of_inclusion_mul_loop (by rw [← hY]; exact hX')
  set fa := φ (i.castSucc.succAbove a) with hfa
  set z := loopAction g⁻¹ (loopWord (Fin.snoc (loopExponent u).toAdd fa)) with hz
  have hgz : loopAction g z = loopWord (Fin.snoc (loopExponent u).toAdd fa) := by
    rw [hz, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  have hW' : ∀ x y, crossingCount W id s(x, y) =
      crossingCount (t * W * t⁻¹) id s(toPerm t x, toPerm t y) := fun x y =>
    (crossingCount_conj_id t hW x y).symm
  refine ⟨z, fun b => ?_, ?_⟩
  · rw [← loopExponent_loopAction g z b, hgz, loopExponent_loopWord]
    rcases eq_or_ne b a with rfl | hb
    · rw [if_pos rfl, hga, Fin.snoc_last]
    · obtain ⟨b', hb'⟩ := Fin.exists_castSucc_eq.2
        (show toPerm g b ≠ Fin.last k from fun e => hb ((toPerm g).injective (e.trans hga.symm)))
      rw [if_neg hb, hW', hts, hts, hX, crossingCount_inclusion_mul_loop hXp,
        ← crossingCount_conj_id g hXp, hga, ← hb', hY, crossingCount_inclusion_mul_loop_last hYp,
        Fin.snoc_castSucc]
  have hl : crossingCount W id s(i.castSucc, i.castSucc.succAbove a) =
      2 * (loopExponent (loopAction g z₁)).toAdd (Fin.last k) := by
    rw [hW', hti, hts, hX, crossingCount_inclusion_mul_loop_last hXp, ← hga,
      loopExponent_loopAction]
  have hmem : g⁻¹ ∈ upperSubgroup (k + 1) (r - 1) :=
    inv_mem (toLast_mem_upperSubgroup hra)
  set φ₂ := φ ∘ toPerm t⁻¹ ∘ toPerm G⁻¹ with hφ₂
  have key := hE.associated_slide hR hk i hi hYp u
    (z := loopAction g z₁) (z' := loopAction g (z₁ * z)) (Fin.init (Fin.init φ₂)) fa (φ i.castSucc)
    (by rw [map_mul (loopAction g), map_mul, toAdd_mul, hgz, loopExponent_loopWord])
  rw [← hl] at key
  have hframe : ∀ v : ℤ, Function.update φ i.castSucc v ∘ toPerm t⁻¹ ∘ toPerm G⁻¹ =
      Fin.snoc (Fin.snoc (Fin.init (Fin.init φ₂)) fa) v := by
    intro v
    funext p
    obtain ⟨q, rfl⟩ := (toPerm G).surjective p
    obtain ⟨x, rfl⟩ := (toPerm t).surjective q
    simp only [Function.comp_apply, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    induction x using Fin.succAboveCases i.castSucc with
    | x => rw [hti, hGl, Function.update_self, Fin.snoc_last]
    | p b =>
      rw [Function.update_of_ne (Fin.succAbove_ne _ _), hts, hGb, Fin.snoc_castSucc]
      rcases eq_or_ne b a with rfl | hb
      · rw [hga, Fin.snoc_last]
      · obtain ⟨b', hb'⟩ := Fin.exists_castSucc_eq.2
          (show toPerm g b ≠ Fin.last k from fun e => hb ((toPerm g).injective (e.trans hga.symm)))
        rw [← hb', Fin.snoc_castSucc, Fin.init, Fin.init, hb', ← hGb, hφ₂]
        simp only [Function.comp_apply, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        rw [← hts b, Equiv.symm_apply_apply]
  have hslot : ∀ (W' : BraidGroup (k + 2)) (v : ℤ) (w : FreeGroup (Fin (k + 1))),
      t * W' * t⁻¹ = inclusion (k + 1).le_succ X * FreeGroup.lift (lastLoop (k + 1)) w →
      V.blockVal R ψ h W' (Function.update φ i.castSucc v) =
        V.slotVal R ψ h i.castSucc
          (inclusion (k + 1).le_succ (inclusion k.le_succ Y * FreeGroup.lift (lastLoop k) u) *
            FreeGroup.lift (lastLoop (k + 1)) (loopAction g w))
          (Fin.snoc (Fin.snoc (Fin.init (Fin.init φ₂)) fa) v) := by
    intro W' v w hw
    rw [V.blockVal_eq_slotVal h i.castSucc, ← ht, hw, ← hframe, ← hY,
      ← V.slotVal_conj h i.castSucc hi hmem _ (Function.update φ i.castSucc v ∘ toPerm t⁻¹),
      map_mul, map_mul, map_inv, inclusion_conj, ← hG]
    congr 1
    group
  rw [hslot _ _ (z₁ * z) (by
      rw [strandLoop_apply, ← ht, map_mul, show t * (W * (t⁻¹ *
        FreeGroup.lift (lastLoop (k + 1)) z * t)) * t⁻¹ =
          t * W * t⁻¹ * FreeGroup.lift (lastLoop (k + 1)) z by group, hX, mul_assoc]),
    ← Function.update_eq_self i.castSucc φ, hslot _ _ z₁ hX, Function.update_eq_self]
  exact key

/-- A slot slides over the strands beyond the overlap any number of times, backwards or
forwards. -/
theorem exists_slides (h : r ≤ n + 1) (i : Fin (n + 1)) (hi : (i : ℕ) < r) (y : Fin n → ℤ)
    (hy : ∀ a, y a ≠ 0 → r ≤ (i.succAbove a : ℕ)) {W : BraidGroup (n + 1)} (hW : toPerm W = 1)
    (φ : Fin (n + 1) → ℤ) :
    ∃ (z : FreeGroup (Fin n)) (v : ℤ),
      (∀ b, 2 * (loopExponent z).toAdd b = ∑ a, y a * if b = a then 2 * φ (i.succAbove a)
        else crossingCount W id s(i.succAbove a, i.succAbove b)) ∧
      Associated (V.blockVal R ψ h (W * strandLoop i z) (Function.update φ i v))
        (V.blockVal R ψ h W φ) := by
  -- the data that slides do not change
  let M : BraidGroup (n + 1) → (Fin (n + 1) → ℤ) → Fin n → Fin n → ℤ := fun W φ a b =>
    if b = a then 2 * φ (i.succAbove a) else crossingCount W id s(i.succAbove a, i.succAbove b)
  have hM : ∀ (W : BraidGroup (n + 1)), toPerm W = 1 → ∀ (φ : Fin (n + 1) → ℤ) z v,
      M (W * strandLoop i z) (Function.update φ i v) = M W φ := fun W hW φ z v => by
    funext a b
    simp only [M, crossingCount_mul_of_pure hW, (crossingCount_strandLoop i z).2, add_zero,
      Function.update_of_ne (Fin.succAbove_ne i a)]
  let P : (Fin n → ℤ) → Prop := fun y => ∀ (W : BraidGroup (n + 1)), toPerm W = 1 → ∀ φ,
    ∃ (z : FreeGroup (Fin n)) (v : ℤ),
      (∀ b, 2 * (loopExponent z).toAdd b = ∑ a, y a * M W φ a b) ∧
      Associated (V.blockVal R ψ h (W * strandLoop i z) (Function.update φ i v))
        (V.blockVal R ψ h W φ)
  suffices hP : P y from hP W hW φ
  have hzero : P 0 := fun W _ φ => ⟨1, φ i, fun b => by simp, by simp⟩
  have hadd : ∀ y y', P y → P y' → P (y + y') := fun y y' h₁ h₂ W hW φ => by
    obtain ⟨z, v, hz, ha⟩ := h₁ W hW φ
    obtain ⟨z', v', hz', ha'⟩ := h₂ (W * strandLoop i z) (by simp [hW, toPerm_strandLoop])
      (Function.update φ i v)
    refine ⟨z * z', v', fun b => ?_, ?_⟩
    · rw [map_mul, toAdd_mul, Pi.add_apply, mul_add, hz, hz', hM W hW, ← Finset.sum_add_distrib]
      simp only [Pi.add_apply, add_mul]
    · rw [map_mul, ← mul_assoc]
      rw [Function.update_idem] at ha'
      exact ha'.trans ha
  have hsingle : ∀ a, r ≤ (i.succAbove a : ℕ) → P (Pi.single a 1) ∧ P (Pi.single a (-1)) := by
    intro a ha
    have hsum : ∀ (c : ℤ) W φ b, ∑ a', (Pi.single a c : Fin n → ℤ) a' * M W φ a' b =
        c * M W φ a b := fun c W φ b => by
      rw [Finset.sum_eq_single a (fun a' _ ne => by simp [ne]) (by simp)]
      simp
    constructor
    · intro W hW φ
      obtain ⟨z, hz, hz'⟩ := hE.exists_slide hR h i hi a ha hW φ
      exact ⟨z, _, fun b => by rw [hsum, one_mul]; exact hz b, hz'⟩
    · intro W hW φ
      obtain ⟨z₀, hz₀, -⟩ := hE.exists_slide hR h i hi a ha hW φ
      have hW' : toPerm (W * strandLoop i z₀⁻¹) = 1 := by simp [hW, toPerm_strandLoop]
      set W' := W * strandLoop i z₀⁻¹ with hW'def
      set v := φ i - φ (i.succAbove a) - crossingCount W' id s(i, i.succAbove a) with hv
      obtain ⟨z, hz, hz'⟩ := hE.exists_slide hR h i hi a ha hW' (Function.update φ i v)
      refine ⟨z₀⁻¹, v, fun b => ?_, ?_⟩
      · rw [hsum, map_inv, toAdd_inv, Pi.neg_apply]
        linarith [hz₀ b]
      have hne := Function.update_of_ne (Fin.succAbove_ne i a) v φ
      rw [Function.update_idem, Function.update_self, hne,
        show v + φ (i.succAbove a) + crossingCount W' id s(i, i.succAbove a) = φ i by
          rw [hv]; ring, Function.update_eq_self] at hz'
      have he : (loopExponent z₀).toAdd = (loopExponent z).toAdd := funext fun b => by
        have := hz b
        rw [show (if b = a then 2 * Function.update φ i v (i.succAbove a) else
            crossingCount W' id s(i.succAbove a, i.succAbove b)) = M W φ a b from
          congrFun (congrFun (hM W hW φ z₀⁻¹ v) a) b] at this
        linarith [hz₀ b]
      have hcancel := (hE.associated_mul h i hi hW' he φ).trans hz'
      rw [hW'def, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at hcancel
      exact hcancel.symm
  have hint : ∀ (a : Fin n), r ≤ (i.succAbove a : ℕ) → ∀ c : ℤ, P (Pi.single a c) := by
    intro a ha c
    induction c using Int.induction_on with
    | zero => simpa using hzero
    | succ c ih => rw [Pi.single_add]; exact hadd _ _ ih (hsingle a ha).1
    | pred c ih => rw [sub_eq_add_neg, Pi.single_add]; exact hadd _ _ ih (hsingle a ha).2
  rw [← Finset.univ_sum_single y]
  refine Finset.sum_induction _ P hadd hzero fun a _ => ?_
  by_cases h0 : y a = 0
  · simpa [h0] using hzero
  · exact hint a (hy a h0) _

end SurgeryValuation.IsSlotFree

end Canon.BraidGroup

end
