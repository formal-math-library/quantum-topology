import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.TreeSubgroup
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Linking
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPair

/-!
# Loops of one strand of a pure braid

Every pure braid is a pure braid on the other strands times a loop of a chosen strand, and the
loops of a strand are described to first order by their exponent sums, which count how often the
strand links each of the others.

## Main definitions

* `Canon.BraidGroup.loopExponent`: the exponent sums of a word in the loops.
* `Canon.BraidGroup.strandLoop`: the loops of the strand at any position.

## Main results

* `Canon.BraidGroup.conj_strandLoop`: conjugation by pure braids keeps the exponent sums.
* `Canon.BraidGroup.crossingCount_strandLoop`: they count the crossings of the strand.
-/

noncomputable section

namespace Canon.BraidGroup

variable {m n : ℕ}

/-- The exponent sums of the generators in a word. -/
def loopExponent : FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)

@[simp]
theorem loopExponent_of (i : Fin n) :
    (loopExponent (FreeGroup.of i)).toAdd = Pi.single i 1 := by
  simp [loopExponent]

/-- The word with given exponents, one power for each generator in turn. -/
def loopWord (l : Fin n → ℤ) : FreeGroup (Fin n) :=
  (List.ofFn fun i => FreeGroup.of i ^ l i).prod

@[simp]
theorem loopExponent_loopWord (l : Fin n → ℤ) : (loopExponent (loopWord l)).toAdd = l := by
  rw [loopWord, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- A word has the exponent sums of another moved by the permutation of a braid that acts on it. -/
theorem loopExponent_loopAction (g : BraidGroup n) (u : FreeGroup (Fin n)) (i : Fin n) :
    (loopExponent (loopAction g u)).toAdd (toPerm g i) = (loopExponent u).toAdd i := by
  have key : ∀ (j : Fin (n - 1)) (u : FreeGroup (Fin n)) (i : Fin n),
      (loopExponent (loopAction (σ j) u)).toAdd (toPerm (σ j) i) =
        (loopExponent u).toAdd i := by
    intro j u i
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of k =>
      rw [loopAction_σ_of, toPerm_σ]
      have hne := left_ne_right j
      rcases eq_or_ne k (left j) with rfl | h₁
      · rw [artinImageInv_left]
        rcases eq_or_ne i (left j) with rfl | h <;> rcases eq_or_ne i (right j) with rfl | h' <;>
          simp_all [Equiv.swap_apply_def, eq_comm]
      rcases eq_or_ne k (right j) with rfl | h₂
      · rw [artinImageInv_right]
        rcases eq_or_ne i (left j) with rfl | h <;> rcases eq_or_ne i (right j) with rfl | h' <;>
          simp_all [Equiv.swap_apply_def, eq_comm]
      · rw [artinImageInv_of_ne j h₁ h₂]
        rcases eq_or_ne i (left j) with rfl | h <;> rcases eq_or_ne i (right j) with rfl | h' <;>
          simp_all [Equiv.swap_apply_def, eq_comm]
    | inv_of k ih => simp only [map_inv, toAdd_inv, Pi.neg_apply, ih]
    | mul x y hx hy => simp only [map_mul, toAdd_mul, Pi.add_apply, hx, hy]
  induction g using induction_on generalizing u i with
  | one => simp
  | σ_mul j g ih => simp only [map_mul, MulAut.mul_apply, Equiv.Perm.mul_apply, key, ih]
  | inv_σ_mul j g ih =>
    rw [map_mul, map_mul, map_inv, map_inv, MulAut.mul_apply, Equiv.Perm.mul_apply, ← ih u i,
      ← key j _ ((toPerm (σ j))⁻¹ (toPerm g i))]
    simp

/-- Pure braids keep the exponent sums. -/
theorem loopExponent_loopAction_of_pure {g : BraidGroup n} (hg : toPerm g = 1)
    (u : FreeGroup (Fin n)) : loopExponent (loopAction g u) = loopExponent u :=
  Multiplicative.toAdd.injective (funext fun i => by
    simpa [hg] using loopExponent_loopAction g u i)

theorem loopExponent_map_castSucc (u : FreeGroup (Fin n)) :
    (loopExponent (FreeGroup.map Fin.castSucc u)).toAdd = Fin.snoc (loopExponent u).toAdd 0 := by
  funext j
  induction u using FreeGroup.induction_on with
  | C1 => induction j using Fin.lastCases <;> simp
  | of k => induction j using Fin.lastCases <;> simp [Pi.single_apply]
  | inv_of k ih => induction j using Fin.lastCases <;> simp_all [Pi.single_apply]
  | mul x y hx hy => induction j using Fin.lastCases <;> simp_all

/-- A loop of the last strand passes a braid of the others. -/
theorem lift_lastLoop_mul_inclusion (u : FreeGroup (Fin n)) (g : BraidGroup n) :
    FreeGroup.lift (lastLoop n) u * inclusion n.le_succ g =
      inclusion n.le_succ g * FreeGroup.lift (lastLoop n) (loopAction g⁻¹ u) := by
  rw [inclusion_conj, map_inv]
  group

/-- A braid that fixes the last position is one on the others times a loop of the last strand. -/
theorem exists_eq_inclusion_mul_loop {g : BraidGroup (n + 1)}
    (hg : toPerm g (Fin.last n) = Fin.last n) : ∃ (b : BraidGroup n) (u : FreeGroup (Fin n)),
    g = inclusion n.le_succ b * FreeGroup.lift (lastLoop n) u := by
  obtain ⟨h, rfl⟩ := exists_ofCombed_of_fixes_last n hg
  refine ⟨h.right, loopAction h.right⁻¹ h.left, ?_⟩
  rw [← lift_lastLoop_mul_inclusion, ← ofCombed_inl, ← ofCombed_inr, ← map_mul,
    SemidirectProduct.inl_left_mul_inr_right]

/-- The part on the other strands of a pure braid is pure. -/
theorem toPerm_eq_one_of_inclusion_mul_loop {b : BraidGroup n} {u : FreeGroup (Fin n)}
    (h : toPerm (inclusion n.le_succ b * FreeGroup.lift (lastLoop n) u) = 1) : toPerm b = 1 := by
  rw [map_mul, toPerm_lift_lastLoop, mul_one] at h
  refine Equiv.ext fun j => Fin.castSucc_injective _ ?_
  rw [← toPerm_inclusion_castSucc, h]
  rfl

/-- A longer passage to the last position ends with the crossing of the last two. -/
theorem toLast_succ_left {j : ℕ} (hj : j ≤ n) :
    toLast (n + 1) j = natGen (n + 2) n * inclusion (n + 1).le_succ (toLast n j) := by
  rcases eq_or_lt_of_le hj with rfl | h
  · rw [toLast_succ _ (Nat.lt_succ_self j), toLast_of_le _ le_rfl, toLast_of_le _ le_rfl]
    simp
  · rw [toLast_succ _ (show j < n + 1 by omega), toLast_succ_left (j := j + 1) h,
      toLast_succ _ h, map_mul, inclusion_natGen _ (show j < n + 1 - 1 by omega), mul_assoc]
termination_by n - j

/-- The crossing of the last two strands carries loops of the one to loops of the other. -/
theorem lift_lastLoop_map_castSucc (u : FreeGroup (Fin n)) :
    FreeGroup.lift (lastLoop (n + 1)) (FreeGroup.map Fin.castSucc u) =
      natGen (n + 2) n * inclusion (n + 1).le_succ (FreeGroup.lift (lastLoop n) u) *
        (natGen (n + 2) n)⁻¹ := by
  refine DFunLike.congr_fun (f := (FreeGroup.lift (lastLoop (n + 1))).comp
    (FreeGroup.map Fin.castSucc)) (g := (MulAut.conj (natGen (n + 2) n)).toMonoidHom.comp
      ((inclusion (n + 1).le_succ).comp (FreeGroup.lift (lastLoop n))))
    (FreeGroup.ext_hom _ _ fun i => ?_) u
  simp [lastLoop_castSucc]

/-- After the crossing of the last two strands an outer loop lies off the last strand, up to a
conjugation by a full twist. -/
theorem conj_outerLoop (u : FreeGroup (Fin n)) : ∃ z : FreeGroup (Fin (n + 1)),
    natGen (n + 2) n * outerLoop n u * (natGen (n + 2) n)⁻¹ =
        inclusion (n + 1).le_succ (FreeGroup.lift (lastLoop n) u) *
          FreeGroup.lift (lastLoop (n + 1)) z ∧
      (loopExponent z).toAdd = 0 := by
  set L := FreeGroup.lift (lastLoop n) u
  set x := FreeGroup.of (Fin.last n)
  refine ⟨loopAction L⁻¹ x * x⁻¹, ?_, ?_⟩
  · have hx : FreeGroup.lift (lastLoop (n + 1)) x = natGen (n + 2) n ^ 2 := by
      rw [FreeGroup.lift_apply_of, lastLoop_of_succ_eq (by simp)]
      rfl
    rw [map_mul, ← mul_assoc, ← lift_lastLoop_mul_inclusion, map_inv, hx, outerLoop_eq_lift,
      lift_lastLoop_map_castSucc, pow_two]
    simp only [L]
    group
  · rw [map_mul, loopExponent_loopAction_of_pure (by rw [map_inv, toPerm_lift_lastLoop]; simp),
      map_inv, mul_inv_cancel, toAdd_one]

/-- After the crossing of the last two strands a pair loop is a loop off the last strand and one
of the last strand with the same exponent sums. -/
theorem conj_pairLoop (u : FreeGroup (Fin n)) : ∃ z : FreeGroup (Fin (n + 1)),
    natGen (n + 2) n * pairLoop n u * (natGen (n + 2) n)⁻¹ =
        inclusion (n + 1).le_succ (FreeGroup.lift (lastLoop n) u) *
          FreeGroup.lift (lastLoop (n + 1)) z ∧
      (loopExponent z).toAdd = Fin.snoc (loopExponent u).toAdd 0 := by
  set s := natGen (n + 2) n
  induction u using FreeGroup.induction_on with
  | C1 => exact ⟨1, by simp, by funext j; induction j using Fin.lastCases <;> simp⟩
  | of i =>
    obtain ⟨z, hz, he⟩ := conj_outerLoop (FreeGroup.of i)
    refine ⟨loopAction (FreeGroup.lift (lastLoop n) (FreeGroup.of i))⁻¹
      (FreeGroup.of i.castSucc) * z, ?_, ?_⟩
    · rw [map_mul (FreeGroup.lift (lastLoop (n + 1))), ← mul_assoc (inclusion _ _),
        ← lift_lastLoop_mul_inclusion, mul_assoc _ (inclusion _ _), ← hz, pairLoop_of,
        outerLoop_of, FreeGroup.lift_apply_of]
      conv_rhs => rw [lastLoop_castSucc]
      rw [lastLoop_castSucc]
      simp only [s]
      group
    · rw [map_mul, toAdd_mul, loopExponent_loopAction_of_pure
        (by rw [map_inv, toPerm_lift_lastLoop]; simp), he, add_zero,
        ← FreeGroup.map.of, loopExponent_map_castSucc]
  | inv_of i ih =>
    obtain ⟨z, hz, he⟩ := ih
    refine ⟨loopAction (FreeGroup.lift (lastLoop n) (FreeGroup.of i)) z⁻¹, ?_, ?_⟩
    · rw [map_inv (FreeGroup.lift (lastLoop n)), map_inv (inclusion (n + 1).le_succ),
        inclusion_conj, map_inv (pairLoop n),
        map_inv (FreeGroup.lift (lastLoop (n + 1))),
        show s * (pairLoop n (FreeGroup.of i))⁻¹ * s⁻¹ =
          (s * pairLoop n (FreeGroup.of i) * s⁻¹)⁻¹ by group, hz]
      group
    · rw [loopExponent_loopAction_of_pure (toPerm_lift_lastLoop _), map_inv, toAdd_inv, he]
      funext j
      induction j using Fin.lastCases <;> simp
  | mul x y hx hy =>
    obtain ⟨z, hz, he⟩ := hx
    obtain ⟨z', hz', he'⟩ := hy
    refine ⟨loopAction (FreeGroup.lift (lastLoop n) y)⁻¹ z * z', ?_, ?_⟩
    · rw [map_mul (FreeGroup.lift (lastLoop n)), map_mul (inclusion (n + 1).le_succ),
        map_mul (pairLoop n), map_mul (FreeGroup.lift (lastLoop (n + 1))),
        mul_assoc (inclusion _ _) (inclusion _ _), ← mul_assoc (inclusion _ (FreeGroup.lift _ y)),
        ← lift_lastLoop_mul_inclusion,
        show s * (pairLoop n x * pairLoop n y) * s⁻¹ =
          (s * pairLoop n x * s⁻¹) * (s * pairLoop n y * s⁻¹) by group, hz, hz']
      group
    · rw [map_mul, toAdd_mul, loopExponent_loopAction_of_pure
        (by rw [map_inv, toPerm_lift_lastLoop]; simp), he, he']
      funext j
      induction j using Fin.lastCases <;> simp

/-- The loops of the strand at position `i` around the others, numbered in their order. -/
def strandLoop (i : Fin (n + 1)) : FreeGroup (Fin n) →* BraidGroup (n + 1) :=
  (MulAut.conj (toLast n i)⁻¹).toMonoidHom.comp (FreeGroup.lift (lastLoop n))

theorem strandLoop_apply (i : Fin (n + 1)) (z : FreeGroup (Fin n)) :
    strandLoop i z = (toLast n i)⁻¹ * FreeGroup.lift (lastLoop n) z * toLast n i := by
  simp [strandLoop]

theorem toPerm_strandLoop (i : Fin (n + 1)) (z : FreeGroup (Fin n)) :
    toPerm (strandLoop i z) = 1 := by
  simp [strandLoop_apply, toPerm_lift_lastLoop]

/-- The passage to the last position moves the others down in their order. -/
theorem toPerm_toLast_succAbove :
    ∀ {n : ℕ} (i : Fin (n + 1)) (j : Fin n), toPerm (toLast n i) (i.succAbove j) = j.castSucc
  | 0, _, j => j.elim0
  | n + 1, i, j => by
    induction i using Fin.lastCases with
    | last => simp [toLast_of_le, Fin.succAbove_last]
    | cast i =>
      rw [Fin.val_castSucc, toLast_succ_left (Nat.le_of_lt_succ i.2), map_mul,
        Equiv.Perm.mul_apply, toPerm_natGen _ (Nat.lt_succ_self n)]
      induction j using Fin.lastCases with
      | last =>
        rw [show i.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega), Fin.succ_last],
          toPerm_inclusion_last]
        exact (Equiv.swap_apply_right _ _).trans (Fin.ext rfl)
      | cast j =>
        rw [Fin.castSucc_succAbove_castSucc, toPerm_inclusion_castSucc,
          toPerm_toLast_succAbove i j]
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> simp [Fin.ext_iff] <;> omega

/-- A strand loop among the first strands. -/
theorem strandLoop_castSucc (i : Fin (n + 1)) (z : FreeGroup (Fin n)) :
    strandLoop i.castSucc (FreeGroup.map Fin.castSucc z) =
      inclusion (n + 1).le_succ (strandLoop i z) := by
  rw [strandLoop_apply, strandLoop_apply, Fin.val_castSucc,
    toLast_succ_left (Nat.le_of_lt_succ i.2), lift_lastLoop_map_castSucc, map_mul, map_mul, map_inv]
  group

/-- Conjugation by a pure braid keeps the exponent sums of a strand loop. -/
theorem conj_strandLoop (i : Fin (n + 1)) {b : BraidGroup (n + 1)} (hb : toPerm b = 1)
    (z : FreeGroup (Fin n)) :
    ∃ z', b * strandLoop i z * b⁻¹ = strandLoop i z' ∧ loopExponent z' = loopExponent z := by
  set t := toLast n i
  have hb' : toPerm (t * b * t⁻¹) = 1 := by simp [hb]
  obtain ⟨X, u, hXu⟩ := exists_eq_inclusion_mul_loop (g := t * b * t⁻¹) (by rw [hb']; rfl)
  have hX : toPerm X = 1 := toPerm_eq_one_of_inclusion_mul_loop (by rw [← hXu]; exact hb')
  refine ⟨loopAction X (u * z * u⁻¹), ?_, ?_⟩
  · rw [strandLoop_apply, strandLoop_apply, inclusion_conj,
      show b = t⁻¹ * (t * b * t⁻¹) * t by group, hXu, map_mul (FreeGroup.lift (lastLoop n)),
      map_mul (FreeGroup.lift (lastLoop n)), map_inv (FreeGroup.lift (lastLoop n))]
    simp only [t]
    group
  · rw [loopExponent_loopAction_of_pure hX, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- Pure factors add their crossings. -/
theorem crossingCount_mul_of_pure {κ : Type*} {a : BraidGroup n} (ha : toPerm a = 1)
    (b : BraidGroup n) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (a * b) f z = crossingCount a f z + crossingCount b f z := by
  rw [crossingCount_mul, ha, Equiv.Perm.coe_one, Function.comp_id]

/-- A loop of the last strand crosses each other strand twice its exponent sum there. -/
theorem crossingCount_lift_lastLoop (u : FreeGroup (Fin n)) :
    (∀ j : Fin n, crossingCount (FreeGroup.lift (lastLoop n) u) id s(Fin.last n, j.castSucc) =
        2 * (loopExponent u).toAdd j) ∧
      ∀ a b : Fin n,
        crossingCount (FreeGroup.lift (lastLoop n) u) id s(a.castSucc, b.castSucc) = 0 := by
  have h1 : ∀ z : Sym2 (Fin (n + 1)), crossingCount (1 : BraidGroup (n + 1)) id z = 0 := fun z => by
    rw [← ofWord_nil, crossingCount_ofWord]
    rfl
  have hinv : ∀ (x : FreeGroup (Fin n)) (z : Sym2 (Fin (n + 1))),
      crossingCount (FreeGroup.lift (lastLoop n) x⁻¹) id z =
        -crossingCount (FreeGroup.lift (lastLoop n) x) id z := fun x z => by
    have e := crossingCount_mul_of_pure (toPerm_lift_lastLoop x⁻¹)
      (FreeGroup.lift (lastLoop n) x) id z
    rw [← map_mul, inv_mul_cancel, map_one, h1] at e
    linarith
  induction u using FreeGroup.induction_on with
  | C1 => simp [h1]
  | of k =>
    have hk : toPerm (toLast n (k + 1)) (Fin.castSucc k) = k.castSucc ∧
        toPerm (toLast n (k + 1)) k.succ = Fin.last n := by
      refine ⟨?_, toPerm_toLast n k.succ⟩
      have := toPerm_toLast_succAbove k.succ k
      rwa [Fin.succAbove_succ_self] at this
    obtain ⟨g, hg, hb⟩ : ∃ g : pureBraidGroup (n + 1),
        (g : BraidGroup (n + 1)) = lastLoop n k ∧ IsBand k.castSucc (Fin.last n) g := by
      let i : Fin (n + 1 - 1) := ⟨k, by omega⟩
      refine ⟨bandElement (toLast n (k + 1)) i, ?_, ?_⟩
      · show toLast n (k + 1) * σ i ^ 2 * (toLast n (k + 1))⁻¹ = _
        rw [lastLoop, natGen_of_lt]
      · have := isBand_bandElement (toLast n (k + 1)) i
        rwa [show left i = k.castSucc from Fin.ext rfl, show right i = k.succ from Fin.ext rfl,
          hk.1, hk.2] at this
    refine ⟨fun j => ?_, fun a b => ?_⟩ <;>
      rw [FreeGroup.lift_apply_of, ← hg, crossingCount_band hb]
    · rcases eq_or_ne j k with rfl | hne
      · simp [Sym2.eq_swap]
      · simp [hne, Ne.symm hne]
    · simp [(Fin.castSucc_ne_last _).symm]
  | inv_of k ih =>
    exact ⟨fun j => by rw [hinv, ih.1, map_inv, toAdd_inv, Pi.neg_apply, mul_neg],
      fun a b => by rw [hinv, ih.2, neg_zero]⟩
  | mul x y hx hy =>
    simp [crossingCount_mul_of_pure (toPerm_lift_lastLoop x), hx.1, hx.2, hy.1, hy.2, mul_add]

/-- A strand loop crosses each other strand twice its exponent sum there. -/
theorem crossingCount_strandLoop (i : Fin (n + 1)) (z : FreeGroup (Fin n)) :
    (∀ j : Fin n, crossingCount (strandLoop i z) id s(i, i.succAbove j) =
        2 * (loopExponent z).toAdd j) ∧
      ∀ a b : Fin n, crossingCount (strandLoop i z) id s(i.succAbove a, i.succAbove b) = 0 := by
  set t := toPerm (toLast n i)
  set L := FreeGroup.lift (lastLoop n) z
  have key : ∀ a b : Fin (n + 1),
      crossingCount (strandLoop i z) id s(a, b) = crossingCount L id s(t a, t b) := fun a b => by
    rw [strandLoop_apply, ← crossingCount_conj L (toLast n i) (f := id) (fun p => by
        simp [L, toPerm_lift_lastLoop]) s(t a, t b)]
    exact (crossingCount_comp _ id (e := ⇑t) t.injective s(a, b)).symm
  exact ⟨fun j => by
      rw [key, toPerm_toLast, toPerm_toLast_succAbove, (crossingCount_lift_lastLoop z).1],
    fun a b => by
      rw [key, toPerm_toLast_succAbove, toPerm_toLast_succAbove,
        (crossingCount_lift_lastLoop z).2]⟩

end Canon.BraidGroup

end
