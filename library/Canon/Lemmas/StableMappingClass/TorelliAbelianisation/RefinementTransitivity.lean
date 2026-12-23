/-
The stabiliser of the surface word moves every quadratic refinement to a normal form.
-/
import Canon.Lemmas.StableMappingClass.Johnson.WordTorelli
import Canon.Lemmas.StableMappingClass.Twists.Chain
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Normal forms of quadratic refinements

A quadratic refinement of the form on exponent vectors modulo two is fixed by its values on the
basis.  Reading it through an automorphism that fixes the surface word, one can make the values
vanish on the basis, with the possible exception of the two letters of the first handle, where
both are one.  So an automorphism fixing the word carries a refinement to each other one with the
same Arf invariant.

## Main results

* `StableMappingClass.TorelliAbelianisation.refinement_eq_of_basis`
* `StableMappingClass.TorelliAbelianisation.exists_normalForm_refinement`
* `StableMappingClass.TorelliAbelianisation.exists_homAction_refinement_eq`
-/

open Surface.Johnson (Homology wordStabilizer form expo form_single J_entries)

noncomputable section

namespace StableMappingClass.TorelliAbelianisation

variable {g n : ℕ}

/-- A quadratic refinement of the form modulo two. -/
abbrev IsRefinement (q : Homology g → ZMod 2) : Prop :=
  ∀ x y, q (x + y) = q x + q y + (form x y : ZMod 2)

/-- The values of a function on the letters `a i` and `b i`. -/
abbrev handleValues (q : Homology g → ZMod 2) (i : Fin g) : ZMod 2 × ZMod 2 :=
  (q (Finsupp.single (.inl i) 1), q (Finsupp.single (.inr i) 1))

/-- A refinement vanishes at zero. -/
theorem IsRefinement.map_zero {q : Homology g → ZMod 2} (hq : IsRefinement q) : q 0 = 0 := by
  simpa using hq 0 0

/-- A refinement does not see signs. -/
theorem IsRefinement.map_neg {q : Homology g → ZMod 2} (hq : IsRefinement q) (x : Homology g) :
    q (-x) = q x + (form x x : ZMod 2) := by
  have h := hq x (-x)
  rw [add_neg_cancel, hq.map_zero, _root_.map_neg, Int.cast_neg, CharTwo.neg_eq] at h
  rw [← CharTwo.add_eq_zero, h]
  ring

/-- Two refinements with equal values on the basis are equal. -/
theorem refinement_eq_of_basis {q q' : Homology g → ZMod 2} (hq : IsRefinement q)
    (hq' : IsRefinement q') (h : ∀ i, handleValues q' i = handleValues q i) : q' = q := by
  let φ : Homology g →+ ZMod 2 :=
    { toFun := fun x => q' x + q x
      map_zero' := by rw [hq.map_zero, hq'.map_zero, add_zero]
      map_add' := fun x y => by
        rw [hq, hq']
        linear_combination CharTwo.add_self_eq_zero (form x y : ZMod 2) }
  have hφ : φ = 0 := by
    refine Finsupp.addHom_ext' fun z => AddMonoidHom.ext_int ?_
    change q' (Finsupp.single z 1) + q (Finsupp.single z 1) = 0
    rcases z with i | i
    · rw [show q' (Finsupp.single (.inl i) 1) = _ from congrArg Prod.fst (h i),
        CharTwo.add_self_eq_zero]
    · rw [show q' (Finsupp.single (.inr i) 1) = _ from congrArg Prod.snd (h i),
        CharTwo.add_self_eq_zero]
  funext x
  exact CharTwo.add_eq_zero.1 (DFunLike.congr_fun hφ x)

/-- `q'` is `q` read through an automorphism that fixes the surface word. -/
abbrev Reaches (q q' : Homology g → ZMod 2) : Prop :=
  ∃ σ ∈ wordStabilizer g, ∀ v, q' v = q (Johnson.homAction g σ v)

/-- Reaching is transitive. -/
theorem Reaches.trans {q q' q'' : Homology g → ZMod 2} (h : Reaches q q') (h' : Reaches q' q'') :
    Reaches q q'' := by
  obtain ⟨σ, hσ, h⟩ := h
  obtain ⟨τ, hτ, h'⟩ := h'
  exact ⟨σ * τ, mul_mem hσ hτ, fun v => by rw [h', h, map_mul]; rfl⟩

/-- Reaching is symmetric. -/
theorem Reaches.symm {q q' : Homology g → ZMod 2} (h : Reaches q q') : Reaches q' q := by
  obtain ⟨σ, hσ, h⟩ := h
  refine ⟨σ⁻¹, inv_mem hσ, fun v => ?_⟩
  rw [h, ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- An automorphism fixing the word reads a refinement as a refinement. -/
theorem Reaches.isRefinement {q q' : Homology g → ZMod 2} (hq : IsRefinement q)
    (h : Reaches q q') : IsRefinement q' := by
  obtain ⟨σ, hσ, h⟩ := h
  intro x y
  rw [h, h, h, map_add, hq]
  congr 2
  exact Johnson.form_linMap σ.toMonoidHom hσ x y

/-- An automorphism fixing the word with prescribed action on the basis reaches the refinement
read through it. -/
theorem exists_reaches_of_linMap (q : Homology g → ZMod 2) {β : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hβ : β ∈ wordStabilizer g) :
    ∃ q', Reaches q q' ∧ ∀ x, q' (Finsupp.single x 1) =
      q (FreeGroup.linMap β.toMonoidHom (Finsupp.single x 1)) :=
  ⟨fun v => q (Johnson.homAction g β v), ⟨β, hβ, fun _ => rfl⟩, fun _ => rfl⟩

/-- One handle is cleaned: both values become their product. -/
theorem exists_reaches_clean_handle {q : Homology g → ZMod 2} (hq : IsRefinement q) (i : Fin g) :
    ∃ q', Reaches q q' ∧
      handleValues q' i =
        (q (Finsupp.single (.inl i) 1) * q (Finsupp.single (.inr i) 1),
          q (Finsupp.single (.inl i) 1) * q (Finsupp.single (.inr i) 1)) ∧
      ∀ j, j ≠ i → handleValues q' j = handleValues q j := by
  have hbin : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hab : (form (Finsupp.single (Sum.inl i) 1) (Finsupp.single (Sum.inr i) 1) : ZMod 2) = 1 ∧
      (form (Finsupp.single (Sum.inr i) 1) (Finsupp.single (Sum.inl i) 1) : ZMod 2) = 1 := by
    constructor <;> simp [form_single, J_entries, CharTwo.neg_eq]
  rcases hbin (q (Finsupp.single (.inl i) 1)) with ha | ha <;>
    rcases hbin (q (Finsupp.single (.inr i) 1)) with hb | hb
  · exact ⟨q, ⟨1, one_mem _, fun v => by rw [map_one]; rfl⟩, by simp [ha, hb], fun _ _ => rfl⟩
  · obtain ⟨β, hβ, -, h1, h2⟩ := Surface.Johnson.exists_twist_right i
    obtain ⟨q', hr, hv⟩ := exists_reaches_of_linMap q hβ
    refine ⟨q', hr, ?_, fun j hj => ?_⟩
    · simp only [handleValues, hv, h1, h2 (.inl i) Sum.inl_ne_inr, hq, hab.2, ha, hb, zero_mul,
        add_zero, CharTwo.add_self_eq_zero]
    · simp only [handleValues, hv, h2 (.inl j) Sum.inl_ne_inr, h2 (.inr j) (by simpa using hj)]
  · obtain ⟨β, hβ, -, h1, h2⟩ := Surface.Johnson.exists_twist_left i
    obtain ⟨q', hr, hv⟩ := exists_reaches_of_linMap q hβ
    refine ⟨q', hr, ?_, fun j hj => ?_⟩
    · simp only [handleValues, hv, h1, h2 (.inr i) Sum.inr_ne_inl, hq, hab.1, ha, hb, mul_zero,
        add_zero, CharTwo.add_self_eq_zero]
    · simp only [handleValues, hv, h2 (.inl j) (by simpa using hj), h2 (.inr j) Sum.inr_ne_inl]
  · exact ⟨q, ⟨1, one_mem _, fun v => by rw [map_one]; rfl⟩, by simp [ha, hb], fun _ _ => rfl⟩

/-- All handles are cleaned at once. -/
theorem exists_reaches_clean {q : Homology g → ZMod 2} (hq : IsRefinement q) (s : Finset (Fin g)) :
    ∃ q', Reaches q q' ∧
      (∀ i ∈ s, handleValues q' i =
        (q (Finsupp.single (.inl i) 1) * q (Finsupp.single (.inr i) 1),
          q (Finsupp.single (.inl i) 1) * q (Finsupp.single (.inr i) 1))) ∧
      ∀ i, i ∉ s → handleValues q' i = handleValues q i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨q, ⟨1, one_mem _, fun v => by rw [map_one]; rfl⟩, by simp, fun _ _ => rfl⟩
  | insert i s hi ih =>
    obtain ⟨q₁, h₁, hs, hn⟩ := ih
    obtain ⟨q₂, h₂, hi', hn'⟩ := exists_reaches_clean_handle (h₁.isRefinement hq) i
    refine ⟨q₂, h₁.trans h₂, fun j hj => ?_, fun j hj => ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [hi', show q₁ (Finsupp.single (.inl j) 1) = _ from congrArg Prod.fst (hn j hi),
          show q₁ (Finsupp.single (.inr j) 1) = _ from congrArg Prod.snd (hn j hi)]
      · rw [hn' j (fun e => hi (e ▸ hj)), hs j hj]
    · rw [Finset.mem_insert, not_or] at hj
      rw [hn' j hj.1, hn j hj.2]

/-- The handles are permuted. -/
theorem exists_reaches_perm (π : Equiv.Perm (Fin (n + 1))) :
    ∀ q : Homology (n + 1) → ZMod 2,
      ∃ q', Reaches q q' ∧ ∀ i, handleValues q' i = handleValues q (π i) := by
  have h : π ∈ Submonoid.closure (Set.range fun k : Fin n => Equiv.swap k.castSucc k.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ n]
    exact Submonoid.mem_top π
  induction h using Submonoid.closure_induction with
  | mem π hπ =>
    obtain ⟨k, rfl⟩ := hπ
    intro q
    obtain ⟨β, hβ, -, h1⟩ := Surface.Johnson.exists_swap k
    obtain ⟨q', hr, hv⟩ := exists_reaches_of_linMap q hβ
    exact ⟨q', hr, fun i => by simp only [handleValues, hv, h1, Sum.map_inl, Sum.map_inr]⟩
  | one => exact fun q => ⟨q, ⟨1, one_mem _, fun v => by rw [map_one]; rfl⟩, fun _ => rfl⟩
  | mul π τ _ _ hπ hτ =>
    intro q
    obtain ⟨q₁, h₁, e₁⟩ := hπ q
    obtain ⟨q₂, h₂, e₂⟩ := hτ q₁
    exact ⟨q₂, h₁.trans h₂, fun i => by rw [e₂, e₁]; rfl⟩

/-- Two handles with values one are traded for none. -/
theorem exists_reaches_pair {q : Homology (n + 2) → ZMod 2} (hq : IsRefinement q)
    (h0 : handleValues q 0 = (1, 1)) (h1 : handleValues q 1 = (1, 1)) :
    ∃ q', Reaches q q' ∧ handleValues q' 0 = (0, 0) ∧ handleValues q' 1 = (0, 0) ∧
      ∀ j, j ≠ 0 → j ≠ 1 → handleValues q' j = handleValues q j := by
  obtain ⟨ha0, hb0⟩ := Prod.mk.injEq .. ▸ h0
  obtain ⟨ha1, hb1⟩ := Prod.mk.injEq .. ▸ h1
  obtain ⟨q₁, hr, hv⟩ := exists_reaches_of_linMap q
    (Twists.chainTwist (n + 2) (2 * (0 : Fin (n + 2)) + 1)).2
  have hodd := fun x => Twists.chainTwist_odd (k := (0 : Fin (n + 2))) (k' := 1) (by simp) x
  simp only [Surface.Johnson.linMap_single, hodd] at hv
  have hne : (0 : Fin (n + 2)) ≠ 1 := zero_ne_one
  refine ⟨q₁, hr, ?_, ?_, fun j hj hj' => ?_⟩
  rotate_left 2
  · simp [handleValues, hv, hj, hj']
  all_goals
    simp [handleValues, hv, hne, hne.symm, hq, hq.map_neg, ha0, hb0, ha1, hb1, form_single,
      J_entries, CharTwo.neg_eq]
  all_goals decide

/-- The Arf invariant of a refinement: the sum over the handles of the products of the two
values. -/
abbrev arfSum (q : Homology g → ZMod 2) : ZMod 2 :=
  ∑ i, q (Finsupp.single (.inl i) 1) * q (Finsupp.single (.inr i) 1)

/-- Cleaned refinements are moved to at most one handle with values one, keeping the sum. -/
theorem exists_reaches_normal (m : ℕ) :
    ∀ q : Homology (n + 2) → ZMod 2, IsRefinement q →
      (∀ i, q (Finsupp.single (.inr i) 1) = q (Finsupp.single (.inl i) 1)) →
      (Finset.univ.filter fun i => q (Finsupp.single (.inl i) 1) = 1).card ≤ m →
      ∃ q', Reaches q q' ∧
        ∀ i, handleValues q' i = if i = 0 then (arfSum q, arfSum q) else (0, 0) := by
  have hbin : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hsq : ∀ z : ZMod 2, z * z = z := by decide
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro q hq hclean hm
    set T := Finset.univ.filter fun i => q (Finsupp.single (.inl i) 1) = 1 with hT
    have hsum : arfSum q = (T.card : ZMod 2) := by
      rw [hT, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hclean, hsq]
      rcases hbin (q (Finsupp.single (.inl i) 1)) with e | e <;> simp [e]
    rcases le_or_gt T.card 1 with h1 | h1
    · rcases Finset.card_le_one_iff_subset_singleton.1 h1 with ⟨j, hj⟩
      obtain ⟨q', hr, hv⟩ := exists_reaches_perm (Equiv.swap 0 j) q
      refine ⟨q', hr, fun i => ?_⟩
      rw [hv, hsum]
      by_cases hi : i = 0
      · subst hi
        rw [if_pos rfl, Equiv.swap_apply_left]
        by_cases hjT : j ∈ T
        · have e : q (Finsupp.single (.inl j) 1) = 1 := by simpa [hT] using hjT
          rw [Finset.eq_singleton_iff_unique_mem.2
            ⟨hjT, fun x hx => Finset.mem_singleton.1 (hj hx)⟩]
          simp [handleValues, hclean, e]
        · have e : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
            hjT (Finset.mem_singleton.1 (hj hx) ▸ hx)
          have e' : q (Finsupp.single (.inl j) 1) = 0 := by
            rcases hbin (q (Finsupp.single (.inl j) 1)) with e' | e'
            · exact e'
            · exact absurd (by simp [hT, e']) hjT
          simp [handleValues, hclean, e, e']
      · rw [if_neg hi]
        have hne : Equiv.swap 0 j i ≠ j := fun e =>
          hi ((Equiv.swap 0 j).injective (e.trans (Equiv.swap_apply_left 0 j).symm))
        have e : q (Finsupp.single (.inl (Equiv.swap 0 j i)) 1) = 0 := by
          rcases hbin (q (Finsupp.single (.inl (Equiv.swap 0 j i)) 1)) with e | e
          · exact e
          · exact absurd (Finset.mem_singleton.1 (hj (by simp [hT, e]))) hne
        simp [handleValues, hclean, e]
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h1
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      let σ : Equiv.Perm (Fin (n + 2)) :=
        Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j)
      have hσ0 : σ 0 = i := by
        have : Equiv.swap 0 i j ≠ 0 := fun e => hij
          ((Equiv.swap 0 i).injective ((Equiv.swap_apply_right 0 i).trans e.symm))
        simp [σ, Equiv.swap_apply_of_ne_of_ne, this.symm]
      have hσ1 : σ 1 = j := by simp [σ]
      obtain ⟨q₁, hr₁, hv₁⟩ := exists_reaches_perm σ q
      obtain ⟨q₂, hr₂, h0, h1', hrest⟩ := exists_reaches_pair (hr₁.isRefinement hq)
        (by rw [hv₁, hσ0]; simp [handleValues, hclean, hi])
        (by rw [hv₁, hσ1]; simp [handleValues, hclean, hj])
      have hval : ∀ x, handleValues q₂ x = if σ x = i ∨ σ x = j then (0, 0)
          else handleValues q (σ x) := by
        intro x
        by_cases hx0 : x = 0
        · rw [hx0, h0, if_pos (Or.inl hσ0)]
        by_cases hx1 : x = 1
        · rw [hx1, h1', if_pos (Or.inr hσ1)]
        rw [hrest x hx0 hx1, hv₁, if_neg]
        rintro (e | e)
        · exact hx0 (σ.injective (e.trans hσ0.symm))
        · exact hx1 (σ.injective (e.trans hσ1.symm))
      have hclean₂ : ∀ x, q₂ (Finsupp.single (.inr x) 1) = q₂ (Finsupp.single (.inl x) 1) := by
        intro x
        have e := hval x
        simp only [handleValues] at e
        split_ifs at e
        · rw [Prod.mk.injEq] at e
          rw [e.1, e.2]
        · rw [Prod.mk.injEq] at e
          rw [e.1, e.2, hclean]
      have hset : (Finset.univ.filter fun x => q₂ (Finsupp.single (.inl x) 1) = 1).image σ =
          (T.erase i).erase j := by
        ext y
        obtain ⟨x, rfl⟩ := σ.surjective y
        have e := congrArg Prod.fst (hval x)
        simp only [handleValues] at e
        simp only [hT, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, σ.injective.eq_iff, exists_eq_right]
        rw [e]
        by_cases hc : σ x = i ∨ σ x = j
        · rw [if_pos hc]
          rcases hc with hc | hc <;> simp [hc]
        · rw [if_neg hc]
          rw [not_or] at hc
          simp [hc.1, hc.2]
      have hcard := congrArg Finset.card hset
      rw [Finset.card_image_of_injective _ σ.injective,
        Finset.card_erase_of_mem (by simp [hT, hj, hij.symm]),
        Finset.card_erase_of_mem (by simp [hT, hi])] at hcard
      obtain ⟨q', hr', hv'⟩ := ih _ (by omega) q₂ ((hr₁.trans hr₂).isRefinement hq) hclean₂
        hcard.le
      refine ⟨q', (hr₁.trans hr₂).trans hr', fun x => ?_⟩
      have hsum₂ : arfSum q₂ = arfSum q := by
        have h2 : (T.card : ZMod 2) = ((T.card - 1 - 1 : ℕ) : ZMod 2) := by
          conv_lhs => rw [show T.card = T.card - 1 - 1 + 2 by omega]
          simp [show (2 : ZMod 2) = 0 from rfl]
        rw [hsum, h2, ← hcard, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hclean₂, hsq]
        rcases hbin (q₂ (Finsupp.single (.inl x) 1)) with e | e <;> simp [e]
      rw [hv', hsum₂]

/-- **Normal form.** Read through a suitable automorphism fixing the word, a refinement vanishes
on the basis outside the first handle, where both values are its Arf invariant. -/
theorem exists_normalForm_refinement (hg : 2 ≤ g) {q : Homology g → ZMod 2}
    (hq : IsRefinement q) :
    ∃ σ ∈ wordStabilizer g, ∀ i : Fin g,
      handleValues (fun v => q (Johnson.homAction g σ v)) i =
        if (i : ℕ) = 0 then (arfSum q, arfSum q) else (0, 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
  obtain ⟨q₁, hr₁, hv₁, -⟩ := exists_reaches_clean hq Finset.univ
  have hsum : arfSum q₁ = arfSum q := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := hv₁ i (Finset.mem_univ i)
    simp only [handleValues, Prod.mk.injEq] at e
    rw [e.1, e.2]
    generalize q (Finsupp.single (.inl i) 1) * q (Finsupp.single (.inr i) 1) = z
    revert z; decide
  obtain ⟨q₂, hr₂, hv₂⟩ := exists_reaches_normal (n := n) _ q₁ (hr₁.isRefinement hq) (fun i => by
    have e := hv₁ i (Finset.mem_univ i)
    simp only [handleValues, Prod.mk.injEq] at e
    rw [e.1, e.2]) le_rfl
  obtain ⟨σ, hσ, h⟩ := hr₁.trans hr₂
  refine ⟨σ, hσ, fun i => ?_⟩
  rw [show (fun v => q (Johnson.homAction (n + 2) σ v)) = q₂ from funext fun v => (h v).symm,
    hv₂ i, hsum]
  simp [Fin.val_eq_zero_iff]

/-- **Transitivity.** Two refinements with the same Arf invariant differ by an automorphism that
fixes the word. -/
theorem exists_homAction_refinement_eq (hg : 2 ≤ g) {q q' : Homology g → ZMod 2}
    (hq : IsRefinement q) (hq' : IsRefinement q') (h : arfSum q = arfSum q') :
    ∃ σ ∈ wordStabilizer g, ∀ v, q' v = q (Johnson.homAction g σ v) := by
  obtain ⟨σ, hσ, hv⟩ := exists_normalForm_refinement hg hq
  obtain ⟨τ, hτ, hv'⟩ := exists_normalForm_refinement hg hq'
  have h₁ : Reaches q fun v => q (Johnson.homAction g σ v) := ⟨σ, hσ, fun _ => rfl⟩
  have h₂ : Reaches q' fun v => q' (Johnson.homAction g τ v) := ⟨τ, hτ, fun _ => rfl⟩
  rw [refinement_eq_of_basis (h₁.isRefinement hq) (h₂.isRefinement hq')
    fun i => by rw [hv, hv', h]] at h₂
  exact h₁.trans h₂.symm

end StableMappingClass.TorelliAbelianisation
