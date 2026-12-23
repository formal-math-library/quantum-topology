/-
Loop data that is given on a few sides and kept outside them, and the contraction of its inner
arcs.
-/
import Canon.Lemmas.Virtual.Arrow.CycleSums
import Canon.Lemmas.Virtual.Arrow.LocalState

/-!
# Local changes of loop data

Splices and weights on a finite type `L` of local sides, embedded in the sides of a diagram, lift
to the diagram when the outer sides keep given splices and weights.  Contracting an arc between two
local sides is a local operation, so the value of the lifted data depends only on the result of the
contractions on `L`.

## Main results

* `Virtual.Arrow.Lifts.contract`: contraction commutes with lifting.
* `Virtual.Arrow.Lifts.loopProduct_contractions`: the value of lifted data after contractions.
-/

open Equiv

namespace Virtual.Arrow

variable {L H : Type*} [DecidableEq L] [DecidableEq H]

/-- The splices `δ` and weights `w` extend the local data `δL`, `wL` along `e` and agree with `δ₀`,
`w₀` on all other sides. -/
structure Lifts (e : L ↪ H) (δ₀ : H → H) (w₀ : H → ℤ) (δL : L → L) (wL : L → ℤ) (δ : Perm H)
    (w : H → ℤ) : Prop where
  /-- The local splices. -/
  apply_local : ∀ l, δ (e l) = e (δL l)
  /-- The local weights. -/
  weight_local : ∀ l, w (e l) = wL l
  /-- The splices of the other sides. -/
  apply_outside : ∀ z, z ∉ Set.range e → δ z = δ₀ z
  /-- The weights of the other sides. -/
  weight_outside : ∀ z, z ∉ Set.range e → w z = w₀ z

omit [DecidableEq L] [DecidableEq H] in
/-- Lifted data is determined by the local and the outer data. -/
theorem Lifts.unique {e : L ↪ H} {δ₀ : H → H} {w₀ : H → ℤ} {δL : L → L} {wL : L → ℤ}
    {δ δ' : Perm H} {w w' : H → ℤ} (h : Lifts e δ₀ w₀ δL wL δ w)
    (h' : Lifts e δ₀ w₀ δL wL δ' w') : δ = δ' ∧ w = w' := by
  constructor
  · ext z
    by_cases hz : z ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hz
      rw [h.apply_local, h'.apply_local]
    · rw [h.apply_outside z hz, h'.apply_outside z hz]
  · funext z
    by_cases hz : z ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hz
      rw [h.weight_local, h'.weight_local]
    · rw [h.weight_outside z hz, h'.weight_outside z hz]

/-- Contraction of an arc between two local sides commutes with lifting. -/
theorem Lifts.contract {e : L ↪ H} {δ₀ : H → H} {w₀ : H → ℤ} {δL : L → L} {wL : L → ℤ}
    {δ : Perm H} {w : H → ℤ} (h : Lifts e δ₀ w₀ δL wL δ w) (hδ : Function.Involutive δ)
    {α : Perm H} {x y : L} (hyx : y ≠ x) (hxy : α (e x) = e y) :
    Lifts e δ₀ w₀ (Arrow.contract (δL, wL) x y).1 (Arrow.contract (δL, wL) x y).2
      (contractPerm α δ (e x)) (contractWeight α δ w (e x)) where
  apply_local l := by
    simp only [contractPerm, Perm.mul_apply, Arrow.contract, hxy, h.apply_local,
      ← e.injective.map_swap]
  weight_local l := by
    have hd : δL x ≠ δL y := fun he => hyx (e.injective (hδ.injective
      (by rw [h.apply_local, h.apply_local, he])))
    simp only [contractWeight, Arrow.contract, hxy, h.apply_local, e.injective.eq_iff,
      h.weight_local]
    split_ifs with h1 h2 h3 <;> first | (exact absurd (h2.symm.trans h3) hd) | simp
  apply_outside z hz := by
    have h1 : z ≠ δ (e x) := fun he => hz (by rw [he, h.apply_local]; exact ⟨_, rfl⟩)
    have h2 : δ z ∉ Set.range e := fun ⟨l, hl⟩ =>
      hz ⟨δL l, by rw [← h.apply_local, hl, hδ z]⟩
    rw [contractPerm, Perm.mul_apply, Perm.mul_apply, hxy,
      swap_apply_of_ne_of_ne h1 (fun he => hz ⟨y, he.symm⟩),
      swap_apply_of_ne_of_ne (fun he => h2 (by rw [he, h.apply_local]; exact ⟨_, rfl⟩))
        (fun he => h2 ⟨y, he.symm⟩),
      h.apply_outside z hz]
  weight_outside z hz := by
    rw [contractWeight, hxy, if_neg (by rintro (rfl | rfl) <;> exact hz ⟨_, rfl⟩),
      if_neg fun he => hz (by rw [he, h.apply_local]; exact ⟨_, rfl⟩),
      if_neg fun he => hz (by rw [he, h.apply_local]; exact ⟨_, rfl⟩), h.weight_outside z hz]

/-- After the contraction of an arc the weights still change their sign along the splices. -/
theorem contractWeight_apply_eq_neg {α δ : Perm H} {w : H → ℤ} (hδ : Function.Involutive δ)
    (hδ' : ∀ z, δ z ≠ z) (hw : ∀ z, w (δ z) = -w z) {x : H} (hx : α x ≠ x) (z : H) :
    contractWeight α δ w x (contractPerm α δ x z) = -contractWeight α δ w x z := by
  generalize hy : α x = y at hx
  generalize hu : δ x = u
  have hux : δ u = x := hu ▸ hδ x
  simp only [contractPerm, contractWeight, Perm.mul_apply, hy, hu]
  by_cases huy : u = y
  · subst huy
    rw [swap_self, Equiv.refl_apply, Equiv.refl_apply]
    by_cases hz : z = x
    · simp [hz, hu]
    by_cases hz' : z = u
    · simp [hz', hux]
    have h1 : δ z ≠ x := fun he => hz' (by rw [← hδ z, he, hu])
    have h2 : δ z ≠ u := fun he => hz (by rw [← hδ z, he, hux])
    simp [hux, hz, hz', h1, h2, hw z]
  have huX : u ≠ x := hu ▸ hδ' x
  have hvx : δ y ≠ x := fun he => huy (by rw [← hu, ← he, hδ y])
  have hvy : δ y ≠ y := hδ' y
  have hvu : δ y ≠ u := fun he => hx (hδ.injective (he.trans hu.symm))
  by_cases hzx : z = x
  · subst z
    simp [swap_apply_of_ne_of_ne huX.symm hx.symm, hu]
  by_cases hzy : z = y
  · subst z
    simp [hux, swap_apply_of_ne_of_ne huX.symm hx.symm]
  by_cases hzu : z = u
  · subst z
    rw [swap_apply_left, swap_apply_of_ne_of_ne hvu hvy,
      if_neg (by rintro (h | h); exacts [hvx h, hvy h]), if_neg hvu, if_pos rfl,
      if_neg (by rintro (h | h); exacts [hzx h, hzy h]), if_pos rfl, hw y, ← hu, hw x]
    ring
  by_cases hzv : z = δ y
  · subst z
    rw [swap_apply_of_ne_of_ne hvu hvy, hδ y, swap_apply_right,
      if_neg (by rintro (h | h); exacts [huX h, huy h]), if_pos rfl,
      if_neg (by rintro (h | h); exacts [hzx h, hzy h]), if_neg hvu, if_pos rfl, hw y, ← hu, hw x]
    ring
  have h1 : δ z ≠ u := fun he => hzx (hδ.injective (he.trans hu.symm))
  have h2 : δ z ≠ y := fun he => hzv (by rw [← he, hδ z])
  rw [swap_apply_of_ne_of_ne hzu hzy, swap_apply_of_ne_of_ne h1 h2,
    if_neg (by
      rintro (h | h)
      · exact hzu (by rw [← hδ z, h, hu])
      · exact h2 h),
    if_neg h1, if_neg fun h => hzy (hδ.injective h),
    if_neg (by rintro (h | h); exacts [hzx h, hzy h]), if_neg hzu, if_neg hzv, hw z]

/-- The value of lifted data, times a power of the value of a weightless loop for each contracted
arc, is the value of the contracted data times that value for each circle that closed. -/
theorem Lifts.loopProduct_contractions {R : Type*} [CommMonoid R] [Fintype H] (f : ℕ → R)
    {α : Perm H} (hα : Function.Involutive α) (hα' : ∀ z, α z ≠ z) {e : L ↪ H} {δ₀ : H → H}
    {w₀ : H → ℤ} (l : List (L × L)) (hl : ∀ p ∈ l, α (e p.1) = e p.2) :
    ∀ (D : (L → L) × (L → ℤ)) (δ : Perm H) (w : H → ℤ), Lifts e δ₀ w₀ D.1 D.2 δ w →
      Function.Involutive δ → (∀ z, δ z ≠ z) → (∀ z, w (δ z) = -w z) → ClosedFlat D l →
      ∃ (δ' : Perm H) (w' : H → ℤ),
        Lifts e δ₀ w₀ (contractAll D l).1 (contractAll D l).2 δ' w' ∧
          f 0 ^ l.length * loopProduct f (loopSums α δ w) =
            f 0 ^ closedCount D l * loopProduct f (loopSums α δ' w') := by
  induction l with
  | nil => exact fun D δ w h _ _ _ _ => ⟨δ, w, h, rfl⟩
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    intro D δ w h hδ hδ' hw hc
    have hxy : α (e x) = e y := hl (x, y) List.mem_cons_self
    have hyx : y ≠ x := fun he => hα' (e x) (hxy.trans (congrArg e he))
    have hinv : Function.Involutive (contractPerm α δ (e x)) := fun z => by
      simp [contractPerm, hδ _]
    have hne : ∀ z, contractPerm α δ (e x) z ≠ z := fun z hz => by
      refine hδ' (swap (δ (e x)) (α (e x)) z) ((swap (δ (e x)) (α (e x))).injective ?_)
      rw [swap_apply_self]
      exact hz
    obtain ⟨δ', w', hL, heq⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ _ _
      (h.contract hδ hyx hxy) hinv hne (fun z => contractWeight_apply_eq_neg hδ hδ' hw (hα' _) z)
      hc.2
    refine ⟨δ', w', hL, ?_⟩
    simp only [closedCount, List.length_cons]
    by_cases hclose : D.1 x = y
    · have hy : δ (e x) = α (e x) := by rw [h.apply_local, hxy, hclose]
      have hperm : contractPerm α δ (e x) = δ := by
        rw [contractPerm, hy, swap_self]
        rfl
      have hwx : w (e x) = 0 := by rw [h.weight_local, hc.1 hclose]
      have hwy : w (α (e x)) = 0 := by rw [← hy, hw, hwx, neg_zero]
      have hweight : contractWeight α δ w (e x) = w := by
        funext z
        simp only [contractWeight]
        split_ifs with h1 h2 h3
        · rcases h1 with rfl | rfl
          · rw [hwx]
          · rw [hwy]
        · exact absurd (Or.inr (h2.trans hy)) h1
        · exact absurd (Or.inl (h3.trans (by rw [← hy, hδ (e x)]))) h1
        · rfl
      rw [hperm, hweight] at heq
      rw [if_pos hclose, pow_succ', mul_assoc, heq, pow_add, pow_one, mul_assoc]
    · have hne' : δ (e x) ≠ α (e x) := by
        rw [h.apply_local, hxy]
        exact fun he => hclose (e.injective he)
      rw [loopSums_contract hα hδ hδ' w (hα' _) hne', loopProduct_zero_zero_cons] at heq
      rw [if_neg hclose, zero_add, pow_succ, mul_assoc, heq]

end Virtual.Arrow
