/-
Potentials of jumps between non-crossing regions.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.GapPotential
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.LinearCombination

/-!
# Potentials of jumps

Jumps modulo two that are prescribed for the pairs of regions of a circle are the increments of a
function which is constant on every region: non-crossing regions form a tree.

## Main results

* `NormalSurfaces.IsRegionPair.exists_potential_of_weight`: the function.
-/

namespace NormalSurfaces

variable {α : Type*} [LinearOrder α] {c : α → Bool} {r : Setoid α}

/-- **A function with prescribed jumps** across neighbours of different regions, constant on
every region. -/
theorem IsRegionPair.exists_potential_of_weight [Finite α] (h : IsRegionPair c r)
    {Adj : α → α → Prop} (hadj : ∀ {x y}, Adj x y → ∀ a b, ¬ Separates a b x y)
    (wt : α → α → ZMod 2) (hsymm : ∀ x y, wt x y = wt y x)
    (hwt : ∀ {x x' y}, r x x' → wt x y = wt x' y) :
    ∃ p : α → ZMod 2, (∀ x y, r x y → p x = p y) ∧
      ∀ x y, Adj x y → ¬ r x y → p x + p y = wt x y := by
  classical
  have := Fintype.ofFinite α
  let key : α → α → Sym2 (Quotient r) := fun x y => s(Quotient.mk r x, Quotient.mk r y)
  suffices H : ∀ S : Finset (Sym2 (Quotient r)), ∃ p : α → ZMod 2, (∀ x y, r x y → p x = p y) ∧
      ∀ x y, Adj x y → ¬ r x y → p x + p y = if key x y ∈ S then wt x y else 0 by
    obtain ⟨p, hp, hj⟩ := H (Finset.univ.image fun z : α × α => key z.1 z.2)
    refine ⟨p, hp, fun x y hxy hr => ?_⟩
    rw [hj x y hxy hr, if_pos (Finset.mem_image.2 ⟨(x, y), Finset.mem_univ _, rfl⟩)]
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ _ _ => rfl, fun _ _ _ _ => by simp⟩
  | @insert k S hk ih =>
    obtain ⟨p, hp, hj⟩ := ih
    by_cases hr' : ∃ u w, Adj u w ∧ ¬ r u w ∧ key u w = k
    · obtain ⟨u, w, huw, hne, rfl⟩ := hr'
      obtain ⟨q, hqu, hqw, hq, hqj⟩ := h.exists_potential @hadj huw hne
      refine ⟨fun x => p x + if q x then wt u w else 0,
        fun x y hxy => by dsimp only; rw [hp x y hxy, if_congr (hq x y hxy) rfl rfl],
        fun x y hxy hne' => ?_⟩
      by_cases hk' : key x y = key u w
      · have hw : wt x y = wt u w := by
          rcases Sym2.eq_iff.1 hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            have h1 := Quotient.exact h1 <;> have h2 := Quotient.exact h2
          · rw [hwt h1, hsymm u y, hwt h2, hsymm w u]
          · rw [hwt h1, hsymm w y, hwt h2]
        have hqxy : ¬(q x ↔ q y) := by
          rcases Sym2.eq_iff.1 hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rw [hq _ _ (Quotient.exact h1), hq _ _ (Quotient.exact h2)] <;> tauto
        have h0 := hj x y hxy hne'
        rw [if_neg (hk' ▸ hk)] at h0
        rw [if_pos (by rw [hk']; exact Finset.mem_insert_self _ _), hw]
        by_cases hx : q x
        · have hy : ¬ q y := fun e => hqxy ⟨fun _ => e, fun _ => hx⟩
          simp only [if_pos hx, if_neg hy]
          linear_combination h0
        · have hy : q y := by_contra fun e => hqxy ⟨fun e' => absurd e' hx, fun e' => absurd e' e⟩
          simp only [if_neg hx, if_pos hy]
          linear_combination h0
      · have hqxy : q x ↔ q y := by
          by_contra hne''
          refine hk' (Sym2.eq_iff.2 ?_)
          rcases hqj x y hxy hne'' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Quotient.sound h1, Quotient.sound h2⟩
          · exact Or.inr ⟨Quotient.sound h2, Quotient.sound h1⟩
        have hiff : key x y ∈ insert (key u w) S ↔ key x y ∈ S := by simp [hk']
        rw [if_congr hiff rfl rfl, ← hj x y hxy hne']
        by_cases hx : q x
        · simp only [if_pos hx, if_pos (hqxy.1 hx)]
          rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
        · simp only [if_neg hx, if_neg (fun e => hx (hqxy.2 e)), add_zero]
    · refine ⟨p, hp, fun x y hxy hne => ?_⟩
      have hk' : key x y ≠ k := fun e => hr' ⟨x, y, hxy, hne, e⟩
      rw [hj x y hxy hne, if_congr (show key x y ∈ insert k S ↔ key x y ∈ S by simp [hk']) rfl rfl]

end NormalSurfaces
