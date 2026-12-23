/-
First returns of permutations, and the successor of glued intervals as a first return.
-/
import Canon.Lemmas.OpenClosedTFT.Data.Cycles
import Canon.Lemmas.OpenClosedTFT.Data.Euler
import Canon.Lemmas.Perm.FirstReturn

/-!
# First returns

`ReturnsTo g s x y` says that `y` is the first point of `s` which the permutation `g` reaches
from `x` in a positive number of steps.

## Main results

* `OpenClosedTFT.ReturnsTo.trans`: a first return of a first return is a first return.
* `OpenClosedTFT.returnsTo_mul`: a factor supported on the set is carried along.
* `OpenClosedTFT.cycleCount_image_of_returnsTo`: the cycles of a first return count the cycles of the
  permutation which meet the set.
* `OpenClosedTFT.returnsTo_gluedSucc`: gluing two intervals gives a first return of the jump.
-/

open Equiv Equiv.Perm Set Function

namespace OpenClosedTFT

variable {X Y Z : Type*}

/-- The permutation reaches `y` from `x` and meets the set at no earlier positive time. -/
def ReturnsTo (g : Perm X) (s : Set X) (x y : X) : Prop :=
  ∃ k, 0 < k ∧ (g ^ k) x = y ∧ ∀ j, 0 < j → j < k → (g ^ j) x ∉ s

variable {g : Perm X} {s : Set X} {x y z : X}

/-- The first return is unique. -/
theorem ReturnsTo.unique (hy : y ∈ s) (hz : z ∈ s) (h : ReturnsTo g s x y)
    (h' : ReturnsTo g s x z) : y = z := by
  obtain ⟨k, hk, rfl, hk'⟩ := h
  obtain ⟨m, hm, rfl, hm'⟩ := h'
  rcases lt_trichotomy k m with hlt | rfl | hlt
  · exact absurd hy (hm' k hk hlt)
  · rfl
  · exact absurd hz (hk' m hm hlt)

/-- A point of the set reached in one step is the first return. -/
theorem ReturnsTo.of_apply (h : g x = y) : ReturnsTo g s x y :=
  ⟨1, one_pos, by simpa using h, fun j hj hj' => absurd hj' (by omega)⟩

/-- A step which misses the set comes before the first return. -/
theorem ReturnsTo.of_step (h : g x ∉ s) (h' : ReturnsTo g s (g x) y) : ReturnsTo g s x y := by
  obtain ⟨k, hk, rfl, hk'⟩ := h'
  refine ⟨k + 1, by omega, by rw [pow_succ, mul_apply], fun j hj hj' => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ, mul_apply]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using h
  · exact hk' i hi (by omega)

/-- A first return of a first return is a first return. -/
theorem ReturnsTo.trans {f : Perm Y} {ι : Y → X} (hι : Injective ι)
    (hf : ∀ a, ReturnsTo g (range ι) (ι a) (ι (f a))) {T : Set Y} {a b : Y}
    (h : ReturnsTo f T a b) : ReturnsTo g (ι '' T) (ι a) (ι b) := by
  obtain ⟨k, hk, rfl, hk'⟩ := h
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    obtain ⟨n, hn, hn', hlt⟩ := hf a
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · refine ⟨n, hn, by simpa using hn', fun j hj hj' hmem => hlt j hj hj' ?_⟩
      exact image_subset_range _ _ hmem
    · have hstep : ∀ j, 0 < j → j < k → (f ^ j) (f a) ∉ T := fun j hj hj' => by
        have := hk' (j + 1) (by omega) (by omega)
        rwa [pow_succ, mul_apply] at this
      obtain ⟨m, hm, hm', hlt'⟩ := ih (a := f a) hpos hstep
      refine ⟨n + m, by omega, ?_, fun j hj hj' => ?_⟩
      · rw [add_comm n m, pow_add, mul_apply, hn', hm', pow_succ, mul_apply]
      · rcases lt_trichotomy j n with hjn | rfl | hjn
        · exact fun hmem => hlt j hj hjn (image_subset_range _ _ hmem)
        · rw [hn', hι.mem_set_image]
          simpa using hk' 1 one_pos (by omega)
        · have := hlt' (j - n) (by omega) (by omega)
          rwa [← hn', ← mul_apply, ← pow_add, Nat.sub_add_cancel hjn.le] at this

/-- A factor which fixes the points outside the set is carried along by first returns. -/
theorem returnsTo_mul {f h' : Perm Y} {ι : Y → X} {h : Perm X}
    (hf : ∀ a, ReturnsTo g (range ι) (ι a) (ι (f a))) (hh : ∀ x, x ∉ range ι → h x = x)
    (hh' : ∀ a, h (ι a) = ι (h' a)) (a : Y) :
    ReturnsTo (g * h) (range ι) (ι a) (ι ((f * h') a)) := by
  obtain ⟨n, hn, hn', hlt⟩ := hf (h' a)
  have key : ∀ i, i < n → ((g * h) ^ (i + 1)) (ι a) = (g ^ (i + 1)) (ι (h' a)) := by
    intro i
    induction i with
    | zero => intro; simp [hh']
    | succ i ih =>
      intro hi
      rw [pow_succ', mul_apply, ih (by omega), mul_apply,
        hh _ (hlt _ (Nat.succ_pos i) (by omega)), pow_succ' g (i + 1), mul_apply]
  refine ⟨n, hn, ?_, fun j hj hj' => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [key m (by omega), hn', mul_apply]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [key i (by omega)]
    exact hlt _ hj hj'

/-- Two points lie on one cycle of a first return exactly when their images lie on one cycle. -/
theorem sameCycle_iff_of_returnsTo [Finite X] {f : Perm Y} {ι : Y → X} (hι : Injective ι)
    (hf : ∀ a, ReturnsTo g (range ι) (ι a) (ι (f a))) (a b : Y) :
    g.SameCycle (ι a) (ι b) ↔ f.SameCycle a b := by
  refine ⟨sameCycle_of_first_return f g ι hι hf a b, fun h => ?_⟩
  refine SameCycle.rel_of_forall_rel_apply (r := fun a b => g.SameCycle (ι a) (ι b))
    ⟨fun a => SameCycle.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩ (fun c => ?_) h
  obtain ⟨k, -, hk, -⟩ := hf c
  rw [← hk]
  exact sameCycle_pow_right.2 (SameCycle.refl _ _)

open SurfaceDatum (cycleCount)

/-- The cycles of a first return which meet a set are as many as those of the permutation which
meet its image. -/
theorem cycleCount_image_of_returnsTo [Finite X] {f : Perm Y} {ι : Y → X} (hι : Injective ι)
    (hf : ∀ a, ReturnsTo g (range ι) (ι a) (ι (f a))) (S : Set Y) :
    cycleCount g (ι '' S) = cycleCount f S := by
  let F : Quotient (SameCycle.setoid f) → Quotient (SameCycle.setoid g) :=
    Quotient.map ι fun _ _ h => (sameCycle_iff_of_returnsTo hι hf _ _).2 h
  have hF : Injective F := by
    intro p q
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    intro h
    exact Quotient.sound ((sameCycle_iff_of_returnsTo hι hf _ _).1
      (Quotient.exact (by simpa [F] using h)))
  rw [cycleCount, cycleCount, ← ncard_image_of_injective _ hF, image_image, image_image]
  rfl

section Glue

open SurfaceDatum

variable {α : Type*} [DecidableEq α] (σ : Perm α) {a b : α}

/-- The successor of glued intervals is the first return of the jump to the other intervals. -/
theorem returnsTo_gluedSucc (hab : a ≠ b) (x : {x : α // x ≠ a ∧ x ≠ b}) :
    ReturnsTo (jump σ a b) (range (Subtype.val : {x : α // x ≠ a ∧ x ≠ b} → α)) x
      (gluedSucc σ a b x) := by
  obtain ⟨x, hxa, hxb⟩ := x
  have hx : jump σ a b x = σ x := by simp [jump, swap_apply_of_ne_of_ne hxa hxb]
  have ha : jump σ a b a = σ b := by simp [jump]
  have hb : jump σ a b b = σ a := by simp [jump]
  have hna : a ∉ range (Subtype.val : {x : α // x ≠ a ∧ x ≠ b} → α) := by simp
  have hnb : b ∉ range (Subtype.val : {x : α // x ≠ a ∧ x ≠ b} → α) := by simp
  rw [gluedSucc_apply hab hxa hxb]
  split_ifs with h₁ h₂ h₃ h₄
  · refine .of_step (by rw [hx, h₁]; exact hna) ?_
    rw [hx, h₁]
    refine .of_step (by rw [ha, h₂]; exact hnb) ?_
    rw [ha, h₂]
    exact .of_apply hb
  · refine .of_step (by rw [hx, h₁]; exact hna) ?_
    rw [hx, h₁]
    exact .of_apply ha
  · refine .of_step (by rw [hx, h₃]; exact hnb) ?_
    rw [hx, h₃]
    refine .of_step (by rw [hb, h₄]; exact hna) ?_
    rw [hb, h₄]
    exact .of_apply ha
  · refine .of_step (by rw [hx, h₃]; exact hnb) ?_
    rw [hx, h₃]
    exact .of_apply hb
  · exact .of_apply hx

/-- The cycles of a permutation inside a pair, for a permutation which agrees there with the
jump, are the new windows. -/
theorem cycleCount_inside_pair [Finite α] (W : Perm α) (hab : a ≠ b)
    (hWa : W a = jump σ a b a) (hWb : W b = jump σ a b b) :
    cycleCount W {x | ∀ y, W.SameCycle x y → y = a ∨ y = b} = newWindows σ a b := by
  set T := {x | ∀ y, W.SameCycle x y → y = a ∨ y = b} with hT
  have hsub : T ⊆ {a, b} := fun x hx => hx x (SameCycle.refl _ _)
  have hclosed : ∀ x, (∀ y, y = a ∨ y = b → W y = a ∨ W y = b) → (x = a ∨ x = b) → x ∈ T := by
    intro x hW hx y hy
    obtain ⟨k, rfl⟩ := hy.exists_nat_pow_eq
    clear hy
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ', mul_apply]; exact hW _ ih
  have hfix : ∀ x, W x = x → (x = a ∨ x = b) → x ∈ T := by
    intro x hW hx y hy
    obtain ⟨k, rfl⟩ := hy.exists_nat_pow_eq
    rw [pow_apply_eq_self_of_apply_eq_self hW]
    exact hx
  have hmem : ∀ x ∈ T, W x = a ∨ W x = b :=
    fun x hx => hx _ ⟨1, by simp⟩
  have hinj := W.injective
  rw [newWindows, ← hWa]
  by_cases h₁ : W a = a
  · have hby : bypass (jump σ a b) a b = W b := by
      rw [bypass, ← hWa, h₁, swap_self, hWb]
      simp
    have haT : a ∈ T := hfix a h₁ (Or.inl rfl)
    rw [hby, if_pos h₁]
    by_cases h₂ : W b = b
    · rw [if_pos h₂, show T = {a, b} from subset_antisymm hsub
        (insert_subset haT (singleton_subset_iff.2 (hfix b h₂ (Or.inr rfl)))), cycleCount,
        image_pair, ncard_pair]
      intro h
      obtain ⟨k, hk⟩ := (show W.SameCycle a b from Quotient.exact h).exists_nat_pow_eq
      rw [pow_apply_eq_self_of_apply_eq_self h₁] at hk
      exact hab hk
    · rw [if_neg h₂, show T = {a} from subset_antisymm (fun x hx => (hsub hx).resolve_right
        fun (e : x = b) => ?_) (singleton_subset_iff.2 haT), cycleCount, image_singleton,
        ncard_singleton]
      subst e
      rcases hmem x hx with h | h
      · exact hab (hinj (h₁.trans h.symm))
      · exact h₂ h
  · rw [if_neg h₁, Nat.zero_add]
    by_cases h₂ : W b = b
    · rw [if_pos, show T = {b} from subset_antisymm (fun x hx => (hsub hx).resolve_left
        fun (e : x = a) => ?_) (singleton_subset_iff.2 (hfix b h₂ (Or.inr rfl))), cycleCount,
        image_singleton, ncard_singleton]
      · subst e
        rcases hmem x hx with h | h
        · exact h₁ h
        · exact hab (hinj (h.trans h₂.symm))
      · rw [bypass_of_apply_ne _ (by rw [← hWb, h₂]; exact hab.symm) hab.symm, ← hWb, h₂]
    · by_cases h₃ : W a = b ∧ W b = a
      · rw [if_pos, show T = {a, b} from subset_antisymm hsub ?_, cycleCount, image_pair,
          show (Quotient.mk (SameCycle.setoid W) b) = Quotient.mk (SameCycle.setoid W) a from
            Quotient.sound (show W.SameCycle b a from ⟨1, by simpa using h₃.2⟩),
          pair_eq_singleton, ncard_singleton]
        · have hW : ∀ y, y = a ∨ y = b → W y = a ∨ W y = b := by
            rintro y (rfl | rfl)
            · exact Or.inr h₃.1
            · exact Or.inl h₃.2
          exact insert_subset (hclosed a hW (Or.inl rfl))
            (singleton_subset_iff.2 (hclosed b hW (Or.inr rfl)))
        · rw [bypass_of_apply_eq _ (hWb.symm.trans h₃.2), ← hWa, h₃.1]
      · rw [if_neg, show T = ∅ from eq_empty_of_forall_notMem fun x hx => ?_, cycleCount,
          image_empty, ncard_empty]
        · rcases hsub hx with rfl | (rfl : x = b)
          · have hb' : b ∈ {y | W.SameCycle x y} := ⟨1, by
              simpa using (hmem x hx).resolve_left h₁⟩
            rcases hx (W b) (hb'.trans ⟨1, by simp⟩) with h | h
            · exact h₃ ⟨(hmem x hx).resolve_left h₁, h⟩
            · exact h₂ h
          · have ha' : W.SameCycle x a := ⟨1, by simpa using (hmem x hx).resolve_right h₂⟩
            rcases hx (W a) (ha'.trans ⟨1, by simp⟩) with h | h
            · exact h₁ h
            · exact h₃ ⟨h, (hmem x hx).resolve_right h₂⟩
        · by_cases h₄ : jump σ a b b = a
          · rw [bypass_of_apply_eq _ h₄, ← hWa]
            exact fun h => h₃ ⟨h, hWb.trans h₄⟩
          · rw [bypass_of_apply_ne _ h₄ hab.symm, ← hWb]
            exact h₂

end Glue

end OpenClosedTFT
