import Canon.LinearAlgebra.SuperVectorSpace.Basic

namespace EpsilonGroupWidening

/-- For `B` with three pairwise distinct elements, the group `ε(B)` is the zero group. -/
theorem epsilonGroup_eq_bot_of_three {B : Type*} {a b c : B} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : epsilonGroup B = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun f hf => funext fun x => ?_
  have h : ∀ y y' : B, y ≠ y' → f y' = -f y := hf
  have key : ∀ x y z : B, x ≠ y → x ≠ z → y ≠ z → f x = 0 := by
    intro x y z hxy hxz hyz
    have h1 := h x y hxy
    have h2 := h x z hxz
    have h3 := h y z hyz
    omega
  show f x = 0
  by_cases hxa : x = a
  · rw [hxa]
    exact key a b c hab hac hbc
  by_cases hxb : x = b
  · rw [hxb]
    exact key b a c (Ne.symm hab) hbc hac
  by_cases hxc : x = c
  · rw [hxc]
    exact key c a b (Ne.symm hac) (Ne.symm hbc) hab
  exact key x a b hxa hxb hab

/-- For `B` with at most one element, the group `ε(B)` is all of `ℤ^B`. -/
theorem epsilonGroup_eq_top_of_subsingleton {B : Type*} [Subsingleton B] :
    epsilonGroup B = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).2 fun f => ?_
  show ∀ b b' : B, b ≠ b' → f b' = -f b
  intro b b' h
  exact absurd (Subsingleton.elim b b') h

/-- The set `Fin 3` does not have two elements: the source's hypothesis fails of it. -/
theorem card_fin_three_ne_two : Nat.card (Fin 3) ≠ 2 := by
  simp

/-- At `B = Fin 3` the group `ε(B)` is the zero group. -/
theorem epsilonGroup_fin_three : epsilonGroup (Fin 3) = ⊥ :=
  epsilonGroup_eq_bot_of_three (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- At `B = Fin 3` the identification `ε(B) → ℤ` at `0` is not an isomorphism: no element of
`ε(B)` takes the value `1` at `0`. -/
theorem not_bijective_eval_fin_three :
    ¬ Function.Bijective (epsilonGroup.eval (0 : Fin 3)) := by
  intro h
  obtain ⟨f, hf⟩ := h.2 1
  have hm : ∀ g : Fin 3 → ℤ, g ∈ epsilonGroup (Fin 3) → g = 0 := by
    rw [epsilonGroup_fin_three]
    exact fun g hg => AddSubgroup.mem_bot.1 hg
  have h0 : f.1 = 0 := hm f.1 f.2
  have h1 : f.1 0 = 1 := hf
  rw [h0] at h1
  simp at h1

/-- The set `Unit` does not have two elements: the source's hypothesis fails of it. -/
theorem card_unit_ne_two : Nat.card Unit ≠ 2 := by
  simp

/-- At `B = Unit` the group `ε(B)` is all of `ℤ^B`. -/
theorem epsilonGroup_unit : epsilonGroup Unit = ⊤ :=
  epsilonGroup_eq_top_of_subsingleton

/-- At `B = Unit` the constant function `1` lies in `ε(B)`. -/
theorem const_one_mem_unit : (fun _ => 1 : Unit → ℤ) ∈ epsilonGroup Unit := by
  rw [epsilonGroup_unit]
  exact AddSubgroup.mem_top _

/-- The printed case: the set `Bool` has two elements. -/
theorem card_bool_eq_two : Nat.card Bool = 2 := by
  simp

/-- The printed case: at `B = Bool` the identification `ε(B) → ℤ` at `true` is an isomorphism. -/
theorem bijective_eval_bool : Function.Bijective (epsilonGroup.eval true) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun x => ?_),
    fun n => ⟨⟨fun x => if x = true then n else -n, ?_⟩, rfl⟩⟩
  · show f.1 x = 0
    cases x
    · rw [f.2 true false (by decide), show f.1 true = 0 from hf, neg_zero]
    · exact hf
  · intro x x' hxx'
    cases x <;> cases x' <;> simp_all

/-- The printed case: at `B = Bool` the two identifications `ε(B) → ℤ` are opposite. -/
theorem eval_false_eq_neg_eval_true (f : epsilonGroup Bool) :
    epsilonGroup.eval false f = -epsilonGroup.eval true f :=
  f.2 true false (by decide)

end EpsilonGroupWidening
