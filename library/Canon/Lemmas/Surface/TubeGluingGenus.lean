/-
The genus of the surface that is glued in pairs to a closed orientable surface.
-/
import Canon.Lemmas.Surface.BoundaryGluing.Presentation
import Canon.Lemmas.Surface.StandardGroup
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Closed surfaces from tubes

If a surface of type `(h, 2 g, 0)` has its boundary circles glued in pairs and the result is the
closed surface of genus `g`, then `h = 0`: both fundamental groups have relators that vanish in
every group of exponent two, and the numbers of their generators are `2 h + 2 g` and `2 g`.

## Main results

* `Surface.IsCircleGluing.genus_eq_zero_of_tubes`
-/

open Function

namespace Surface

/-- A relator which every assignment of generators into a group of exponent two kills puts no
restriction on the homomorphisms to it. -/
theorem card_monoidHom_presentedGroup {α : Type*} [Finite α] {r : FreeGroup α}
    (hr : ∀ f : α → Multiplicative (ZMod 2), FreeGroup.lift f r = 1) :
    Nat.card (PresentedGroup {r} →* Multiplicative (ZMod 2)) = 2 ^ Nat.card α := by
  let e : (PresentedGroup {r} →* Multiplicative (ZMod 2)) ≃ (α → Multiplicative (ZMod 2)) :=
    { toFun := fun φ x => φ (PresentedGroup.of x)
      invFun := fun f => PresentedGroup.toGroup (f := f) (by
        rintro _ rfl
        exact hr f)
      left_inv := fun φ => PresentedGroup.ext fun x => by simp
      right_inv := fun f => funext fun x => by simp }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The relator of a closed surface vanishes in every group of exponent two. -/
theorem lift_surfaceRelator_eq_one {g : ℕ} (f : Fin g ⊕ Fin g → Multiplicative (ZMod 2)) :
    FreeGroup.lift f (surfaceRelator g) = 1 := by
  simp only [surfaceRelator, map_list_prod, List.map_ofFn]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  simp only [Function.comp_apply, map_mul, map_inv, FreeGroup.lift_apply_of]
  generalize f (Sum.inl i) = a
  generalize f (Sum.inr i) = b
  revert a b
  decide

/-- The relator of a gluing without free circles vanishes in every group of exponent two. -/
theorem lift_gluingWord_eq_one {h a b : ℕ} (sg : Fin b → Bool)
    (f : (Fin h ⊕ Fin h) ⊕ GluingIndex a b 0 → Multiplicative (ZMod 2)) :
    FreeGroup.lift f (gluingWord (gluingBlocks h a sg 0)) = 1 := by
  have key : ∀ x y : Multiplicative (ZMod 2),
      x * y⁻¹ * x⁻¹ * y = 1 ∧ x * x = 1 ∧ x * y * y * x = 1 ∧ y⁻¹ * x⁻¹ * y * x = 1 := by
    decide
  simp only [gluingWord, map_list_prod, List.map_map]
  refine List.prod_eq_one fun z hz => ?_
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hz
  simp only [gluingBlocks, List.mem_reverse, List.mem_append, List.mem_map] at hB
  simp only [Function.comp_apply]
  rcases hB with ((⟨j, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
  · simp only [GluingBlock.word, map_mul, map_inv, FreeGroup.lift_apply_of]
    exact (key _ _).1
  · simp only [GluingBlock.word, map_mul, FreeGroup.lift_apply_of]
    exact (key _ 1).2.1
  · rcases sg i
    · simp only [Bool.false_eq_true, if_false, GluingBlock.word, map_mul, FreeGroup.lift_apply_of]
      exact (key _ _).2.2.1
    · simp only [if_true, GluingBlock.word, map_mul, map_inv, FreeGroup.lift_apply_of]
      exact (key _ _).2.2.2
  · exact i.elim0

/-- **Tubes carry all the genus.**  If a surface of type `(h, 2 g, 0)` becomes the closed surface
of genus `g` when its boundary circles are glued in pairs, it has genus zero. -/
theorem IsCircleGluing.genus_eq_zero_of_tubes {P : Type*} [TopologicalSpace P] {h g : ℕ}
    {γfold : Fin 0 → Circle → P} {γtube : Fin g → Bool → Circle → P}
    {γfree : Fin 0 → Circle → P} {q : P → standard g} (hP : IsOfType P h (0 + 2 * g + 0) 0)
    (hG : IsCircleGluing γfold γtube γfree q) (hq : Surjective q) : h = 0 := by
  obtain ⟨x⟩ := hP.nonempty
  obtain ⟨sg, ⟨e₁⟩⟩ := hG.exists_mulEquiv_presentedGroup hP hq (q x)
  obtain ⟨e₂⟩ := nonempty_fundamentalGroup_standard_mulEquiv g (q x)
  let e := e₁.symm.trans e₂
  have hc := Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2)) e)
  rw [card_monoidHom_presentedGroup (lift_gluingWord_eq_one sg),
    card_monoidHom_presentedGroup lift_surfaceRelator_eq_one] at hc
  have hexp := Nat.pow_right_injective le_rfl hc
  simp only [Nat.card_sum, Nat.card_fin, GluingIndex, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hexp
  omega

end Surface
