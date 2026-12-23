import Canon.Lemmas.Perm.FirstReturn

/-!
# Permutations with one cycle, and first-return maps

* `Equiv.Perm.forall_sameCycle_iff_of_first_return`: let `f` be a first-return map of the
  permutation `g` along an injection `Ψ` such that every cycle of `g` meets the image of `Ψ`.
  Then `g` runs through all its points in one cycle exactly when `f` does.
-/

namespace Equiv.Perm

variable {G X : Type*}

/-- If `f` is a first-return map of `g` along the injection `Ψ`, the images of two points on one
cycle of `f` lie on one cycle of `g`. -/
theorem sameCycle_apply_of_first_return (f : Perm G) (g : Perm X) (Ψ : G → X)
    (hfr : ∀ x, ∃ n : ℕ, (g ^ n) (Ψ x) = Ψ (f x)) {x x' : G} (h : f.SameCycle x x') :
    g.SameCycle (Ψ x) (Ψ x') := by
  refine SameCycle.rel_of_forall_rel_apply (r := fun a b => g.SameCycle (Ψ a) (Ψ b))
    ⟨fun a => SameCycle.refl _ _, fun hab => hab.symm, fun hab hbc => hab.trans hbc⟩
    (fun a => ?_) h
  obtain ⟨n, hn⟩ := hfr a
  exact ⟨n, by rw [zpow_natCast, hn]⟩

/-- Let `f` be a first-return map of `g` along the injection `Ψ`, and let every cycle of `g`
meet the image of `Ψ`. Then `g` runs through all points in one cycle if and only if `f` does. -/
theorem forall_sameCycle_iff_of_first_return [Finite X] (f : Perm G) (g : Perm X) (Ψ : G → X)
    (hΨ : Function.Injective Ψ)
    (hfr : ∀ x, ∃ n : ℕ, 0 < n ∧ (g ^ n) (Ψ x) = Ψ (f x) ∧
      ∀ i : ℕ, 0 < i → i < n → (g ^ i) (Ψ x) ∉ Set.range Ψ)
    (hcov : ∀ y : X, ∃ x, g.SameCycle (Ψ x) y) :
    (∀ a b, g.SameCycle a b) ↔ ∀ x x', f.SameCycle x x' := by
  constructor
  · intro h x x'
    exact sameCycle_of_first_return f g Ψ hΨ hfr x x' (h _ _)
  · intro h a b
    obtain ⟨x, hx⟩ := hcov a
    obtain ⟨x', hx'⟩ := hcov b
    have key := sameCycle_apply_of_first_return f g Ψ
      (fun u => (hfr u).imp fun n hn => hn.2.1) (h x x')
    exact hx.symm.trans (key.trans hx')

end Equiv.Perm
