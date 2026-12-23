/-
Signs of framings of two operators compare the orientations of their determinant lines.
-/
import Canon.Lemmas.Supplements.DeterminantLine.FramingSigns
import Canon.Lemmas.Supplements.DeterminantLine.Transport

/-!
# Signs that compare two orientations

Let the framings of two operators have signs, which other framings change by their relative signs.
Then the orientations of the two determinant lines correspond to each other.

## Main result

* `Supplements.DeterminantLine.existsUnique_equiv_ray_of_sign`
-/

open SingularInstanton Module

noncomputable section

namespace Supplements.DeterminantLine

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {A B : U → T}

/-- **Signs of pairs of framings compare orientations.**  Let framings of the maps `A` and `B` have
a sign, which other framings change by their relative signs.  Then there is exactly one bijection
between the orientations of the determinant lines that relates the framings with the sign one. -/
theorem existsUnique_equiv_ray_of_sign (hA : IsLinearMap ℝ fun u : U0 => A u)
    (hB : IsLinearMap ℝ fun u : U0 => B u) (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0)
    (h0 : (fun _ => 0) ∈ Q0) {f₀ g₀ : Border U T} (hf₀ : f₀.IsFraming A U0 T0 Q0)
    (hg₀ : g₀.IsFraming B U0 T0 Q0) {s : Border U T → Border U T → ℤˣ}
    (hs : ∀ {f g f' g'}, f.IsFraming A U0 T0 Q0 → g.IsFraming B U0 T0 Q0 →
      f'.IsFraming A U0 T0 Q0 → g'.IsFraming B U0 T0 Q0 →
      (s f g * s f' g' : ℤˣ) = relSign A U0 T0 Q0 f f' * relSign B U0 T0 Q0 g g') :
    ∃! e : Ray ℝ (Line hA T0) ≃ Ray ℝ (Line hB T0), ∀ {f g o}, f.IsFraming A U0 T0 Q0 →
      g.IsFraming B U0 T0 Q0 → IsInducedBy f o → (IsInducedBy g (e o) ↔ s f g = 1) := by
  have hu (a b : ℤˣ) : ((a * b : ℤˣ) : ℤ) = 1 ↔ a = b := by
    revert a b
    decide
  have k₁ {f} (hf : f.IsFraming A U0 T0 Q0) : relSign A U0 T0 Q0 f f = 1 :=
    relSign_self hf U0.zero_mem T0.zero_mem hA.map_zero
  have k₂ {g} (hg : g.IsFraming B U0 T0 Q0) : relSign B U0 T0 Q0 g g = 1 :=
    relSign_self hg U0.zero_mem T0.zero_mem hB.map_zero
  obtain ⟨σ, h₁⟩ := exists_equiv_units hA T0 hQ h0 hf₀ (u := fun f => s f.1 g₀) fun f f' => by
    rw [← hu, hs f.2 hg₀ f'.2 hg₀, k₂ hg₀, mul_one]
  obtain ⟨τ, h₂⟩ := exists_equiv_units hB T0 hQ h0 hg₀ (u := fun g => s f₀ g₀ * s f₀ g.1)
    fun g g' => by
      rw [mul_right_inj, ← hu, hs hf₀ g.2 hf₀ g'.2, k₁ hf₀, one_mul]
  have key {f g o} (hf : f.IsFraming A U0 T0 Q0) (hg : g.IsFraming B U0 T0 Q0)
      (ho : IsInducedBy f o) : IsInducedBy g (τ.symm (σ o)) ↔ s f g = 1 := by
    obtain ⟨o', ho'⟩ := exists_isInducedBy (hD := hB) (f := g) ⟨hg.1, fun _ => trivial, hg.2.2⟩
    have h3 : IsInducedBy g (τ.symm (σ o)) ↔ σ o = τ o' :=
      ⟨fun h => by rw [← τ.apply_symm_apply (σ o), h.unique hg ho'],
        fun h => by rwa [h, τ.symm_apply_apply]⟩
    rw [h3, h₁ ⟨f, hf⟩ o ho, h₂ ⟨g, hg⟩ o' ho']
    have h4 : s f g * s f₀ g₀ = (s f g₀ * s f₀ g₀) * (s f₀ g * s f₀ g₀) := Units.ext (by
      rw [Units.val_mul (_ * _), hs hf hg hf₀ hg₀, hs hf hg₀ hf₀ hg₀, hs hf₀ hg hf₀ hg₀, k₁ hf₀,
        k₂ hg₀, mul_one, one_mul])
    generalize s f g = a, s f₀ g₀ = b, s f g₀ = c, s f₀ g = d at h4 ⊢
    revert a b c d
    decide
  refine ⟨σ.trans τ.symm, key, fun e he => Equiv.ext fun o => ?_⟩
  obtain ⟨e₁, h₃⟩ := exists_equiv_isInducedBy hA T0 hQ h0 hf₀
  obtain ⟨e₂, h₄⟩ := exists_equiv_isInducedBy hB T0 hQ h0 hg₀
  obtain ⟨⟨f, hf⟩, h₅⟩ := Quot.exists_rep (e₁.symm o)
  obtain ⟨⟨g, hg⟩, h₆⟩ := Quot.exists_rep (e₂.symm (e o))
  have ho := (h₃ ⟨f, hf⟩ o).2 ((congrArg e₁ h₅).trans (e₁.apply_symm_apply o))
  have ho' := (h₄ ⟨g, hg⟩ (e o)).2 ((congrArg e₂ h₆).trans (e₂.apply_symm_apply (e o)))
  exact ho'.unique hg ((key hf hg ho).2 ((he hf hg ho).1 ho'))

end Supplements.DeterminantLine
