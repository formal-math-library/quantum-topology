import Canon.Lemmas.Supplements.DeterminantLine.FramingRay

/-!
# Signs of framings and of orientations

If every framing of a linear map has a sign, such that two framings have the same one exactly if
their relative sign is `1`, then these are signs of the two orientations of the determinant line.

## Main result

* `Supplements.DeterminantLine.exists_equiv_units`
-/

open SingularInstanton Module

namespace Supplements.DeterminantLine

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} (hD : IsLinearMap ℝ fun u : U0 => D u) (T0 : Submodule ℝ T)

/-- **Signs of framings** which differ by the relative signs are signs of the orientations of the
determinant line. -/
theorem exists_equiv_units {Q0 : Set (U → ℝ)} (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0)
    (h0 : (fun _ => 0) ∈ Q0) {f₀ : Border U T} (hf₀ : f₀.IsFraming D U0 T0 Q0)
    {u : {f : Border U T // f.IsFraming D U0 T0 Q0} → ℤˣ}
    (hu : ∀ f g, relSign D U0 T0 Q0 f.1 g.1 = 1 ↔ u f = u g) :
    ∃ σ : Ray ℝ (Line hD T0) ≃ ℤˣ, ∀ f o, IsInducedBy f.1 o → σ o = u f := by
  obtain ⟨e, he⟩ := exists_equiv_isInducedBy hD T0 hQ h0 hf₀
  let F : (Quot fun f g : {f : Border U T // f.IsFraming D U0 T0 Q0} =>
      relSign D U0 T0 Q0 f.1 g.1 = 1) → ℤˣ := Quot.lift u fun f g => (hu f g).1
  have hF : Function.Injective F := fun x y => by
    induction x using Quot.inductionOn
    induction y using Quot.inductionOn
    exact fun h => Quot.sound ((hu _ _).2 h)
  have hF' (x) : Function.Surjective F := fun ε => by
    have h1 : F x ≠ F (e.symm (-e x)) := fun h =>
      Module.Ray.ne_neg_self (e x) (e.symm_apply_eq.1 (hF h).symm).symm
    exact ((by decide : ∀ a b c : ℤˣ, a ≠ b → c = a ∨ c = b) _ _ ε h1).elim (fun h => ⟨x, h.symm⟩)
      fun h => ⟨e.symm (-e x), h.symm⟩
  exact ⟨e.symm.trans (.ofBijective F ⟨hF, hF' (.mk _ ⟨f₀, hf₀⟩)⟩), fun f o h => congrArg F
    (e.symm_apply_eq.2 ((he f o).1 h).symm)⟩

end Supplements.DeterminantLine
