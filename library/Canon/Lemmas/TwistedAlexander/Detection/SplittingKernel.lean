/-
A split residually finite group whose push-offs satisfy the conditions has a finitely generated
kernel.
-/
import Canon.Lemmas.TwistedAlexander.Detection.Endgame
import Canon.Lemmas.TwistedAlexander.Detection.Splitting

/-!
# The kernel of the height of a split group

Let a residually finite group split along `p m : A → B` with `A` free, both groups finitely
generated, and let the two conditions hold at the kernel of every homomorphism of `B` to a finite
group in which `p` and `m` are conjugate.  Then the push-offs are injective, so the base embeds,
so they are bijective, and the kernel of the height is the finitely generated base.

* `TwistedAlexanderB.Detection.IsSplitting.fg_ker_of_conditions`
-/

namespace TwistedAlexanderB.Detection

variable {π A B : Type} [Group π] [Group A] [Group B] [IsFreeGroup A] [Group.FG A] [Group.FG B]
  [Group.ResiduallyFinite π] {φ : π →* Multiplicative ℤ} {p m : A →* B} {j : B →* π} {t : π}

/-- **The kernel of the height is finitely generated** when the two conditions hold at every
extendable homomorphism of the base to a finite group. -/
theorem IsSplitting.fg_ker_of_conditions (hs : IsSplitting φ p m j t)
    (h : ∀ (H : Type) [Group H] [Finite H] (β : B →* H) (g : H),
      (∀ a, g * β (p a) * g⁻¹ = β (m a)) →
        (p.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap p ≤ ⁅β.ker.comap p, β.ker.comap p⁆) ∧
        (m.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap m ≤ ⁅β.ker.comap m, β.ker.comap m⁆)) :
    φ.ker.FG := by
  have hp : Function.Injective p := injective_of_bijective_comp p (fun S _ _ _ =>
    (TwistedAlexanderB.bijective_comp_of_isSolvable p m h S).1) fun a ha =>
    exists_isPGroup_apply_ne_one 2 ha
  have hm : Function.Injective m := injective_of_bijective_comp m (fun S _ _ _ =>
    (TwistedAlexanderB.bijective_comp_of_isSolvable p m h S).2) fun a ha =>
    exists_isPGroup_apply_ne_one 2 ha
  obtain ⟨hp', hm'⟩ := bijective_of_residuallyFinite p m h j (hs.injective hp hm) t hs.conj
  exact hs.fg_ker hp'.2 hm'.2

end TwistedAlexanderB.Detection
