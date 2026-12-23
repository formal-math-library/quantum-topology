/-
Involutions in a subgroup of index at most two of a group with a retraction.
-/
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Involutions below a retraction

A group has a retraction to a group `P` such that its involutions are conjugate to involutions of
`P`, and in `P` the kernel of a character that is odd on an involution has no involution.  Then in
a subgroup holding all conjugates of `P` either every character kills the involutions, or a
character of the whole group is not trivial there and has a kernel without involutions.

## Main results

* `NormalSurfaces.Haken.forall_hom_involution_or_exists_hom`.
-/

namespace NormalSurfaces.Haken

variable {G P H : Type*} [Group G] [Group P] [Group H]

/-- **Even involutions, or a character with a kernel without involutions.** -/
theorem forall_hom_involution_or_exists_hom (r : G →* P) (j : P →* G) (hrj : ∀ p, r (j p) = p)
    (hinv : ∀ g : G, g * g = 1 → ∃ h b, b * b = 1 ∧ g = h * j b * h⁻¹)
    (hker : ∀ (χ : P →* Multiplicative (ZMod 2)) (d k : P),
      d * d = 1 → χ d ≠ 1 → k * k = 1 → χ k = 1 → k = 1)
    {F : H →* G} (hF : Function.Injective F) (hrange : ∀ h p, h * j p * h⁻¹ ∈ F.range) :
    (∀ g : H, g * g = 1 → ∀ χ : H →* Multiplicative (ZMod 2), χ g = 1) ∨
      ∃ χ : G →* Multiplicative (ZMod 2), χ.comp F ≠ 1 ∧
        ∀ g : G, g * g = 1 → χ g = 1 → g = 1 := by
  by_cases hall : ∀ g : H, g * g = 1 → ∀ χ : H →* Multiplicative (ZMod 2), χ g = 1
  · exact Or.inl hall
  push Not at hall
  obtain ⟨g, hg, ψ, hψ⟩ := hall
  obtain ⟨h, b, hb, hgb⟩ := hinv (F g) (by rw [← map_mul, hg, map_one])
  let conj : P →* F.range :=
    (((MulAut.conj h).toMonoidHom).comp j).codRestrict F.range fun p => hrange h p
  let χP : P →* Multiplicative (ZMod 2) :=
    ψ.comp ((MonoidHom.ofInjective hF).symm.toMonoidHom.comp conj)
  have hχb : χP b = ψ g := congrArg ψ <| (MonoidHom.ofInjective hF).injective <| by
    show (MonoidHom.ofInjective hF) ((MonoidHom.ofInjective hF).symm (conj b)) = _
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext hgb.symm
  have hconj : ∀ u p, χP (r (u * j p * u⁻¹)) = χP p := fun u p => by
    rw [map_mul, map_mul, map_mul, map_mul, hrj, mul_comm (χP (r u)), mul_assoc, ← map_mul χP,
      ← map_mul r, mul_inv_cancel, map_one, map_one, mul_one]
  refine Or.inr ⟨χP.comp r, fun h1 => hψ ?_, fun u hu hχu => ?_⟩
  · have h2 := DFunLike.congr_fun h1 g
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hgb, hconj, hχb] at h2
    exact h2
  · obtain ⟨v, k, hk, rfl⟩ := hinv u hu
    rw [MonoidHom.comp_apply, hconj] at hχu
    rw [hker χP b k hb (hχb ▸ hψ) hk hχu, map_one, mul_one, mul_inv_cancel]

end NormalSurfaces.Haken
