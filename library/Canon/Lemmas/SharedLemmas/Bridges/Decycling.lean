import Canon.Lemmas.Garside.SummitRepresentative
import Canon.Lemmas.Braid.DualSummit

/-!
# Decycling by canonical forms and by greatest lower bounds

The official relation `Garside.IsDecycling` moves the last factor of a left-canonical form to the
front. The solution of the conjugacy problem works with `Garside.Summit.IsDecyclingStep`, which
finds the conjugator as a greatest lower bound in the order of prefixes and needs no canonical form.
The two relations are equal for every Garside structure, and so in the braid group on any number of
strands, for the Artin generators and for the band generators. Without a Garside structure they can
differ: for the integers with the generator `1` and `Δ = 0`, the integer `1` has no canonical form,
but it is its own decycling by greatest lower bounds.
-/

namespace SharedLemmas

open Garside Garside.Summit Braid

variable {G : Type*} [Group G] {S : Set G} {Δ : G}

/-- For a Garside structure the two decyclings are the same relation. -/
theorem isDecycling_eq_isDecyclingStep {ℓ : G → ℤ} (h : Hyp S Δ ℓ) :
    IsDecycling S Δ = IsDecyclingStep S Δ :=
  funext fun _ => funext fun _ => propext h.isDecycling_iff_isDecyclingStep

/-- In a group with one element the two decyclings are the same relation. -/
theorem isDecycling_eq_isDecyclingStep_of_subsingleton [Subsingleton G] :
    IsDecycling S Δ = IsDecyclingStep S Δ := by
  have hle (x y : G) : Le S x y := Subsingleton.elim x y ▸ Le.refl x
  exact funext fun W => funext fun W' => propext (iff_of_true
    (Or.inl ⟨0, ⟨by simp, List.isChain_nil, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩)
    ⟨1, ⟨hle _ _, hle _ _, fun _ _ _ => hle _ _⟩, Subsingleton.elim _ _⟩)

/-- A braid group on fewer than two strands has one element. -/
theorem subsingleton_braidGroup {n : ℕ} (hn : n < 2) : Subsingleton (BraidGroup n) := by
  have : IsEmpty (Fin (n - 1)) := ⟨fun i => absurd i.isLt (by omega)⟩
  have h := BraidGroup.closure_range_σ n
  rw [Set.range_eq_empty, Subgroup.closure_empty] at h
  exact Subgroup.subsingleton_iff.1 (subsingleton_of_bot_eq_top h)

/-- **Decycling of braids.** In the braid group with the Artin generators and the half twist the
two decyclings are the same relation. -/
theorem isDecycling_eq_isDecyclingStep_artin (n : ℕ) :
    IsDecycling (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)) (garside n) =
      IsDecyclingStep (Set.range BraidGroup.σ) (garside n) := by
  rcases lt_or_ge n 2 with hn | hn
  · have := subsingleton_braidGroup hn
    exact isDecycling_eq_isDecyclingStep_of_subsingleton
  · exact isDecycling_eq_isDecyclingStep (summitHyp n hn)

/-- **Decycling of braids, dual structure.** In the braid group with the band generators and the
element `δ` the two decyclings are the same relation. -/
theorem isDecycling_eq_isDecyclingStep_band (n : ℕ) :
    IsDecycling (bandGenerators n) (dualGarside n) =
      IsDecyclingStep (bandGenerators n) (dualGarside n) := by
  rcases lt_or_ge n 2 with hn | hn
  · have := subsingleton_braidGroup hn
    exact isDecycling_eq_isDecyclingStep_of_subsingleton
  · exact isDecycling_eq_isDecyclingStep (dualSummitHyp n hn)

/-- Without a Garside structure the two relations can differ. For the integers, written
multiplicatively, with the generator `1` and `Δ = 0`, the integer `1` is its own decycling by
greatest lower bounds and has no decycling by canonical forms. -/
theorem isDecyclingStep_and_not_isDecycling :
    IsDecyclingStep {Multiplicative.ofAdd (1 : ℤ)} 1 (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 1) ∧
      ∀ W', ¬IsDecycling {Multiplicative.ofAdd (1 : ℤ)} 1 (Multiplicative.ofAdd 1) W' := by
  have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ Submonoid.closure {Multiplicative.ofAdd (1 : ℤ)} :=
    Submonoid.subset_closure rfl
  have hnonneg {A : Multiplicative ℤ}
      (hA : A ∈ Submonoid.closure {Multiplicative.ofAdd (1 : ℤ)}) : 0 ≤ A.toAdd := by
    obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hA
    simp
  have hsimple {A : Multiplicative ℤ} (hA : A ∈ simples {Multiplicative.ofAdd (1 : ℤ)} 1) :
      A = 1 := by
    have h₁ := hnonneg hA.1
    have h₂ := hnonneg hA.2
    rw [mul_one, toAdd_inv] at h₂
    exact Multiplicative.toAdd.injective (by rw [toAdd_one]; omega)
  refine ⟨⟨Multiplicative.ofAdd 1, ⟨?_, ?_, fun t ht _ => ?_⟩, by simp⟩, ?_⟩
  · simpa using Le.refl (S := {Multiplicative.ofAdd (1 : ℤ)}) _
  · simpa [Le] using hmem
  · simpa using ht
  · rintro W' (⟨u, hW, -⟩ | ⟨u, l, A, hW, -⟩)
    · simpa using hW.2.2
    · have hA := hW.1 A (by simp)
      exact hA.2.1 (hsimple hA.1)

end SharedLemmas
