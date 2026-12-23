/-
Supported families of one factor of a product, with a stage that depends on the other factor.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Fibred supported families

A family supported in `U ⊆ B` and a smooth function `β` on `A` that vanishes outside a compact
subset of `V` give the family `(a, b) ↦ (a, Φ (t * β a) b)`, supported in `V ×ˢ U`; likewise
with the factors exchanged.

## Main results

* `Manifold.IsSupportedFamily.fibre_snd`, `Manifold.IsSupportedFamily.fibre_fst`.
-/

open Set Function
open scoped ContDiff

namespace Manifold

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {B : Type*} [NormedAddCommGroup B]
  [NormedSpace ℝ B] {V C : Set A} {U : Set B} {Φ : ℝ → B → B} {β : A → ℝ}

/-- A supported family of the second factor, run for a time that depends on the first. -/
theorem IsSupportedFamily.fibre_snd (hΦ : IsSupportedFamily U Φ) (hβ : ContDiff ℝ ∞ β)
    (hC : IsCompact C) (hCV : C ⊆ V) (hβ0 : ∀ a ∉ C, β a = 0) :
    IsSupportedFamily (V ×ˢ U) fun t (p : A × B) => (p.1, Φ (t * β p.1) p.2) := by
  obtain ⟨h1, h2, ⟨Φ', h3, h4⟩, K, hK, hKU, hid⟩ := hΦ
  have ht : ContDiff ℝ ∞ fun q : ℝ × A × B => q.1 * β q.2.1 :=
    contDiff_fst.mul (hβ.comp (contDiff_fst.comp contDiff_snd))
  have hsm : ∀ {g : ℝ → B → B}, ContDiff ℝ ∞ (uncurry g) →
      ContDiff ℝ ∞ (uncurry fun t (p : A × B) => (p.1, g (t * β p.1) p.2)) := fun {g} hg =>
    (contDiff_fst.comp contDiff_snd).prodMk
      (hg.comp (ht.prodMk (contDiff_snd.comp contDiff_snd)))
  refine ⟨hsm h1, fun p => by simp [h2],
    ⟨fun t p => (p.1, Φ' (t * β p.1) p.2), hsm h3, fun t p => by simp [(h4 _ _).1, (h4 _ _).2]⟩,
    C ×ˢ K, hC.prod hK, prod_mono hCV hKU, fun t p hp => ?_⟩
  by_cases ha : p.1 ∈ C
  · simp [hid _ p.2 fun hb => hp ⟨ha, hb⟩]
  · simp [hβ0 _ ha, h2]

/-- A supported family of the first factor, run for a time that depends on the second. -/
theorem IsSupportedFamily.fibre_fst (hΦ : IsSupportedFamily U Φ) (hβ : ContDiff ℝ ∞ β)
    (hC : IsCompact C) (hCV : C ⊆ V) (hβ0 : ∀ a ∉ C, β a = 0) :
    IsSupportedFamily (U ×ˢ V) fun t (p : B × A) => (Φ (t * β p.2) p.1, p.2) := by
  obtain ⟨h1, h2, ⟨Φ', h3, h4⟩, K, hK, hKU, hid⟩ := hΦ
  have ht : ContDiff ℝ ∞ fun q : ℝ × B × A => q.1 * β q.2.2 :=
    contDiff_fst.mul (hβ.comp (contDiff_snd.comp contDiff_snd))
  have hsm : ∀ {g : ℝ → B → B}, ContDiff ℝ ∞ (uncurry g) →
      ContDiff ℝ ∞ (uncurry fun t (p : B × A) => (g (t * β p.2) p.1, p.2)) := fun {g} hg =>
    (hg.comp (ht.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd)
  refine ⟨hsm h1, fun p => by simp [h2],
    ⟨fun t p => (Φ' (t * β p.2) p.1, p.2), hsm h3, fun t p => by simp [(h4 _ _).1, (h4 _ _).2]⟩,
    K ×ˢ C, hK.prod hC, prod_mono hKU hCV, fun t p hp => ?_⟩
  by_cases ha : p.2 ∈ C
  · simp [hid _ p.1 fun hb => hp ⟨hb, ha⟩]
  · simp [hβ0 _ ha, h2]

end Manifold
