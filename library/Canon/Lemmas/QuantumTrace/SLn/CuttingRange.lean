/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.QuantumTorus
import Canon.QuantumTrace.SLn.NTriangulation

/-!
# The image of a cutting map

The cutting map of Fock–Goncharov tori has for image the span of the monomials whose exponents
agree at small vertices over the same vertex.

## Main results

* `Skein.FockGoncharovTorus.range_cutting`: the image.
-/

open Surface

noncomputable section

namespace Skein.FockGoncharovTorus

variable {R : Type*} [CommRing R] {S S₀ : Type*} [TopologicalSpace S] [TopologicalSpace S₀]
  {F E E₀ : Type*} [Fintype F] {lam : IdealTriangulation S F E}
  {lam₀ : IdealTriangulation S₀ F E₀} {pr : S₀ → S}

omit [Fintype F] in
/-- Every small vertex has a copy on the cut surface. -/
theorem surjective_projectVertex (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) (n : ℕ) :
    Function.Surjective (projectVertex h (n := n)) := fun u => by
  obtain ⟨⟨f, b⟩, hb⟩ := u.2
  exact ⟨lam₀.smallVertex f b, Subtype.ext ((h f _).trans hb)⟩

/-- **The image of cutting: matched exponents.** -/
theorem range_cutting (ω : Rˣ) (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) (n : ℕ) :
    LinearMap.range (cutting ω h n).toLinearMap =
      Submodule.span R (QuantumTorus.e ω (lam₀.nForm n) '' {a : lam₀.smallVertices n → ℤ |
        ∀ u v, projectVertex h u = projectVertex h v → a u = a v}) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [LinearMap.range_eq_map, ← QuantumTorus.span_e, Submodule.map_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨fun v => k (projectVertex h v), fun u v huv => by
      simp only [huv], ?_⟩
    simp [cutting, QuantumTorus.lift_e]
  · rintro _ ⟨a, ha, rfl⟩
    choose s hs using surjective_projectVertex h n
    refine ⟨QuantumTorus.e ω (lam.nForm n) fun u => a (s u), ?_⟩
    simp only [AlgHom.toLinearMap_apply, cutting, QuantumTorus.lift_e]
    exact congrArg _ (funext fun v => ha _ _ (hs _))

end Skein.FockGoncharovTorus
