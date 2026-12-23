/-
Boundary elements of the free pieces of a chain of fillings.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Sections
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Boundary elements

Sections do not depend on the marked elements beyond their conjugacy classes and orientations, if
these die in the base. In a free group a generator and its product with a word in the other
generators are not conjugate, up to inverse.

## Main results

* `Manifold3.CyclicSurgery.Tower.HasSections.congr`
* `Manifold3.CyclicSurgery.Tower.mul_of_ne_conj`
-/

namespace Manifold3.CyclicSurgery.Tower

universe u

/-- **Sections move along conjugacy and inversion** of marked elements that die in the base. -/
theorem HasSections.congr {G P : Type u} [Group G] [Group P] {J : Type*} {p : G →* P}
    {e e' : J → G} (h : HasSections p e) (c : J → G) (ε : J → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (he' : ∀ j, e' j = c j * e j ^ ε j * (c j)⁻¹) (he : ∀ j, p (e j) = 1) : HasSections p e' := by
  intro E V _ _ π ι hπ hι hker hconj r hr
  choose l hl using fun j => hπ (c j)
  have hεε : ∀ j (x : E), (x ^ ε j) ^ ε j = x := fun j x => by
    rcases hε j with h1 | h1 <;> simp [h1]
  have hεε' : ∀ j, (e j ^ ε j) ^ ε j = e j := fun j => by
    rcases hε j with h1 | h1 <;> simp [h1]
  obtain ⟨s, hs, hsr⟩ := h E V π ι hπ hι hker hconj (fun j => ((l j)⁻¹ * r j * l j) ^ ε j)
    fun j => by
    rw [map_zpow, map_mul, map_mul, map_inv, hl, hr, he', ← hεε' j]
    congr 1
    rw [hεε' j]
    group
  refine ⟨s, hs, fun j => ?_⟩
  obtain ⟨f, hf⟩ : s (c j) * (l j)⁻¹ ∈ ι.range := hker ▸ MonoidHom.mem_ker.2 (by
    rw [map_mul, map_inv, hl, ← MonoidHom.comp_apply, hs, MonoidHom.id_apply, mul_inv_cancel])
  have hcomm : r j * ι f * (r j)⁻¹ = ι f := by
    have hp : p (π (r j)) = 1 := by rw [hr, he', map_mul, map_mul, map_zpow, he]; simp
    conv_lhs => rw [show f = .ofAdd f.toAdd from rfl, hconj, hp]
    simp
  rw [he', map_mul, map_mul, map_zpow, map_inv, hsr, hεε]
  calc s (c j) * ((l j)⁻¹ * r j * l j) * (s (c j))⁻¹
      = ι f * r j * (ι f)⁻¹ := by rw [hf]; group
    _ = r j * ι f * (r j)⁻¹ * r j * (ι f)⁻¹ := by rw [hcomm]
    _ = r j := by group

/-- A generator times a word, other than `1`, in the other generators is not conjugate to the
generator, up to inverse. -/
theorem mul_of_ne_conj {σ τ : Type*} {R : FreeGroup σ} (hR : R ≠ 1) (t : τ)
    (g : FreeGroup (σ ⊕ τ)) :
    FreeGroup.map Sum.inl R * FreeGroup.of (Sum.inr t) ≠ g * FreeGroup.of (Sum.inr t) * g⁻¹ ∧
      FreeGroup.map Sum.inl R * FreeGroup.of (Sum.inr t) ≠
        g * (FreeGroup.of (Sum.inr t))⁻¹ * g⁻¹ := by
  let φ : FreeGroup (σ ⊕ τ) →* FreeGroup σ := FreeGroup.lift (Sum.elim FreeGroup.of fun _ => 1)
  have hφ : φ.comp (FreeGroup.map Sum.inl) = MonoidHom.id _ := by ext x; simp [φ]
  constructor <;> intro h <;> refine hR ?_ <;>
    simpa [φ, show φ (FreeGroup.map Sum.inl R) = R from DFunLike.congr_fun hφ R] using congrArg φ h

end Manifold3.CyclicSurgery.Tower
