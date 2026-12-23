/-
Classes of local sections of the spinor line bundle with the same zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionQuotient

/-!
# Local sections with prescribed zeros

To join and to smooth sections with given zeros one only needs that the local sections have
continuous quotients without zeros, and that smooth combinations with such a quotient are sections
of the same kind.

## Main definition

* `SeibergWitten.VortexSurface.PrescribesZeros`: these classes of local sections.

## Main result

* `SeibergWitten.VortexSurface.prescribesZeros_isMovingSectionAt`: sections with zeros along a
  surface.
-/

open Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The sections `σ` with `G σ p` near the points `p` have the same zeros: they have continuous
quotients without zeros, and a smooth combination that has such a quotient is one of them. -/
structure PrescribesZeros (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (G : (ℝ → Y → ℍ[ℝ]) → ℝ × Y → Prop) : Prop where
  exists_section (p : ℝ × Y) : ∃ σ, G σ p
  eventually {σ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y} (h : G σ p) : ∀ᶠ q in 𝓝 p, G σ q
  frequently_ne_zero {σ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y} (h : G σ p) : ∃ᶠ q in 𝓝 p, σ q.1 q.2 ≠ 0
  isComparableAt {σ τ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y} (h : G σ p) (h' : G τ p) :
    IsComparableAt he u σ τ p
  of_sum {σ τ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y} {s : Finset (ℝ × Y)} {c : ℝ × Y → ℝ × Y → ℂ}
    {ρ : ℝ × Y → ℝ → Y → ℍ[ℝ]} (h : G τ p) (h' : IsComparableAt he u σ τ p)
    (hρ : ∀ i ∈ s, G (ρ i) p)
    (hc : ∀ i ∈ s, ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (c i) q)
    (hσ : ∀ᶠ q in 𝓝 p, σ q.1 q.2 =
      ∑ i ∈ s, spinorSMul (direction he u q.2) (c i q) (ρ i q.1 q.2)) : G σ p

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

section Rules

variable {G : (ℝ → Y → ℍ[ℝ]) → ℝ × Y → Prop} {σ τ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}
  (hG : PrescribesZeros he u G) (h : G σ p)
include hG h

/-- Multiples of a section by a smooth function without zeros. -/
theorem PrescribesZeros.of_spinorSMul {a : ℝ × Y → ℂ}
    (ha : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ a q) (h0 : a p ≠ 0)
    (hτ : ∀ᶠ q in 𝓝 p, τ q.1 q.2 = spinorSMul (direction he u q.2) (a q) (σ q.1 q.2)) : G τ p := by
  refine hG.of_sum (s := {p}) (c := fun _ => a) (ρ := fun _ => σ) h ⟨a, ?_⟩ (fun _ _ => h)
    (fun _ _ => ha) (by simpa using hτ)
  filter_upwards [ha, ha.self_of_nhds.continuousAt.eventually_ne h0, hτ] with q h1 h2 h3
    using ⟨h1.continuousAt, h2, h3⟩

/-- The conditions are local. -/
theorem PrescribesZeros.congr (hτ : ∀ᶠ q in 𝓝 p, τ q.1 q.2 = σ q.1 q.2) : G τ p :=
  hG.of_spinorSMul h (a := fun _ => 1) (.of_forall fun _ => contMDiffAt_const) one_ne_zero
    (hτ.mono fun q hq => by simp [hq, spinorSMul])

end Rules

variable {v : ℝ → Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e} {k : ι → ℕ} {C : Set (ℝ × Y)}

/-- **Sections with zeros along a surface**, if there are such sections near every point. -/
theorem prescribesZeros_isMovingSectionAt [T2Space Y] [CompactSpace Y] [Finite ι]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : ℝ × Y => v q.1 q.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hT : ∀ i t, ∀ q : ℝ × ℂ, ‖q.2‖ < (T i).radius →
      v t (T i q) = ![1, 0, 0] ∧ direction he u (T i q) = ![-1, 0, 0])
    (hC : ∀ p, ∃ τ, IsMovingSectionAt he u T k C v τ p) :
    PrescribesZeros he u (IsMovingSectionAt he u T k C v) where
  exists_section := hC
  eventually h := h.eventually hn hn1 hT (.of_forall hC)
  frequently_ne_zero h := h.frequently_ne_zero
  isComparableAt h h' := h.isComparableAt hn hn1 hv hv1 hT h'
  of_sum h h' hρ hc hσ := h.of_sum hn hn1 hT h' hρ hc hσ

end SeibergWitten.VortexSurface
