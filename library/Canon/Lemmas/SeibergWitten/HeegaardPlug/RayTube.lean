/-
Tubes about the rays of the handles, with an explicit normal section.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleCores
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# Tubes about the rays of the handles

The surfaces of all discs and pages of an aligned field run along the rays of its handles. There a
normal section is known explicitly, and we may choose it for all surfaces.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.rayTube`: tubes about the rays.
* `SeibergWitten.HeegaardPlug.AlignedField.raySection`: the normal section near the rays.
* `SeibergWitten.HeegaardPlug.AlignedField.axisFoot`: its retraction to the rays.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.raySection_handle`: the section in the coordinates of the
  handles.
-/

open Metric FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

/-- The projection to the time and the direction of the axis. -/
def axisProjection : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (innerSL ℝ 1).smulRight 1 + (innerSL ℝ (VortexSurface.unit 1)).smulRight (VortexSurface.unit 1)

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)

/-- The closed tubes of the radius `r` about the rays of the handles, from the length `l₁` to the
length `l₂`. -/
def rayTube (l₁ l₂ r : ℝ) : Set M :=
  ⋃ j, N.handle j '' {p | p 0 ∈ Icc l₁ l₂ ∧ p 1 ^ 2 + p 2 ^ 2 ≤ r ^ 2}

open Classical in
/-- The point of the axis with the same place, for points of the handles. -/
def axisFoot (y : M) : M :=
  if h : ∃ j, y ∈ (N.handle j).target then
    N.handle h.choose (spacePoint ((N.handle h.choose).symm y 0, 0)) else y

/-- In the handle `j` the multiple of the spinor `x j` by the function `h` of the place on the
axis. -/
def axisField (x : Fin g ⊕ Fin g → ℍ[ℝ]) (h : ℝ → ℝ) (y : M) : ℍ[ℝ] :=
  ∑ j, N.coreFunction (Pi.single j fun p => h (p 0)) y • x j

/-- The normal section near the rays, for the unit field `v` and the direction `n` of the
spinors. -/
def raySection (x : Fin g ⊕ Fin g → ℍ[ℝ]) (n : M → Fin 3 → ℝ) (v : ℝ → M → Fin 3 → ℝ) (t : ℝ)
    (y : M) : ℍ[ℝ] :=
  alphaPart (v t y) (n y) (N.axisField x (fun r => 2 * μ / H.rate r) y)

/-- The spinor of the Dirac operator of this section. -/
def raySpinor (x : Fin g ⊕ Fin g → ℍ[ℝ]) (n : M → Fin 3 → ℝ) (v : ℝ → M → Fin 3 → ℝ) (t : ℝ)
    (y : M) : ℍ[ℝ] :=
  betaPart (v t y) (n y) (N.axisField x (fun r => H.rate r / μ) y)

variable (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B)

include hp

theorem axisFoot_handle : N.axisFoot (N.handle j p) = N.handle j (spacePoint (p 0, 0)) := by
  have h1 : p ∈ (N.handle j).source := (N.isScaled j).source_eq ▸ hp
  have h2 : ∃ i, N.handle j p ∈ (N.handle i).target := ⟨j, (N.handle j).map_source h1⟩
  have h3 : h2.choose = j := by
    by_contra h
    exact disjoint_left.1 (N.disjoint h) (.inl h2.choose_spec) (.inl ((N.handle j).map_source h1))
  rw [axisFoot, dif_pos h2, h3, (N.handle j).left_inv h1]

theorem axisField_handle (x : Fin g ⊕ Fin g → ℍ[ℝ]) (h : ℝ → ℝ) :
    N.axisField x h (N.handle j p) = h (p 0) • x j := by
  rw [axisField, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij => ?_]
  · rw [N.coreFunction_handle hp, Pi.single_eq_same]
  · rw [N.coreFunction_handle hp, Pi.single_eq_of_ne hij.symm, Pi.zero_apply, zero_smul]

variable (x : Fin g ⊕ Fin g → ℍ[ℝ]) (n : M → Fin 3 → ℝ) (v : ℝ → M → Fin 3 → ℝ) (t : ℝ)

theorem raySection_handle : N.raySection x n v t (N.handle j p) =
    (2 * μ / H.rate (p 0)) • alphaPart (v t (N.handle j p)) (n (N.handle j p)) (x j) := by
  rw [raySection, N.axisField_handle j hp, alphaPart, alphaPart, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, smul_comm]

theorem raySpinor_handle : N.raySpinor x n v t (N.handle j p) =
    (H.rate (p 0) / μ) • betaPart (v t (N.handle j p)) (n (N.handle j p)) (x j) := by
  rw [raySpinor, N.axisField_handle j hp, betaPart, betaPart, mul_smul_comm, smul_mul_assoc,
    ← smul_add, smul_comm]

end SeibergWitten.HeegaardPlug.AlignedField
