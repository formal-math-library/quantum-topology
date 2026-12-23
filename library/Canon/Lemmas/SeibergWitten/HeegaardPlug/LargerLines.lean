/-
Lines in a plug with larger bounds.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLines
import Canon.Lemmas.SeibergWitten.VortexSurface.LargerBounds

/-!
# Lines in a plug with larger bounds

The wide curve of a line in a plug keeps its properties if the bounds of the strip become larger. So
one line serves for all strips whose bounds are large.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.withBounds`: **the same line**, with larger
  bounds.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten

section Class

variable {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Nearly complex linear equations, with a larger constant. -/
theorem VortexSurface.WideCurve.IsLinearClass.mono {c c' : ℝ} {s : Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ}
    {θ : ℝ → Y → ℝ} {Start} (h : WideCurve.IsLinearClass he u c s v θ Start) (hc : c ≤ c') :
    WideCurve.IsLinearClass he u c' s v θ Start where
  exists_norm_le := h.exists_norm_le
  exists_pathMean_le hχ h0 _ hε := by
    obtain ⟨δ, ρ₀, hδ, h1⟩ := h.exists_pathMean_le hχ h0 hε
    refine ⟨δ, ρ₀, hδ, fun ρ A φ V hρ hA hV => (h1 ρ A φ V hρ hA hV).trans ?_⟩
    gcongr
    exact pathMean_nonneg _
  exists_abs_integral_le := h.exists_abs_integral_le

variable [T2Space Y] [CompactSpace Y]

/-- A class of approximate solutions, with larger bounds of the strip. -/
theorem VortexEnd.StillSet.LineStart.HasClass.mono {J ι : Type*} {n g l : ℕ} {N : StillSet he u J}
    {f : ℂ → ℝ} {ε : ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e}
    {k m m' : ι → ℕ} {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
    {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]} {b : Fin n → ℝ → ℝ}
    {η : Fin n → Y → Fin 3 → ℝ} {w : ℝ → ℝ → Y → Fin 3 → ℝ} {x y : ℝ → MonopoleFloer.Field Y}
    {z : ℝ → ℝ → MonopoleFloer.Field Y} {s : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η w x y z}
    {Z : StripSize g} {θ : Y → ℝ} {G : Fin l → ℝ → ℝ → Y → SpinorPair} {X : WideCurve Y g}
    (h : s.HasClass Z θ G X) {B : StripBounds} (hB : Z.ends ≤ B.ends) :
    s.HasClass { Z with toStripBounds := B } θ G X :=
  let ⟨ε₁, Z₀, c, h1, h2, h3⟩ := h
  ⟨ε₁, Z₀, c, h1, h2.mono Z.r_pos Z.ends_nonneg hB, h3⟩

end Class

namespace HeegaardPlug.AlignedField

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {Z : StripSize g} {f : ℂ → ℝ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y}

/-- **The same line**, over the strip with larger bounds. -/
def PlugLine.withBounds (Λ : N.PlugLine s Z f he u) (C : StripBounds) (hK : Z.K ≤ C.K)
    (hκ : Z.κ ≤ C.κ) (hA : Z.A ≤ C.A) (hℓ : C.ℓ = Z.ℓ) (hinner : Z.inner ≤ C.inner)
    (hends : Z.ends ≤ C.ends) (hexchange : Z.exchange ≤ C.exchange) :
    N.PlugLine s { Z with toStripBounds := C } f he u :=
  have h : Z.exchange / (8 * Z.r) ≤ C.exchange / (8 * Z.r) := by
    have := Z.r_pos
    gcongr
  { Λ with
    isRayCurve := { Λ.isRayCurve with
      wall_le := fun hx t => ⟨(Λ.isRayCurve.wall_le hx t).1.trans h,
        (Λ.isRayCurve.wall_le hx t).2.trans h⟩ }
    isLinearClass := fun ε₁ => (Λ.isLinearClass ε₁).mono h
    hasClass := Λ.hasClass.mono hends
    hasLine := Λ.hasLine.mono hK hκ hA hℓ hinner hends }

/-- A line at rest stays at rest. -/
theorem PlugLine.IsStill.withBounds {Λ : N.PlugLine s Z f he u} (h : Λ.IsStill) {C : StripBounds}
    (hK : Z.K ≤ C.K) (hκ : Z.κ ≤ C.κ) (hA : Z.A ≤ C.A) (hℓ : C.ℓ = Z.ℓ) (hinner : Z.inner ≤ C.inner)
    (hends : Z.ends ≤ C.ends) (hexchange : Z.exchange ≤ C.exchange) :
    (Λ.withBounds C hK hκ hA hℓ hinner hends hexchange).IsStill where
  __ := h

end HeegaardPlug.AlignedField

end SeibergWitten
