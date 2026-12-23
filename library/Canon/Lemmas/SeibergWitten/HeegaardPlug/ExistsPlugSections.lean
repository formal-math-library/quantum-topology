/-
Surfaces in a plug have normal sections that are fit for an exchange.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSections
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RaySections

/-!
# Surfaces with sections for an exchange

Two copies of a manifold exchange the fields near the rays of the handles. Each surface with room
near the rays has normal sections that are fit for this.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom.exists_hasPlugSections`
-/

open Manifold SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁}

/-- **A surface with room has normal sections that are fit for an exchange**, with thin tubes about
the rays and with any narrow tube about its zeros. -/
theorem HasRoom.exists_hasPlugSections (h : R.HasRoom s) (hH : s.handle.IsRaised H s.left s.right)
    (hs : 156 ≤ s.room) (hμ : 0 < μ) (hB : H.radius 0 < B) (hn : N.IsFitting (direction he u))
    (hA : Disjoint A (F.short.image F.short.radius))
    (hfr : ∀ j, ∀ y ∈ (N.core (s.right + s.room) j).target, ∀ i, e i y = N.frame i y)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0) (hδ₁ : δ₁ ≤ 1) :
    ∃ r₁ > 0, ∀ r ∈ Ioc 0 r₁,
      Disjoint (N.rayTube (s.strip - 4 - r) (s.right + 3 / 4 * s.room + r) r) R.still.carrier ∧
      ∀ d₀ > 0, ∀ {C O : Set M}, IsClosed C → IsOpen O → C ⊆ O →
        R.still.HasSections R.unit R.length (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
          (fun _ => m) (fun _ => F.short.rotation 0) R.ends (fun _ _ _ => 0) (fun _ => R.sheet) R.σ
          (R.IsPlugSection s r d₀ C O) := by
  obtain ⟨r₁, hr₁, H⟩ := h.exists_hasSections hH hs hμ hB hn hA hfr hu hu0 hδ₁
  refine ⟨r₁, hr₁, fun r hr => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H r hr
  exact ⟨h2.mono_left h1, fun d₀ hd₀ C O hC hO hCO =>
    (R.hasSurface.hasSections_and hu hu0 (h3 d₀ hd₀) hC hO hCO).mono fun _ _ _ _ _ _ h =>
      ⟨h.1.1, h.1.2, h.2 _ _⟩⟩

end SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface
