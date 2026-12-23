/-
Normal sections that are fit for an exchange are explicit in the larger boxes of the exchange.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangePair
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSections

/-!
# Sections in the boxes of an exchange

A normal section that is fit for an exchange of two copies is explicit in thin tubes about the rays
of the handles. Elsewhere in the boxes of the exchange the section of the surface is not small.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom.exists_isRaySection`
-/

open Set Topology
open scoped ContDiff Manifold Quaternion

namespace SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁}

/-- **The sections that are fit for an exchange** are explicit near the rays in the larger boxes. -/
theorem HasRoom.exists_isRaySection (hR : R.HasRoom s) (hn : N.IsFitting (direction he u))
    (hμ : 0 < μ) (hB : s.right + s.room ≤ B) (hH : s.handle.IsRaised H s.left s.right)
    (hw : 1 / 4 < s.handle.tubeWidth) {r : ℝ} (hr : r ∈ Ioc 0 (1 / 8)) :
    ∃ c > 0, ∀ {ε' d₀ d : ℝ} {C O : Set M} {σ P B : ℝ → M → ℍ[ℝ]} {foot : ℝ × M → ℝ × M}
      {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, ε' < c → R.IsPlugSection s r d₀ C O σ P B d foot R' →
        R.IsRaySection s ε' r σ P B := by
  obtain ⟨c, hc, h1⟩ := hR.exists_le_norm hn.dotProduct_self hn.exists_eq hμ hB hH hw hr.1
  have h2 := s.nine_le_room
  have h3 : s.strip = s.start + 5 * s.room / 8 := rfl
  refine ⟨c, hc, fun hε' hσ => ⟨fun j p hp hl hw => ?_, fun j p hp hp' hp'' hy t => ?_⟩⟩
  · exact eventually_nhdsSet_iff_forall.1 (hσ.agreesNear _ (.inl rfl)).eventually_eq _
      (mem_iUnion.2 ⟨j, p, ⟨⟨by linarith, hp.1.2⟩, hw⟩, rfl⟩)
  · refine hε'.trans_le ((h1 j p ⟨by linarith [hp.1.1], hp.1.2⟩ (hp.2.trans (by norm_num)) ?_
      t).resolve_right hy)
    by_contra! h4
    have h5 : r ^ 2 ≤ 1 / 64 := by nlinarith [hr.1, hr.2]
    exact hp' ⟨⟨by linarith [hr.2], not_lt.1 fun h6 => h4.2.not_gt (hp'' h6.le)⟩,
      (h4.2.trans_le h5).le⟩

end SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface
