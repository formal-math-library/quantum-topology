/-
Normal sections near a surface in a plug that are fit for an exchange.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowRays
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugBuilder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RoomBounds

/-!
# Normal sections in an exchange

Two copies of a manifold exchange the fields near the rays of the handles. The explicit pairs near a
surface have a normal section. It is fit for the exchange if it is explicit in the tubes about the
rays, and if the tube about its zeros is narrow.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.IsPlugSection`: such sections.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom.exists_isPlugStart`: the lines
  with such a section are fit for an exchange.
-/

open Manifold Metric FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {f : ℂ → ℝ}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

/-- **A normal section that is fit for an exchange.** It is explicit in the tubes of the radius `r`
about the rays. The tube about its zeros is smaller than `d₀`, and over the set `C` it is in `O`. -/
structure IsPlugSection (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) (s : FineScale w d)
    (r d₀ : ℝ) (C O : Set M) (σ P B : ℝ → M → ℍ[ℝ]) (d : ℝ) (foot : ℝ × M → ℝ × M)
    (R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Prop where
  le : d ≤ d₀
  agreesNear (K : Set M)
    (hK : K ∈ ({N.rayTube (s.strip - 5) (s.right + 3 / 4 * s.room + 1 / 4) r,
      N.rayTube (s.strip - 4 - r) (s.right + 3 / 4 * s.room + r) r} : Set (Set M))) :
    AgreesNear K (N.rayTube (s.strip - 4) (s.right + 3 / 4 * s.room) 0)
      (N.raySection (N.axisSpinor (direction he u)) (direction he u) R.unit) (fun _ _ => 0)
      (N.raySpinor (N.axisSpinor (direction he u)) (direction he u) R.unit) N.axisFoot
      (fun _ => axisProjection) σ P B d foot R'
  mem {t : ℝ} {y : M} (hσ : ‖σ t y‖ < d) (hC : (foot (t, y)).2 ∈ C) : y ∈ O

variable {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁}

/-- **The lines with such a section** are fit for an exchange. -/
theorem HasRoom.exists_isPlugStart (hR : R.HasRoom s) (hn : N.IsFitting (direction he u))
    (hμ : 0 < μ) (hε : 0 < ε) (hB : s.right + s.room ≤ B)
    (hH : s.handle.IsRaised H s.left s.right) (hw : 1 / 4 < s.handle.tubeWidth) {r : ℝ}
    (hr : r ∈ Ioc 0 (1 / 8)) (hd : Disjoint
      (N.rayTube (s.strip - 4 - r) (s.right + 3 / 4 * s.room + r) r) R.still.carrier) :
    ∃ d₀ > 0, ∃ C O, IsClosed C ∧ IsOpen O ∧ C ⊆ O ∧ ∀ {ε₁ : ℝ}
      {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
      (Λ : R.LineStart f ε₁ x₁ x₂ z),
        R.IsPlugSection s r d₀ C O Λ.σ Λ.P Λ.B Λ.d Λ.foot Λ.R → Λ.ε' < d₀ →
          4 * Λ.r < R.radius →
          N.AgreesInExchange s (N.exchangePair s f) (direction he u) Λ.A Λ.φ →
            R.IsPlugStart s r Λ := by
  obtain ⟨c₁, hc₁, h1⟩ := hR.exists_le_norm hn.dotProduct_self hn.exists_eq hμ hB hH hw hr.1
  obtain ⟨c₂, hc₂, h2⟩ := exists_forall_mem_rayTube hn.dotProduct_self hn.exists_eq hB hH hw hμ hr.1
  obtain ⟨C, O, hC, hO, hCO, h3⟩ := N.exists_mem_tube s hε hB hr.1
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C, O, hC, hO, hCO, fun Λ hΛ hε' h4 h8 => ?_⟩
  have h5 := s.nine_le_room
  have h6 := s.hasLongRay.one_le
  have h7 : s.strip = s.start + 5 * s.room / 8 := rfl
  exact {
    mem_Ioc := hr
    disjoint_carrier := hd
    agreesNear := hΛ.agreesNear _ (.inr rfl)
    mem_tube := fun {Z X} h hσ hf hd j p hp t ht hZ hc => h3 h (fun t y hy => by
      rw [hσ] at hy ⊢
      rw [hf]
      have h9 := hy.trans_le hd
      exact ⟨Λ.isCurveSetting.isRetraction.eq_zero (t, y) h9, hΛ.mem h9⟩) j hp t ht hZ hc
    mem_rayTube := fun hy h => h2 _ (by linarith) _ (by linarith) _ hy
      (h.trans_le (hΛ.le.trans (min_le_right _ _)))
    lt_norm := fun j p hp hp' t => (h1 j p ⟨by linarith [hp.1], by linarith [hp.2]⟩
      (hp'.2.trans (by norm_num)) (.inr hp'.1) t).imp_left fun h =>
        (hε'.trans_le (min_le_left _ _)).trans_le h
    four_mul_lt := h4
    agreesInExchange := h8 }

end SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface
