/-
The wide curves of the lines near slides in an exchange.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugBuilder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideRigid
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingSurface

/-!
# The wide curves of slides in an exchange

The lines near the surface of a slide have wide curves. The axes of the handles lie on this surface,
so the curves are fit for an exchange with other lines.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.IsSliding.isPlugCurve`
-/

open HeegaardFloer Metric FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k k 0 δ₁ η₁} {Γ : ℝ → ℝ → ExactField o}
  {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {c' : ℝ → ℝ} {s₁ : ℝ} {x : SymmetricProductSpace S g}
  {x' : Fin g ⊕ Fin g → ℝ} {K₂ : ℝ}

omit [T2Space M] [CompactSpace M] in
/-- **The axes of the handles** lie on the surface of a slide. -/
theorem IsSliding.axis_mem_surface (hR : R.IsSliding Γ Θ c' s₁ x x' K₂) {j : Fin g ⊕ Fin g}
    {E : Slide} {K : ℝ → ExactField o} (hK : N.IsSlide j E Θ K) (hd : 0 ≤ d)
    (hB : H.radius d + 1 ≤ B) (i : Fin g ⊕ Fin g) {r : ℝ} (hr : r ∈ Icc 0 (H.radius 0)) (t : ℝ) :
    (t, N.handle i (spacePoint (r, 0))) ∈ R.surface := by
  rw [hR.surface_eq]
  exact ⟨_, .inr ⟨i, r, hr, rfl⟩, (hK.apply_eq_or (c' t) s₁ _).elim And.right fun h =>
    (hK.axis_notMem hd hB i hr h.1).elim⟩

/-- **The wide curve of a line near a slide is fit for an exchange.** The weight `θ'` is the edge
function `θ` near the surface, and `θ` is one near the axes of the handles. -/
theorem IsSliding.isPlugCurve (hR : R.IsSliding Γ Θ c' s₁ x x' K₂) {j : Fin g ⊕ Fin g}
    {E : Slide} {K : ℝ → ExactField o} (hK : N.IsSlide j E Θ K) (hd : 0 ≤ d)
    (hB : H.radius d + 1 ≤ B) {s : FineScale w d} (hH : s.handle.IsRaised H s.left s.right)
    {f : ℂ → ℝ} {ε₁ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    {Λ : R.LineStart f ε₁ x₁ x₂ z} {Z : StripSize g} {X : WideCurve M g}
    (hX : X.v = R.unit ∧ X.σ = Λ.σ ∧ X.P = Λ.P ∧ X.B = Λ.B ∧ X.foot = Λ.foot ∧ X.d ∈ Ioc 0 Λ.d)
    (hcar : ∀ t y, ‖Λ.σ t y‖ < X.d → X.IsOverStrip Z (Λ.foot (t, y)) → y ∉ R.still.carrier)
    (hray : N.IsRayCurve s Z he u X) {θ θ' : M → ℝ} {O : Set M} (hO : IsOpen O)
    (hθO : EqOn θ' θ O) (hOs : closure (Prod.snd '' R.surface) ⊆ O)
    (hθ : ∀ j, ∀ r ∈ Ico (s.right + s.room / 4 + 1) B,
      ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), θ y = 1)
    (hlin : ∀ ε₁ : ℝ, WideCurve.IsLinearClass he u (Z.exchange / (8 * Z.r))
      (fun y => Real.sin (N.exchangeAngle s y)) (fun t => N.exchangeUnit (R.field t).field)
      (fun _ => θ') (Λ.IsStart ε₁)) : R.IsPlugCurve s Z Λ θ' X where
  curve_eq := hX
  notMem_carrier {t y} hσ h := hcar t y (hX.2.1 ▸ hσ) (hX.2.2.2.2.1 ▸ h)
  isRayCurve := hray
  weight_eq_one i r hr := by
    have hl := s.hasLongRay.add_le_tubeLength
    have h0 := s.nine_le_room
    have h1 : r < H.radius 0 := (show r < H.tubeLength by
      rw [hH.tubeLength_eq]; linarith [hr.2]).trans_le
        (H.tubeLength_le_core.trans (H.le_radius 0 le_rfl))
    have h2 : 0 ≤ r := by linarith [hr.1, s.right_pos]
    have h3 := H.strictMono_radius.monotone hd
    filter_upwards [hθ i r ⟨by linarith [hr.1], by linarith⟩,
      hO.mem_nhds (hOs (subset_closure ⟨_, hR.axis_mem_surface hK hd hB i ⟨h2, h1.le⟩ 0, rfl⟩))]
        with y h4 h5
    rw [hθO h5, h4]
  isLinearClass := hlin

end SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface
