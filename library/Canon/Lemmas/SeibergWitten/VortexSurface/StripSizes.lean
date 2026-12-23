/-
The numbers of a wide strip, and exact solutions near its curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidSegments
import Canon.Lemmas.SeibergWitten.VortexSurface.WideEnds
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The numbers of a wide strip

Estimates for a holomorphic curve and the functions on its wide strip hold if the numbers of the
strip are chosen in the right order. We say this once for all properties, and collect what the
estimates read of a curve with exact solutions near it.

## Main definitions

* `SeibergWitten.VortexSurface.StripSize`: the numbers of a wide strip.
* `SeibergWitten.VortexSurface.HoldsForStrips`: a property holds for all wide strips whose numbers
  are chosen in the right order.
* `SeibergWitten.VortexSurface.WideCurve.HasLine`: exact solutions near a curve with a wide strip.

## Main results

* `SeibergWitten.VortexSurface.HoldsForStrips.and`: two properties.
* `SeibergWitten.VortexSurface.HoldsForStrips.mono`: weaker properties.
* `SeibergWitten.VortexSurface.holdsForStrips_disjoint_tsupport`: the supports of the cut-off
  functions.
-/

open Filter FloerAnalysis Manifold FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- The bounds of a wide strip that are given first: the constants `K`, `κ` and `A` of the strip,
the margin `ℓ`, the bounds of the curve near its ends, and the size of an exchange with another
curve. -/
structure StripBounds where
  (K κ A ℓ inner ends exchange : ℝ)
  K_pos : 0 < K
  κ_pos : 0 < κ
  A_nonneg : 0 ≤ A
  ℓ_pos : 0 < ℓ
  inner_nonneg : 0 ≤ inner
  ends_nonneg : 0 ≤ ends

/-- All numbers of a wide strip: the scale `r` and the height `h` of its barriers, the ends `α` and
`β`, the unit `c` of time, the size `M` of the coupling, and the bound `K₁` of the inverse along the
curve. -/
structure StripSize (g : ℕ) extends StripBounds where
  (r α β h c M K₁ : ℝ)
  (p p₁ q q' : Fin g → Bool → ℝ)
  r_pos : 0 < r
  c_pos : 0 < c
  M_pos : 0 < M
  le (j : Fin g) : p₁ j false ≤ p j false ∧ p j true ≤ p₁ j true

/-- The property `P` holds for cut-off functions `η` at the barriers of the strip and `τ` near a
finite set, and then for all small neighbourhoods `C` of this set. -/
def StripSize.HoldsForCuts {g : ℕ} (Z : StripSize g)
    (P : (Fin g → ℝ → ℝ) → (ℂ → ℝ) → Set ℂ → Prop) : Prop :=
  ∀ Z₁ : Set ℂ, Z₁.Finite → (∀ z ∈ Z₁, z.re ∈ Ioo Z.ℓ (1 - Z.ℓ)) →
    ∀ η, IsEdgeCutoff Z.p₁ Z.q η → ∃ δ > 0, ∀ τ, IsPointCutoff δ Z₁ τ → ∃ t₀ > 0,
      ∀ C ⊆ Metric.thickening t₀ Z₁, P η τ C

/-- The property `P` holds for all wide strips with the bounds `B`, if the numbers are chosen in the
right order: the size of the coupling and the bound of the inverse, then the length of the strip,
and the height and the scale of the barriers, and then the cut-off functions. -/
def HoldsForStrips {g : ℕ} (B : StripBounds)
    (P : StripSize g → (Fin g → ℝ → ℝ) → (ℂ → ℝ) → Set ℂ → Prop) : Prop :=
  ∃ M₀ : ℝ, ∀ M K₁, M₀ ≤ M → ∃ L₀ h₀ r₀ : ℝ, 0 < L₀ ∧ 0 < r₀ ∧ ∀ Z : StripSize g,
    Z.toStripBounds = B → Z.M = M → Z.K₁ = K₁ → Z.α ∈ Icc (-L₀) 0 → Z.β ∈ Icc 1 (1 + L₀) →
      h₀ ≤ Z.h → Z.r ≤ r₀ → Z.HoldsForCuts (P Z)

section

variable {g : ℕ} {B : StripBounds}
  {P Q : StripSize g → (Fin g → ℝ → ℝ) → (ℂ → ℝ) → Set ℂ → Prop}

/-- Weaker properties. -/
theorem HoldsForStrips.mono (h : HoldsForStrips B P)
    (hPQ : ∀ Z η τ C, IsEdgeCutoff Z.p₁ Z.q η → (∃ δ Z₁, IsPointCutoff δ Z₁ τ) → P Z η τ C →
      Q Z η τ C) : HoldsForStrips B Q := by
  obtain ⟨M, h⟩ := h
  refine ⟨M, fun M' K₁ hM => ?_⟩
  obtain ⟨L, h₀, r₀, hL, hr, h⟩ := h M' K₁ hM
  refine ⟨L, h₀, r₀, hL, hr, fun Z h1 h2 h3 h4 h5 h6 h7 Z₁ h8 h9 η hη => ?_⟩
  obtain ⟨δ, hδ, h⟩ := h Z h1 h2 h3 h4 h5 h6 h7 Z₁ h8 h9 η hη
  refine ⟨δ, hδ, fun τ hτ => ?_⟩
  obtain ⟨t, ht, h⟩ := h τ hτ
  exact ⟨t, ht, fun C hC => hPQ Z η τ C hη ⟨δ, Z₁, hτ⟩ (h C hC)⟩

/-- **Two properties** hold at once. -/
theorem HoldsForStrips.and (h : HoldsForStrips B P) (h' : HoldsForStrips B Q) :
    HoldsForStrips B fun Z η τ C => P Z η τ C ∧ Q Z η τ C := by
  obtain ⟨M, h⟩ := h
  obtain ⟨M', h'⟩ := h'
  refine ⟨max M M', fun N K₁ hN => ?_⟩
  obtain ⟨L, h₀, r₀, hL, hr, h⟩ := h N K₁ ((le_max_left _ _).trans hN)
  obtain ⟨L', h₀', r₀', hL', hr', h'⟩ := h' N K₁ ((le_max_right _ _).trans hN)
  refine ⟨min L L', max h₀ h₀', min r₀ r₀', lt_min hL hL', lt_min hr hr', ?_⟩
  intro Z h1 h2 h3 h4 h5 h6 h7 Z₁ h8 h9 η hη
  obtain ⟨δ, hδ, h⟩ := h Z h1 h2 h3 ⟨by linarith [h4.1, min_le_left L L'], h4.2⟩
    ⟨h5.1, by linarith [h5.2, min_le_left L L']⟩ ((le_max_left _ _).trans h6)
    (h7.trans (min_le_left _ _)) Z₁ h8 h9 η hη
  obtain ⟨δ', hδ', h'⟩ := h' Z h1 h2 h3 ⟨by linarith [h4.1, min_le_right L L'], h4.2⟩
    ⟨h5.1, by linarith [h5.2, min_le_right L L']⟩ ((le_max_right _ _).trans h6)
    (h7.trans (min_le_right _ _)) Z₁ h8 h9 η hη
  have hmono {x : ℝ} (hx : min δ δ' ≤ x) {τ} (hτ : IsPointCutoff (min δ δ') Z₁ τ) :
      IsPointCutoff x Z₁ τ :=
    { hτ with eq_one := fun hz => hτ.eq_one fun h => hz (Metric.thickening_mono hx _ h) }
  refine ⟨min δ δ', lt_min hδ hδ', fun τ hτ => ?_⟩
  obtain ⟨t, ht, h⟩ := h τ (hmono (min_le_left _ _) hτ)
  obtain ⟨t', ht', h'⟩ := h' τ (hmono (min_le_right _ _) hτ)
  exact ⟨min t t', lt_min ht ht', fun C hC =>
    ⟨h C (hC.trans (Metric.thickening_mono (min_le_left _ _) _)),
      h' C (hC.trans (Metric.thickening_mono (min_le_right _ _) _))⟩⟩

section Several

variable {R S : StripSize g → (Fin g → ℝ → ℝ) → (ℂ → ℝ) → Set ℂ → Prop}

/-- A consequence of two properties. -/
theorem HoldsForStrips.mono₂ (hP : HoldsForStrips B P) (hQ : HoldsForStrips B Q)
    (h : ∀ Z η τ C, IsEdgeCutoff Z.p₁ Z.q η → P Z η τ C → Q Z η τ C → R Z η τ C) :
    HoldsForStrips B R :=
  (hP.and hQ).mono fun Z η τ C hη _ h' => h Z η τ C hη h'.1 h'.2

/-- A consequence of three properties. -/
theorem HoldsForStrips.mono₃ (hP : HoldsForStrips B P) (hQ : HoldsForStrips B Q)
    (hR : HoldsForStrips B R)
    (h : ∀ Z η τ C, IsEdgeCutoff Z.p₁ Z.q η → P Z η τ C → Q Z η τ C → R Z η τ C → S Z η τ C) :
    HoldsForStrips B S :=
  (hP.and hQ).mono₂ hR fun Z η τ C hη h' => h Z η τ C hη h'.1 h'.2

end Several

/-- **Small neighbourhoods** of the points near which functions are cut off. -/
theorem holdsForStrips_disjoint_tsupport (B : StripBounds) :
    HoldsForStrips (g := g) B fun Z _ τ C => Z.α ≤ 0 ∧ 1 ≤ Z.β ∧
      (∃ δ Z₁, Z₁.Finite ∧ IsPointCutoff δ Z₁ τ) ∧ Disjoint (tsupport τ) C ∧
        C ⊆ {z | z.re ∈ Ioo 0 1} := by
  refine ⟨0, fun _ _ _ => ⟨1, 0, 1, one_pos, one_pos, ?_⟩⟩
  intro Z _ _ _ hα hβ _ _ Z₁ hZ₁ hre η _
  refine ⟨1, one_pos, fun τ hτ => ?_⟩
  have h0 : IsOpen ((tsupport τ)ᶜ ∩ {z | z.re ∈ Ioo 0 1}) :=
    (isClosed_tsupport τ).isOpen_compl.inter (isOpen_Ioo.preimage Complex.continuous_re)
  obtain ⟨t, ht, h⟩ := hZ₁.isCompact.exists_thickening_subset_open h0 fun z hz =>
    ⟨notMem_tsupport_iff_eventuallyEq.2 (hτ.eventually_eq_zero hz), Z.ℓ_pos.trans (hre z hz).1,
      (hre z hz).2.trans (sub_lt_self 1 Z.ℓ_pos)⟩
  exact ⟨t, ht, fun C hC => ⟨hα.2, hβ.1, ⟨1, Z₁, hZ₁, hτ⟩, disjoint_right.2 fun z hz =>
    (h (hC hz)).1, fun z hz => (h (hC hz)).2⟩⟩

end

/-- The wide curve `X` with approximate solutions `(A ρ, φ ρ)` near the exact solutions `z ρ`. The
fields `W ρ i` are the clocks, and `G i ρ` are further columns. From the approximate to the exact
solutions the linearised equations stay onto. The equation on the strip is invertible, perhaps with
a clock. Where `θ` is not zero, conormal fields along the curve are functions on the strip, so that
there the curve may be exchanged with another one. -/
structure WideCurve.HasLine {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g m n : ℕ}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (θ : ℝ → Y → ℝ)
    (G : Fin m → ℝ → ℝ → Y → SpinorPair) (W : ℝ → Fin n → ℝ → Y → SpinorPair)
    (A φ : ℝ → ℝ → Y → ℍ[ℝ]) (z : ℝ → ℝ → MonopoleFloer.Field Y) (X : WideCurve Y g) : Prop where
  isWide : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q'
  isInner : X.IsInner he u Z.inner
    (fun j => {z : ℂ | z.re ∈ Icc (Z.p₁ j false) (Z.p₁ j true) \ Icc Z.ℓ (1 - Z.ℓ)}) θ
  exists_clock : ∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ Z.A ∧
    let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 X.S) w
    T.IsInvertible ∧ ∀ x, ‖x‖ ≤ Z.A * ‖T x‖
  exists_start : ∃ (Z₀ : Set (ℝ × Y)) (b : ℝ → Y → ℝ)
    (Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop) (C : ℝ),
      X.IsStartClass he u (1 / 2) f Z.K₁ Z.r Z.q Z.q' Z₀ G Start ∧
      X.HasEndBound he u (1 / 2) f Z.ends Z.r Z.p₁ Z.q' b G Start ∧
      (∀ t y, X.σ t y = 0 → θ t y ≠ 0 → (t, y) ∈ Z₀) ∧
        ∀ᶠ ρ in atTop, Start (C / ρ) ρ (A ρ) (φ ρ)
  exists_near : ∃ K τ₀ τ : ℝ, 0 < τ₀ ∧ τ₀ ≤ τ ∧ τ ≤ 1 / 64 ∧ ∀ᶠ ρ in atTop,
    ∃ (v m w : ℝ → Y → Fin 3 → ℝ) (V : ℝ → Y → SpinorPair),
      IsMovingStart he u w v m K τ₀ ρ (fun _ _ => 1) (W ρ) (A ρ) (φ ρ) ∧
        IsNearbyLine he u v m τ ρ (fun _ _ => 1) w (A ρ) (φ ρ) V (z ρ) ∧
          IsRigidSegment he u (W ρ) (A ρ) (φ ρ) V

end SeibergWitten.VortexSurface
