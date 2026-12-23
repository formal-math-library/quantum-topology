/-
The reference lines of static ends beside a partner.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndTerms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelledCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillPartners
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCutoffs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedPlugLines
import Canon.Lemmas.SeibergWitten.VortexSurface.UnturnedCurves

/-!
# Reference lines beside a partner

A line in a plug comes to rest near the static curve of a label. Over the same strip there is a line
at rest near this curve, the reference line of the label. It can be exchanged with each static end,
and then one number bounds the operators of both lines. So the signs of the first line are compared
with those of the label.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.AreReferenceLines`: the reference lines of a label and of
  its partner.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsOver.exists_line`: the reference line of a
  label, with its turns.
* `SeibergWitten.HeegaardPlug.holdsWithScale_exists_areReferenceLines`: **the reference lines of all
  labels and partners.**
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L w : ℝ}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {δ₀ : ℝ}
  {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {m : Y → Fin 3 → ℝ}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

section Field

variable {thin : Set (E.Surface × ℝ)} {d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}
  {Z : StripSize (E.genus + 1 - 1)}

/-- **The reference line `Λ` of the label `l`** can be exchanged with the line `Λ₀`, which is the
partner `Q`. Both lines are at rest, and beside each other they have bounds. -/
structure AlignedField.AreReferenceLines
    (C₀ : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ) (K K' : ExactField (-o))
    (l : N.StripLabel Ω s n₀ m) (Q : Partner Y (E.genus + 1 - 1))
    (Λ : N.PlugLine s Z vortexProfile he u) (Λ₀ : N.PlugLine s Z vortexProfile Q.isFrame Q.field) :
    Prop where
  isStill : Λ.IsStill ∧ Λ₀.IsStill
  curve_eq : Λ.curve = l.curve.curve.turned (N.wholeTurn l.1.2)
  turn_eq (t : ℝ) : Λ.turn t = N.exchangeUnit l.curve.form
  base_eq : Λ.base = K ∧ Λ₀.base = K'
  isNearExplicit : IsNearExplicit he u l.curve.form (Λ.start.A · 0) (Λ.start.φ · 0)
    fun ρ => l.curve.monopole (ρ ^ 2)
  partner_eq : Λ₀.curve = Q.curve ∧ Λ₀.start.A = Q.form ∧ Λ₀.start.φ = Q.spinor ∧ Λ₀.turn = Q.turn
  hasPartner : Λ.curve.HasPartner he u Λ.turn Z vortexProfile (fun _ => Λ.weight) (m := 0) nofun
    Λ.start.A Λ.start.φ (Λ.partner Λ₀ C₀)
  exists_bound : ∃ K₀, ∀ K ≥ K₀, ∀ᶠ ρ in atTop, Λ.curve.HasBoundedEnds he u Z vortexProfile Z.cutoff
    Λ.turn (Λ.start.A ρ 0) (Λ.start.φ ρ 0) (Λ.partner Λ₀ C₀) K ρ

/-- The field at rest of a line is `N` in the frame of the line. -/
theorem AlignedField.PlugLine.base_eq_of_frame_eq (Λ : N.PlugLine s Z vortexProfile he u)
    {K : ExactField (-o)} (h : K.form = N.form) (hK : K.frame = e) : Λ.base = K :=
  ExactField.eq_of_form_eq (Λ.surface.frame_first.trans hK.symm) h.symm

/-- **The reference line of a label**, with its turns: a line in the plug which is at rest. -/
theorem AlignedField.StripLabel.IsOver.exists_line {l : N.StripLabel Ω s n₀ m} (hl : l.IsOver Z)
    (hZ : N.IsExchangeScale s Z) (hμ : μ ≤ 1) (hle : l.1.1.1.frame = e)
    (hlu : ∀ y, u y = l.1.1.1.vector (m y) y) {θ : ℝ → Y → ℝ} {i k : ℕ}
    {G : Fin i → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin k → ℝ → Y → SpinorPair}
    {A₁ φ₁ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y}
    {X X₀ : WideCurve Y (E.genus + 1 - 1)} {ς : ℝ}
    (h : X.HasLine he u Z vortexProfile θ G W A₁ φ₁ z) (hς : ς = -1 ∨ ς = 1)
    (hX : X.IsEnd he u Z ς X₀)
    (hR : X₀.HasSameEnd he u Z (l.curve.curve.turned (N.wholeTurn l.1.2))) :
    ∃ Λ : N.PlugLine s Z vortexProfile he u, Λ.IsStill ∧
      Λ.curve = l.curve.curve.turned (N.wholeTurn l.1.2) ∧
      (∀ t, Λ.turn t = N.exchangeUnit l.curve.form) ∧
      IsNearExplicit he u l.curve.form (Λ.start.A · 0) (Λ.start.φ · 0)
        fun ρ => l.curve.monopole (ρ ^ 2) := by
  subst hle
  obtain rfl : u = fun y => l.1.1.1.vector (m y) y := funext hlu
  obtain ⟨k, hk, hl⟩ := hl
  obtain ⟨Λ, hΛ, hf, hc, hz, hn⟩ := hl.exists_line hZ.isStripSize hk
  obtain ⟨Λ', hΛ', h2, h3, h4, h5, h6, h7⟩ := hΛ.exists_turned hZ
    (isUnitaryFrame_wholeTurn l.1.2 ⟨hZ.ε_mem.1.le, hZ.ε_mem.2⟩ ⟨hZ.μ_pos.le, hμ⟩) h hς hX
    (by rwa [hc])
  refine ⟨Λ', hΛ', by rw [h2, hc]; rfl, fun t => ?_, ?_⟩
  · rw [h6]
    exact congrArg N.exchangeUnit ((hΛ.field_eq t).trans (hf.trans hl.form_eq.symm))
  · rw [h3, h4]
    exact hn

end Field

variable {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {ε δ : ℕ → ℝ}

/-- **The reference line of each label beside each partner**: two lines at rest, which are
partners. -/
theorem holdsWithScale_exists_areReferenceLines (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    (Ω : StripSigns E or P ν δ₀) (hm : ∀ y, m y ⬝ᵥ m y = 1) (n₀ : ℕ)
    (b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds)
    (hb : ∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), b n { s with bound := K } = b n s) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ B} s _ N => ∀ {Z}, Z.toStripBounds = b n s →
      N.IsExchangeScale s Z → ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {C₀ : Matrix _ _ ℝ} {K K' : ExactField (-o)}
        {A' φ : ℝ → ℝ → Y → ℍ[ℝ]} {l l₀ : N.StripLabel Ω s n₀ m} {Q : Partner Y _},
      N.IsEndPartner Ω s Z C₀ K K' A' φ l₀ Q → K.form = N.form → K'.form = N.form → K.frame = e →
      K'.frame = Q.frame → (∀ i j, C₀ i j ≠ 0 → i.isLeft = j.isLeft ∧
        ∀ p ∈ ball 0 B, m (N.handle j p) = m (N.handle i p)) →
      l.IsOver Z → l.1.1.1.frame = e → (∀ y, u y = l.1.1.1.vector (m y) y) →
      -- a line that comes to rest at the label
      ∀ {i k : ℕ} {θ : ℝ → Y → ℝ} {G : Fin i → ℝ → ℝ → Y → SpinorPair}
        {W : ℝ → Fin k → ℝ → Y → SpinorPair} {A₁ φ₁ : ℝ → ℝ → Y → ℍ[ℝ]}
        {z : ℝ → ℝ → MonopoleFloer.Field Y} {X X₀ : WideCurve Y (E.genus + 1 - 1)} {ς : ℝ},
      X.HasLine he u Z vortexProfile θ G W A₁ φ₁ z → ς = -1 ∨ ς = 1 → X.IsEnd he u Z ς X₀ →
      X₀.HasSameEnd he u Z (l.curve.curve.turned (N.wholeTurn l.1.2)) →
      (greenOperator Z.green (.const ℝ (l.term Z))).IsInvertible →
      (greenOperator Z.green (.const ℝ (l₀.term Z))).IsInvertible →
      ∃ (Λ : N.PlugLine s Z vortexProfile he u)
        (Λ₀ : N.PlugLine s Z vortexProfile Q.isFrame Q.field),
          N.AreReferenceLines C₀ K K' l Q Λ Λ₀ := by
  have hf : IsProfile (1 / 2) vortexProfile := (exists_isProfile (by norm_num)).choose_spec
  refine ((hA.holdsWithScale_isRaised hF hwind).and ((holdsWithScale_exists_isEdgeCutoff hA hw).and
    (holdsWithScale_hasBoundedEnds hA hf b hb))).mono ?_
  rintro n d H μ B s _ N ⟨⟨hs, hH, -, hμ, hA'⟩, hη, hB⟩ Z hZb hZ e he u C₀ K K' A' φ l l₀ Q hQ hK
    hK' hKe hKe' hC hl hle hlu i k θ G W A₁ φ₁ z X X₀ ς h hς hX hR hS hS'
  obtain ⟨Λ, hΛ, h1, h2, h3⟩ := hl.exists_line hZ hμ.2 hle hlu h hς hX hR
  obtain ⟨Λ₀, hΛ₀, h4, h5, h6, h7⟩ := hQ.exists_line
  have h8 : direction he u = m := by
    rw [show u = fun y => l.1.1.1.vector (m y) y from funext hlu]
    exact ExactField.direction_eq_of_frame_eq _ hle hm
  have h9 : direction Q.isFrame Q.field = m := by
    rw [show Q.field = fun y => l₀.1.1.1.vector (m y) y from funext hQ.field_eq]
    exact ExactField.direction_eq_of_frame_eq _ hQ.frame_eq.symm hm
  have h10 : Λ.AgreesWith Λ₀ 1 := Λ.agreesWith Λ₀ hZ.right_add_le fun i j hij => by
    obtain rfl : i = j := by_contra fun h => hij (Matrix.one_apply_ne h)
    exact ⟨rfl, fun p _ => by rw [h8, h9]⟩
  have h11 : Λ.AgreesWith Λ₀ C₀ := Λ.agreesWith Λ₀ hZ.right_add_le fun i j hij =>
    ⟨(hC i j hij).1, fun p hp => by
      rw [h8, h9]
      exact (hC i j hij).2 p (ball_subset_ball hZ.right_add_le hp)⟩
  have h12 := hΛ.hasPartner hZ hH hs hA' hf h10 h11 hΛ₀
  have h13 : l₀.term Z = Λ₀.curve.stripTerm Z 0 := by
    have h : N.wholeTurn l₀.1.2 = 1 := by
      rw [hQ.turns_eq]
      exact funext fun _ => congrFun Orientation.middleTurn_zero _
    rw [AlignedField.StripLabel.term, h, WideCurve.turned_one, h4, hQ.curve_eq]
  refine ⟨Λ, Λ₀, ⟨hΛ, hΛ₀⟩, h1, h2,
    ⟨Λ.base_eq_of_frame_eq hK hKe, Λ₀.base_eq_of_frame_eq hK' hKe'⟩, h3, ⟨h4, h5, h6, h7⟩, h12,
    hB hZb hZ (Z.isEdgeCutoff_cutoff (hη hZ.isStripSize)) hΛ h10 h12 ?_ (h13 ▸ hS')⟩
  rw [h1]
  exact hS

end SeibergWitten.HeegaardPlug
