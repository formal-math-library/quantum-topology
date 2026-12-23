/-
Lines in a plug from lines near a surface with a wide curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLines

/-!
# How to build lines in a plug

A line in a plug consists of a surface, of exact solutions near it with their explicit pairs, and of
a wide curve. For each of the three we collect what is needed for an exchange with another line.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.IsPlugSurface`: the surface is fit for an
  exchange.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.IsPlugStart`: the pairs are fit for it.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.IsPlugCurve`: the curve is fit for it.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.plugLine`: the line in the plug.
-/

open Filter Manifold Metric FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd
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
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {f : ℂ → ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n l : ℕ} {δ₁ η₁ : ℝ}

/-- **A surface that is fit for an exchange.** It has room, and where the fields are exchanged
nothing moves. The moving field is never opposite to that of `N`. -/
structure IsPlugSurface (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) (s : FineScale w d) :
    Prop where
  hasRoom : R.HasRoom s
  frame_eq (j : Fin g ⊕ Fin g) (y : M) (hy : y ∈ (N.core (s.right + s.room) j).target) (i : Fin 3) :
    e i y = N.frame i y
  field_eq (t : ℝ) (y : M) (hy : Real.cos (N.exchangeAngle s y) ≠ 0) :
    (R.field t).field y = N.field y
  exists_le_dotProduct : ∃ c > 0, ∀ t y,
    c ≤ 1 + N.exchangeUnit (N.inFrame G₁).field y ⬝ᵥ N.exchangeUnit (R.field t).field y

/-- **A line that is fit for an exchange.** Its normal section is explicit in the tubes of the
radius `r` about the rays, and near the rays the tube of the section is narrow. -/
structure IsPlugStart (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) (s : FineScale w d) (r : ℝ)
    {ε₁ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (Λ : R.LineStart f ε₁ x₁ x₂ z) : Prop where
  mem_Ioc : r ∈ Ioc 0 (1 / 8)
  disjoint_carrier : Disjoint
    (N.rayTube (s.strip - 4 - r) (s.right + 3 / 4 * s.room + r) r) R.still.carrier
  agreesNear : AgreesNear (N.rayTube (s.strip - 4 - r) (s.right + 3 / 4 * s.room + r) r)
    (N.rayTube (s.strip - 4) (s.right + 3 / 4 * s.room) 0)
    (N.raySection (N.axisSpinor (direction he u)) (direction he u) R.unit) (fun _ _ => 0)
    (N.raySpinor (N.axisSpinor (direction he u)) (direction he u) R.unit) N.axisFoot
    (fun _ => axisProjection) Λ.σ Λ.P Λ.B Λ.d Λ.foot Λ.R
  mem_tube {Z : StripSize g} {X : WideCurve M g} (h : N.IsRayCurve s Z he u X) (hσ : X.σ = Λ.σ)
    (hf : X.foot = Λ.foot) (hd : X.d ≤ Λ.d) (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 (s.right + s.room)) {t : ℝ} (ht : ‖X.σ t (N.handle j p)‖ < X.d)
    (hZ : X.IsOverStrip Z (X.foot (t, N.handle j p)))
    (hc : Real.cos (N.exchangeAngle s (N.handle j p)) ≠ 0) :
    p 0 ∈ Icc (s.strip - 4) (s.right + 3 / 4 * s.room) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ r ^ 2
  mem_rayTube {y : M} (hy : y ∈ N.rayTube (s.strip - 4) (s.right + 3 / 4 * s.room) (1 / 8))
    (h : ‖N.raySection (N.axisSpinor (direction he u)) (direction he u)
      (fun _ y => (√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y) 0 y‖ < Λ.d) :
    y ∈ N.rayTube (s.strip - 4) (s.right + 3 / 4 * s.room) r
  lt_norm (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 ∈ Icc (s.start + s.room + 3 / 2) (s.right + 3 / 4 * s.room))
    (hp' : p 1 ^ 2 + p 2 ^ 2 ∈ Icc (r ^ 2) (1 / 64)) (t : ℝ) :
    Λ.ε' < ‖R.σ t (N.handle j p)‖ ∨ N.handle j p ∈ R.still.carrier
  four_mul_lt : 4 * Λ.r < R.radius
  agreesInExchange : N.AgreesInExchange s (N.exchangePair s f) (direction he u) Λ.A Λ.φ

/-- **A wide curve that is fit for an exchange**, near the line `Λ`, with the weight `θ`. -/
structure IsPlugCurve (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) (s : FineScale w d)
    (Z : StripSize g) {ε₁ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M}
    {z : ℝ → ℝ → MonopoleFloer.Field M} (Λ : R.LineStart f ε₁ x₁ x₂ z) (θ : M → ℝ)
    (X : WideCurve M g) : Prop where
  curve_eq : X.v = R.unit ∧ X.σ = Λ.σ ∧ X.P = Λ.P ∧ X.B = Λ.B ∧ X.foot = Λ.foot ∧ X.d ∈ Ioc 0 Λ.d
  notMem_carrier {t : ℝ} {y : M} (hσ : ‖X.σ t y‖ < X.d) (h : X.IsOverStrip Z (X.foot (t, y))) :
    y ∉ R.still.carrier
  isRayCurve : N.IsRayCurve s Z he u X
  weight_eq_one (j : Fin g ⊕ Fin g) {r : ℝ}
    (hr : r ∈ Icc (s.right + s.room / 2) (s.right + 3 / 4 * s.room)) :
    ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), θ y = 1
  isLinearClass (ε₁ : ℝ) : WideCurve.IsLinearClass he u (Z.exchange / (8 * Z.r))
    (fun y => Real.sin (N.exchangeAngle s y)) (fun t => N.exchangeUnit (R.field t).field)
    (fun _ => θ) (Λ.IsStart ε₁)

/-- **The line in the plug** near a surface with its wide curve. -/
def plugLine {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} (hR : R.IsPlugSurface s)
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    {Λ : R.LineStart f (lineBound M g) x₁ x₂ z} {r : ℝ} (hΛ : R.IsPlugStart s r Λ) {θ : M → ℝ}
    {X : WideCurve M g} (hX : R.IsPlugCurve s Z Λ θ X) {G : Fin l → ℝ → ℝ → M → SpinorPair}
    (h : Λ.HasClass Z θ G X) (hline : X.HasLine he u Z f (fun _ => θ) G
      (fun _ i => clockField he (R.weight i) (R.test i)) Λ.A Λ.φ fun ρ => z (ρ ^ 2)) :
    N.PlugLine s Z f he u where
  surface := R
  monopole := z
  start := Λ
  curve := X
  weight := θ
  column := G
  width := r
  hasRoom := hR.hasRoom
  curve_eq := hX.curve_eq
  notMem_carrier := hX.notMem_carrier
  isRayCurve := hX.isRayCurve
  width_mem := hΛ.mem_Ioc
  disjoint_carrier := hΛ.disjoint_carrier
  agreesNear :=
    { hΛ.agreesNear with
      eventually_foot_eq := hΛ.agreesNear.eventually_foot_eq.mono fun _ h t ht =>
        h t (ht.trans_le hX.curve_eq.2.2.2.2.2.2)
      mem := fun t y ht => hΛ.agreesNear.mem t y (ht.trans_le hX.curve_eq.2.2.2.2.2.2) }
  mem_tube := hΛ.mem_tube hX.isRayCurve hX.curve_eq.2.1 hX.curve_eq.2.2.2.2.1
    hX.curve_eq.2.2.2.2.2.2
  mem_rayTube hy h := hΛ.mem_rayTube hy (h.trans_le hX.curve_eq.2.2.2.2.2.2)
  lt_norm := hΛ.lt_norm
  two_mul_le := by linarith [hΛ.four_mul_lt, Λ.r_pos]
  agreesInExchange := hΛ.agreesInExchange
  frame_eq := hR.frame_eq
  field_eq := hR.field_eq
  exists_le_dotProduct := hR.exists_le_dotProduct
  weight_eq_one := hX.weight_eq_one
  isLinearClass := hX.isLinearClass
  hasClass := h
  hasLine := hline

end SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface
