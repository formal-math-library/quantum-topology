/-
Lines near surfaces in a plug with their wide curves, and the exchange of two of them.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisSpinor
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BaseFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangePair
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayTube
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceRoom
import Canon.Lemmas.SeibergWitten.VortexEnd.GivenSection
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings

/-!
# Lines in a plug

The exact solutions near the surface of a disc, of a page or of a generator in a plug have a wide
curve. Near the zeros of the field and on the rays of the handles all these curves are the same. So
two of them can exchange the fields in the handles. We collect what is known of one line, and say
what the exchange with another line is.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine`: a line with its wide curve.
* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.IsStill`: nothing moves.
* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.copy`: a line in the exchange with another one.
* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.partner`: a line at rest as a partner.
* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.AgreesWith`: lines that are the same in handles.
-/

open Manifold Metric FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}

/-- **A line with its wide curve**: the exact solutions near a surface, the explicit pairs near
them, and the curve over the strip with the numbers `Z`. Near the rays of the handles the section
and the curve are explicit. Where the fields of two copies are exchanged, nothing moves, and the
explicit pairs are those of all lines. -/
structure AlignedField.PlugLine (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)
    (Z : StripSize g) (f : ℂ → ℝ) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : M) → TangentSpace (𝓡 3) y) where
  /-- The ends of the moving field. -/
  {G₁ G₂ : ExactField o}
  /-- The orders along the short orbit, and the numbers of clocks and of further columns. -/
  {k m n l : ℕ}
  {δ₁ η₁ : ℝ}
  /-- The ends of the exact solutions. -/
  {x₁ x₂ : ℝ → MonopoleFloer.Field M}
  /-- The surface, with its moving field. -/
  surface : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁
  /-- The exact solutions. -/
  monopole : ℝ → ℝ → MonopoleFloer.Field M
  /-- The explicit pairs near them. -/
  start : surface.LineStart f (lineBound M g) x₁ x₂ monopole
  /-- The wide curve. -/
  curve : WideCurve M g
  /-- The weight of the places near the curve. -/
  weight : M → ℝ
  /-- Further columns, for example the modes of the clocks on the curve. -/
  column : Fin l → ℝ → ℝ → M → SpinorPair
  /-- The width of the tubes about the rays where the section is explicit. -/
  width : ℝ
  hasRoom : surface.HasRoom s
  -- the curve
  curve_eq : curve.v = surface.unit ∧ curve.σ = start.σ ∧ curve.P = start.P ∧ curve.B = start.B ∧
    curve.foot = start.foot ∧ curve.d ∈ Ioc 0 start.d
  notMem_carrier {t : ℝ} {y : M} (hσ : ‖curve.σ t y‖ < curve.d)
    (h : curve.IsOverStrip Z (curve.foot (t, y))) : y ∉ surface.still.carrier
  isRayCurve : N.IsRayCurve s Z he u curve
  -- the section near the rays
  width_mem : width ∈ Ioc 0 (1 / 8)
  disjoint_carrier : Disjoint
    (N.rayTube (s.strip - 4 - width) (s.right + 3 / 4 * s.room + width) width) surface.still.carrier
  agreesNear : AgreesNear
    (N.rayTube (s.strip - 4 - width) (s.right + 3 / 4 * s.room + width) width)
    (N.rayTube (s.strip - 4) (s.right + 3 / 4 * s.room) 0)
    (N.raySection (N.axisSpinor (direction he u)) (direction he u) surface.unit) (fun _ _ => 0)
    (N.raySpinor (N.axisSpinor (direction he u)) (direction he u) surface.unit) N.axisFoot
    (fun _ => axisProjection) start.σ start.P start.B curve.d start.foot start.R
  mem_tube (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (s.right + s.room))
    {t : ℝ} (hσ : ‖curve.σ t (N.handle j p)‖ < curve.d)
    (h : curve.IsOverStrip Z (curve.foot (t, N.handle j p)))
    (hc : Real.cos (N.exchangeAngle s (N.handle j p)) ≠ 0) :
    p 0 ∈ Icc (s.strip - 4) (s.right + 3 / 4 * s.room) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ width ^ 2
  mem_rayTube {y : M} (hy : y ∈ N.rayTube (s.strip - 4) (s.right + 3 / 4 * s.room) (1 / 8))
    (h : ‖N.raySection (N.axisSpinor (direction he u)) (direction he u)
      (fun _ y => (√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y) 0 y‖ < curve.d) :
    y ∈ N.rayTube (s.strip - 4) (s.right + 3 / 4 * s.room) width
  lt_norm (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 ∈ Icc (s.start + s.room + 3 / 2) (s.right + 3 / 4 * s.room))
    (hp' : p 1 ^ 2 + p 2 ^ 2 ∈ Icc (width ^ 2) (1 / 64)) (t : ℝ) :
    start.ε' < ‖surface.σ t (N.handle j p)‖ ∨ N.handle j p ∈ surface.still.carrier
  two_mul_le : 2 * start.r ≤ surface.radius
  agreesInExchange :
    N.AgreesInExchange s (N.exchangePair s f) (direction he u) start.A start.φ
  -- where the handles are exchanged
  frame_eq (j : Fin g ⊕ Fin g) (y : M) (hy : y ∈ (N.core (s.right + s.room) j).target) (i : Fin 3) :
    e i y = N.frame i y
  field_eq (t : ℝ) (y : M) (hy : Real.cos (N.exchangeAngle s y) ≠ 0) :
    (surface.field t).field y = N.field y
  exists_le_dotProduct : ∃ c > 0, ∀ t y,
    c ≤ 1 + N.exchangeUnit (N.inFrame G₁).field y ⬝ᵥ N.exchangeUnit (surface.field t).field y
  -- the pairs
  weight_eq_one (j : Fin g ⊕ Fin g) {r : ℝ}
    (hr : r ∈ Icc (s.right + s.room / 2) (s.right + 3 / 4 * s.room)) :
    ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), weight y = 1
  isLinearClass (ε₁ : ℝ) : WideCurve.IsLinearClass he u (Z.exchange / (8 * Z.r))
    (fun y => Real.sin (N.exchangeAngle s y)) (fun t => N.exchangeUnit (surface.field t).field)
    (fun _ => weight) (start.IsStart ε₁)
  hasClass : start.HasClass Z weight column curve
  hasLine : curve.HasLine he u Z f (fun _ => weight) column
    (fun _ i => clockField he (surface.weight i) (surface.test i)) start.A start.φ
    fun ρ => monopole (ρ ^ 2)

namespace AlignedField.PlugLine

variable {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g} {f : ℂ → ℝ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} (Λ : N.PlugLine s Z f he u)

/-- The field at rest in the frame of the line. The moving field is never opposite to it. -/
def base : ExactField o := N.inFrame Λ.G₁

/-- The direction of the moving field, by which the fields are turned. -/
def turn (t : ℝ) : M → Fin 3 → ℝ := N.exchangeUnit (Λ.surface.field t).field

/-- **Nothing moves**, nothing is left out, and there are no clocks and no further columns. -/
structure IsStill : Prop where
  isStatic : Λ.curve.IsStatic Z.c
  region_eq : Λ.curve.Z = ∅
  stripTerm_eq (t : ℝ) : Λ.curve.stripTerm Z t = Λ.curve.stripTerm Z 0
  clock_eq : Λ.n = 0
  column_eq : Λ.l = 0
  field_eq (t : ℝ) : (Λ.surface.field t).field = (Λ.surface.field 0).field
  pair_eq (ρ t : ℝ) : Λ.start.A ρ t = Λ.start.A ρ 0 ∧ Λ.start.φ ρ t = Λ.start.φ ρ 0
  monopole_eq (r t : ℝ) : Λ.monopole r t = Λ.monopole r 0

variable {e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : M) → TangentSpace (𝓡 3) y} (Λ' : N.PlugLine s Z f he' u')
  (m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)

/-- **The line `Λ` in the exchange with `Λ'`**, which mixes the handles by the matrix `m`. The sign
`τ` is `-1` for the first copy and `1` for the second one. -/
def copy (τ : ℝ) : CurveCopy M g :=
  { N.exchangeSide s m τ Λ.base Λ'.start.A Λ'.start.φ with
    frame := e
    isFrame := he
    field := u
    curve := Λ.curve
    turn := Λ.turn
    weight := fun _ => Λ.weight
    form := Λ.start.A
    spinor := Λ.start.φ }

/-- **The partner of the line `Λ`**: the line `Λ'`, which should be at rest. -/
def partner : Partner M g :=
  { Λ'.copy Λ m.transpose 1 with
    first := N.exchangeSide s m (-1) Λ.base Λ'.start.A Λ'.start.φ
    monopole := fun ρ => Λ'.monopole (ρ ^ 2) 0 }

/-- **The lines `Λ` and `Λ'` agree in the handles** which are mixed by the matrix `m`: the spinors
have the same directions there, and where the fields are exchanged the explicit pairs are equal. -/
structure AgreesWith : Prop where
  direction_eq {i j : Fin g ⊕ Fin g} (h : m i j ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 (s.right + s.room)) :
    direction he' u' (N.handle j p) = direction he u (N.handle i p)
  pair_eq {i j : Fin g ⊕ Fin g} (h : m i j ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 (s.right + s.room)) (hc : Real.cos (N.exchangeAngle s (N.handle i p)) ≠ 0)
    (ρ t : ℝ) : Λ'.start.A ρ t (N.handle j p) = Λ.start.A ρ t (N.handle i p) ∧
      Λ'.start.φ ρ t (N.handle j p) = Λ.start.φ ρ t (N.handle i p)

variable {m}

/-- **Two lines agree** in the handles if the spinors have the same directions in handles of one
kind. -/
theorem agreesWith (hB : s.right + s.room ≤ B) (h : ∀ i j, m i j ≠ 0 → i.isLeft = j.isLeft ∧
    ∀ p ∈ ball 0 (s.right + s.room), direction he' u' (N.handle j p) =
      direction he u (N.handle i p)) : Λ.AgreesWith Λ' m where
  direction_eq hm _ hp := (h _ _ hm).2 _ hp
  pair_eq hm _ hp hc ρ t := Λ.agreesInExchange.eq Λ'.agreesInExchange (h _ _ hm).1
    ((h _ _ hm).2 0 (mem_ball_self (add_pos s.right_pos s.room_pos)))
    (ball_subset_ball hB hp) hc ρ t

end AlignedField.PlugLine

end SeibergWitten.HeegaardPlug
