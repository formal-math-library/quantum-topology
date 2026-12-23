/-
Two copies of a manifold with holomorphic curves that are exchanged in the cores.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSizes

/-!
# Exchanged curves

Two copies of a three-manifold have frames, holomorphic curves with wide strips, and pairs of a
one-form and a spinor near these curves. In the cores, the neighbourhoods of the ends of the curves,
both copies are the same. So there is a complex structure on the fields over both copies which
exchanges the fields in the cores, and turns them elsewhere. We collect what is needed for it.

## Main definitions

* `SeibergWitten.VortexSurface.ExchangeSide`: the exchange, seen from one copy.
* `SeibergWitten.VortexSurface.CurveCopy`: a copy with a curve.
* `SeibergWitten.VortexSurface.CurveCopy.IsExchangeable`, `CurveCopy.AreExchanged`: the conditions.
* `SeibergWitten.VortexSurface.Partner`: a second copy.
* `SeibergWitten.VortexSurface.WideCurve.HasPartner`: a curve can be exchanged with a partner.

## Main results

* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.symm`: the conditions are symmetric.
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **The exchange, seen from one copy** of the manifold and of the wide strip. In the cores
`handle i s`, before the edge (`s = false`) and behind it (`s = true`), the fields of the other copy
are mixed by a matrix and multiplied by `-cosine`; the cores `i` of this copy and `j` of the other
one may be mixed if `mixed s i j`. The own fields are turned by a unit field and multiplied by
`sine`. On the strip both factors depend on the place. -/
structure ExchangeSide (Y : Type*) [TopologicalSpace Y] (g : ℕ) where
  /-- The cores. -/
  handle : Fin g → Bool → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) Y
  /-- The cores of both copies that may be mixed. -/
  mixed : Bool → Fin g → Fin g → Prop
  /-- The factors of the exchanged and of the own fields. -/
  (cosine sine : Y → ℝ)
  /-- The static field, to which the moving field `turn` of a curve is turned back. It is a unit
  field where `sine` does not vanish. -/
  v : Y → Fin 3 → ℝ
  /-- The factors on the strip. -/
  (cosine₁ sine₁ : ℝ → ℝ)
  /-- The complex structure on the strip, `I` or `-I`. -/
  unit : ℂ
  /-- The pairs of the other copy in the cores of this one, at the scale `ρ`. -/
  (form' spinor' : ℝ → ℝ → Y → ℍ[ℝ])

/-- **One copy**: a frame and a field of the manifold, a curve with its weight, and its pairs at the
scale `ρ`. -/
structure CurveCopy (Y : Type*) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (g : ℕ) extends ExchangeSide Y g where
  /-- The frame. -/
  frame : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y
  isFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ
  /-- The vector field. -/
  field : (y : Y) → TangentSpace (𝓡 3) y
  /-- The curve. -/
  curve : WideCurve Y g
  /-- The moving field by which the own fields are turned. It is a unit field where `sine` does not
  vanish. -/
  turn : ℝ → Y → Fin 3 → ℝ
  /-- The weight of the places near the curve. -/
  weight : ℝ → Y → ℝ
  /-- The pairs at the scale `ρ`. -/
  (form spinor : ℝ → ℝ → Y → ℍ[ℝ])

section

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {g : ℕ}

omit [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The orthogonal matrices `B`, for both sides of the strip, mix cores which may be mixed. -/
structure ExchangeSide.Mixes (E : ExchangeSide Y g) (B : Bool → Matrix (Fin g) (Fin g) ℝ) :
    Prop where
  mem_orthogonalGroup (s : Bool) : B s ∈ Matrix.orthogonalGroup (Fin g) ℝ
  mixed {s : Bool} {i j : Fin g} (h : B s i j ≠ 0) : E.mixed s i j

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The first entry `U` of the complex structure on the fields over both copies, at `V` and `V'`.
The fields are turned by the unit field `v`. -/
def ExchangeSide.Turns {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (E E' : ExchangeSide Y g)
    (B : Bool → Matrix (Fin g) (Fin g) ℝ)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) (V V' U : Y → SpinorPair) : Prop :=
  ∃ W : Y → SpinorPair, (∀ i s, ∀ x ∈ (E.handle i s).source,
      W (E.handle i s x) = ∑ j, B s i j • V' (E'.handle j s x)) ∧
    ∀ y, U y = E.sine y • turnPair (v y) (direction he u y) (V y) - E.cosine y • W y

/-- The first entry of the complex structure on the functions on both strips, at `a` and `a'`. -/
def ExchangeSide.turnStrip {Y : Type*} [TopologicalSpace Y] (E : ExchangeSide Y g)
    (B : Bool → Matrix (Fin g) (Fin g) ℝ) (a a' : ℂ → EuclideanSpace ℂ (Fin g)) (z : ℂ) :
    EuclideanSpace ℂ (Fin g) :=
  .toLp 2 fun i => (E.sine₁ z.re * E.unit) * a z i -
    E.cosine₁ z.re * ∑ j, B (decide (1 / 2 < z.re)) i j * a' z j

namespace CurveCopy

variable (P P' : CurveCopy Y g)

/-- The first entry `U` of the complex structure on the fields over `P` and `P'`, at `V` and `V'`
and the time `t`. -/
def Turns (B : Bool → Matrix (Fin g) (Fin g) ℝ) (t : ℝ) (V V' U : Y → SpinorPair) : Prop :=
  P.toExchangeSide.Turns P'.toExchangeSide B P.isFrame P.field (P.turn t) V V' U

/-- The one-form between those of both copies, at the scale `ρ`: `r` is between `0` and `1 / 2`. -/
def mixedForm (r ρ : ℝ) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  P.form ρ t y + (r * P.cosine y ^ 2) • (P.form' ρ t y - P.form ρ t y)

/-- The spinor between those of both copies, at the scale `ρ`. -/
def mixedSpinor (r ρ : ℝ) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  P.spinor ρ t y + (r * P.cosine y ^ 2) • (P.spinor' ρ t y - P.spinor ρ t y)

/-- The linearised equations at the pair between those of both copies, for `s = 1`, and their
formal adjoint, for `s = -1`. -/
def hessian (s r ρ : ℝ) (V : ℝ → Y → SpinorPair) : ℝ → Y → SpinorPair :=
  pathHessian P.isFrame P.field s (P.mixedForm r ρ) (P.mixedSpinor r ρ) V

end CurveCopy

/-! ### The conditions -/

/-- **The linearised equations at the pairs of a class are nearly complex linear** for the moving
field `v`, where `s` is not zero: near the curve, where `θ` is one, up to terms of the size `c`, and
elsewhere up to forms that are small. -/
structure WideCurve.IsLinearClass {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (c : ℝ) (s : Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ) (θ : ℝ → Y → ℝ)
    (Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop) : Prop where
  exists_norm_le : ∃ C δ ρ₀ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair),
    ρ₀ ≤ ρ → Start δ ρ A φ → IsTestField univ V → ∀ t y, s y ≠ 0 →
      ‖antilinearTerm he u v (-1) A φ V t y‖ ≤ C * ‖V t y‖
  exists_pathMean_le {χ : Y → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) (h0 : ∀ y, s y = 0 → χ y = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ ρ₀ : ℝ, 0 < δ ∧
    ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ → Start δ ρ A φ →
      IsTestField univ V →
        pathMean e (fun t y => (θ t y * χ y) • antilinearTerm he u v (-1) A φ V t y) ≤
          c * pathMean e (fun t y => (θ t y * χ y) • V t y) +
            ε * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V))
  exists_abs_integral_le {χ : Y → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) (h0 : ∀ y, s y = 0 → χ y = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ ρ₀ : ℝ, 0 < δ ∧
    ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V X : ℝ → Y → SpinorPair), ρ₀ ≤ ρ → Start δ ρ A φ →
      IsTestField univ V → IsTestField univ X →
        |∫ p : ℝ × Y, (1 - θ p.1 p.2) * χ p.2 * ⟪antilinearTerm he u v (-1) A φ V p.1 p.2,
            X p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
          ε * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V)) *
            (pathMean e X + pathMean e (pathHessian he u 1 A φ X))

/-- Functions on the wide strip have values at the point `p` of the curve. -/
def WideCurve.IsOverStrip (Z : StripSize g) (X : WideCurve Y g) (p : ℝ × Y) : Prop :=
  ∃ j b, X.π p ∈ stripPart Z.r ∅ Z.q' j ∧ (X.L p (.single j b) ≠ 0 ∨ X.L' p (.single j b) ≠ 0)

/-- **One copy of an exchange.** The factors change slowly, they are the same on the curve and on
the strip, and between the edges nothing is exchanged. Where the fields are turned, the linearised
equations are nearly complex linear. The fields `G` are further columns. -/
structure CurveCopy.IsExchangeable {m : ℕ} (P : CurveCopy Y g) (Z : StripSize g) (f : ℂ → ℝ)
    (G : Fin m → ℝ → ℝ → Y → SpinorPair) : Prop where
  -- the functions
  contMDiff_cosine : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ P.cosine
  contMDiff_sine : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ P.sine
  sq_add_sq (y : Y) : P.cosine y ^ 2 + P.sine y ^ 2 = 1
  norm_gradient_le (y : Y) :
    ‖pathGradient P.frame (fun _ => P.cosine) 0 y‖ ≤ Z.exchange / (8 * Z.r) ∧
      ‖pathGradient P.frame (fun _ => P.sine) 0 y‖ ≤ Z.exchange / (8 * Z.r)
  cosine_mul_sine_nonneg (y : Y) : 0 ≤ P.cosine y * P.sine y
  disjoint : Pairwise fun a b : Fin g × Bool =>
    Disjoint (P.handle a.1 a.2).target (P.handle b.1 b.2).target
  tsupport_subset : tsupport P.cosine ⊆ ⋃ i, ⋃ s, (P.handle i s).target
  -- the strip
  unit_mul_self : P.unit * P.unit = -1
  contDiff_cosine₁ : ContDiff ℝ ∞ P.cosine₁
  contDiff_sine₁ : ContDiff ℝ ∞ P.sine₁
  sq_add_sq₁ (x : ℝ) : P.cosine₁ x ^ 2 + P.sine₁ x ^ 2 = 1
  abs_deriv_le (x : ℝ) : |deriv P.cosine₁ x| ≤ Z.exchange / (8 * Z.r) ∧
    |deriv P.sine₁ x| ≤ Z.exchange / (8 * Z.r)
  cosine₁_eq_zero {x : ℝ} (hx : x ∈ Icc 0 1) : P.cosine₁ x = 0
  sine₁_eq_zero {j : Fin g} {x : ℝ} (hx : x ∉ Ioo (Z.p₁ j false) (Z.p₁ j true)) : P.sine₁ x = 0
  potential_smul {x : ℝ} (hx : x ∈ Icc 0 1) (t : ℝ) (b : EuclideanSpace ℂ (Fin g)) :
    P.curve.S (x, t) (Complex.I • b) = Complex.I • P.curve.S (x, t) b
  wall_le {j : Fin g} {x : ℝ} (hx : P.sine₁ x ≠ 0) (t : ℝ) :
    |P.curve.m j (x, t)| ≤ Z.exchange / (8 * Z.r) ∧ |P.curve.c j (x, t)| ≤ Z.exchange / (8 * Z.r)
  -- the angle is the same on the curve and on the strip, and so is the complex structure
  angle_eq {t : ℝ} {y : Y} (h0 : P.curve.σ t y = 0) {j : Fin g}
    (h : P.curve.π (t, y) ∈ stripPart Z.r P.curve.Z Z.q' j)
    (hj : ∃ b, P.curve.L (t, y) (.single j b) ≠ 0 ∨ P.curve.L' (t, y) (.single j b) ≠ 0) :
    P.cosine y = P.cosine₁ (P.curve.π (t, y)).re ∧ P.sine y = P.sine₁ (P.curve.π (t, y)).re
  -- the fields are turned by the unit field of the curve; it moves only where nothing is exchanged
  contMDiff_unitField : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ P.v
  isSteady_turn : IsSteady P.frame P.turn
  dotProduct_self {y : Y} (hy : P.sine y ≠ 0) (t : ℝ) :
    P.v y ⬝ᵥ P.v y = 1 ∧ P.turn t y ⬝ᵥ P.turn t y = 1
  exists_le_dotProduct : ∃ c > 0, ∀ t y, c ≤ 1 + P.v y ⬝ᵥ P.turn t y
  turn_eq_unitField {y : Y} (hy : P.cosine y ≠ 0) (t : ℝ) : P.turn t y = P.v y
  turn_eq {t : ℝ} {y : Y} (hσ : ‖P.curve.σ t y‖ < P.curve.d)
    (h : P.curve.IsOverStrip Z (P.curve.foot (t, y))) (hy : P.sine y ≠ 0) :
    P.turn t y = P.curve.v t y
  lift_smul {t : ℝ} {y : Y} (h0 : P.curve.σ t y = 0) {j : Fin g}
    (h : P.curve.π (t, y) ∈ stripPart Z.r P.curve.Z Z.q' j) (b : EuclideanSpace ℂ (Fin g)) :
    P.curve.L (t, y) (P.unit • b) = P.curve.L (t, y) b * imQ (direction P.isFrame P.field y) ∧
      P.curve.L' (t, y) (P.unit • b) = P.curve.L' (t, y) b * imQ (direction P.isFrame P.field y)
  -- the pairs
  exists_start : ∃ (Z₀ : Set (ℝ × Y)) (b : ℝ → Y → ℝ)
    (Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop) (C : ℝ),
      P.curve.IsStartClass P.isFrame P.field (1 / 2) f Z.K₁ Z.r Z.q Z.q' Z₀ G Start ∧
      P.curve.HasEndBound P.isFrame P.field (1 / 2) f Z.ends Z.r Z.p₁ Z.q' b G Start ∧
      (∀ t y, P.curve.σ t y = 0 → P.weight t y ≠ 0 → (t, y) ∈ Z₀) ∧
      WideCurve.IsLinearClass P.isFrame P.field (Z.exchange / (8 * Z.r)) P.sine P.turn
        P.weight Start ∧
      ∀ᶠ ρ in atTop, ∀ r ∈ Icc (0 : ℝ) (1 / 2),
        Start (C / ρ) ρ (P.mixedForm r ρ) (P.mixedSpinor r ρ)
  -- the transition
  eventually_norm_sub_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ρ in atTop, ∀ t y, P.cosine y ≠ 0 →
    P.sine y ≠ 0 → ‖P.form' ρ t y - P.form ρ t y‖ ≤ ε ∧ ‖P.spinor' ρ t y - P.spinor ρ t y‖ ≤ ε
  eventually_pathMean_le {χ : Y → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ)
    (h0 : ∀ y, P.cosine y * P.sine y = 0 → χ y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in atTop, ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ V, IsTestField univ V →
      pathMean P.frame (fun t y => ((1 - P.weight t y) * χ y) • V t y) ≤
        ε * (pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V))

/-- **Where the copies `P` and `P'` are exchanged, they are one**: the frames, the factors, the
pairs, the curves and the walls of the strips agree. -/
structure CurveCopy.AreExchanged (Z : StripSize g) (P P' : CurveCopy Y g) : Prop where
  mixed_iff (s : Bool) (i j : Fin g) : P'.mixed s j i ↔ P.mixed s i j
  unit_eq : P'.unit = P.unit
  q'_eq {s : Bool} {i j : Fin g} (h : P.mixed s i j) : Z.q' i s = Z.q' j s
  strip_eq (x : ℝ) : P'.cosine₁ x = -P.cosine₁ x ∧ P'.sine₁ x = -P.sine₁ x
  source_eq (i j : Fin g) (s s' : Bool) : (P'.handle j s').source = (P.handle i s).source
  isFrameIdentification {i j : Fin g} {s : Bool} (h : P.mixed s i j) :
    IsFrameIdentification P'.frame P.frame ((P'.handle j s).symm.trans (P.handle i s))
  -- in the cores
  eq {i j : Fin g} {s : Bool} (h : P.mixed s i j) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (P.handle i s).source) :
    let y := P.handle i s x
    let y' := P'.handle j s x
    direction P'.isFrame P'.field y' = direction P.isFrame P.field y ∧
      P'.cosine y' = -P.cosine y ∧ P'.sine y' = -P.sine y ∧ P'.v y' = P.v y ∧
      (P.cosine y ≠ 0 → ∀ ρ t,
        P.form' ρ t y = P'.form ρ t y' ∧ P.spinor' ρ t y = P'.spinor ρ t y' ∧
          P'.form' ρ t y' = P.form ρ t y ∧ P'.spinor' ρ t y' = P.spinor ρ t y)
  -- the curves agree where the copies are exchanged
  curve_eq {i j : Fin g} {s : Bool} (h : P.mixed s i j) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (P.handle i s).source) (hx0 : P.cosine (P.handle i s x) ≠ 0) (t : ℝ)
    (hσ : (‖P.curve.σ t (P.handle i s x)‖ < min P.curve.d P'.curve.d ∧
        P.curve.IsOverStrip Z (P.curve.foot (t, P.handle i s x))) ∨
      ‖P'.curve.σ t (P'.handle j s x)‖ < min P.curve.d P'.curve.d ∧
        P'.curve.IsOverStrip Z (P'.curve.foot (t, P'.handle j s x))) :
    let y := P.handle i s x
    let y' := P'.handle j s x
    (∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 (t, x),
      P'.curve.σ p.1 (P'.handle j s p.2) = P.curve.σ p.1 (P.handle i s p.2)) ∧
      P'.curve.v t y' = P.curve.v t y ∧
      ∃ t₀, ∃ x₀ ∈ (P.handle i s).source, P.curve.foot (t, y) = (t₀, P.handle i s x₀) ∧
        P'.curve.foot (t, y') = (t₀, P'.handle j s x₀) ∧
        P'.curve.π (t₀, P'.handle j s x₀) = P.curve.π (t₀, P.handle i s x₀) ∧
        decide (1 / 2 < (P.curve.π (t₀, P.handle i s x₀)).re) = s ∧
        ∀ b b' : EuclideanSpace ℂ (Fin g), b i = b' j →
          P'.curve.L (t₀, P'.handle j s x₀) b' = P.curve.L (t₀, P.handle i s x₀) b ∧
            P'.curve.L' (t₀, P'.handle j s x₀) b' = P.curve.L' (t₀, P.handle i s x₀) b
  wall_eq {i j : Fin g} {x : ℝ} (hx : P.cosine₁ x ≠ 0)
    (h : P.mixed (decide (1 / 2 < x)) i j) (t : ℝ) :
    P'.curve.m j (x, t) = P.curve.m i (x, t) ∧ P'.curve.c j (x, t) = P.curve.c i (x, t)

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The conditions on exchanged copies are symmetric. -/
theorem CurveCopy.AreExchanged.symm {Z : StripSize g} {P P' : CurveCopy Y g}
    (h : P.AreExchanged Z P') : P'.AreExchanged Z P where
  mixed_iff s i j := (h.mixed_iff s j i).symm
  unit_eq := h.unit_eq.symm
  q'_eq hij := (h.q'_eq ((h.mixed_iff _ _ _).1 hij)).symm
  strip_eq x := by simp [h.strip_eq x]
  source_eq i j s s' := (h.source_eq j i s' s).symm
  isFrameIdentification hij := by
    simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
      (h.isFrameIdentification ((h.mixed_iff _ _ _).1 hij)).symm
  eq {i j s} hij x hx := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.eq ((h.mixed_iff _ _ _).1 hij) (x := x)
      (by rwa [h.source_eq j i s s] at hx)
    refine ⟨h1.symm, by rw [h2, neg_neg], by rw [h3, neg_neg], h4.symm, fun h0 ρ t => ?_⟩
    obtain ⟨h6, h7, h8, h9⟩ := h5 (fun h6 => h0 (by rw [h2, h6, neg_zero])) ρ t
    exact ⟨h8, h9, h6, h7⟩
  curve_eq {i j s} hij x hx hx0 t hσ := by
    have hij' := (h.mixed_iff _ _ _).1 hij
    have hs : (P'.handle i s).source = (P.handle j s).source := h.source_eq _ _ _ _
    rw [hs] at hx
    obtain ⟨h1, hv, t₀, x₀, hx₀, h2, h3, h4, h5, h6⟩ := h.curve_eq hij' hx
      (by rwa [(h.eq hij' hx).2.1, neg_ne_zero] at hx0) t (by rwa [or_comm, min_comm])
    exact ⟨h1.mono fun _ h => h.symm, hv.symm, t₀, x₀, hs ▸ hx₀, h3, h2, h4.symm, by rwa [h4],
      fun b b' hb => ⟨(h6 b' b hb.symm).1.symm, (h6 b' b hb.symm).2.symm⟩⟩
  wall_eq {i j x} hx hij t := by
    have := h.wall_eq (by rwa [(h.strip_eq x).1, neg_ne_zero] at hx) ((h.mixed_iff _ _ _).1 hij) t
    exact ⟨this.1.symm, this.2.symm⟩

end

/-- **A partner**: the second copy, and the exchange as the first copy sees it. -/
structure Partner (Y : Type*) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (g : ℕ) extends CurveCopy Y g where
  /-- The exchange, seen from the first copy. -/
  first : ExchangeSide Y g
  /-- The solutions near the curve of the second copy, at the scale `ρ`. -/
  monopole : ℝ → MonopoleFloer.Field Y

section

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {g m : ℕ} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The first copy of the manifold, with the curve `X` and the field `w` by which its fields are
turned. -/
def Partner.firstCopy (Q : Partner Y g)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (w : ℝ → Y → Fin 3 → ℝ) (θ : ℝ → Y → ℝ)
    (A φ : ℝ → ℝ → Y → ℍ[ℝ]) (X : WideCurve Y g) : CurveCopy Y g :=
  { Q.first with
    frame := e
    isFrame := he
    field := u
    curve := X
    turn := w
    weight := θ
    form := A
    spinor := φ }

/-- **The curve `X` can be exchanged with the partner `Q`**, whose curve and pairs do not move. The
fields over the copy of `X` are turned by `w`. -/
structure WideCurve.HasPartner (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (w : ℝ → Y → Fin 3 → ℝ) (Z : StripSize g) (f : ℂ → ℝ)
    (θ : ℝ → Y → ℝ) (G : Fin m → ℝ → ℝ → Y → SpinorPair) (A φ : ℝ → ℝ → Y → ℍ[ℝ])
    (Q : Partner Y g) (X : WideCurve Y g) : Prop where
  isExchangeable : (Q.firstCopy he u w θ A φ X).IsExchangeable Z f G
  isExchangeable' : Q.toCurveCopy.IsExchangeable (m := 0) Z f nofun
  areExchanged : (Q.firstCopy he u w θ A φ X).AreExchanged Z Q.toCurveCopy
  -- the partner does not move
  isStatic : Q.curve.IsStatic Z.c
  eq_empty : Q.curve.Z = ∅
  exists_hasLine : Q.curve.HasLine Q.isFrame Q.field Z f Q.weight (m := 0) (n := 0) nofun
    (fun _ => nofun) Q.form Q.spinor fun ρ _ => Q.monopole ρ
  turn_eq (t : ℝ) : Q.turn t = Q.turn 0
  form_eq (ρ t : ℝ) : Q.form ρ t = Q.form ρ 0 ∧ Q.spinor ρ t = Q.spinor ρ 0

end

end SeibergWitten.VortexSurface
