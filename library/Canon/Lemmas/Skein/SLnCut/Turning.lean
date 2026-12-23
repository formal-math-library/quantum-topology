import Canon.Skein.SLn.Web
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Turning a framing in a fibre chart

In a fibre chart with coordinates `(x, y, h)` a framing `f` of a curve with velocity `v`, `v₀ ≠ 0`,
has a part in the plane `x = 0` along `v`, which does not see multiples of `v`.  It is turned by
rotating this part by an angle `θ` and then contracting its `y`-coordinate by the factor `1 - β`,
where `β` and `θ` are functions of the point.  The result depends on the oriented framed point
only, so a turned web does not depend on the parametrisation.

## Main definitions

* `Skein.SLnCut.planePart`, `Skein.SLnCut.turnLin`, `Skein.SLnCut.turnCoord`: in coordinates.
* `Skein.SLnCut.turnFraming`, `Skein.SLnCut.turnPair`, `Skein.SLnCut.turnCurve`: in the manifold.
* `Skein.SLnCut.IsTurnable`: the turning keeps the framing transversal.

## Main results

* `Skein.SLnCut.continuousWithinAt_turn`: turned framings are continuous in families.
* `Skein.SLnCut.linearIndependent_turnFraming`: they are transversal.
* `Skein.SLnCut.framedPoints_turnCurve`: the framed points of a turned curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open Fibred

/-- The coordinate space of a fibre chart. -/
abbrev Coords : Type := EuclideanSpace ℝ (Fin 3)

/-- The part of `f` in the plane `x = 0` along the vector `v`, as a pair `(y, h)`. -/
def planePart (v f : Coords) : ℝ × ℝ :=
  (f 1 - f 0 * v 1 / v 0, f 2 - f 0 * v 2 / v 0)

/-- The rotation by `θ` followed by the contraction of the first coordinate by `1 - β`. -/
def turnLin (β θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - β) * (Real.cos θ * z.1 - Real.sin θ * z.2), Real.sin θ * z.1 + Real.cos θ * z.2)

/-- The vector `f` with its part in the plane turned. -/
def turnCoord (β θ : ℝ) (v f : Coords) : Coords :=
  f + ((turnLin β θ (planePart v f)).1 - (planePart v f).1) • EuclideanSpace.single (1 : Fin 3) 1 +
    ((turnLin β θ (planePart v f)).2 - (planePart v f).2) • EuclideanSpace.single (2 : Fin 3) 1

/-- Turning by nothing changes no plane vector. -/
theorem turnLin_zero_zero (z : ℝ × ℝ) : turnLin 0 0 z = z := by
  simp [turnLin]

/-- Turning by nothing changes no framing in coordinates. -/
theorem turnCoord_zero_zero (v f : Coords) : turnCoord 0 0 v f = f := by
  simp [turnCoord, turnLin_zero_zero]

/-- The plane part vanishes exactly for multiples of the velocity. -/
theorem planePart_eq_zero_iff {v f : Coords} (hv : v 0 ≠ 0) :
    planePart v f = 0 ↔ f = (f 0 / v 0) • v := by
  rw [planePart, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i
    · show f 0 = _
      simp [hv]
    · show f 1 = f 0 / v 0 * v 1
      linear_combination h1
    · show f 2 = f 0 / v 0 * v 2
      linear_combination h2
  · intro h
    constructor
    · rw [show f 1 = f 0 / v 0 * v 1 from congrArg (fun w : Coords => w 1) h]
      ring
    · rw [show f 2 = f 0 / v 0 * v 2 from congrArg (fun w : Coords => w 2) h]
      ring

/-- The part in the plane of the turned vector is the turned part. -/
theorem planePart_turnCoord (β θ : ℝ) (v f : Coords) :
    planePart v (turnCoord β θ v f) = turnLin β θ (planePart v f) := by
  refine Prod.ext ?_ ?_ <;> simp [planePart, turnCoord] <;> ring

/-- A turning is injective except where it contracts to a line. -/
theorem turnLin_ne_zero {β θ : ℝ} {z : ℝ × ℝ} (hz : z ≠ 0)
    (h : β = 1 → (turnLin β θ z).2 ≠ 0) : turnLin β θ z ≠ 0 := by
  intro h0
  by_cases hβ : β = 1
  · exact h hβ (by rw [h0]; rfl)
  simp only [turnLin, Prod.mk_eq_zero, mul_eq_zero, sub_eq_zero, Ne.symm hβ, false_or] at h0
  refine hz (Prod.ext ?_ ?_)
  · show z.1 = 0
    linear_combination Real.cos θ * h0.1 + Real.sin θ * h0.2 -
      z.1 * Real.sin_sq_add_cos_sq θ
  · show z.2 = 0
    linear_combination Real.cos θ * h0.2 - Real.sin θ * h0.1 - z.2 * Real.sin_sq_add_cos_sq θ

/-- The part in the plane only sees the framed point. -/
theorem planePart_smul_add {v f : Coords} (hv : v 0 ≠ 0) {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    planePart (a • v) (b • f + c • v) = b • planePart v f := by
  simp [planePart]
  constructor <;> field_simp <;> ring

/-- Turning is homogeneous. -/
theorem turnLin_smul (β θ b : ℝ) (z : ℝ × ℝ) : turnLin β θ (b • z) = b • turnLin β θ z := by
  simp [turnLin]
  constructor <;> ring

/-- The turned vector of another representative of the framed point is the representative of
the turned vector. -/
theorem turnCoord_smul_add {v f : Coords} (hv : v 0 ≠ 0) {a : ℝ} (ha : a ≠ 0) (β θ b c : ℝ) :
    turnCoord β θ (a • v) (b • f + c • v) = b • turnCoord β θ v f + c • v := by
  simp only [turnCoord, planePart_smul_add hv ha, turnLin_smul, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → M}
  {β θ : Coords → ℝ}

/-- The coordinates of a tangent vector in a fibre chart. -/
def fibreCoord (ψ : Coords → M) (x : M) (v : TangentSpace I x) : Coords :=
  mfderiv I 𝓘(ℝ, Coords) (fibreInv ψ) x v

/-- The tangent vector of the chart with the coordinates `w` at `q`, read in the model space. -/
def fibreVec (I : ModelWithCorners ℝ E H) (ψ : Coords → M) (q w : Coords) : E :=
  mfderiv 𝓘(ℝ, Coords) I ψ q w

open Classical in
/-- The framing `f` at the point `x` of a curve with velocity `v`, turned in the chart `ψ`. -/
def turnFraming (ψ : Coords → M) (β θ : Coords → ℝ) (x : M) (v f : TangentSpace I x) :
    TangentSpace I x :=
  if x ∈ range ψ then
    (fibreVec I ψ (fibreInv ψ x) (turnCoord (β (fibreInv ψ x))
      (θ (fibreInv ψ x)) (fibreCoord ψ x v) (fibreCoord ψ x f)) :)
  else f

omit [IsManifold I ∞ M] in
/-- In the image of the chart the turned framing has the turned coordinates. -/
theorem turnFraming_of_mem {x : M} (hx : x ∈ range ψ) (v f : TangentSpace I x) :
    @Eq E (turnFraming ψ β θ x v f) (fibreVec I ψ (fibreInv ψ x) (turnCoord (β (fibreInv ψ x))
      (θ (fibreInv ψ x)) (fibreCoord ψ x v) (fibreCoord ψ x f))) :=
  if_pos hx

omit [IsManifold I ∞ M] in
/-- Off the image of the chart nothing is turned. -/
theorem turnFraming_of_notMem {x : M} (hx : x ∉ range ψ) (v f : TangentSpace I x) :
    turnFraming ψ β θ x v f = f :=
  if_neg hx

/-- The oriented framed point with its framing turned. -/
def turnPair (ψ : Coords → M) (β θ : Coords → ℝ) (x : TangentPair I M) : TangentPair I M :=
  ⟨x.1, x.2.1, turnFraming ψ β θ x.1 x.2.1 x.2.2⟩

/-- The framed curve with its framing turned. -/
def turnCurve (ψ : Coords → M) (β θ : Coords → ℝ) (γ : ℝ → TangentBundle I M) (s : Set ℝ) :
    ℝ → TangentBundle I M :=
  fun t => ⟨(γ t).proj, turnFraming ψ β θ (γ t).proj (curveVelocity γ s t) (γ t).2⟩

/-- The turning keeps the framing `f` at `x` transversal to `v`, and makes its part in the plane
upward where `β = 1`. -/
def IsTurnable (ψ : Coords → M) (β θ : Coords → ℝ) (x : M) (v f : TangentSpace I x) : Prop :=
  ∀ q, ψ q = x → (β q ≠ 0 ∨ θ q ≠ 0) → fibreCoord ψ x v 0 ≠ 0 ∧
    (β q = 1 → 0 < (turnLin (β q) (θ q) (planePart (fibreCoord ψ x v) (fibreCoord ψ x f))).2)

variable (hF : IsFibreChart o p e ψ)
include hF

/-- Coordinates invert the differential of the chart. -/
theorem fibreCoord_mfderiv (q : Coords) (w : Coords) :
    fibreCoord ψ (ψ q) (mfderiv 𝓘(ℝ, Coords) I ψ q w) = w := by
  have h := mfderiv_comp q ((hF.contMDiffAt_fibreInv ⟨q, rfl⟩).mdifferentiableAt (by simp))
    (hF.contMDiff.mdifferentiableAt (by simp) (x := q))
  rw [show fibreInv ψ ∘ ψ = id from funext hF.fibreInv_apply, mfderiv_id] at h
  exact (congrArg (fun L : Coords →L[ℝ] Coords => L w) h).symm

/-- The differential of the chart inverts coordinates. -/
theorem mfderiv_fibreCoord (q : Coords) (v : TangentSpace I (ψ q)) :
    mfderiv 𝓘(ℝ, Coords) I ψ q (fibreCoord ψ (ψ q) v) = v := by
  have h := mfderiv_comp_of_eq (x := ψ q) (hF.contMDiff.mdifferentiableAt (by simp) (x := q))
    ((hF.contMDiffAt_fibreInv ⟨q, rfl⟩).mdifferentiableAt (by simp)) (hF.fibreInv_apply q)
  have h2 : mfderiv I I (ψ ∘ fibreInv ψ) (ψ q) = mfderiv I I id (ψ q) := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [hF.isOpen_range.mem_nhds ⟨q, rfl⟩] with y hy using hF.apply_fibreInv hy
  rw [h2, mfderiv_id] at h
  rw [hF.fibreInv_apply] at h
  exact (congrArg (fun L : E →L[ℝ] E => L v) h).symm

/-- In the chart a turned framing is the turned coordinate vector. -/
theorem fibreCoord_turnFraming (q : Coords) (v f : TangentSpace I (ψ q)) :
    fibreCoord ψ (ψ q) (turnFraming ψ β θ (ψ q) v f) =
      turnCoord (β q) (θ q) (fibreCoord ψ (ψ q) v) (fibreCoord ψ (ψ q) f) := by
  have h := turnFraming_of_mem (β := β) (θ := θ) (mem_range_self (f := ψ) q) v f
  rw [hF.fibreInv_apply] at h
  exact (congrArg (fun w : E => fibreCoord ψ (ψ q) w) h).trans (fibreCoord_mfderiv hF q _)

/-- The turning is trivial where both parameters vanish. -/
theorem turnFraming_eq_self {x : M} (v f : TangentSpace I x)
    (h : ∀ q, ψ q = x → β q = 0 ∧ θ q = 0) : turnFraming ψ β θ x v f = f := by
  by_cases hx : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hx
    obtain ⟨h1, h2⟩ := h q rfl
    have h3 := turnFraming_of_mem (β := β) (θ := θ) (mem_range_self (f := ψ) q) v f
    rw [hF.fibreInv_apply, h1, h2, turnCoord_zero_zero] at h3
    exact h3.trans (mfderiv_fibreCoord hF q f)
  · exact turnFraming_of_notMem hx v f

/-- Turning commutes with the change of representatives of a framed point. -/
theorem turnFraming_smul_add {x : M} {v f : TangentSpace I x} (h : IsTurnable ψ β θ x v f)
    {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    turnFraming ψ β θ x (a • v) (b • f + c • v) = b • turnFraming ψ β θ x v f + c • v := by
  by_cases hx : ∀ q, ψ q = x → β q = 0 ∧ θ q = 0
  · rw [turnFraming_eq_self hF _ _ hx, turnFraming_eq_self hF _ _ hx]
  push Not at hx
  obtain ⟨q, rfl, hq⟩ := hx
  have hv := (h q rfl (by
    by_cases h1 : β q = 0
    exacts [Or.inr (hq h1), Or.inl h1])).1
  have hinj : Function.Injective (fibreCoord (I := I) ψ (ψ q)) :=
    Function.LeftInverse.injective (g := fun w => mfderiv 𝓘(ℝ, Coords) I ψ q w)
      (mfderiv_fibreCoord hF q)
  have hlin : ∀ (r s : ℝ) (y z : TangentSpace I (ψ q)),
      fibreCoord ψ (ψ q) (r • y + s • z) = r • fibreCoord ψ (ψ q) y + s • fibreCoord ψ (ψ q) z :=
    fun r s y z => by simp [fibreCoord]; rfl
  have hsm : fibreCoord ψ (ψ q) (a • v) = a • fibreCoord ψ (ψ q) v := by simp [fibreCoord]; rfl
  refine hinj ?_
  rw [fibreCoord_turnFraming hF, hlin, hlin, hsm, fibreCoord_turnFraming hF,
    turnCoord_smul_add hv ha]

/-- A turned framing is transversal to the velocity. -/
theorem linearIndependent_turnFraming {x : M} {v f : TangentSpace I x}
    (h : IsTurnable ψ β θ x v f) (hvf : LinearIndependent ℝ ![v, f]) :
    LinearIndependent ℝ ![v, turnFraming ψ β θ x v f] := by
  by_cases hx : ∀ q, ψ q = x → β q = 0 ∧ θ q = 0
  · rwa [turnFraming_eq_self hF _ _ hx]
  push Not at hx
  obtain ⟨q, rfl, hq⟩ := hx
  obtain ⟨hv, hpos⟩ := h q rfl (by
    by_cases h1 : β q = 0
    exacts [Or.inr (hq h1), Or.inl h1])
  have hz : planePart (fibreCoord ψ (ψ q) v) (fibreCoord ψ (ψ q) f) ≠ 0 := fun h0 => by
    have h1 := congrArg (fun w : Coords => mfderiv 𝓘(ℝ, Coords) I ψ q w)
      ((planePart_eq_zero_iff hv).1 h0)
    beta_reduce at h1
    set r : ℝ := fibreCoord ψ (ψ q) f 0 / fibreCoord ψ (ψ q) v 0
    have h1' : f = r • v :=
      (mfderiv_fibreCoord hF q f).symm.trans (h1.trans ((map_smul _ r _).trans
        (congrArg (fun w : TangentSpace I (ψ q) => r • w) (mfderiv_fibreCoord hF q v))))
    have h2 := LinearIndependent.pair_iff.1 hvf r (-1) (by rw [h1']; module)
    simp at h2
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h3 := congrArg (fibreCoord ψ (ψ q)) hab
  simp only [fibreCoord, map_add, map_smul, map_zero] at h3
  change a • fibreCoord ψ (ψ q) v + b • fibreCoord ψ (ψ q) (turnFraming ψ β θ (ψ q) v f) = 0 at h3
  rw [fibreCoord_turnFraming hF] at h3
  have hb : b = 0 := by
    by_contra hb
    refine turnLin_ne_zero hz (fun h1 => (hpos h1).ne') ?_
    have h4 : b • turnCoord (β q) (θ q) (fibreCoord ψ (ψ q) v) (fibreCoord ψ (ψ q) f) +
        a • fibreCoord ψ (ψ q) v = 0 := by rw [← h3, add_comm]
    have h5 := planePart_smul_add (f := turnCoord (β q) (θ q) (fibreCoord ψ (ψ q) v)
      (fibreCoord ψ (ψ q) f)) hv one_ne_zero b a
    rw [h4, one_smul, planePart_turnCoord] at h5
    exact (smul_eq_zero.1 (h5.symm.trans (by simp [planePart]))).resolve_left hb
  refine ⟨?_, hb⟩
  rw [hb, zero_smul, add_zero] at hab
  exact (smul_eq_zero.1 hab).resolve_right fun hv0 => hv (by
    simp [fibreCoord, hv0]; rfl)

/-- **The turned curve carries the turned framed points.** -/
theorem framedPoints_turnCurve {γ : ℝ → TangentBundle I M} {s : Set ℝ}
    (h : ∀ t ∈ s, IsTurnable ψ β θ (γ t).proj (curveVelocity γ s t) (γ t).2) :
    framedPoints (turnCurve ψ β θ γ s) s = turnPair ψ β θ '' framedPoints γ s := by
  have hv : ∀ t ∈ s, @Eq E (curveVelocity (turnCurve ψ β θ γ s) s t) (curveVelocity γ s t) :=
    fun t ht => curveVelocity_congr ht fun r _ => rfl
  ext x
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    refine ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, ?_⟩
    refine tangentPair_ext rfl (congrArg (a • · : E → E) (hv t ht)).symm ?_
    refine (turnFraming_smul_add hF (h t ht) ha.ne' b c).trans ?_
    exact congrArg (fun w : E => b • (show E from
      turnFraming ψ β θ (γ t).proj (curveVelocity γ s t) (γ t).2) + c • w) (hv t ht).symm
  · rintro ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩
    refine ⟨t, ht, a, b, c, ha, hb, ?_⟩
    refine tangentPair_ext rfl (congrArg (a • · : E → E) (hv t ht)).symm ?_
    refine (turnFraming_smul_add hF (h t ht) ha.ne' b c).trans ?_
    exact congrArg (fun w : E => b • (show E from
      turnFraming ψ β θ (γ t).proj (curveVelocity γ s t) (γ t).2) + c • w) (hv t ht).symm

/-- Coordinates of tangent vectors are continuous over the image of the chart. -/
theorem continuousWithinAt_fibreCoord {Z : Type*} [TopologicalSpace Z] {P : Z → M}
    {g : ∀ z, TangentSpace I (P z)} {s : Set Z} {z₀ : Z}
    (hg : ContinuousWithinAt (fun z => (⟨P z, g z⟩ : TangentBundle I M)) s z₀)
    (hr : P z₀ ∈ range ψ) :
    ContinuousWithinAt (fun z => fibreCoord ψ (P z) (g z)) s z₀ := by
  have hev : ∀ᶠ z in 𝓝[s] z₀, P z ∈ range ψ :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp_continuousWithinAt
      hg).preimage_mem_nhdsWithin (hF.isOpen_range.mem_nhds hr)
  have h1 : ContinuousOn (tangentMapWithin I 𝓘(ℝ, Coords) (fibreInv ψ) (range ψ))
      (π E (TangentSpace I) ⁻¹' range ψ) :=
    ContMDiffOn.continuousOn_tangentMapWithin
      (fun x hx => (hF.contMDiffAt_fibreInv hx).contMDiffWithinAt) (by simp)
      hF.isOpen_range.uniqueMDiffOn
  have h2 : ContinuousWithinAt
      (fun z => tangentMapWithin I 𝓘(ℝ, Coords) (fibreInv ψ) (range ψ) ⟨P z, g z⟩) s z₀ :=
    (h1.continuousAt ((hF.isOpen_range.preimage
      (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds hr)).comp_continuousWithinAt hg
  refine (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Coords)).continuous.snd).continuousAt
    |>.comp_continuousWithinAt h2).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev] with z hz
    show fibreCoord ψ (P z) (g z) = mfderivWithin I 𝓘(ℝ, Coords) (fibreInv ψ) (range ψ) (P z) (g z)
    rw [mfderivWithin_of_isOpen hF.isOpen_range hz]
    rfl
  · show fibreCoord ψ (P z₀) (g z₀) =
      mfderivWithin I 𝓘(ℝ, Coords) (fibreInv ψ) (range ψ) (P z₀) (g z₀)
    rw [mfderivWithin_of_isOpen hF.isOpen_range hr]
    rfl

/-- **Turned framings are continuous.**  Let a point, two tangent vectors there and functions
`β`, `θ` of compact common support `K` depend continuously on a parameter, the first vector
having nonzero `x`-coordinate at the points of the image of `K`.  Then the turned second vector
depends continuously on the parameter. -/
theorem continuousWithinAt_turn [T2Space M] {Z : Type*} [TopologicalSpace Z] {P : Z → M}
    {v f : ∀ z, TangentSpace I (P z)} {s : Set Z} {z₀ : Z} {B Θ : Z → Coords → ℝ}
    (hB : Continuous fun w : Z × Coords => B w.1 w.2)
    (hΘ : Continuous fun w : Z × Coords => Θ w.1 w.2)
    {K : Set Coords} (hK : IsCompact K) (hK0 : ∀ z q, q ∉ K → B z q = 0 ∧ Θ z q = 0)
    (hv : ContinuousWithinAt (fun z => (⟨P z, v z⟩ : TangentBundle I M)) s z₀)
    (hf : ContinuousWithinAt (fun z => (⟨P z, f z⟩ : TangentBundle I M)) s z₀)
    (h0 : ∀ q ∈ K, ψ q = P z₀ → fibreCoord ψ (P z₀) (v z₀) 0 ≠ 0) :
    ContinuousWithinAt
      (fun z => (⟨P z, turnFraming ψ (B z) (Θ z) (P z) (v z) (f z)⟩ : TangentBundle I M)) s z₀ := by
  have hP : ContinuousWithinAt P s z₀ :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp_continuousWithinAt hv
  by_cases hz : P z₀ ∈ ψ '' K
  · obtain ⟨q, hq, hqz⟩ := hz
    have hr : P z₀ ∈ range ψ := ⟨q, hqz⟩
    have hev : ∀ᶠ z in 𝓝[s] z₀, P z ∈ range ψ :=
      hP.preimage_mem_nhdsWithin (hF.isOpen_range.mem_nhds hr)
    have hcoord : ∀ g : ∀ z, TangentSpace I (P z),
        ContinuousWithinAt (fun z => (⟨P z, g z⟩ : TangentBundle I M)) s z₀ →
        ContinuousWithinAt (fun z => fibreCoord ψ (P z) (g z)) s z₀ :=
      fun g hg => continuousWithinAt_fibreCoord hF hg hr
    have hqc : ContinuousWithinAt (fun z => fibreInv ψ (P z)) s z₀ :=
      (hF.contMDiffAt_fibreInv hr).continuousAt.comp_continuousWithinAt hP
    have hne := h0 q hq hqz
    have hvc := hcoord v hv
    have hfc := hcoord f hf
    have happ : ∀ (i : Fin 3) {g : Z → Coords}, ContinuousWithinAt g s z₀ →
        ContinuousWithinAt (fun z => g z i) s z₀ := fun i g hg =>
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt.comp_continuousWithinAt hg
    have hBz := hB.continuousAt.comp_continuousWithinAt (continuousWithinAt_id.prodMk hqc)
    have hΘz := hΘ.continuousAt.comp_continuousWithinAt (continuousWithinAt_id.prodMk hqc)
    simp only [Function.comp_def, id] at hBz hΘz
    have hz1 : ContinuousWithinAt
        (fun z => planePart (fibreCoord ψ (P z) (v z)) (fibreCoord ψ (P z) (f z))) s z₀ :=
      ((happ 1 hfc).sub (((happ 0 hfc).mul (happ 1 hvc)).div (happ 0 hvc) hne)).prodMk
        ((happ 2 hfc).sub (((happ 0 hfc).mul (happ 2 hvc)).div (happ 0 hvc) hne))
    have hw : ContinuousWithinAt (fun z => turnCoord (B z (fibreInv ψ (P z)))
        (Θ z (fibreInv ψ (P z))) (fibreCoord ψ (P z) (v z)) (fibreCoord ψ (P z) (f z))) s z₀ := by
      have hc := Real.continuous_cos.continuousAt.comp_continuousWithinAt hΘz
      have hsn := Real.continuous_sin.continuousAt.comp_continuousWithinAt hΘz
      exact (hfc.add (((((continuousWithinAt_const (b := (1 : ℝ))).sub hBz).mul
        ((hc.mul hz1.fst).sub (hsn.mul hz1.snd))).sub hz1.fst).smul continuousWithinAt_const)).add
        ((((hsn.mul hz1.fst).add (hc.mul hz1.snd)).sub hz1.snd).smul continuousWithinAt_const)
    have hpair : ContinuousWithinAt (fun z => (⟨fibreInv ψ (P z), turnCoord (B z (fibreInv ψ (P z)))
        (Θ z (fibreInv ψ (P z))) (fibreCoord ψ (P z) (v z)) (fibreCoord ψ (P z) (f z))⟩ :
          TangentBundle 𝓘(ℝ, Coords) Coords)) s z₀ :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Coords)).symm.continuous.continuousAt
        |>.comp_continuousWithinAt (hqc.prodMk hw)
    refine ((hF.contMDiff.continuous_tangentMap (by simp)).continuousAt.comp_continuousWithinAt
      hpair).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hev] with z hz
      refine tangentBundle_ext (hF.apply_fibreInv hz).symm ?_
      exact turnFraming_of_mem hz (v z) (f z)
    · refine tangentBundle_ext (hF.apply_fibreInv hr).symm ?_
      exact turnFraming_of_mem hr (v z₀) (f z₀)
  · have hout : ∀ᶠ z in 𝓝[s] z₀, P z ∉ ψ '' K := hP.preimage_mem_nhdsWithin
      ((hK.image hF.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hz)
    have heq : ∀ z, P z ∉ ψ '' K → turnFraming ψ (B z) (Θ z) (P z) (v z) (f z) = f z :=
      fun z hz => turnFraming_eq_self hF _ _ fun q hq => hK0 z q fun hqK => hz ⟨q, hqK, hq⟩
    refine hf.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hout] with z hz
      rw [heq z hz]
    · rw [heq z₀ hz]

end Skein.SLnCut
