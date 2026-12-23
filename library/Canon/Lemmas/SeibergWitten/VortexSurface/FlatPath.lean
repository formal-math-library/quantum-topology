/-
Monopoles and flow lines of flat data of a contact form.
-/
import Canon.EmbeddedContact.Homology
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents
import Canon.Lemmas.MonopoleFloer.Stable.Basic
import Canon.Lemmas.SeibergWitten.LargeField.WindingForm
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexLine.VortexModel
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebPath

/-!
# Flat data of a contact form

Let `α` be a nondegenerate contact form. We take the monopole data of a contact form `α'` near `α`
whose short closed orbits are those of `α`, and which is flat near them. For a large perturbation
`r` the monopoles of bounded energy are near vortices along the orbit sets. The zeros of a path of
pairs are a surface in the product with the line, and for `r` to infinity such surfaces converge to
holomorphic currents.

## Main definitions

* `SeibergWitten.VortexSurface.IsFlatPath P o α α' v L T`: these data.
* `SeibergWitten.VortexSurface.IsVortexFamily P α' v c T g x k`: the monopoles `x r m`.
* `SeibergWitten.VortexSurface.IsLineBetween P r x y n z`: the flow line `z` from `x` to a gauge
  transform of `y`.
* `SeibergWitten.VortexSurface.HasCurrentLimit P α' v r y p m 𝒞`: the zeros of the paths `y n`
  converge to the current `𝒞`.
* `SeibergWitten.VortexSurface.IsCurrentLine P α' v x p m 𝒞 z`: the flow lines `z r` of the current
  `𝒞`.

## Main results

* `SeibergWitten.VortexSurface.IsReebPath.exists_eq`: the data of a contact form in terms of one
  frame.
* `SeibergWitten.VortexSurface.IsFlatPath.shrink`, `EmbeddedContact.RigidCurrents.nonempty_shrink`:
  the radii of the tubes do not matter.
-/

open EmbeddedContact EmbeddedContact.Flat Filter Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- The data of a contact form in terms of one frame `e` and the components `n` of the field. -/
theorem IsReebPath.exists_eq {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}
    (hP : IsReebPath P o α v) :
    ∃ (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (n : Y → Fin 3 → ℝ)
      (h₁ : _) (h₂ : _) (h₃ : _) (h₄ : _) (h₅ : _),
      P = ⟨fun _ => e, fun _ => he, h₁, n, h₂, h₃, fun t y => t • v y, h₄, h₅⟩ := by
  obtain ⟨e, he, h₁, n, h₂, h₃, w, h₄, h₅⟩ := P
  obtain ⟨e₀, rfl⟩ : ∃ e₀, e = fun _ => e₀ := ⟨e 0, funext hP.frame_eq⟩
  obtain rfl : w = fun t y => t • v y := funext fun t => funext (hP.form_eq t)
  exact ⟨e₀, he 0, n, h₁, h₂, h₃, h₄, h₅, rfl⟩

/-- The monopole data `P` of the contact form `α'` are flat near the closed orbits of `α` of period
less than `L`, and `α'` has no other closed orbits of period less than `L`. There the linearised
Reeb flows of `α` and `α'` are joined by nondegenerate ones. The Reeb field of `α'` is positive for
`α`. -/
structure IsFlatPath {ι : Type*} (P : DataPath Y) (o : Manifold.Orientation (𝓡 3) Y)
    (α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (v : Y → Fin 3 → ℝ) (L : ℝ)
    (T : ι → LinearTube (P.frame 0)) : Prop extends IsReebPath P o α' v where
  apply_pos (y : Y) : 0 < α y fun _ => ∑ k, v y k • P.frame 0 k y
  isFlatBelow : IsFlatBelow v L T
  isAdapted (i : ι) :
    (T i).IsAdapted (P.isLocalFrameOn 0) (fun y => ∑ k, P.direction y k • P.frame 0 k y) v 0
  isReebOrbit (i : ι) : Manifold3.IsReebOrbit α (fun t => T i (t, 0)) (T i).period
  isHyperbolicOrbit_iff (i : ι) : Manifold3.IsHyperbolicOrbit α (T i).orbit ↔ (T i).shear ≠ 0
  exists_orbit_eq (γ : ℝ → Y) (τ : ℝ) :
    Manifold3.IsReebOrbit α γ τ → τ < L → ∃ i, (T i).orbit = range γ
  exists_isContactTube (i : ι) : ∃ (ρ : ℝ) (H : ℝ × ℂ → ℝ) (B : ℝ × ℝ → ℂ →L[ℝ] ℂ),
    IsContactTube α (T i).period ρ (T i) H ∧ ContDiff ℝ ∞ B ∧ (∀ t, B (0, t) = hessian H t) ∧
      (∀ s, IsNondegenerateLoop (T i).period fun t => B (s, t)) ∧
        ∀ t z, B (1, t) z = (T i).rotation t * z - Complex.I * (T i).shear t * star z

variable {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {L : ℝ} {ι : Type*}

/-- Data that are flat near the closed orbits are so in smaller tubes. -/
theorem IsFlatPath.shrink {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
    {α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}
    {T : ι → LinearTube (P.frame 0)} (h : IsFlatPath P o α α' v L T) {r : ℝ} (h0 : 0 < r)
    (hr : ∀ i, r ≤ (T i).radius) :
    IsFlatPath P o α α' v L fun i => (T i).shrink h0 (hr i) where
  __ := h.toIsReebPath
  apply_pos := h.apply_pos
  isFlatBelow := h.isFlatBelow.shrink h0 hr
  isAdapted i := (h.isAdapted i).shrink h0 (hr i)
  isReebOrbit := h.isReebOrbit
  isHyperbolicOrbit_iff := h.isHyperbolicOrbit_iff
  exists_orbit_eq := h.exists_orbit_eq
  exists_isContactTube := h.exists_isContactTube

variable {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)}

omit [CompactSpace Y] [T2Space Y] in
/-- The rigid currents do not depend on the radii of the tubes. -/
theorem _root_.EmbeddedContact.RigidCurrents.nonempty_shrink
    {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    {d : FarFloer.Taubes.OrientationData α J}
    {α' : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {X : Y → ℝ × FarFloer.Taubes.Space →L[ℝ] ℝ × FarFloer.Taubes.Space}
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {T : ι → LinearTube e}
    (R : RigidCurrents d Γ L α' X T) {r : ℝ} (h0 : 0 < r) (hr : ∀ i, r ≤ (T i).radius) :
    Nonempty (RigidCurrents d Γ L α' X fun i => (T i).shrink h0 (hr i)) :=
  ⟨{ R with current := fun k => { R.current k with } }⟩

variable [ConnectedSpace Y]

/-- For large `r` the monopoles `x r m` belong to the generators `m` of action less than `L`. They
are near vortices along the orbits, with the radial vortices `g`, their energy tends to the action
and their degree is `k m`. All monopoles of energy at most `L` are among them, up to gauge
transformations. -/
structure IsVortexFamily (P : DataPath Y) (α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ)
    (v : Y → Fin 3 → ℝ) (c : ℝ) (T : ι → LinearTube (P.frame 0)) (g : ℕ → ℂ → ℝ)
    (x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y) (k : GeneratorBelow α Γ L → ℤ) :
    Prop where
  isRadialVortex (d : ℕ) : IsRadialVortex (1 / 2) d (g d)
  eventually_isMonopole (m : GeneratorBelow α Γ L) : ∀ᶠ r in atTop,
    FurtherProofs.MonopoleKnot.IsMonopole (P.datum r).isLocalFrameOn (P.datum r).field
        (P.datum r).perturbation (x r m) ∧
      MonopoleFloer.IsNondegenerate (P.datum r).isLocalFrameOn (P.datum r).field
        (P.datum r).perturbation (blowUp (P.datum r).frame (x r m)) ∧
      (P.datum r).HasDegree (x r m) (k m)
  exists_isApproximate (m : GeneratorBelow α Γ L) :
    ∃ (D : VortexModel (P.isLocalFrameOn 0) (P.datum 0).field v T (1 / 2) g
      fun i => m.1.1 (T i).orbit) (C : ℝ), ∀ᶠ r in atTop, IsApproximate T (1 / 2)
        (fun i => realConnection (g (m.1.1 (T i).orbit)))
        (fun i z => z ^ m.1.1 (T i).orbit * Real.exp (g (m.1.1 (T i).orbit) z)) D.vacuum
        D.correction C (√r) (conjugateField (P.isLocalFrameOn 0) (P.datum 0).field D.turn (x r m))
  tendsto_reebEnergy (m : GeneratorBelow α Γ L) :
    Tendsto (fun r => reebEnergy P α' c (x r m)) atTop (𝓝 (EmbeddedContact.action α m.1.1))
  eventually_existsUnique : ∀ᶠ r in atTop, ∀ y,
    FurtherProofs.MonopoleKnot.IsMonopole (P.datum r).isLocalFrameOn (P.datum r).field
      (P.datum r).perturbation y → reebEnergy P α' c y ≤ L →
        ∃! m, ∃ h ∈ gaugeGroup Y,
          gaugeField (P.datum r).isLocalFrameOn (P.datum r).field h (x r m) = y

/-- The path `z` is a flow line for the perturbation `r`, from the pair `x` to a gauge transform of
`y`, and its flow is `n`. -/
def IsLineBetween (P : DataPath Y) (r : ℝ) (x y : MonopoleFloer.Field Y) (n : ℤ)
    (z : ℝ → MonopoleFloer.Field Y) : Prop :=
  ∃ g ∈ gaugeGroup Y, IsFlowLine (P.datum r).isLocalFrameOn (P.datum r).field
      (P.datum r).perturbation x
      (gaugeField (P.datum r).isLocalFrameOn (P.datum r).field g y) z ∧
    (P.datum r).flow x (gaugeField (P.datum r).isLocalFrameOn (P.datum r).field g y) = n

/-- The path `y` is a gauge transform of `z`, up to a shift of the time. -/
def IsSameLine (P : DataPath Y) (r : ℝ) (y z : ℝ → MonopoleFloer.Field Y) : Prop :=
  ∃ g ∈ gaugeGroup Y, ∃ s, ∀ t,
    y t = gaugeField (P.datum r).isLocalFrameOn (P.datum r).field g (z (t + s))

/-- The zeros of the parts `α` of the paths `y n`, for the perturbations `r n`, converge to the
holomorphic current `𝒞` from `p` to `m`, up to translations. -/
def HasCurrentLimit (P : DataPath Y) (α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ)
    (v : Y → Fin 3 → ℝ) (r : ℕ → ℝ) (y : ℕ → ℝ → MonopoleFloer.Field Y) (p m : Set Y →₀ ℕ)
    (𝒞 : Set (ℝ × Y) →₀ ℕ) : Prop :=
  let z (n : ℕ) (t : ℝ) : MonopoleFloer.Field Y := ((y n t).1, (√(r n))⁻¹ • (y n t).2)
  let Z (n : ℕ) : Set (ℝ × Y) := smallSet (P.isLocalFrameOn 0) (P.datum 0).field v (z n)
  ∃ (c : ℕ → (ℂ → ℝ × Y) → ℤ) (τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (a : ℕ → ℝ), (∀ n, IsWindingForm (P.isLocalFrameOn 0) (P.datum 0).field v (z n) (τ n) ∧
      IsDiscCount (Z n) (c n) ∧ IsCountingForm (Z n) (c n) (τ n)) ∧
    IsBrokenLimit α' (leftMul (P.isLocalFrameOn 0) v) Z c (k := 1) (fun n _ => a n) (fun _ => 𝒞)
      ![m, p]

/-- For large `r` the flow lines `z r` from the monopole `x r m` to `x r p` are regular and have the
flow one. For `r` to infinity their zeros converge to the current `𝒞`. -/
structure IsCurrentLine (P : DataPath Y) (α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ)
    (v : Y → Fin 3 → ℝ) (x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y)
    (p m : GeneratorBelow α Γ L) (𝒞 : Set (ℝ × Y) →₀ ℕ) (z : ℝ → ℝ → MonopoleFloer.Field Y) :
    Prop where
  eventually_isLineBetween : ∀ᶠ r in atTop, IsLineBetween P r (x r m) (x r p) 1 (z r) ∧
    IsRegularWithin (P.datum r).isLocalFrameOn (P.datum r).field (P.datum r).perturbation univ
      fun t => blowUp (P.datum r).frame (z r t)
  hasCurrentLimit (r : ℕ → ℝ) : Tendsto r atTop atTop →
    (∀ n, IsLineBetween P (r n) (x (r n) m) (x (r n) p) 1 (z (r n))) →
      HasCurrentLimit P α' v r (fun n => z (r n)) p.1.1 m.1.1 𝒞

end SeibergWitten.VortexSurface
