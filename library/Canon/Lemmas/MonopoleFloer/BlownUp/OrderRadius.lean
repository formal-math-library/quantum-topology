/-
The radius and the unit spinor of points of the blow-up in every order of the scale.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.BlownPerturbation
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombFlow

/-!
# Radii in every order

A triple `(ξ, a, (1 + r) φ)` lies in the completion once for every order of the scale.  Its radius
and its unit spinor are functions on all of them.

## Main definitions

* `MonopoleFloer.orderRadius hT J n x`: the radius `r`.
* `MonopoleFloer.orderSpinor hT J n x`: the triple `(0, 0, φ)`.

## Main results

* `MonopoleFloer.orderRadius_embed`, `MonopoleFloer.orderSpinor_embed`: the values at triples.
* `MonopoleFloer.contDiffOn_orderSpinor`: both are smooth off the triples without a spinor.
-/

open scoped Manifold ContDiff
open Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.MonopoleKnot
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace MonopoleFloer

section Definitions

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))
  (J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair))
  (n : ℕ) (x : Completion (FrameFields e.isFrame SpinorPair))

/-- The radius of the point which `x` records in the order `n`, if `J` generates the constant gauge
transformations. -/
def orderRadius : ℝ :=
  ‖J ((hT.inclusion ^ n) x)‖ - 1

/-- The unit spinor of the point which `x` records in the order `n`, if `J` generates the constant
gauge transformations. -/
def orderSpinor : Completion (FrameFields e.isFrame SpinorPair) :=
  -(‖J ((hT.inclusion ^ n) x)‖⁻¹ • J (J x))

end Definitions

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} (hu0 : ∀ x, u x ≠ 0)
  (hJ : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
    ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
      ∀ n, J (hT.embed n v) = hT.embed n w)
include hu0 hJ

/-- The radius of the point of a triple. -/
theorem orderRadius_embed (n : ℕ) (v : FrameFields e.isFrame SpinorPair) :
    orderRadius hT J n (hT.embed n v) =
      (pairPoint e.toFun (extendedSection.symm ⇑v).2).radius := by
  rw [orderRadius, inclusion_pow_embed_self, ← hT.embed_zero, norm_phase hu0 hJ]
  rfl

/-- The unit spinor of the point of a triple. -/
theorem orderSpinor_embed (n : ℕ) {v φ : FrameFields e.isFrame SpinorPair} (hφ : ⇑φ =
      extendedSection (0, 0, (pairPoint e.toFun (extendedSection.symm ⇑v).2).spinor)) :
    orderSpinor hT J n (hT.embed n v) = hT.embed n φ := by
  have hv := (isSmoothExtended_symm v.contMDiff).2.2
  let w : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (extendedSection (0, 0, (extendedSection.symm ⇑v).2.2))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hv⟩)
  rw [orderSpinor, inclusion_pow_embed_self, ← hT.embed_zero, norm_phase hu0 hJ,
    phase_phase hu0 hJ (w := w) rfl, smul_neg, neg_neg, ← map_smul]
  refine congrArg _ (FrameFields.ext' ?_)
  rw [hφ, FrameFields.coe_smul]
  refine (map_smul extendedSection _ _).symm.trans (congrArg extendedSection ?_)
  exact Prod.ext (smul_zero _) (Prod.ext (smul_zero _) rfl)

omit hu0 in
/-- The radius and the unit spinor are smooth off the triples without a spinor. -/
theorem contDiffOn_orderSpinor (n : ℕ) : ContDiffOn ℝ ∞
    (fun x => (orderRadius hT J n x, orderSpinor hT J n x)) {x | J x ≠ 0} := by
  have h0 : ∀ x ∈ {x | J x ≠ 0}, J ((hT.inclusion ^ n) x) ≠ 0 := fun x hx => by
    rw [phase_inclusion_pow hJ]
    exact (map_ne_zero_iff _ (hT.injective_inclusion_pow n)).2 hx
  have h1 : ContDiffOn ℝ ∞ (fun x => ‖J ((hT.inclusion ^ n) x)‖) {x | J x ≠ 0} :=
    ((J ∘L hT.inclusion ^ n).contDiff.contDiffOn).norm ℝ h0
  exact (h1.sub contDiffOn_const).prodMk ((h1.inv fun x hx => norm_ne_zero_iff.2 (h0 x hx)).smul
    (J ∘L J).contDiff.contDiffOn).neg

end MonopoleFloer
