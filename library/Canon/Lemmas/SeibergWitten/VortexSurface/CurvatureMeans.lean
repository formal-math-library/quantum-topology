/-
The means of the curvature of a path of pairs as functions of the path.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine
import Canon.Lemmas.SeibergWitten.VortexSurface.FluxCondition

/-!
# Means of the curvature

The means of the curvature of a path of pairs against smooth one-forms do not see gauge
transformations, and they are continuous. When the path is moved in time, they have velocities,
which are means again.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isObservable_curvatureMeans`: conditions with velocities.
* `FurtherProofs.MonopoleKnot.SliceDatum.isPathCondition_curvatureMeans`: continuity.
* `FurtherProofs.MonopoleKnot.SliceDatum.FollowsCurves.shift`: one may look at trajectories later.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {κ κ' Q : Type*}

/-- Some of the functions of an observable, which have their velocities among them. -/
theorem IsObservable.comp {δ : κ → κ} {δ' : κ' → κ'} {T : (ℝ × D.Slice → PairSpace) → κ → ℝ}
    (h : D.IsObservable δ T) {m : κ' → κ} (hm : ∀ j, m (δ' j) = δ (m j)) :
    D.IsObservable δ' fun v j => T v (m j) where
  isCondition j := h.isCondition (m j)
  hasDerivAt hw j τ := hm j ▸ h.hasDerivAt hw (m j) τ
  hasDerivAt_add hw j := hm j ▸ h.hasDerivAt_add hw (m j)

variable {ρ : κ → Weight} {η : κ → D.Slice → Fin 3 → ℝ}

/-- **Means of the curvature** at a later time are conditions which have velocities. -/
theorem isObservable_curvatureMeans {δ : κ → κ} (h : ∀ j, ρ (δ j) = (ρ j).velocity ∧ η (δ j) = η j ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j)) (S : ℝ) :
    D.IsObservable δ fun v => D.curvatureMeans ρ η fun t => (D.pathEquiv.symm v).2 (t + S) := by
  let G := {η : D.Slice → Fin 3 → ℝ // ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η}
  let m (j : κ) : Weight × G := (⟨fun t => (ρ j).1 (t - S),
    (ρ j).2.1.comp (contDiff_id.sub contDiff_const),
    (ρ j).2.2.comp_homeomorph (Homeomorph.subRight S)⟩, ⟨η j, (h j).2.2⟩)
  have h1 := D.isObservable_means fun g : G => D.isInvariantFunction_curvature g.2
  have h2 := h1.comp (δ' := δ) (m := m) fun j => by
    refine Prod.ext (Subtype.ext (funext fun t => ?_)) (Subtype.ext (h j).2.1)
    simp only [m, (h j).1, Weight.velocity, Prod.map_fst]
    rw [deriv_comp_sub_const]
  convert h2 using 3 with v j
  refine (integral_sub_right_eq_self _ S).symm.trans (integral_congr_ae (.of_forall fun t => ?_))
  simp only [sub_add_cancel, m]
  rfl

/-- **Means of the curvature** do not see gauge transformations, and they are continuous. -/
theorem isPathCondition_curvatureMeans {j : κ} (h : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j)) :
    D.IsPathCondition fun z => D.curvatureMeans ρ η z j := by
  obtain ⟨R, hR⟩ := (ρ j).2.2.isCompact.isBounded.exists_norm_le
  have h1 : (fun z => D.curvatureMeans ρ η z j) =
      curvatureFlux D.isLocalFrameOn D.field fun t => (ρ j).1 t • η j :=
    funext fun z => (curvatureFlux_smul _ _ _ _ z).symm
  rw [h1]
  refine isPathCondition_curvatureFlux (R := R + 1)
    (((ρ j).2.1.contMDiff.comp contMDiff_fst).smul (h.comp contMDiff_snd)) fun t ht => ?_
  have h2 : (ρ j).1 t = 0 := by_contra fun h2 => by
    have h3 := hR t (subset_tsupport _ h2)
    rw [Real.norm_eq_abs] at h3
    linarith
  rw [h2, zero_smul]

variable {Λ : Type*} [Preorder Λ] {lab : Λ → Set (MonopoleFloer.Field D.Slice)} {l : Fin 2 → Λ}
  {T : (ℝ → MonopoleFloer.Field D.Slice) → κ → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ} {E : ℝ}
  {p : ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}

/-- Trajectories follow curves at all times, so one may look at them later. -/
theorem FollowsCurves.shift (h : D.FollowsCurves lab l T x c V B E p) (S : ℝ) :
    D.FollowsCurves lab l (fun z => T fun t => z (t + S)) x c V B E p where
  exists_le := h.exists_le
  follows hz hE hB hi hj := by
    refine (h.follows hz hE hB hi hj).imp_right (Or.imp (fun h => ⟨h.1, fun τ => ?_⟩)
      fun ⟨hi, hj, q, σ, h⟩ => ⟨hi, hj, q, σ - S, fun τ => ?_⟩)
    · simpa only [add_assoc] using h.2 (S + τ)
    · convert h τ using 5
      ring

end FurtherProofs.MonopoleKnot.SliceDatum
