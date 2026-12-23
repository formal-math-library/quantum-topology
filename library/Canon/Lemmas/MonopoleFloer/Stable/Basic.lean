/-
Monopoles and flow lines between them that determine a part of the Floer complex.
-/
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum

/-!
# Rigid systems

The perturbation of a datum of monopole Floer theory need not be regular, but finitely many
monopoles and the flow lines between them may be. If no other flow lines end there, then the regular
data near the given one have monopoles and flow lines near these, and no others matter.

## Main definitions

* `MonopoleFloer.IsNearPath he u r y z`: paths of pairs whose distance is less than `r`, up to gauge
  transformations.
* `FurtherProofs.MonopoleKnot.SliceDatum.change D Q ε`: the datum with a changed perturbation.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsIsolatedSystem D A x`: monopoles at which no other flow
  lines end.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidSystem D A x lower upper z`: the monopoles `x` and
  the flow lines `z`.

## Main result

* `MonopoleFloer.IsNearPath.trans`: the triangle inequality.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The paths `y` and `z` of pairs are *near* each other, up to `r`: after a gauge transformation of
`z` that depends on the time, the connections and the spinors on the product with the line differ by
less than `r` at each point. -/
def IsNearPath (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (r : ℝ) (y z : ℝ → Field Y) : Prop :=
  ∃ g : ℝ → Y → ℂ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × Y => g p.1 p.2) ∧
    ∀ t, g t ∈ gaugeGroup Y ∧ ∀ p, ‖deriv (fun s => g s p) t‖ < r ∧
      ‖(gaugeField he u (g t) (z t) - y t).1 p‖ < r ∧ ‖(gaugeField he u (g t) (z t) - y t).2 p‖ < r

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {r r' : ℝ} {x y z : ℝ → Field Y}

theorem IsNearPath.mono (h : IsNearPath he u r x y) (hr : r ≤ r') : IsNearPath he u r' x y :=
  h.imp fun _ h => ⟨h.1, fun t => ⟨(h.2 t).1, fun p => ⟨((h.2 t).2 p).1.trans_le hr,
    ((h.2 t).2 p).2.1.trans_le hr, ((h.2 t).2 p).2.2.trans_le hr⟩⟩⟩

variable (hu0 : ∀ x, u x ≠ 0)
include hu0

/-- Gauge transformations keep the distances at each point. -/
theorem norm_gaugeField_sub {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (x x' : Field Y) (y : Y) :
    ‖(gaugeField he u g x - gaugeField he u g x').1 y‖ = ‖(x - x').1 y‖ ∧
      ‖(gaugeField he u g x - gaugeField he u g x').2 y‖ = ‖(x - x').2 y‖ := by
  have h := gaugeField_add_smul (he := he) (u := u) (g := g) x' (x - x') 1
  rw [one_smul, one_smul, add_sub_cancel, ← sub_eq_iff_eq_add'] at h
  rw [h]
  exact ⟨rfl, SeibergWitten.norm_spinorSMul
    (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _⟩

/-- **The distances of paths** satisfy the triangle inequality. -/
theorem IsNearPath.trans (h : IsNearPath he u r x y) (h' : IsNearPath he u r' y z) :
    IsNearPath he u (r + r') x z := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨g', hg', h'⟩ := h'
  refine ⟨fun t p => g' t p * g t p, contDiff_mul.comp_contMDiff (hg'.prodMk_space hg), fun t =>
    ⟨mul_mem_gaugeGroup (h' t).1 (h t).1, fun p => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := (h t).2 p
  obtain ⟨h4, h5, h6⟩ := (h' t).2 p
  have hd {g : ℝ → Y → ℂ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Y => g p.1 p.2) : DifferentiableAt ℝ (fun s => g s p) t :=
    (hg.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) t
  have h7 := norm_gaugeField_sub (he := he) hu0 (h t).1 (gaugeField he u (g' t) (z t)) (y t) p
  rw [← gaugeField_gaugeField hu0 (h t).1 (h' t).1]
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_fun_mul (hd hg') (hd hg), add_comm r]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, (h t).1.2 p, (h' t).1.2 p, mul_one, one_mul]
    exact add_lt_add h4 h1
  · have h8 := (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le h2 (h7.1.trans_le h5.le))
    simpa using h8
  · have h8 := (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le h3 (h7.2.trans_le h6.le))
    simpa using h8

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The datum `D` with a member of a family of perturbations added. -/
abbrev change (D : SliceDatum) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : TameFamily D.isLocalFrameOn D.field E) (ε : E) : SliceDatum :=
  D.perturb (isTame_add D.contMDiff_field D.field_ne_zero D.isTame (Q.isTame ε))

/-- The monopoles `x m` of the datum `D` form an *isolated system* up to the energy `A`.  They are
nondegenerate and lie in different classes.  Flow lines of energy at most `A` that end at one of
them begin at one of them, up to gauge transformations, and their flow is positive if they move. -/
structure IsIsolatedSystem (D : SliceDatum) {G : Type*} (A : ℝ)
    (x : G → MonopoleFloer.Field D.Slice) : Prop where
  isNondegenerate (m : G) : D.IsNondegenerate (x m)
  eq_of_gaugeField {m m' : G} {g : D.Slice → ℂ} : g ∈ gaugeGroup D.Slice →
    gaugeField D.isLocalFrameOn D.field g (x m) = x m' → m = m'
  exists_tendsToField {m : G} {y : ℝ → MonopoleFloer.Field D.Slice} : IsSmoothFamily y →
    (∀ t, timeDeriv 1 y t = -gradient D.isLocalFrameOn D.field D.perturbation (y t)) →
    (∀ t, D.functional (y t) ≤ D.functional (x m) + A) → TendsToField D.frame atTop y (x m) →
      ∃ m', ∃ g ∈ gaugeGroup D.Slice,
        TendsToField D.frame atBot y (gaugeField D.isLocalFrameOn D.field g (x m'))
  one_le_flow {m m' : G} {g : D.Slice → ℂ} {y : ℝ → MonopoleFloer.Field D.Slice} :
    g ∈ gaugeGroup D.Slice → IsFlowLine D.isLocalFrameOn D.field D.perturbation (x m)
      (gaugeField D.isLocalFrameOn D.field g (x m')) y →
    D.functional (x m) ≤ D.functional (gaugeField D.isLocalFrameOn D.field g (x m')) + A →
    (∃ t, y t ≠ x m) → 1 ≤ D.flow (x m) (gaugeField D.isLocalFrameOn D.field g (x m'))

/-- The monopoles `x m` of the datum `D` and the flow lines `z i` from `x (lower i)` to a gauge
transform of `x (upper i)` form a *rigid system* up to the energy `A`. They are regular, and the
flow lines have the flow one. Flow lines of energy at most `A` that end at one of the monopoles
begin at one of them, up to gauge transformations. If their flow is at most one then they are
constant or one of the `z i`, up to gauge transformations and translations of the time. -/
structure IsRigidSystem (D : SliceDatum) {G ι : Type*} (A : ℝ) (x : G → MonopoleFloer.Field D.Slice)
    (lower upper : ι → G) (z : ι → ℝ → MonopoleFloer.Field D.Slice) : Prop where
  isMonopole (m : G) : IsMonopole D.isLocalFrameOn D.field D.perturbation (x m)
  isNondegenerate (m : G) :
    MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation (blowUp D.frame (x m))
  eq_of_gaugeField {m m' : G} {g : D.Slice → ℂ} : g ∈ gaugeGroup D.Slice →
    gaugeField D.isLocalFrameOn D.field g (x m) = x m' → m = m'
  functional_lt {m m' : G} {g : D.Slice → ℂ} : g ∈ gaugeGroup D.Slice →
    D.flow (x m) (gaugeField D.isLocalFrameOn D.field g (x m')) = 1 →
      D.functional (x m) < D.functional (gaugeField D.isLocalFrameOn D.field g (x m')) + A
  isFlowLine (i : ι) : ∃ g ∈ gaugeGroup D.Slice,
    IsFlowLine D.isLocalFrameOn D.field D.perturbation (x (lower i))
        (gaugeField D.isLocalFrameOn D.field g (x (upper i))) (z i) ∧
      D.flow (x (lower i)) (gaugeField D.isLocalFrameOn D.field g (x (upper i))) = 1
  isRegularWithin (i : ι) : IsRegularWithin D.isLocalFrameOn D.field D.perturbation univ
    fun t => blowUp D.frame (z i t)
  exists_tendsToField {m : G} {y : ℝ → MonopoleFloer.Field D.Slice} : IsSmoothFamily y →
    (∀ t, timeDeriv 1 y t = -gradient D.isLocalFrameOn D.field D.perturbation (y t)) →
    (∀ t, D.functional (y t) ≤ D.functional (x m) + A) → TendsToField D.frame atTop y (x m) →
      ∃ m', ∃ g ∈ gaugeGroup D.Slice,
        TendsToField D.frame atBot y (gaugeField D.isLocalFrameOn D.field g (x m'))
  existsUnique {m m' : G} {g : D.Slice → ℂ} {y : ℝ → MonopoleFloer.Field D.Slice} :
    g ∈ gaugeGroup D.Slice → IsFlowLine D.isLocalFrameOn D.field D.perturbation (x m)
      (gaugeField D.isLocalFrameOn D.field g (x m')) y →
    D.functional (x m) ≤ D.functional (gaugeField D.isLocalFrameOn D.field g (x m')) + A →
    D.flow (x m) (gaugeField D.isLocalFrameOn D.field g (x m')) ≤ 1 → (∃ t, y t ≠ x m) →
      ∃! i, ∃ g' ∈ gaugeGroup D.Slice, ∃ s, ∀ t,
        y t = gaugeField D.isLocalFrameOn D.field g' (z i (t + s))

end FurtherProofs.MonopoleKnot.SliceDatum
