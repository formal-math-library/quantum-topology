/-
Generic isotopies: a smooth isotopy of links in 3-space is perturbed, keeping its ends, to one
whose vertical projection is in general position except for finitely many events.
-/
import Canon.Lemmas.Reidemeister.Smooth.Generic
import Canon.Lemmas.Reidemeister.Smooth.EventIsolated
import Canon.Lemmas.Reidemeister.GenericOpen
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Perturbation
import Canon.Lemmas.Reidemeister.Smooth.Damping
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.Reidemeister.Smooth.HorizontalLift

/-!
# Generic isotopies of links

Let `F u`, `u ∈ ℝ`, be a smooth isotopy of links in 3-space.  The curves of the isotopy are moved
horizontally by a polynomial field with coefficient vector `p`, damped by a function `χ` of the
time which vanishes outside the open interval from `0` to `1`:

`pertLink S D χ F p u i t = F u i t + χ u • horizLift (pertField S D p (F u i t))`.

The vertical projection of this family is the perturbed family `pertCurve` of
`Canon/Lemmas/Reidemeister/Smooth/MultiJet.lean`, so for almost every `p` it has the generic
properties `Reidemeister.Smooth.GenericJets` at the times strictly between `0` and `1`.  For small
`p` the perturbed curves are still links, close to those of `F`, and their projections are in
general position near the two ends of the time interval when those of `F` are at the ends.

## Main definitions

* `Reidemeister.Smooth.pertLink`: the perturbed family of space curves.

## Main results

* `Reidemeister.Smooth.eventually_embedded_pertLink`, `eventually_close_pertLink`: for small
  coefficients the perturbed curves are embedded and close to the given ones.
* `Reidemeister.Smooth.exists_perturbed_isotopy`: an isotopy with regular ends is replaced by a
  nearby isotopy with the same ends and generic jets.
* `Diagram.exists_generic_isotopy`: an isotopy with regular ends is replaced by a nearby isotopy
  with the same ends whose vertical projections are in general position except at finitely many
  times, with one nondegenerate cusp, tangency or triple point at each of them.  This combines the
  perturbed isotopy with the reading of the generic jets as events
  (`Reidemeister.Smooth.GenericJets.isGeneric_or_isEventTimeAt`) and the finiteness of event times
  (`Diagram.exists_finite_event_times`).
-/

open scoped ContDiff Topology Manifold
open MeasureTheory Set Filter
open Diagram (vertProj vertProjL planeDet)

noncomputable section

namespace Reidemeister.Smooth

/-- The vertical projection of the horizontal lift of a vector of the plane is the vector. -/
private theorem vertProj_horizLift (v : EuclideanSpace ℝ (Fin 2)) :
    vertProj (horizLift v) = v := by
  ext i
  fin_cases i <;> simp [vertProj, horizLift]

/-- The horizontal lift of a vector of the plane has height zero. -/
private theorem horizLift_apply_two (v : EuclideanSpace ℝ (Fin 2)) : horizLift v 2 = 0 := by
  simp [horizLift]

variable {ι : Type*}

/-- The perturbed family of space curves: the curves of the family `F` are moved horizontally by
the polynomial field `pertField S D p`, damped by the function `χ` of the time. -/
def pertLink (S D : ℕ) (χ : ℝ → ℝ) (F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : ι) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  F u i t + χ u • horizLift (pertField S D p (F u i t))

/-- The vertical projection of the perturbed family of space curves is the perturbed family of
the projected curves. -/
theorem vertProj_pertLink (S D : ℕ) (χ : ℝ → ℝ) (F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : ι) (t : ℝ) :
    vertProj (pertLink S D χ F p u i t) =
      pertCurve S D (fun u _ _ => χ u) F (fun u i t => vertProj (F u i t)) p u i t := by
  simp only [pertLink, pertCurve, ← Diagram.vertProjL_apply, map_add, map_smul]
  rw [Diagram.vertProjL_apply (horizLift _), vertProj_horizLift]

/-- The perturbation does not change heights. -/
theorem pertLink_apply_two (S D : ℕ) (χ : ℝ → ℝ) (F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : ι) (t : ℝ) :
    pertLink S D χ F p u i t 2 = F u i t 2 := by
  simp [pertLink, horizLift_apply_two]

/-- With zero coefficients the family is not perturbed. -/
theorem pertLink_zero (S D : ℕ) (χ : ℝ → ℝ) (F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (u : ℝ) (i : ι) (t : ℝ) : pertLink S D χ F 0 u i t = F u i t := by
  simp [pertLink, pertField_zero]

/-- At the times where the damping function vanishes the family is not perturbed. -/
theorem pertLink_of_eq_zero (S D : ℕ) {χ : ℝ → ℝ} (F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) {u : ℝ} (hu : χ u = 0) (i : ι) (t : ℝ) :
    pertLink S D χ F p u i t = F u i t := by
  simp [pertLink, hu]

/-- The perturbed family of space curves is jointly smooth in the coefficients, the time and the
parameter. -/
theorem contDiff_pertLink (S D : ℕ) {χ : ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hχ : ContDiff ℝ ∞ χ) (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2) (i : ι) :
    ContDiff ℝ ∞ fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      pertLink S D χ F z.1.1 z.1.2 i z.2 := by
  have hut : ContDiff ℝ ∞ fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      ((z.1.2, z.2) : ℝ × ℝ) := (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have h2 : ContDiff ℝ ∞ fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      χ z.1.2 := hχ.comp (contDiff_snd.comp contDiff_fst)
  have hFz : ContDiff ℝ ∞ fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      F z.1.2 i z.2 := (hF i).comp hut
  have hpz : ContDiff ℝ ∞ fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      z.1.1 := contDiff_fst.comp contDiff_fst
  have h3 := (contDiff_pertField S D).comp (hpz.prodMk hFz)
  exact hFz.add (h2.smul (horizLift.contDiff.comp h3))

/-- For fixed coefficients the perturbed family of space curves is jointly smooth in the time and
the parameter. -/
theorem contDiff_pertLink_right (S D : ℕ) {χ : ℝ → ℝ}
    {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiff ℝ ∞ χ)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (i : ι) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => pertLink S D χ F p q.1 i q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (((p, q.1), q.2) : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  exact (contDiff_pertLink S D hχ hF i).comp h

/-- The perturbed curves are smooth. -/
theorem contDiff_pertLink_curve (S D : ℕ) {χ : ℝ → ℝ}
    {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiff ℝ ∞ χ)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : ι) :
    ContDiff ℝ ∞ (pertLink S D χ F p u i) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => ((u, t) : ℝ × ℝ) := contDiff_const.prodMk contDiff_id
  exact (contDiff_pertLink_right S D hχ hF p i).comp h

/-- The perturbed curves are periodic. -/
theorem periodic_pertLink (S D : ℕ) (χ : ℝ → ℝ) {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi))
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : ι) :
    Function.Periodic (pertLink S D χ F p u i) (2 * Real.pi) := fun t => by
  simp only [pertLink]
  rw [hper u i t]

/-- **Small perturbations are embedded.**  If the curves of the family `F` are embedded with
nonzero velocities, so are the perturbed curves at all times of a compact set, for all small
coefficients. -/
theorem eventually_embedded_pertLink [Finite ι] (S D : ℕ) {χ : ℝ → ℝ}
    {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiff ℝ ∞ χ)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi))
    (hinj : ∀ u i j s t, F u i s = F u j t → i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi))
    (hder : ∀ u i t, deriv (F u i) t ≠ 0) {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ p in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), ∀ u ∈ K,
      (∀ i t, deriv (pertLink S D χ F p u i) t ≠ 0) ∧
        ∀ i j s t, pertLink S D χ F p u i s = pertLink S D χ F p u j t →
          i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  refine hK.eventually_forall_of_forall_eventually fun u₀ _ => ?_
  have h := eventually_injective_on (T := 2 * Real.pi) (by positivity)
    (h := fun i (a : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ) =>
      pertLink S D χ F a.1.1 a.1.2 i a.2)
    (fun i => (contDiff_pertLink S D hχ hF i).of_le (by simp))
    (fun i a => periodic_pertLink S D χ hper a.1 a.2 i) (R := fun _ => univ)
    (fun _ => isClosed_univ) (fun _ _ _ _ => mem_univ _)
    (a₀ := ((0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), u₀))
    (fun i τ _ => by
      have e : (fun x => pertLink S D χ F 0 u₀ i x) = F u₀ i :=
        funext fun x => pertLink_zero S D χ F u₀ i x
      simp only [e]
      exact hder u₀ i τ)
    (fun i j σ _ τ _ hh => by
      simp only [pertLink_zero] at hh
      exact hinj u₀ i j σ τ hh)
  filter_upwards [h] with a ha
  exact ⟨fun i t => ha.1 i t (mem_univ _),
    fun i j s t hh => ha.2 i j s (mem_univ _) t (mem_univ _) hh⟩

/-- **Small perturbations are close.**  At all times of a compact set the perturbed curves and
their velocities differ from those of the family `F` by at most `ε`, for all small
coefficients. -/
theorem eventually_close_pertLink [Finite ι] (S D : ℕ) {χ : ℝ → ℝ}
    {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiff ℝ ∞ χ)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi)) {K : Set ℝ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), ∀ u ∈ K, ∀ i t,
      ‖pertLink S D χ F p u i t - F u i t‖ ≤ ε ∧
        ‖deriv (pertLink S D χ F p u i) t - deriv (F u i) t‖ ≤ ε := by
  refine hK.eventually_forall_of_forall_eventually fun u₀ _ => ?_
  rw [eventually_all]
  intro i
  have hG := (contDiff_pertLink S D hχ hF i).of_le (m := 1) (by simp)
  have hFz : ContDiff ℝ 1 fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      F z.1.2 i z.2 :=
    ((hF i).of_le (by simp)).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have h1 := eventually_forall_dist_lt (T := 2 * Real.pi) (by positivity)
    (h := fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      pertLink S D χ F z.1.1 z.1.2 i z.2 - F z.1.2 i z.2)
    (hG.continuous.sub hFz.continuous)
    (fun a t => by
      simp only
      rw [periodic_pertLink S D χ hper a.1 a.2 i t, hper a.2 i t])
    ((0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), u₀) hε
  have h2 := eventually_forall_dist_lt (T := 2 * Real.pi) (by positivity)
    (h := fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      deriv (fun x => pertLink S D χ F z.1.1 z.1.2 i x) z.2 - deriv (fun x => F z.1.2 i x) z.2)
    ((continuous_deriv_curve hG).sub (continuous_deriv_curve hFz))
    (fun a t => by
      simp only
      rw [Knot.Perturbation.periodic_deriv (periodic_pertLink S D χ hper a.1 a.2 i) t,
        Knot.Perturbation.periodic_deriv (hper a.2 i) t])
    ((0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), u₀) hε
  filter_upwards [h1, h2] with a ha1 ha2 t
  have k1 := ha1 t
  have k2 := ha2 t
  simp only [pertLink_zero, sub_self, dist_zero_right] at k1 k2
  exact ⟨k1.le, k2.le⟩

/-- **A perturbed isotopy with generic jets.**  A smooth isotopy `F` of links in 3-space whose two
ends have vertical projections in general position can be replaced by a smooth isotopy `G` with
the same ends, as close to `F` as we please together with the velocities and with the same
heights, such that the family of the vertical projections of `G` has the generic properties
`Reidemeister.Smooth.GenericJets` at the times strictly between `0` and `1` and is in general
position at the times near `0` and near `1`. -/
theorem exists_perturbed_isotopy {n : ℕ}
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (h0 : IsGeneric (2 * Real.pi) fun i t => vertProj (F 0 i t))
    (h1 : IsGeneric (2 * Real.pi) fun i t => vertProj (F 1 i t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧ G 0 = F 0 ∧ G 1 = F 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, ‖G u i t - F u i t‖ ≤ ε ∧
        ‖deriv (G u i) t - deriv (F u i) t‖ ≤ ε ∧ G u i t 2 = F u i t 2) ∧
      GenericJets (fun u i t => vertProj (G u i t)) (Ioo 0 1) ∧
      ∃ η > 0, ∀ u, |u| < η ∨ |u - 1| < η →
        IsGeneric (2 * Real.pi) fun i t => vertProj (G u i t) := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, 42 < S := ⟨43, by norm_num⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, 23 ≤ D := ⟨23, le_refl _⟩
  have hχ := contDiff_damping
  have hper : ∀ u i, Function.Periodic (fun t => F u i t) (2 * Real.pi) :=
    fun u i => (F u).periodic i
  have hinj : ∀ u i j s t, F u i s = F u j t → i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) :=
    fun u i j s t h => (F u).injective h
  have hder : ∀ u i t, deriv (fun t => F u i t) t ≠ 0 := fun u i t => (F u).deriv_ne_zero i t
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => vertProj (F q.1 i q.2) :=
    fun i => vertProjL.contDiff.comp (hF i)
  have hemb := eventually_embedded_pertLink S D (F := fun u i t => F u i t) hχ hF hper hinj
    hder (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hclose := eventually_close_pertLink S D (F := fun u i t => F u i t) hχ hF hper
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hε
  have hg : ∀ i, ContDiff ℝ 1
      fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
        vertProj (pertLink S D damping (fun u i t => F u i t) z.1.1 z.1.2 i z.2) := fun i =>
    vertProjL.contDiff.comp ((contDiff_pertLink S D hχ hF i).of_le (by simp))
  have hgper : ∀ i (a : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ),
      Function.Periodic
        (fun x => vertProj (pertLink S D damping (fun u i t => F u i t) a.1 a.2 i x))
        (2 * Real.pi) := fun i a t => by
    simp only
    rw [periodic_pertLink S D damping hper a.1 a.2 i t]
  have hend0 := eventually_isGeneric hg hgper
    (a₀ := ((0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), (0 : ℝ)))
    (by simpa only [pertLink_zero] using h0)
  have hend1 := eventually_isGeneric hg hgper
    (a₀ := ((0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))
    (by simpa only [pertLink_zero] using h1)
  obtain ⟨r0, hr0, hr0'⟩ := Metric.eventually_nhds_iff.1 hend0
  obtain ⟨r1, hr1, hr1'⟩ := Metric.eventually_nhds_iff.1 hend1
  have hsmall : ∀ᶠ p in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)),
      dist p 0 < min r0 r1 := Metric.ball_mem_nhds 0 (lt_min hr0 hr1)
  have hae := ae_genericJets (S := S) (D := D) (F := fun u i t => F u i t)
    (c := fun u i t => vertProj (F u i t)) hS hD hχ hF hc hinj hder
    Measure.addHaar
  obtain ⟨p, ⟨hp1, hp2, hp3⟩, hp4⟩ := exists_and_of_eventually_of_ae Measure.addHaar _
    (hemb.and (hclose.and hsmall)) hae
  have hembAll : ∀ u, (∀ i t, deriv (pertLink S D damping (fun u i t => F u i t) p u i) t ≠ 0) ∧
      ∀ i j s t, pertLink S D damping (fun u i t => F u i t) p u i s =
        pertLink S D damping (fun u i t => F u i t) p u j t →
          i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
    intro u
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · exact hp1 u hu
    · have hχu : damping u = 0 := (damping_eq_zero_iff u).2 fun h => hu ⟨h.1.le, h.2.le⟩
      have e : pertLink S D damping (fun u i t => F u i t) p u = fun i t => F u i t := by
        funext i t
        exact pertLink_of_eq_zero S D _ p hχu i t
      rw [e]
      exact ⟨hder u, hinj u⟩
  have hsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      pertLink S D damping (fun u i t => F u i t) p q.1 i q.2 := fun i =>
    contDiff_pertLink_right S D (F := fun u i t => F u i t) hχ hF p i
  let G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n := fun u =>
    Knot.Link.ofContDiff (pertLink S D damping (fun u i t => F u i t) p u)
      (contDiff_pertLink_curve S D (F := fun u i t => F u i t) hχ hF p u)
      (periodic_pertLink S D damping hper p u) (hembAll u).1 (hembAll u).2
  have hG : ∀ u i t, G u i t = pertLink S D damping (fun u i t => F u i t) p u i t :=
    fun u i t => rfl
  refine ⟨G, hsm, ?_, ?_, ?_, ?_, ?_⟩
  · ext i t
    rw [hG, pertLink_of_eq_zero S D _ p ((damping_eq_zero_iff 0).2 (by simp))]
  · ext i t
    rw [hG, pertLink_of_eq_zero S D _ p ((damping_eq_zero_iff 1).2 (by simp))]
  · intro u hu i t
    exact ⟨(hp2 u hu i t).1, (hp2 u hu i t).2,
      pertLink_apply_two S D damping (fun u i t => F u i t) p u i t⟩
  · have e : (fun u i t => vertProj (G u i t)) =
        pertCurve S D (fun u _ _ => damping u) (fun u i t => F u i t)
          (fun u i t => vertProj (F u i t)) p := by
      funext u i t
      exact vertProj_pertLink S D damping (fun u i t => F u i t) p u i t
    have e2 : Ioo (0 : ℝ) 1 = {u | damping u ≠ 0} := by
      ext u
      simp [damping_eq_zero_iff]
    rw [e, e2]
    exact hp4
  · refine ⟨min r0 r1, lt_min hr0 hr1, fun u hu => ?_⟩
    rcases hu with hu | hu
    · have hd : dist ((p, u) : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) (0, 0) <
          r0 := by
        rw [Prod.dist_eq]
        exact max_lt (hp3.trans_le (min_le_left _ _))
          (by rw [Real.dist_eq, sub_zero]; exact hu.trans_le (min_le_left _ _))
      exact hr0' hd
    · have hd : dist ((p, u) : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) (0, 1) <
          r1 := by
        rw [Prod.dist_eq]
        exact max_lt (hp3.trans_le (min_le_right _ _))
          (by rw [Real.dist_eq]; exact hu.trans_le (min_le_right _ _))
      exact hr1' hd

end Reidemeister.Smooth

namespace Diagram

/-- **Generic isotopies.**  A smooth isotopy `F` of links in 3-space whose two ends have vertical
projections in general position can be replaced by a smooth isotopy `G` with the same ends, as
close to `F` as we please together with the velocities and with the same heights, such that the
vertical projections of the links `G u`, `0 ≤ u ≤ 1`, are in general position except at finitely
many times strictly between `0` and `1`, at each of which exactly one event takes place: a
nondegenerate cusp, a nondegenerate tangency or a nondegenerate triple point. -/
theorem exists_generic_isotopy {n : ℕ}
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (h0 : Reidemeister.IsGeneric (2 * Real.pi) fun i t => vertProj (F 0 i t))
    (h1 : Reidemeister.IsGeneric (2 * Real.pi) fun i t => vertProj (F 1 i t)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧ G 0 = F 0 ∧ G 1 = F 1 ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, ‖G u i t - F u i t‖ ≤ ε ∧
        ‖deriv (G u i) t - deriv (F u i) t‖ ≤ ε ∧ G u i t 2 = F u i t 2) ∧
      ∃ T : Set ℝ, T.Finite ∧ T ⊆ Set.Ioo 0 1 ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, u ∉ T →
          Reidemeister.IsGeneric (2 * Real.pi) fun i t => vertProj (G u i t)) ∧
        ∀ e ∈ T, ∃ x, IsEventTimeAt (fun u i t => vertProj (G u i t)) e x := by
  obtain ⟨G, hG, hG0, hG1, hclose, hjets, η, hη, hends⟩ :=
    Reidemeister.Smooth.exists_perturbed_isotopy F hF h0 h1 hε
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => vertProj (G q.1 i q.2) :=
    fun i => vertProjL.contDiff.comp (hG i)
  have hper : ∀ u i, Function.Periodic (fun t => vertProj (G u i t)) (2 * Real.pi) :=
    fun u i t => by
      simp only
      rw [(G u).periodic i t]
  have hev : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Reidemeister.IsGeneric (2 * Real.pi) (fun i t => vertProj (G u i t)) ∨
        ∃ x, IsEventTimeAt (fun u i t => vertProj (G u i t)) u x := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · exact Or.inl (hends u (Or.inl (by rw [← h, abs_zero]; exact hη)))
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · exact Or.inl (hends u (Or.inr (by rw [h', sub_self, abs_zero]; exact hη)))
    exact hjets.isGeneric_or_isEventTimeAt hc hper ⟨h, h'⟩
  exact ⟨G, hG, hG0, hG1, hclose,
    exists_finite_event_times hc hper (hends 0 (Or.inl (by rw [abs_zero]; exact hη)))
      (hends 1 (Or.inr (by rw [sub_self, abs_zero]; exact hη))) hev⟩

end Diagram
