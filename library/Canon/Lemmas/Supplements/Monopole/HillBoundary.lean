/-
Critical points on the boundary of the blow-up at the centre of a hill.
-/
import Canon.Lemmas.Supplements.Monopole.BoundaryTerm
import Canon.Lemmas.MonopoleFloer.Push.LiftFamilies

/-!
# The centre of a hill

A hill keeps the critical points on the boundary of the blow-up and adds its value at zero to their
rates.  The terms of these points change in the direction normal to the boundary only, if the further
perturbation vanishes at the zeros of the gradient with its first and second derivatives.

## Main results

* `Supplements.Monopole.IsFlat.rate_eq`: the rates.
* `Supplements.Monopole.IsFlat.isPointTerm`: the terms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer UniformSpace SemilinearFlow
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Supplements.Monopole

section Radial

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {κ : ℝ → ℝ} {a : Y → Fin 3 → ℝ}

/-- The derivative of a function of the norm of the spinor times the spinor at a reducible pair. -/
private theorem fieldDerivative_radialTerm_reducible
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hκ : ContDiff ℝ ∞ κ)
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) :
    fieldDerivative (radialTerm e κ) ![h] (a, 0) = (0, κ 0 • h.2) := by
  rw [fieldDerivative_radialTerm_one he hκ (x := (a, 0)) ⟨ha, contMDiff_const⟩ hh]
  simp [radialDerivative]

/-- It does not change when the connection is moved. -/
private theorem snd_fieldDerivative_radialTerm
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hκ : ContDiff ℝ ∞ κ)
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {b : Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {φ : Y → ℍ[ℝ]}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    (fieldDerivative (radialTerm e κ) ![(b, 0), (0, φ)] (a, 0)).2 = 0 := by
  funext y
  have h0 : IsSmoothField ((0, φ) : MonopoleFloer.Field Y) := ⟨contMDiff_const, hφ⟩
  have h1 (s : ℝ) : (fieldDerivative (radialTerm e κ) ![(0, φ)] ((a, 0) + s • (b, 0))).2 y =
      κ 0 • φ y := by
    have has : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a + s • b) :=
      ha.add ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hb)
    rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
      fieldDerivative_radialTerm_reducible he hκ has h0]
    rfl
  exact (congrArg (fun f : ℝ → ℍ[ℝ] => deriv f 0) (funext h1)).trans (deriv_const _ _)

end Radial

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

/-- The small further perturbations vanish at the zeros of the gradients with hills, with their first
and second derivatives. -/
def IsFlat (P : D.Push p σ k) : Prop :=
  ∀ n y, IsSmoothField y → gradient D.isLocalFrameOn D.field (P.hill n) y = 0 → ∀ m ≤ 2,
    ∀ hs : Fin m → MonopoleFloer.Field D.Slice, (∀ i, IsSmoothField (hs i)) →
      fieldDerivative (P.family.map (P.small n)) hs y = 0

namespace IsFlat

variable {C K : ℝ} {P : D.Push p σ k} (hP : IsFlat P) (hk : IsHillProfile k C K) {n : ℕ}
  {c : BlownUp D.Slice} (hc : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c)
  (hr : c.radius = 0)
include hP hk hc hr

/-- **The rate at the centre of a hill.** -/
theorem rate_eq : rate D.isLocalFrameOn D.field (P.datum n).perturbation c =
    rate D.isLocalFrameOn D.field D.perturbation c + k 0 := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hT := P.isPush.isTame hu hu0 D.isTame hk n
  have hc' := (P.isCriticalPoint_hill_iff hk (n := n) (.inl hr)).2 hc
  have hx := isStationary_blowDown hu hu0 hT hc'
  have h1 := rate_add (k := 0) hu hu0 hT (P.family.isTame (P.small n)).isSmoothMap (P.isTame n) hc'
    ((P.isCriticalPoint_iff n c).2 hc') hr fun h hh => by
      rw [hP n _ hx.1 hx.2 1 one_le_two _ (by simpa using hh)]
      simp; rfl
  have h2 := (blownGradient_add_radialTerm hu hu0 D.isTame
    (hk.contDiff.comp (contDiff_id.div_const (P.radius n ^ 2))) hc.1).1
  rw [add_zero] at h1
  rw [h1, P.isPush.eq_add]
  exact h2.trans (by simp [hr])

/-- **The term at the centre of a hill.** -/
theorem isPointTerm {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
    {B : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (hB : IsPointTerm hn D.perturbation c B) {φ : FrameFields D.isLocalFrameOn SpinorPair}
    (hφ : ⇑φ = extendedSection (0, 0, c.spinor)) :
    IsPointTerm hn (P.datum n).perturbation c (lineTerm B φ (k 0)) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  set κ : ℝ → ℝ := fun x => k (x / P.radius n ^ 2) with hκ
  have hκ' : ContDiff ℝ ∞ κ := hk.contDiff.comp (contDiff_id.div_const _)
  have hT := P.isPush.isTame hu hu0 D.isTame hk n
  have hf := P.family.isTame (P.small n)
  have hc' := (P.isCriticalPoint_hill_iff hk (n := n) (.inl hr)).2 hc
  have hc'' := (P.isCriticalPoint_iff n c).2 hc'
  have hx := isStationary_blowDown hu hu0 hT hc'
  have h0 : c.blowDown = (c.form, 0) := Prod.ext rfl (by rw [BlownUp.blowDown, hr, zero_smul])
  have hk0 : κ 0 = k 0 := by simp [hκ]
  have h1 : IsPointTerm hn (P.hill n) c (lineTerm B φ (k 0)) := by
    have h := P.isPush.eq_add n
    rw [h] at hT hc' ⊢
    refine isPointTerm_add hu hu0 D.isTame (isSmoothMap_radialTerm D.isLocalFrameOn hκ') hT hc hc'
      hr (fun h hh => ?_) (fun b hb => ?_) hB hφ
    · rw [h0, fieldDerivative_radialTerm_reducible D.isLocalFrameOn hκ' hc.1.1.1 hh, hk0]
    · rw [h0, snd_fieldDerivative_radialTerm D.isLocalFrameOn hκ' hc.1.1.1 hb hc.1.1.2]
  have h2 := isPointTerm_add (k := 0) hu hu0 hT hf.isSmoothMap (P.isTame n) hc' hc'' hr
    (fun h hh => ?_) (fun b hb => ?_) h1 hφ
  · rwa [lineTerm_zero] at h2
  · rw [hP n _ hx.1 hx.2 1 one_le_two _ (by simpa using hh)]
    simp; rfl
  · rw [hP n _ hx.1 hx.2 2 le_rfl _ (by
      simpa [Fin.forall_fin_two] using ⟨⟨hb, contMDiff_const⟩, contMDiff_const, hc.1.1.2⟩)]
    rfl

end IsFlat

end Supplements.Monopole
