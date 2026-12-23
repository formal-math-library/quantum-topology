/-
The limits of operators at the copies of a pair.
-/
import Canon.Lemmas.MonopoleFloer.Copies.SectionLegs
import Canon.Lemmas.MonopoleFloer.Levels.FieldChange
import Canon.Lemmas.MonopoleFloer.Levels.LimitFields
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceNear
import Canon.Lemmas.MonopoleFloer.Signs.TurnedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTurns

/-!
# Limits at the copies of a pair

Isometries of pairs carry the linearised monopole equations at a pair to those at its copies. So if
the pair has a limit of operators over the cylinder, then so do its copies, and these limits move
continuously with them.

## Main results

* `FurtherProofs.MonopoleKnot.PairIso.exists_isLimitAt`: one isometry.
* `FurtherProofs.MonopoleKnot.DataPath.exists_isMovingLimit_of_isLimitAt`: **the limits move.**
-/

open MonopoleFloer
open scoped ContDiff Manifold
open private isInvertible_line_of_green from Canon.Lemmas.MonopoleFloer.Levels.ReferenceNear

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section One

private theorem sub_comp_add {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup H'] [NormedSpace ℝ H'] (L : H →L[ℝ] H') (β t : H →L[ℝ] H)
    (β' t' : H' →L[ℝ] H') :
    (t' - β') ∘L L + ((β' - t') ∘L L - L ∘L (β - t)) = L ∘L (t - β) := by
  ext v
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

variable {D D' : SliceDatum} {a : D.Slice → Fin 3 → ℝ} {a' : D'.Slice → Fin 3 → ℝ}
  {hq : IsTame D.isLocalFrameOn D.field fun _ => (a, 0)}
  {hq' : IsTame D'.isLocalFrameOn D'.field fun _ => (a', 0)} {F : PairIso D.Slice D'.Slice}
  (h : F.CarriesGradient D.isLocalFrameOn D.field (fun _ => (a, 0)) D'.isLocalFrameOn D'.field
    fun _ => (a', 0))
  (hF : PairIso.IsIsometry (D := D.perturb hq) (D' := D'.perturb hq') F)
include h hF

/-- **The copy of a pair** has a limit of operators if the pair has one. -/
theorem PairIso.exists_isLimitAt {z : MonopoleFloer.Field D.Slice} {x : D.Limit}
    (hx : D.IsLimitAt a z x) {β : D.ZeroTerm} {β' : D'.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible) (hβ' : (D'.line (.const ℝ β')).IsInvertible) :
    ∃ x', D'.IsLimitAt a' (F.pair z) x' := by
  obtain ⟨_, hz, t, ht, rfl⟩ := hx
  have hz' : IsSmoothField (F.pair z) := (h.isSmoothField_pair_iff z).2 hz
  have h1 : t.1.2 = (D.perturb hq).limitTerm hz := congrArg Prod.snd ht
  have h2 : t.1.1 = blowUp D.frame z := congrArg Prod.fst ht
  have h3 : z.2 ≠ 0 := fun h0 => t.2.1 (by
    rw [h2]
    exact (congrArg (_ • ·) h0).trans (smul_zero _))
  have h4 : (F.pair z).2 ≠ 0 := fun h0 => h3 (by
    have h5 : F.variation (0, z.2) = 0 :=
      Prod.ext (funext fun y => (F.form y).map_zero) ((add_zero _).symm.trans h0)
    exact congrArg Prod.snd (F.variation_eq_zero_iff.1 h5))
  obtain ⟨h5, h6⟩ := PairIso.hasCommutator_sectionIso (D := D.perturb hq) (D' := D'.perturb hq') h
    hF hz hβ hβ'
  refine ⟨.inl ⟨(blowUp D'.frame (F.pair z), (D'.perturb hq').limitTerm hz'),
    fun h0 : (blowUp D'.frame (F.pair z)).spinor = 0 => by
      simpa [h0] using (isConfiguration_blowUp D'.isLocalFrameOn hz' h4).1.2.2,
    isInvertible_line_of_green hβ' ?_⟩, hq', hz', _, rfl, rfl⟩
  have h7 := t.2.2
  rw [h1] at h7
  exact HasCommutator.isInvertible h5 h6 (SliceDatum.injective_green hβ)
    (SliceDatum.injective_green hβ') (SliceDatum.denseRange_green hβ)
    (SliceDatum.denseRange_green hβ') (sub_comp_add _ _ _ _ _)
    (MetricBundle.isInvertible_greenOperator (Ψ := D.metric.cylinderEnd 1 (by norm_num)) hβ h7)

end One

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {γ : unitInterval → V}
  {a : unitInterval → Y → Fin 3 → ℝ} {F : ℝ → PairIso Y Y}
  (hq : ∀ v, IsTame (Q.datum (γ v)).isLocalFrameOn (Q.datum (γ v)).field fun _ => (a v, 0))
  (h : ∀ v : unitInterval, (F v).CarriesGradient (Q.isLocalFrameOn (γ 0)) (Q.datum (γ 0)).field
    (fun _ => (a 0, 0)) (Q.isLocalFrameOn (γ v)) (Q.datum (γ v)).field fun _ => (a v, 0))
  (hF : ∀ v : unitInterval, PairIso.IsIsometry (D := (Q.datum (γ 0)).perturb (hq 0))
    (D' := (Q.datum (γ v)).perturb (hq v)) (F v))
  (h0 : ∀ z, (F 0).pair z = z) (hs : ∀ z, IsSmoothField z → IsSmoothFamily fun s => (F s).pair z)
include h hF h0 hs

/-- **The limits of the copies** of a pair move continuously. -/
theorem exists_isMovingLimit_of_isLimitAt {β : ∀ v, (Q.datum (γ v)).ZeroTerm}
    (hβ : ∀ v, ((Q.datum (γ v)).line (.const ℝ (β v))).IsInvertible) {z : MonopoleFloer.Field Y}
    {x₀ : (Q.datum (γ 0)).Limit} (hx₀ : (Q.datum (γ 0)).IsLimitAt (a 0) z x₀) :
    ∃ (x : ∀ v, (Q.datum (γ v)).Limit) (T : C(unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair))),
      x 0 = x₀ ∧ (∀ v : unitInterval, (Q.datum (γ v)).IsLimitAt (a v) ((F v).pair z) (x v)) ∧
        Q.IsMovingLimit γ x ∧ ∀ v, (x v).term = (Q.datum (γ v)).fieldTerm (T v) := by
  choose x hx using fun v : unitInterval => PairIso.exists_isLimitAt (h v) (hF v) hx₀ (hβ 0) (hβ v)
  have h1 := hs z (hx₀.elim fun _ h => h.elim fun h _ => h)
  have h2 : Continuous fun p : unitInterval × Y => ((p.1 : ℝ), p.2) := by fun_prop
  obtain ⟨T, hT⟩ := exists_term_eq_fieldTerm (Q := Q) (γ := γ) (h1.1.continuous.comp h2)
    (h1.2.continuous.comp h2) hx
  refine ⟨x, T, SliceDatum.IsLimitAt.eq (D := Q.datum (γ 0)) ((congrArg (fun z =>
    (Q.datum (γ 0)).IsLimitAt (a 0) z (x 0)) (h0 z)).mp (hx 0)) hx₀, hx, ?_, hT⟩
  refine ((Q.datum 0).fieldTerm.continuous.comp T.continuous).congr fun v => ?_
  rw [hT]
  refine ContinuousLinearMap.ext fun w => ?_
  have h3 := Q.fieldTerm_sliceChange (γ v) 0 (T v) ((Q.sliceChange (γ v) 0).symm w)
  rw [(Q.sliceChange (γ v) 0).apply_symm_apply] at h3
  exact h3

end DataPath

end FurtherProofs.MonopoleKnot
