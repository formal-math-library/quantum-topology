/-
Limits of monopoles of isometric copies and the isometries of their sections.
-/
import Canon.Lemmas.MonopoleFloer.Copies.Sections
import Canon.Lemmas.MonopoleFloer.Signs.LimitSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedLegs

/-!
# Limits of isometric copies

An isometry of two slices which carries one gradient of the Chern-Simons-Dirac functional to the
other one takes the linearised equations at the limit of a monopole to those at the limit of the
corresponding monopole.  If all pairs correspond to themselves, then so do all sections.

## Main results

* `FurtherProofs.MonopoleKnot.PairIso.sectionIso_eq_self`: the identity.
* `FurtherProofs.MonopoleKnot.PairIso.takesOperator_of_isLimitAt`: **the equations at limits.**
-/

open MonopoleFloer UniformSpace
open scoped Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.PairIso

open InstantonKnot

private theorem hasCommutator_neg {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'}
    {X Y Z : H →L[ℝ] H'} (h : HasCommutator R R' X (Y - Z)) :
    HasCommutator (-R) (-R') X (Z - Y) := fun f => by
  have h1 : (Z - Y).compLpL 2 MeasureTheory.volume (R f) =
      -(Y - Z).compLpL 2 MeasureTheory.volume (R f) := by
    rw [← neg_one_smul ℝ ((Y - Z).compLpL 2 MeasureTheory.volume (R f)), ← smul_apply,
      ← ContinuousLinearMap.smul_compLpL, neg_one_smul, neg_sub]
  simp only [neg_apply, map_neg, h1, neg_neg]
  exact (neg_sub_neg _ _).trans ((neg_sub _ _).symm.trans (congrArg _ (h f)))

/-- If all pairs correspond to themselves, then so do all sections. -/
theorem sectionIso_eq_self {D : SliceDatum} {F : PairIso D.Slice D.Slice}
    (h : F.CarriesGradient D.isLocalFrameOn D.field D.perturbation D.isLocalFrameOn D.field
      D.perturbation) (hF : F.IsIsometry) (h0 : ∀ x, F.pair x = x)
    (s : Completion (SmoothSection D.pairs)) : sectionIso h hF s = s := by
  have h1 (v : MonopoleFloer.Field D.Slice) : F.variation v = v := by
    have h1 := F.pair_add 0 v
    rw [h0, h0, zero_add, zero_add] at h1
    exact h1.symm
  have h2 (y : D.Slice) : F.map y = y := by
    classical
    by_contra hy
    have h2 := congrFun (congrArg Prod.snd (h1 (0, Pi.single y 1))) y
    have h3 : F.spinor y (Pi.single (M := fun _ => ℍ[ℝ]) y 1 (F.map y)) = 1 :=
      h2.trans (Pi.single_eq_same y 1)
    rw [Pi.single_eq_of_ne hy, map_zero] at h3
    exact zero_ne_one h3
  have h3 (y : D.Slice) (p : SpinorPair) : F.value y p = p := by
    have h3 := h1 (fun _ => SeibergWitten.imVec p.fst, fun _ => p.snd)
    have h4 : F.form y (SeibergWitten.imVec p.fst) = SeibergWitten.imVec p.fst :=
      congrFun (congrArg Prod.fst h3) y
    have h5 : F.spinor y p.snd = p.snd := congrFun (congrArg Prod.snd h3) y
    have h6 (q : ℍ[ℝ]) : (q.re : ℍ[ℝ]) + SeibergWitten.imQ (SeibergWitten.imVec q) = q := by
      ext <;> simp [SeibergWitten.imVec, SeibergWitten.imQ_re, SeibergWitten.imQ_imI,
        SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
    rw [value_apply, h4, h5, h6]
    rfl
  refine Completion.induction_on s (isClosed_eq (by fun_prop) (by fun_prop)) fun s => ?_
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective s
  exact sectionIso_coe h hF fun y => by rw [h2, h3]

variable {D D' : SliceDatum} {a : D.Slice → Fin 3 → ℝ} {a' : D'.Slice → Fin 3 → ℝ}
  {hq : IsTame D.isLocalFrameOn D.field fun _ => (a, 0)}
  {hq' : IsTame D'.isLocalFrameOn D'.field fun _ => (a', 0)} {F : PairIso D.Slice D'.Slice}
  (h : F.CarriesGradient D.isLocalFrameOn D.field (fun _ => (a, 0)) D'.isLocalFrameOn D'.field
    fun _ => (a', 0))
  (hF : IsIsometry (D := D.perturb hq) (D' := D'.perturb hq') F)

/-- **The equations at limits** of monopoles correspond to each other. -/
theorem takesOperator_of_isLimitAt {z : MonopoleFloer.Field D.Slice} {x : D.Limit} {x' : D'.Limit}
    (hx : D.IsLimitAt a z x) (hx' : D'.IsLimitAt a' (F.pair z) x') {β : D.ZeroTerm}
    {β' : D'.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
    (hβ' : (D'.line (.const ℝ β')).IsInvertible) :
    TakesOperator (-D.green β) (-D'.green β')
      (sectionIso (D := D.perturb hq) (D' := D'.perturb hq') h hF).toContinuousLinearEquiv
      (β - x.term) (β' - x'.term) := by
  obtain ⟨_, hz, t, ht, rfl⟩ := hx
  obtain ⟨_, hz', t', ht', rfl⟩ := hx'
  have h1 : SliceDatum.Limit.term (D := D) (.inl t) = (D.perturb hq).limitTerm hz :=
    congrArg Prod.snd ht
  have h2 : SliceDatum.Limit.term (D := D') (.inl t') = (D'.perturb hq').limitTerm hz' :=
    congrArg Prod.snd ht'
  rw [h1, h2]
  obtain ⟨h3, h4⟩ := hasCommutator_sectionIso (D := D.perturb hq) (D' := D'.perturb hq') h hF hz hβ
    hβ'
  exact ⟨hasCommutator_neg h3, hasCommutator_neg h4⟩

end FurtherProofs.MonopoleKnot.PairIso
