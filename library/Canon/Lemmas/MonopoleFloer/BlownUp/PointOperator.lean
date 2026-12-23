/-
The operators of all points of the blow-up, up to the free operator.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.SpinorOperator

/-!
# Operators of points of the blow-up

The operator that orients a point of the blow-up is a term of order zero minus the free operator,
for the points of the boundary as well.

## Main definitions

* `MonopoleFloer.blownOperator hn hq hc M N`: the operator of the point `c` on sections.
* `MonopoleFloer.blownTerm hn hq hc M N`: its terms of order zero.

## Main results

* `MonopoleFloer.extendedSection_extendedHessian_eq`: the operator is that of the point.
* `MonopoleFloer.blownOperator_eq`: it is the sum of the terms of order zero and minus the free
  operator.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot Module UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul imQ)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

/-- The identity of operators behind `blownOperator_eq`. -/
private theorem blownOperator_algebra {A : Type*} [Ring A] [Algebra ℝ A]
    {P Q T S B O D D' D'' G : A} {r l : ℝ} (hP : P * P = P) (hQ : Q * P = Q)
    (hS : S = 1 + (r - 1) • P + (1 - r) • Q) :
    (1 - P) * ((B - T) * S + O) + P * (D - T + D' + D'') - l • (P - Q) +
        (r - 1) • (G + Q * (P * (D - T + D' + D'')) - (2 * l) • Q) =
      (1 - P) * (B * S + O) + (r - 1) • ((1 - P) * (P * T - T * P + T * Q)) +
        P * (D + D' + D'') + l • (Q - P) +
          (r - 1) • (G + Q * (D + D' + D'') - Q * T - (l + l) • Q) - T := by
  have h1 : (1 - P) * ((B - T) * S + O) = (1 - P) * (B * S + O) - (1 - P) * (T * S) := by
    noncomm_ring
  have h2 (X : A) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
  have h3 (X : A) : Q * (P * X) = Q * X := by rw [← mul_assoc, hQ]
  rw [h1, h3, hS]
  simp only [mul_add, mul_sub, sub_mul, one_mul, mul_one, mul_smul_comm, h2]
  module

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {c : BlownUp Y}

/-- The spinor part has no other components. -/
theorem fst_spinorPart (v : FrameFields e.isFrame SpinorPair) (y : Y) :
    (spinorPart e v y).fst = 0 := by
  rw [spinorPart, fieldMul_apply]
  rfl

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hq : IsSmoothMap q)
  (hc : IsConfiguration e.toFun c)
  (M : FrameFields e.isFrame SpinorPair → End ℝ (FrameFields e.isFrame SpinorPair))
  (N : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair →
    End ℝ (FrameFields e.isFrame SpinorPair))

/-- The operator of a point of the blow-up, for the means `M` of the derivatives of the perturbation
and their derivatives `N`. -/
def blownOperator : End ℝ (FrameFields e.isFrame SpinorPair) :=
  let f := spinorField e hc.1.2
  let g := spinorOperator hn M hc.1 f
  let Q := (innerₛₗ ℝ f).smulRight f
  (1 - spinorPart e) * (sliceOperator hn hq (isSmoothField_blowDown hc.1) *
    stretch e f c.radius + orbitTerm hn hc) + diracTerm hn M N hc.1 -
      ⟪f, g⟫ • (spinorPart e - Q) + (c.radius - 1) •
        ((innerₛₗ ℝ g).smulRight f + Q * diracTerm hn M N hc.1 - (2 * ⟪f, g⟫) • Q)

/-- The terms of order zero in the operator of a point of the blow-up. -/
def blownTerm : End ℝ (FrameFields e.isFrame SpinorPair) :=
  let f := spinorField e hc.1.2
  let g := spinorOperator hn M hc.1 f
  let x := pairSection e.isFrame (isSmoothField_blowDown hc.1)
  let P := spinorPart e
  let T := freeOperator (he := e.isFrame) hn
  let S := stretch e f c.radius
  let Q := (innerₛₗ ℝ f).smulRight f
  let D := pairTerm hn isSmoothMap_zero (pairSection e.isFrame hc.1) +
    N x f * (fieldMul e (contMDiff_const (c := pairValue)) * S) + M x * P
  (1 - P) * (pairTerm hn hq x * S + orbitTerm hn hc) +
    (c.radius - 1) • ((1 - P) * (P * T - T * P + (innerₛₗ ℝ f).smulRight (T f))) + P * D +
      ⟪f, g⟫ • (Q - P) + (c.radius - 1) • ((innerₛₗ ℝ g).smulRight f + Q * D -
        (innerₛₗ ℝ (T f)).smulRight f - (⟪f, g⟫ + ⟪f, g⟫) • Q)

variable {hn} in
/-- **The operator of a point is minus the free operator up to terms of order zero.** -/
theorem blownOperator_eq (hT : (freeOperator (he := e.isFrame) hn).IsSymmetric) :
    blownOperator hn hq hc M N = blownTerm hn hq hc M N - freeOperator hn := by
  have hs {p : Field Y → Field Y} (hp : IsSmoothMap p) {z : Field Y} (hz : IsSmoothField z) :
      sliceOperator hn hp hz = pairTerm hn hp (pairSection e.isFrame hz) - freeOperator hn := by
    rw [← neg_inj, neg_sub, freeOperator_sub_pairTerm]
  set T := freeOperator (he := e.isFrame) hn
  set f := spinorField e hc.1.2 with hf
  set P := spinorPart e
  have hPP : P * P = P := LinearMap.ext fun v => FrameFields.ext' (funext fun y => by
    simp only [P, spinorPart, Module.End.mul_apply, fieldMul_apply]
    rfl)
  have hfP : P f = f := FrameFields.ext' (spinorPart_eq (w := (0, 0, c.spinor)) rfl)
  have hQP : (innerₛₗ ℝ f).smulRight f * P = (innerₛₗ ℝ f).smulRight f := LinearMap.ext fun v => by
    simp only [Module.End.mul_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply]
    rw [← isSymmetric_spinorPart, hfP]
  have hQT : (innerₛₗ ℝ f).smulRight f * T = (innerₛₗ ℝ (T f)).smulRight f := by
    ext1 v
    simp only [Module.End.mul_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply]
    rw [hT]
  have hTQ : T * (innerₛₗ ℝ f).smulRight f = (innerₛₗ ℝ f).smulRight (T f) := by
    ext1 v
    simp only [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul]
  have h2 := blownOperator_algebra (T := T)
    (B := pairTerm hn hq (pairSection e.isFrame (isSmoothField_blowDown hc.1)))
    (S := stretch e f c.radius) (O := orbitTerm hn hc)
    (G := (innerₛₗ ℝ (spinorOperator hn M hc.1 f)).smulRight f)
    (l := ⟪f, spinorOperator hn M hc.1 f⟫) (r := c.radius)
    (D := pairTerm hn isSmoothMap_zero (pairSection e.isFrame hc.1))
    (D' := N (pairSection e.isFrame (isSmoothField_blowDown hc.1)) f *
      (fieldMul e (contMDiff_const (c := pairValue)) * stretch e f c.radius))
    (D'' := M (pairSection e.isFrame (isSmoothField_blowDown hc.1)) * P) hPP hQP rfl
  rw [hTQ, hQT] at h2
  refine Eq.trans ?_ h2
  simp only [blownOperator, diracTerm, hs]
  rfl

variable [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {T : End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T} (h : IsJetScale hT)
  {M : FrameFields e.isFrame SpinorPair → End ℝ (FrameFields e.isFrame SpinorPair)}
  {N N' : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair →
    End ℝ (FrameFields e.isFrame SpinorPair)} (hq : IsTame e.isFrame u q)
  (hM : IsMeanTerm hT (spinorPart e) (sectionMap hq.isSmoothMap) M N N')

include hu hu0 h hM

/-- **The operator of any point of the blow-up** on sections. -/
theorem extendedSection_extendedHessian_eq {w : Extended Y}
    {v : FrameFields e.isFrame SpinorPair} (hv : extendedSection w = ⇑v) :
    extendedSection (extendedHessian e.isFrame u q c w) =
      ⇑(blownOperator hn hq.isSmoothMap hc M N v) := by
  have hw : IsSmoothExtended w := by
    rw [← extendedSection.symm_apply_apply w, hv]
    exact isSmoothExtended_symm v.contMDiff
  set τ := toTangent e.toFun c w.2 with hτ
  set f := spinorField e hc.1.2 with hf
  set g := spinorOperator hn M hc.1 f
  have hg : ⇑g = extendedSection (0, 0, spinorGradient e.isFrame u q c) :=
    extendedSection_spinorGradient h hq hM hu0 hn hc.1
  set D := diracTerm hn M N hc.1 v with hD
  have hA : Continuous fun y => (D y).snd :=
    ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp D.contMDiff).continuous
  have h1 := extendedHessian_eq hu hu0 hq hc hw hA
    (hasDerivAt_diracTerm h hq hM hu0 hn hc hv.symm) fun y => by abel
  have hgs := contMDiff_spinorGradient_point hu hu0 hq hc.1
  have h4 {ψ : Y → ℍ[ℝ]} (h : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
      (v : FrameFields e.isFrame SpinorPair) :
      ∫ z, ⟪ψ z, (v z).snd⟫ ∂frameVolume e.toFun = ⟪spinorField e h, v⟫ :=
    (inner_tripleField (e := e) ⟨contMDiff_const, contMDiff_const, h⟩ v).symm
  have hg' : g = spinorField e hgs := FrameFields.ext' hg
  have hvs (z : Y) : w.2.2 z = (v z).snd := congrArg WithLp.snd (congrFun hv z)
  simp only [hvs, h4 hc.1.2, h4 hgs, ← hg', rate_eq_inner hc.1.2 hg] at h1
  set X := sliceOperator hn hq.isSmoothMap (isSmoothField_blowDown hc.1) (stretch e f c.radius v) +
    orbitTerm hn hc v with hX
  have h5 : blownOperator hn hq.isSmoothMap hc M N v =
      X - spinorPart e X + D - ⟪f, g⟫ • (spinorPart e v - ⟪f, v⟫ • f) +
        (c.radius - 1) • (⟪g, v⟫ • f + ⟪f, D⟫ • f - (2 * ⟪f, g⟫) • ⟪f, v⟫ • f) := rfl
  have ht : τ.2.1 = ⟪f, v⟫ := by
    rw [← h4 hc.1.2]
    simp only [τ, toTangent, hvs]
  have hη (y : Y) : τ.2.2 y = (v y).snd - ⟪f, v⟫ • c.spinor y := by
    rw [← ht, ← hvs]
    rfl
  have hL : ⇑(sliceOperator hn hq.isSmoothMap (isSmoothField_blowDown hc.1)
      (stretch e f c.radius v)) =
        extendedSection (pairHessian e.isFrame u q c.blowDown (spread e.toFun c w)) := by
    have h6 := extendedSection_spread (e := e) ⟨contMDiff_const, contMDiff_const, hc.1.2⟩ hw
    rw [show tripleField e hw = v from FrameFields.ext' hv] at h6
    rw [coe_sliceOperator]
    refine congrArg (fun w => extendedSection (pairHessian e.isFrame u q c.blowDown w)) ?_
    exact (congrArg extendedSection.symm h6.symm).trans (LinearEquiv.symm_apply_apply _ _)
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
  have hf1 (y : Y) : (f y).fst = 0 := by
    simp only [f, spinorField, tripleField, FrameFields.coe_mk, extendedSection_apply]
    simp [h0]
  have hf2 (y : Y) : (f y).snd = c.spinor y := rfl
  have hD0 (y : Y) : (D y).fst = 0 := fst_spinorPart _ y
  set k := ∫ z, ⟪spinorSMul (direction e.isFrame u z) Complex.I (c.spinor z), (v z).snd⟫
    ∂frameVolume e.toFun with hk
  have hO (y : Y) : orbitTerm hn hc v y =
      k • extendedSection ((fun y => ‖c.spinor y‖ ^ 2, 0) : Extended Y) y := by
    rw [hk, h4 (contMDiff_spinorSMul (he := e.isFrame) (u := u) hn
      (contMDiff_const (c := Complex.I)) hc.1.2)]
    rfl
  rw [h1, h5]
  simp only [← hτ, ht, hη]
  funext y
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · change (extendedSection _ y).fst = WithLp.fst _
    simp only [FrameFields.coe_add, FrameFields.coe_sub, FrameFields.coe_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, WithLp.add_fst, WithLp.sub_fst, WithLp.smul_fst, hf1, hD0,
      fst_spinorPart, hX, hL, hO, extendedSection_apply]
    simp only [Prod.fst_zero, Pi.zero_apply, h0, smul_zero, zero_sub, sub_zero, add_zero,
      mul_comm _ k, Quaternion.coe_add, Quaternion.coe_mul, Quaternion.coe_mul_eq_smul, smul_neg,
      WithLp.toLp_fst]
    abel
  · change (extendedSection _ y).snd = WithLp.snd _
    simp only [FrameFields.coe_add, FrameFields.coe_sub, FrameFields.coe_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, WithLp.add_snd, WithLp.sub_snd, WithLp.smul_snd, hf2,
      snd_spinorPart]
    change (D y).snd - ⟪f, g⟫ • ((v y).snd - ⟪f, v⟫ • c.spinor y) + ((c.radius - 1) *
      (⟪g, v⟫ + ⟪f, D⟫ - 2 * ⟪f, g⟫ * ⟪f, v⟫)) • c.spinor y = _
    module

end MonopoleFloer
