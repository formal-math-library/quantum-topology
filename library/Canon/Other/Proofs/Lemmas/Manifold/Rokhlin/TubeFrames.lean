import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SurgeryPieces
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveProduct

/-!
# The frame of a new solid torus along a longitude

Read in space, the frame of a new solid torus along the circle of its disc is that of the tube
along a longitude after one more turn, so its parity is the framing of the tube.

## Main results

* `Canon.Link.IsSurgeryGluing.matrixParity_longitude`
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology Real

namespace Canon

open SpinBall (PosMatrix rowVector matrixParity)
open Skein.FrameParity (E3)
open UnknotTube (splitEquiv)

lemma exists_exp_two_pi_eq (z : Circle) : ∃ t : ℝ, Circle.exp (2 * π * t) = z := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  exact ⟨θ / (2 * π), by field_simp⟩

lemma re_unitPoint (t : ℝ) : (unitPoint t).re = Real.cos (2 * π * t) := by
  rw [unitPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

lemma im_unitPoint (t : ℝ) : (unitPoint t).im = Real.sin (2 * π * t) := by
  rw [unitPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

namespace Link

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3}

/-- Along the core the frame that turns once in the plane across a vector round the tube has
the parity of the framing. -/
theorem HasTubeFramings.parity_coreFrame {f : Fin L.numComponents → ℤ}
    (hfr : L.HasTubeFramings τ f) (i : Fin L.numComponents) (a b : C(Circle, E3))
    (h : ∀ z, LinearIndependent ℝ ![a z, b z])
    (ha : ∀ t, a (Circle.exp (2 * π * t)) = fderiv ℝ (τ i) (t, 0) (0, Complex.I))
    (hb : ∀ t, b (Circle.exp (2 * π * t)) =
      Real.cos (2 * π * t) • fderiv ℝ (τ i) (t, 0) (0, 1) -
        Real.sin (2 * π * t) • fderiv ℝ (τ i) (t, 0) (1, 0)) :
    SpinBall.parity (loopHomologyClass (spacePairMap a b h)) = (f i : ZMod 2) := by
  have hτ := hfr.1
  have hD : Continuous fun t : ℝ => fderiv ℝ (τ i) (t, 0) :=
    ((hτ.smooth i).continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
  have hper : ∀ v, Periodic (fun t => fderiv ℝ (τ i) (t, 0) v) 1 := fun v t => by
    show fderiv ℝ (τ i) (t + 1, 0) v = fderiv ℝ (τ i) (t, 0) v
    rw [hτ.fderiv_add_one]
  obtain ⟨N, hN⟩ := exists_circleMap_of_periodic (hD.clm_apply
    (continuous_const (y := ((0 : ℝ), Complex.I)))) (hper _)
  obtain ⟨P, hP⟩ := exists_circleMap_of_periodic (hD.clm_apply
    (continuous_const (y := ((0 : ℝ), (1 : ℂ))))) (hper _)
  obtain ⟨T, hT⟩ := exists_circleMap_of_periodic (hD.clm_apply
    (continuous_const (y := ((1 : ℝ), (0 : ℂ))))) (hper _)
  let a2 : C(Circle × Circle, E3) := ⟨fun q => N q.1, by fun_prop⟩
  let b2 : C(Circle × Circle, E3) :=
    ⟨fun q => (q.2 : ℂ).re • P q.1 - (q.2 : ℂ).im • T q.1, by fun_prop⟩
  have h2 : ∀ q, LinearIndependent ℝ ![a2 q, b2 q] := fun ⟨w, z⟩ => by
    show LinearIndependent ℝ ![N w, (z : ℂ).re • P w - (z : ℂ).im • T w]
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq w
    rw [hN, hP, hT, ← map_smul, ← map_smul, ← map_sub]
    refine linearIndependent_pair_map _ (hτ.deriv_bijective i _).1 ?_
    rw [show (z : ℂ).re • ((0 : ℝ), (1 : ℂ)) - (z : ℂ).im • ((1 : ℝ), (0 : ℂ)) =
      (-(z : ℂ).im, ((z : ℂ).re : ℂ)) from Prod.ext (by simp) (by simp)]
    refine linearIndependent_coords fun p q e1 e2 e3 => ?_
    simp at e1 e2 e3
    refine ⟨e3, by_contra fun hq => z.coe_ne_zero (Complex.ext ?_ ?_)⟩
    · simpa [hq, e3] using e2
    · simpa [hq] using e1
  let G := spacePairMap a2 b2 h2
  have hid : spacePairMap a b h = G.comp ((ContinuousMap.id _).prodMk (ContinuousMap.id _)) := by
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    show SpinBall.framePair 1 (spaceQuaternion (a z)) (spaceQuaternion (b z)) =
      SpinBall.framePair 1 (spaceQuaternion (N z))
        (spaceQuaternion ((z : ℂ).re • P z - (z : ℂ).im • T z))
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    rw [ha, hb, hN, hP, hT, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  rw [hid, ← closedCurveClass_eq_loopHomologyClass, closedCurveClass_comp_prodMk, map_add,
    closedCurveClass_eq_loopHomologyClass, closedCurveClass_eq_loopHomologyClass]
  -- along the core
  have h01 : ∀ z, LinearIndependent ℝ ![P z, T z] := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    rw [hP, hT]
    refine linearIndependent_pair_map _ (hτ.deriv_bijective i _).1
      (linearIndependent_coords fun p q e1 e2 e3 => ?_)
    simp at e1 e2
    exact ⟨e2, e1⟩
  have hNP : ∀ z, LinearIndependent ℝ ![N z, P z] := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    rw [hN, hP]
    refine linearIndependent_pair_map _ (hτ.deriv_bijective i _).1
      (linearIndependent_coords fun p q e1 e2 e3 => ?_)
    simp at e2 e3
    exact ⟨e3, e2⟩
  let x : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y => (y.2, 0), by fun_prop⟩
  let p : C(unitInterval × ℝ, ℝ × ℂ) :=
    ⟨fun y => (0, ⟨(y.1 : ℝ), 1 - (y.1 : ℝ)⟩), by simp only [Complex.mk_eq_add_mul_I]; fun_prop⟩
  let q : C(unitInterval × ℝ, ℝ × ℂ) :=
    ⟨fun y => ((y.1 : ℝ), ((1 - (y.1 : ℝ) : ℝ) : ℂ)), by fun_prop⟩
  obtain ⟨A, B, hA, hB, hAp, hBp, hAB⟩ := hτ.exists_tubeFamily i x p q
    (fun s t => by simp [x, hτ.fderiv_add_one]) (fun s t => by simp [p]) (fun s t => by simp [q])
    fun y => by
      refine linearIndependent_coords fun s t e1 e2 e3 => ?_
      simp at e1 e2 e3
      rcases eq_or_ne y.1 0 with h0 | h0
      · simp [h0] at e2 e3
        exact ⟨e3, e2⟩
      · have ht : t = 0 := e1.resolve_right h0
        simp [ht, h0] at e2
        exact ⟨e2, ht⟩
  have hfirst : SpinBall.parity (loopHomologyClass (spacePairMap N P hNP)) =
      1 + (f i : ZMod 2) := by
    rw [frameParity_eq_of_periodic_family hNP h01 A B hAp hBp hAB
      (fun t => by simp [hA, hB, hN, hP, x, p, q]
                   constructor)
      fun t => by simp [hA, hB, hP, hT, x, p, q]
                  congr 2]
    refine ((hτ.framedKnot i).parity_frame_eq rfl ⟨0, Nat.one_pos⟩ P T h01 (fun t => hP t)
      fun t => ?_).trans ?_
    · rw [hT]
      have h1 := ((hτ.smooth i).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
      rw [show (τ i ∘ fun y => (id y, (0 : ℂ))) = L.curve i from funext (hτ.core i)] at h1
      exact h1.deriv.symm
    · rw [(hτ.framedKnot i).framingNumber_eq_of_hasPushOffLinking _ (hfr.hasPushOffLinking i)]
  have hsecond : SpinBall.parity (loopHomologyClass
      (G.comp ((ContinuousMap.const _ (1 : Circle)).prodMk (ContinuousMap.id Circle)))) = 1 := by
    let b' : C(Circle, E3) := ⟨fun z => (z : ℂ).re • P 1 + (z : ℂ).im • (-T 1), by fun_prop⟩
    have h' : ∀ z, LinearIndependent ℝ ![(ContinuousMap.const Circle (N 1)) z, b' z] := fun z => by
      have := h2 (1, z)
      simpa [a2, b2, b', sub_eq_add_neg] using this
    refine Eq.trans (congrArg _ (congrArg loopHomologyClass ?_))
      ((frameParity_loopHomologyClass _ _ h' (ContinuousMap.id Circle)).symm.trans
        (frameParity_eq_one_of_linear _ b' (fun _ => rfl) (fun _ => rfl) h'))
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    show SpinBall.framePair 1 (spaceQuaternion (N 1))
        (spaceQuaternion ((z : ℂ).re • P 1 - (z : ℂ).im • T 1)) =
      SpinBall.framePair 1 (spaceQuaternion (N 1))
        (spaceQuaternion ((z : ℂ).re • P 1 + (z : ℂ).im • (-T 1)))
    rw [smul_neg, sub_eq_add_neg]
  have hfirst' : G.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (1 : Circle))) =
      spacePairMap N P hNP := ContinuousMap.ext fun z => Subtype.ext (by
    show SpinBall.framePair 1 (spaceQuaternion (N z))
        (spaceQuaternion (((1 : Circle) : ℂ).re • P z - ((1 : Circle) : ℂ).im • T z)) =
      SpinBall.framePair 1 (spaceQuaternion (N z)) (spaceQuaternion (P z))
    simp)
  simp only [ContinuousMap.id_apply] at *
  rw [hfirst', hfirst, hsecond, add_comm (1 : ZMod 2), add_assoc,
    show (1 : ZMod 2) + 1 = 0 by decide, add_zero]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

namespace IsSurgeryGluing

variable (g : L.IsSurgeryGluing o τ ψ σ)

include g in
/-- Curves in space and in a solid torus that the gluing identifies have equal carried
velocities. -/
theorem differential_eq_of_curves (i : Fin L.numComponents) {γ : ℝ → E3} {k : ℝ → ℝ × ℂ} {t : ℝ}
    {γ' : E3} {k' : ℝ × ℂ} (hγt : γ t ∉ L.image) (hγ : HasDerivAt γ γ' t) (hk : HasDerivAt k k' t)
    (he : ∀ᶠ x in 𝓝 t, ψ (toSphereThree (γ x)) = σ i (k x)) :
    differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (γ t) γ' =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (k t) k' := by
  have hf' : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (γ t) :=
    (g.isLocalDiffeomorphAt_exterior hγt).contMDiffAt.mdifferentiableAt (by simp)
  have hs' : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (k t) :=
    (g.solid_localDiffeomorph i _).contMDiffAt.mdifferentiableAt (by simp)
  have h1 := (hf'.hasMFDerivAt.comp t hγ.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
    (f₁ := σ i ∘ k) (he.mono fun x hx => hx.symm)
  have h2 := hasMFDerivAt_unique (hs'.hasMFDerivAt.comp t hk.hasFDerivAt.hasMFDerivAt) h1
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (k t) ((1 : ℝ) • k') =
      mfderiv (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (γ t) ((1 : ℝ) • γ') :=
    congrArg (fun D => D (1 : ℝ)) h2
  simp only [one_smul] at h3
  exact h3.symm

/-- The parity of the frame of a new solid torus, read in space along the circle of a disc, is the
framing of its tube. -/
theorem matrixParity_longitude {f : Fin L.numComponents → ℤ} (hfr : L.HasTubeFramings τ f)
    (i : Fin L.numComponents) {r : ℝ} (hr : 0 < r) (c : C(Circle, ↥L.complement))
    (hc : ∀ t, (c (Circle.exp (2 * π * t))).1 = τ i (t, (r : ℂ)))
    (e : C(Circle, PositiveFrames o 3))
    (he0 : ∀ t, (e (Circle.exp (2 * π * t))).1 0 = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i)
      ⟨(0, (r : ℂ) * unitPoint t), (1, 0)⟩)
    (he1 : ∀ t, (e (Circle.exp (2 * π * t))).1 1 = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i)
      ⟨(0, (r : ℂ) * unitPoint t), (0, 1)⟩)
    (hfoot : ∀ z, PositiveFrames.foot o 3 ((g.exteriorFrame.comp c) z) =
      PositiveFrames.foot o 3 (e z)) :
    matrixParity (closedCurveClass (PositiveFrames.ratioMap (g.exteriorFrame.comp c) e hfoot)) =
      (f i : ZMod 2) := by
  have hτ := hfr.1
  set R := PositiveFrames.ratioMap (g.exteriorFrame.comp c) e hfoot with hR
  let a : C(Circle, E3) :=
    ⟨fun z => rowVector (R z).1 0, (SpinBall.continuous_rowVector 0).comp (by fun_prop)⟩
  let b : C(Circle, E3) :=
    ⟨fun z => rowVector (R z).1 1, (SpinBall.continuous_rowVector 1).comp (by fun_prop)⟩
  have h : ∀ z, LinearIndependent ℝ ![a z, b z] := fun z =>
    SpinBall.linearIndependent_rowVector (R z).2.ne'
  have hnot : ∀ t (z : ℂ), z ≠ 0 → τ i (t, z) ∉ L.image := fun t z hz =>
    hτ.apply_notMem_image t hz
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hu0 : unitPoint 0 = 1 := by simp [unitPoint]
  have hpt : ∀ t, ψ (toSphereThree (τ i (t, (r : ℂ)))) =
      σ i (0, (r : ℂ) * unitPoint t) := fun t => by
    rw [g.gluing i 0 t r hr, hu0, mul_one]
  have hrad : ∀ (s : ℝ) (w : ℂ), HasDerivAt (fun x : ℝ => (x : ℂ) * w) w s := fun s w => by
    simpa using (hasDerivAt_id s).ofReal_comp.mul_const w
  have hda : ∀ t, a (Circle.exp (2 * π * t)) =
      fderiv ℝ (τ i) (t, (r : ℂ)) (0, (r : ℂ) * (2 * π * Complex.I)) := fun t => by
    have hd : HasDerivAt (fun x : ℝ => τ i (t, (r : ℂ) * unitPoint x))
        (fderiv ℝ (τ i) (t, (r : ℂ)) (0, (r : ℂ) * (2 * π * Complex.I))) 0 := by
      refine ((hτ.smooth i).differentiable (by simp) (t, (r : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq
        0 ((hasDerivAt_const 0 t).prodMk ?_) (by simp [hu0])
      simpa [hu0] using (hasDerivAt_unitPoint 0).const_mul (r : ℂ)
    have key := g.differential_eq_of_curves i (γ := fun x => τ i (t, (r : ℂ) * unitPoint x))
      (k := fun x : ℝ => (x, (r : ℂ) * unitPoint t)) (t := 0)
      (hnot _ _ (mul_ne_zero hrne (Circle.coe_ne_zero _))) hd
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 _))
      (Filter.Eventually.of_forall fun x => (g.gluing i x t r hr).symm)
    simp only [hu0, mul_one] at key
    refine g.rowVector_ratio_exteriorFrame _ (e _) (hfoot _)
      ((he0 t).trans (TotalSpace.ext ?_ (heq_of_eq ?_)))
    · show σ i (0, _) = ψ (toSphereThree (c _).1)
      rw [hc]
      exact (hpt t).symm
    · show differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) _ _ =
        differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (c _).1 _
      rw [hc]
      exact key.symm
  have hdb : ∀ t, b (Circle.exp (2 * π * t)) =
      Real.cos (2 * π * t) • fderiv ℝ (τ i) (t, (r : ℂ)) (0, 1) -
        (Real.sin (2 * π * t) / (2 * π * r)) • fderiv ℝ (τ i) (t, (r : ℂ)) (1, 0) := fun t => by
    have hd1 : HasDerivAt (fun x : ℝ => τ i (t, (x : ℂ)))
        (fderiv ℝ (τ i) (t, (r : ℂ)) (0, 1)) r :=
      ((hτ.smooth i).differentiable (by simp) (t, (r : ℂ))).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_const r t).prodMk (hasDerivAt_id r).ofReal_comp)
    have key1 := g.differential_eq_of_curves i (γ := fun x : ℝ => τ i (t, (x : ℂ)))
      (k := fun x : ℝ => ((0 : ℝ), (x : ℂ) * unitPoint t)) (t := r) (hnot _ _ hrne) hd1
      ((hasDerivAt_const r (0 : ℝ)).prodMk (hrad r _))
      ((eventually_gt_nhds hr).mono fun x hx => by
        show ψ (toSphereThree (τ i (t, (x : ℂ)))) = σ i (0, (x : ℂ) * unitPoint t)
        rw [g.gluing i 0 t x hx, hu0, mul_one])
    have hd2 : HasDerivAt (fun x : ℝ => τ i (x, (r : ℂ)))
        (fderiv ℝ (τ i) (t, (r : ℂ)) (1, 0)) t :=
      ((hτ.smooth i).differentiable (by simp) (t, (r : ℂ))).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))
    have key2 := g.differential_eq_of_curves i (γ := fun x : ℝ => τ i (x, (r : ℂ)))
      (k := fun x : ℝ => ((0 : ℝ), (r : ℂ) * unitPoint x)) (t := t) (hnot _ _ hrne) hd2
      ((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_unitPoint t).const_mul (r : ℂ)))
      (Filter.Eventually.of_forall hpt)
    refine g.rowVector_ratio_exteriorFrame _ (e _) (hfoot _)
      ((he1 t).trans (TotalSpace.ext ?_ (heq_of_eq ?_)))
    · show σ i (0, _) = ψ (toSphereThree (c _).1)
      rw [hc]
      exact (hpt t).symm
    · show differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) _ _ =
        differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (c _).1 _
      rw [hc]
      let S : ℝ × ℂ →L[ℝ] E3 :=
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (0, (r : ℂ) * unitPoint t)
      let D : E3 →L[ℝ] E3 :=
        differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (τ i (t, (r : ℂ)))
      have k1 : D (fderiv ℝ (τ i) (t, (r : ℂ)) (0, 1)) = S (0, unitPoint t) := key1
      have k2 : D (fderiv ℝ (τ i) (t, (r : ℂ)) (1, 0)) =
          S (0, (r : ℂ) * (2 * π * Complex.I * unitPoint t)) := key2
      show S (0, 1) = D _
      rw [map_sub, map_smul, map_smul, k1, k2, ← map_smul, ← map_smul, ← map_sub]
      refine congrArg S (Prod.ext (by simp) ?_)
      have hn := Real.cos_sq_add_sin_sq (2 * π * t)
      simp only [Prod.snd_sub, Prod.smul_snd]
      apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, Complex.one_re, Complex.one_im, re_unitPoint, im_unitPoint, smul_eq_mul,
          Complex.re_ofNat, Complex.im_ofNat] <;> field_simp <;>
        first | linear_combination -(π * r * 2) * hn | linear_combination -hn | ring
  rw [matrixParity, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
    closedCurveClass_eq_loopHomologyClass]
  show SpinBall.parity (loopHomologyClass (spacePairMap a b h)) = _
  -- move to the core
  let x : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y => (y.2, (((1 - (y.1 : ℝ)) * r : ℝ) : ℂ)), by
    fun_prop⟩
  let p : C(unitInterval × ℝ, ℝ × ℂ) :=
    ⟨fun y => (0, (((1 - (y.1 : ℝ)) * (2 * π * r) + y.1 : ℝ) : ℂ) * Complex.I), by fun_prop⟩
  let q : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y =>
    (-(Real.sin (2 * π * y.2) * ((1 - (y.1 : ℝ)) / (2 * π * r) + y.1)),
      (Real.cos (2 * π * y.2) : ℂ)), by fun_prop⟩
  have hpos : ∀ s : unitInterval, 0 < (1 - (s : ℝ)) * (2 * π * r) + s ∧
      0 < (1 - (s : ℝ)) / (2 * π * r) + s := fun s => by
    have hs := s.2.1
    have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.2 s.2.2
    have : 0 < 2 * π * r := by positivity
    rcases hs.eq_or_lt with h | h
    · rw [← h]; constructor <;> simp <;> positivity
    · constructor <;> positivity
  obtain ⟨A, B, hA, hB, hAp, hBp, hAB⟩ := hτ.exists_tubeFamily i x p q
    (fun s t => by simp [x, hτ.fderiv_add_one]) (fun s t => by simp [p])
    (fun s t => by simp [q, mul_add, -Complex.ofReal_cos]) fun y => by
      refine linearIndependent_coords fun s t e1 e2 e3 => ?_
      obtain ⟨h1, h2⟩ := hpos y.1
      simp [-Complex.ofReal_cos] at e1 e2 e3
      have hs : s = 0 := e3.resolve_right h1.ne'
      refine ⟨hs, by_contra fun ht => ?_⟩
      simp [ht, -Complex.ofReal_cos] at e2
      have hsin : Real.sin (2 * π * y.2) = 0 :=
        (e1.resolve_left ht).resolve_right h2.ne'
      have := Real.cos_sq_add_sin_sq (2 * π * y.2)
      rw [e2, hsin] at this
      norm_num at this
  have hD : Continuous fun t : ℝ => fderiv ℝ (τ i) (t, 0) :=
    ((hτ.smooth i).continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
  have hA1 : ∀ t, A (1, t) = fderiv ℝ (τ i) (t, 0) (0, Complex.I) := fun t => by
    simp [hA, x, p]
  have hB1 : ∀ t, B (1, t) = Real.cos (2 * π * t) • fderiv ℝ (τ i) (t, 0) (0, 1) -
      Real.sin (2 * π * t) • fderiv ℝ (τ i) (t, 0) (1, 0) := fun t => by
    rw [hB, ← map_smul, ← map_smul, ← map_sub]
    refine congrArg₂ (fun y d => fderiv ℝ (τ i) y d) (by simp [x])
      (Prod.ext (by simp [q]) (by simp [q]))
  obtain ⟨a', ha'⟩ := exists_circleMap_of_periodic
    (A.continuous.comp (continuous_const.prodMk continuous_id)) fun t => hAp 1 t
  obtain ⟨b', hb'⟩ := exists_circleMap_of_periodic
    (B.continuous.comp (continuous_const.prodMk continuous_id)) fun t => hBp 1 t
  have h' : ∀ z, LinearIndependent ℝ ![a' z, b' z] := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    rw [ha', hb']
    exact hAB _
  rw [frameParity_eq_of_periodic_family h h' A B hAp hBp hAB (fun t => ?_)
    fun t => ⟨(ha' t).symm, (hb' t).symm⟩]
  · exact hfr.parity_coreFrame i a' b' h' (fun t => (ha' t).trans (hA1 t))
      fun t => (hb' t).trans (hB1 t)
  · constructor
    · rw [hA, hda]
      refine congrArg₂ (fun y d => fderiv ℝ (τ i) y d) (by simp [x]) (Prod.ext (by simp [p]) ?_)
      simp [p]
      ring
    · rw [hB, hdb, ← map_smul, ← map_smul, ← map_sub]
      refine congrArg₂ (fun y d => fderiv ℝ (τ i) y d) (by simp [x])
        (Prod.ext (by simp [q]; ring) (by simp [q]))

end IsSurgeryGluing

end Link

end Canon

end
