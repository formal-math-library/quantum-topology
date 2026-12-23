/-
The spun disc with all the holes is the double of the standard handlebody.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Transverse
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainProfile
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainPush
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Manifold3.HeegaardSplitting
import Mathlib.LinearAlgebra.Determinant

/-!
# The double of the standard handlebody

The spun disc with all the `g` holes consists of the two halves `b ≥ 0` and `b ≤ 0`, `b` being
the last coordinate.  With `q` the other three coordinates the half `b ≥ 0` is the graph
`b = √(F q)` over the standard handlebody `F ≥ 0`, and `(q, b) ↦ q + ε b ∇F q` is, for small `ε`,
a diffeomorphism of a neighbourhood of this half onto a neighbourhood of the handlebody.  The
reflection `b ↦ -b` carries this half to the other one.

## Main result

* `Manifold3.GenusBound.exists_double_splitting`: a smooth Heegaard splitting of genus `g` of the
  spun disc with all the holes, exchanged by an orientation-reversing involution which fixes the
  surface.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold Manifold.SpunDomain Surface.StandardModel

noncomputable section

namespace Manifold3.GenusBound

/-- The first three coordinates. -/
def qPart : Ambient →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[w.1 0, w.1 1, w.2 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun a w => by ext i; fin_cases i <;> simp }

/-- The last coordinate. -/
def bPart : Ambient →L[ℝ] ℝ :=
  (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane)

/-- The values of the first three coordinates. -/
theorem qPart_apply (w : Ambient) : qPart w = !₂[w.1 0, w.1 1, w.2 0] :=
  rfl

/-- The value of the last coordinate. -/
theorem bPart_apply (w : Ambient) : bPart w = w.2 1 :=
  rfl

/-- The four coordinates determine the point. -/
theorem eq_of_qPart_eq {v w : Ambient} (hq : qPart v = qPart w) (hb : bPart v = bPart w) : v = w :=
    by
  have h := fun i => congrArg (fun u : Space => u i) hq
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i
  · simpa [qPart_apply] using h 0
  · simpa [qPart_apply] using h 1
  · simpa [qPart_apply] using h 2
  · exact hb

/-- Minus the defect of the standard handlebody. -/
def domainFun (g : ℕ) (q : Space) : ℝ :=
  -defect g q

/-- The function of the handlebody is smooth. -/
theorem contDiff_domainFun (g : ℕ) : ContDiff ℝ ∞ (domainFun g) := by
  have h0 : ContDiff ℝ ∞ fun q : Space => q 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ fun q : Space => q 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ ∞ fun q : Space => q 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  unfold domainFun defect profile
  fun_prop

/-- The gradient of the function of the handlebody does not vanish on its surface. -/
theorem gradField_domainFun_ne_zero {g : ℕ} {q : Space} (hq : domainFun g q = 0) :
    gradField (domainFun g) q ≠ 0 := by
  intro h
  have hc : q ∈ carrier g := by
    rw [carrier_eq_zeroSet]
    exact neg_eq_zero.1 hq
  refine fderiv_defect_ne_zero hc (ContinuousLinearMap.ext fun w => ?_)
  have h1 := inner_gradField (domainFun g) q w
  rw [h, inner_zero_left, show domainFun g = fun q => -defect g q from rfl, fderiv_fun_neg] at h1
  simpa using h1.symm

/-- The equation of the spun disc with all the holes. -/
theorem spinFun_eq (g : ℕ) (w : Ambient) :
    spinFun (profileFun g Finset.univ) w = bPart w ^ 2 - domainFun g (qPart w) := by
  simp [spinFun, profileFun_univ, domainFun, defect, qPart_apply, bPart_apply,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
  ring

section Push

variable {g : ℕ}

/-- The equation at a point of the spun disc. -/
theorem bPart_sq_val (x : (isDefining_profileFun g Finset.univ).Carrier) :
    bPart ((isDefining_profileFun g Finset.univ).val x) ^ 2 = domainFun g (qPart
        ((isDefining_profileFun g Finset.univ).val x)) := by
  have h := (isDefining_profileFun g Finset.univ).spinFun_val x
  rw [spinFun_eq] at h
  linarith

/-- The differential of the equation. -/
theorem tangent_equation (x : (isDefining_profileFun g Finset.univ).Carrier) (v : TangentSpace (𝓡
    3) x) :
    2 * bPart ((isDefining_profileFun g Finset.univ).val x) * bPart (mfderiv (𝓡 3) 𝓘(ℝ, Ambient)
        (isDefining_profileFun g Finset.univ).val x v) =
      inner ℝ (gradField (domainFun g) (qPart ((isDefining_profileFun g Finset.univ).val x)))
        (qPart (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) (isDefining_profileFun g Finset.univ).val x v)) := by
  have h := (isDefining_profileFun g Finset.univ).fderiv_spinFun_mfderiv_val x v
  have hd : HasFDerivAt (fun w : Ambient => bPart w ^ 2 - domainFun g (qPart w)) _
      ((isDefining_profileFun g Finset.univ).val x) :=
    (bPart.hasFDerivAt.pow 2).sub ((((contDiff_domainFun g).differentiable (by simp)) _).hasFDerivAt
      |>.comp _ qPart.hasFDerivAt)
  have hW : ∀ W : Ambient, fderiv ℝ (spinFun (profileFun g Finset.univ)) ((isDefining_profileFun g
      Finset.univ).val x) W =
      2 * bPart ((isDefining_profileFun g Finset.univ).val x) * bPart W -
        fderiv ℝ (domainFun g) (qPart ((isDefining_profileFun g Finset.univ).val x)) (qPart W) :=
            fun W => by
    rw [show spinFun (profileFun g Finset.univ) = fun w : Ambient => bPart w ^ 2 - domainFun g
        (qPart w)
      from funext (spinFun_eq g), hd.fderiv]
    simp
  rw [inner_gradField]
  exact sub_eq_zero.1 ((hW _).symm.trans h)

/-- The push in ambient coordinates. -/
def pushAmbient (g : ℕ) (ε : ℝ) (w : Ambient) : Space :=
  qPart w + (ε * bPart w) • gradField (domainFun g) (qPart w)

/-- The push of the spun disc into space. -/
def push (g : ℕ) (ε : ℝ) (x : (isDefining_profileFun g Finset.univ).Carrier) :
    Space :=
  pushAmbient g ε ((isDefining_profileFun g Finset.univ).val x)

/-- The push is smooth. -/
theorem contMDiff_push (ε : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (push g ε) := by
  have h : ContDiff ℝ ∞ (pushAmbient g ε) :=
    qPart.contDiff.add ((contDiff_const.mul bPart.contDiff).smul
      ((contDiff_gradField (contDiff_domainFun g)).comp qPart.contDiff))
  exact h.contMDiff.comp (isDefining_profileFun g Finset.univ).contMDiff_val

/-- The differential of the push. -/
theorem mfderiv_push (ε : ℝ) (x : (isDefining_profileFun g Finset.univ).Carrier) (v : TangentSpace
    (𝓡 3) x) :
    (mfderiv (𝓡 3) (𝓡 3) (push g ε) x v : Space) =
      qPart (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) (isDefining_profileFun g Finset.univ).val x v) +
        (ε * bPart (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) (isDefining_profileFun g Finset.univ).val x v)) •
          gradField (domainFun g) (qPart ((isDefining_profileFun g Finset.univ).val x)) +
        (ε * bPart ((isDefining_profileFun g Finset.univ).val x)) • fderiv ℝ (gradField (domainFun
            g)) (qPart ((isDefining_profileFun g Finset.univ).val x))
          (qPart (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) (isDefining_profileFun g Finset.univ).val x v)) := by
  have hd : HasFDerivAt (pushAmbient g ε) _ ((isDefining_profileFun g Finset.univ).val x) :=
    qPart.hasFDerivAt.add ((bPart.hasFDerivAt.const_mul ε).smul
      ((((contDiff_gradField (contDiff_domainFun g)).differentiable (by simp)) _).hasFDerivAt.comp
        ((isDefining_profileFun g Finset.univ).val x) qPart.hasFDerivAt))
  have hm : mfderiv (𝓡 3) (𝓡 3) (push g ε) x v =
      mfderiv 𝓘(ℝ, Ambient) (𝓡 3) (pushAmbient g ε) ((isDefining_profileFun g Finset.univ).val x)
        (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) (isDefining_profileFun g Finset.univ).val x v) := by
    rw [show push g ε = pushAmbient g ε ∘ (isDefining_profileFun g Finset.univ).val from rfl,
      mfderiv_comp x hd.hasMFDerivAt.mdifferentiableAt ((isDefining_profileFun g
          Finset.univ).contMDiff_val.mdifferentiableAt
        (by simp))]
    rfl
  have key : ∀ W : Ambient, fderiv ℝ (pushAmbient g ε) ((isDefining_profileFun g Finset.univ).val
      x) W =
      qPart W + (ε * bPart W) • gradField (domainFun g) (qPart ((isDefining_profileFun g
          Finset.univ).val x)) +
        (ε * bPart ((isDefining_profileFun g Finset.univ).val x)) •
          fderiv ℝ (gradField (domainFun g)) (qPart ((isDefining_profileFun g Finset.univ).val x))
              (qPart W) := fun W => by
    rw [hd.fderiv]
    simp
    abel
  rw [hm, mfderiv_eq_fderiv]
  exact key _

/-- The constant of the push and what follows from it. -/
theorem exists_push_constant (g : ℕ) :
    ∃ ε > 0, ∃ L, 0 ≤ L ∧
      (∀ x : (isDefining_profileFun g Finset.univ).Carrier,
        0 ≤ bPart ((isDefining_profileFun g Finset.univ).val x) →
          IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (push g ε) x ∧
          (0 < bPart ((isDefining_profileFun g Finset.univ).val x) →
            0 < domainFun g (push g ε x))) ∧
      InjOn (push g ε) {x | 0 ≤ bPart ((isDefining_profileFun g Finset.univ).val x)} ∧
      ∀ x : (isDefining_profileFun g Finset.univ).Carrier,
        |domainFun g (push g ε x) - (bPart ((isDefining_profileFun g Finset.univ).val x) ^ 2 +
          ε * bPart ((isDefining_profileFun g Finset.univ).val x) *
            ‖gradField (domainFun g) (qPart ((isDefining_profileFun g Finset.univ).val x))‖ ^ 2)| ≤
          L * ε ^ 2 * bPart ((isDefining_profileFun g Finset.univ).val x) ^ 2 *
            ‖gradField (domainFun g) (qPart ((isDefining_profileFun g Finset.univ).val x))‖ ^ 2 :=
                by
  have hval : Continuous (isDefining_profileFun g Finset.univ).val := (isDefining_profileFun g
      Finset.univ).contMDiff_val.continuous
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (bPart.continuous.comp hval).continuousOn
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    (qPart.continuous.comp hval).continuousOn
  obtain ⟨L, hL, hbd⟩ := exists_gradient_bound (contDiff_domainFun g) (R + 1)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans
    (hB (Classical.arbitrary (isDefining_profileFun g Finset.univ).Carrier) (mem_univ _))
  set ε := 1 / (3 * (B * L + 1))
  have hε : 0 < ε := by positivity
  have hεL : ε * B * L ≤ 1 / 3 := by
    have : ε * (B * L + 1) = 1 / 3 := by simp only [ε]; field_simp
    nlinarith
  have hmem : ∀ x : (isDefining_profileFun g Finset.univ).Carrier, qPart ((isDefining_profileFun g
      Finset.univ).val x) ∈ Metric.closedBall (0 : Space) (R + 1) :=
    fun x => mem_closedBall_zero_iff.2 ((hR x (mem_univ _)).trans (by linarith))
  have habs : ∀ x : (isDefining_profileFun g Finset.univ).Carrier, |bPart ((isDefining_profileFun g
      Finset.univ).val x)| ≤ B := fun x => by
    simpa [Real.norm_eq_abs] using hB x (mem_univ _)
  have hest : ∀ x : (isDefining_profileFun g Finset.univ).Carrier,
      |domainFun g (push g ε x) - (bPart ((isDefining_profileFun g Finset.univ).val x) ^ 2 + ε *
          bPart ((isDefining_profileFun g Finset.univ).val x) *
        ‖gradField (domainFun g) (qPart ((isDefining_profileFun g Finset.univ).val x))‖ ^ 2)| ≤
      L * ε ^ 2 * bPart ((isDefining_profileFun g Finset.univ).val x) ^ 2 *
        ‖gradField (domainFun g) (qPart ((isDefining_profileFun g Finset.univ).val x))‖ ^ 2 := fun
            x => by
    have hstep : ‖(ε * bPart ((isDefining_profileFun g Finset.univ).val x)) • gradField (domainFun
        g) (qPart ((isDefining_profileFun g Finset.univ).val x))‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (habs x) hε.le)
        (hbd _ (hmem x)).1 (norm_nonneg _) (by positivity)) ?_
      linarith
    have hin : push g ε x ∈ Metric.closedBall (0 : Space) (R + 1) :=
      mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (add_le_add (hR x (mem_univ _)) hstep))
    exact abs_push_sub_le (bPart_sq_val x) ((hbd _ hin).2.2 _ (hmem x)).2
  refine ⟨ε, hε, L, hL, fun x hx => ⟨?_, fun hpos => ?_⟩, fun x hx y hy hxy => ?_, hest⟩
  · refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => contMDiff_push ε y) ?_
    have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (push g ε) x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h0 := mfderiv_push ε x v
      rw [hv] at h0
      obtain ⟨hw, ht⟩ := push_regular hε (by linarith) ⟨hx, le_of_abs_le (habs x)⟩
        (hbd _ (hmem x)).2.1 (fun h => gradField_domainFun_ne_zero h) (bPart_sq_val x)
        (tangent_equation x v) h0.symm
      refine (isDefining_profileFun g Finset.univ).injective_mfderiv_val x ?_
      rw [map_zero]
      exact eq_of_qPart_eq (hw.trans (map_zero qPart).symm) (ht.trans (map_zero bPart).symm)
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := ((show Space →L[ℝ] Space from mfderiv (𝓡 3) (𝓡 3) (push g ε) x) : Space →ₗ[ℝ]
          Space))).1 hinj⟩
  · set b := bPart ((isDefining_profileFun g Finset.univ).val x)
    set G := ‖gradField (domainFun g) (qPart ((isDefining_profileFun g Finset.univ).val x))‖ ^ 2
    have hG : 0 ≤ G := sq_nonneg _
    have h := (abs_le.1 (hest x)).1
    have hLεb : L * ε * b ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (le_of_abs_le (habs x)) (mul_nonneg hL hε.le)
      linarith
    nlinarith [mul_nonneg (mul_nonneg hε.le hpos.le) (mul_nonneg hG (sub_nonneg.2 hLεb))]
  · have hL1 := hbd _ (hmem x)
    obtain ⟨hq, hb⟩ := push_injective hL hε.le (by linarith) ⟨hx, le_of_abs_le (habs x)⟩
      ⟨hy, le_of_abs_le (habs y)⟩ (bPart_sq_val x) (bPart_sq_val y)
      (hL1.2.2 _ (hmem y)).1 (hL1.2.2 _ (hmem y)).2 hxy
    exact (isDefining_profileFun g Finset.univ).val_injective (eq_of_qPart_eq hq hb)

/-- The image of the half `b ≥ 0` under the push is the standard handlebody. -/
theorem image_push {ε L : ℝ} (hε : 0 < ε)
    (hloc : ∀ x : (isDefining_profileFun g Finset.univ).Carrier, 0 ≤ bPart ((isDefining_profileFun
        g Finset.univ).val x) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (push g ε) x ∧
      (0 < bPart ((isDefining_profileFun g Finset.univ).val x) → 0 < domainFun g (push g ε x)))
    (hest : ∀ x : (isDefining_profileFun g Finset.univ).Carrier,
      |domainFun g (push g ε x) - (bPart ((isDefining_profileFun g Finset.univ).val x) ^ 2 + ε *
          bPart ((isDefining_profileFun g Finset.univ).val x) *
        ‖gradField (domainFun g) (qPart ((isDefining_profileFun g Finset.univ).val x))‖ ^ 2)| ≤
      L * ε ^ 2 * bPart ((isDefining_profileFun g Finset.univ).val x) ^ 2 * ‖gradField (domainFun
          g) (qPart ((isDefining_profileFun g Finset.univ).val x))‖ ^ 2) :
    push g ε '' {x | 0 ≤ bPart ((isDefining_profileFun g Finset.univ).val x)} = smoothHandlebody g
        := by
  set H := {x : (isDefining_profileFun g Finset.univ).Carrier | 0 ≤ bPart ((isDefining_profileFun g
      Finset.univ).val x)}
  have hval : Continuous (isDefining_profileFun g Finset.univ).val := (isDefining_profileFun g
      Finset.univ).contMDiff_val.continuous
  have hzero : ∀ x : (isDefining_profileFun g Finset.univ).Carrier, bPart ((isDefining_profileFun g
      Finset.univ).val x) = 0 →
      push g ε x = qPart ((isDefining_profileFun g Finset.univ).val x) := fun x hx => by
    simp [push, pushAmbient, hx]
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [smoothHandlebody_eq, Set.mem_ofPred_eq]
    rcases eq_or_lt_of_le (show 0 ≤ bPart ((isDefining_profileFun g Finset.univ).val x) from hx)
        with h | h
    · rw [hzero x h.symm]
      have := bPart_sq_val x
      rw [← h, domainFun] at this
      linarith
    · have := (hloc x hx).2 h
      rw [domainFun] at this
      linarith
  -- the part of the handlebody in the image is open in it
  have hnhds : ∀ x ∈ H, ∀ᶠ z in 𝓝 (push g ε x), 0 ≤ domainFun g z → z ∈ push g ε '' H := by
    intro x hx
    obtain ⟨Φ, hxΦ, heq⟩ := (hloc x hx).1
    rcases eq_or_lt_of_le (show 0 ≤ bPart ((isDefining_profileFun g Finset.univ).val x) from hx)
        with h | h
    · -- on the surface the points with `b < 0` go outside
      set c := fun x : (isDefining_profileFun g Finset.univ).Carrier => bPart
          ((isDefining_profileFun g Finset.univ).val x) +
        ε * ‖gradField (domainFun g) (qPart ((isDefining_profileFun g Finset.univ).val x))‖ ^ 2 +
        L * ε ^ 2 * bPart ((isDefining_profileFun g Finset.univ).val x) * ‖gradField (domainFun g)
            (qPart ((isDefining_profileFun g Finset.univ).val x))‖ ^ 2
      have hc : Continuous c := by
        have hg := (contDiff_gradField (contDiff_domainFun g)).continuous
        fun_prop
      have hcx : 0 < c x := by
        have hG : gradField (domainFun g) (qPart ((isDefining_profileFun g Finset.univ).val x)) ≠ 0
            :=
          gradField_domainFun_ne_zero (by rw [← bPart_sq_val x, ← h]; ring)
        simp only [c, ← h]
        have : 0 < ε * ‖gradField (domainFun g) (qPart ((isDefining_profileFun g Finset.univ).val
            x))‖ ^ 2 := by positivity
        linarith
      have hopen : IsOpen (Φ '' (Φ.source ∩ {z | 0 < c z})) :=
        Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
          (Φ.open_source.inter (isOpen_lt continuous_const hc)) inter_subset_left
      filter_upwards [hopen.mem_nhds ⟨x, ⟨hxΦ, hcx⟩, (heq hxΦ).symm⟩] with z hz hFz
      obtain ⟨w, ⟨hw, hcw⟩, rfl⟩ := hz
      rw [← heq hw] at hFz ⊢
      refine ⟨w, show 0 ≤ bPart ((isDefining_profileFun g Finset.univ).val w) from not_lt.1 fun
          hneg => ?_, rfl⟩
      have h1 := (abs_le.1 (hest w)).2
      have h2 : bPart ((isDefining_profileFun g Finset.univ).val w) * c w < 0 :=
          mul_neg_of_neg_of_pos hneg hcw
      simp only [c] at h2
      nlinarith
    · have hopen : IsOpen (Φ '' (Φ.source ∩ {z | 0 < bPart ((isDefining_profileFun g
          Finset.univ).val z)})) :=
        Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
          (Φ.open_source.inter (isOpen_lt continuous_const (bPart.continuous.comp hval)))
          inter_subset_left
      filter_upwards [hopen.mem_nhds ⟨x, ⟨hxΦ, h⟩, (heq hxΦ).symm⟩] with z hz _
      obtain ⟨w, ⟨hw, hbw⟩, rfl⟩ := hz
      exact ⟨w, (show 0 < bPart ((isDefining_profileFun g Finset.univ).val w) from hbw).le, heq hw⟩
  -- follow the vertical segment up to the surface
  have hyd : defect g y ≤ 0 := by rwa [smoothHandlebody_eq] at hy
  have hP : 0 ≤ profile g (y 0) (y 1) := by
    rw [defect] at hyd
    linarith [sq_nonneg (y 2)]
  set T := Real.sqrt (profile g (y 0) (y 1))
  have hT : |y 2| ≤ T := Real.abs_le_sqrt (by rw [defect] at hyd; linarith)
  let σ : Icc (y 2) T → Space := fun t => !₂[y 0, y 1, (t : ℝ)]
  have hσ : Continuous σ := by fun_prop
  have hIclosed : IsClosed (push g ε '' H) :=
    ((isClosed_le continuous_const (bPart.continuous.comp hval)).isCompact.image
      (contMDiff_push ε).continuous).isClosed
  have hσF : ∀ t, 0 ≤ domainFun g (σ t) := fun t => by
    have h1 : |(t : ℝ)| ≤ T := abs_le.2 ⟨by linarith [t.2.1, neg_abs_le (y 2)], t.2.2⟩
    have h2 : (t : ℝ) ^ 2 ≤ profile g (y 0) (y 1) := by
      rw [← Real.sq_sqrt hP, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    simp [domainFun, defect, σ]
    linarith
  have hclopen : IsClopen (σ ⁻¹' (push g ε '' H)) := by
    refine ⟨hIclosed.preimage hσ, isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
    obtain ⟨x, hx, hxt⟩ := ht
    have := hnhds x hx
    rw [hxt] at this
    filter_upwards [hσ.continuousAt.eventually this] with s hs
    exact hs (hσF s)
  have hne : (σ ⁻¹' (push g ε '' H)).Nonempty := by
    have hyT : y 2 ≤ T := le_of_abs_le hT
    have hpt : spinFun (profileFun g Finset.univ) (!₂[y 0, y 1], !₂[T, 0]) = 0 := by
      rw [spinFun_eq]
      simp [domainFun, defect, qPart_apply, bPart_apply, T, Real.sq_sqrt hP]
    refine ⟨⟨T, hyT, le_rfl⟩, (isDefining_profileFun g Finset.univ).point _ hpt, ?_, ?_⟩
    · change 0 ≤ bPart (!₂[y 0, y 1], !₂[T, 0])
      simp [bPart_apply]
    · rw [hzero _ (by simp [bPart_apply])]
      simp [qPart_apply, σ]
  have : PreconnectedSpace (Icc (y 2) T) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hall := hclopen.eq_univ hne
  have hy2 : σ ⟨y 2, le_rfl, le_of_abs_le hT⟩ = y := by
    ext i
    fin_cases i <;> simp [σ]
  rw [← hy2]
  exact eq_univ_iff_forall.1 hall _

/-- The reflection of the last coordinate, as a linear map. -/
def flipMap : Ambient →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (w.1, !₂[w.2 0, -w.2 1])
      map_add' := fun v w => by
        refine Prod.ext rfl (PiLp.ext fun i => ?_)
        fin_cases i <;> simp
        ring
      map_smul' := fun a w => by
        refine Prod.ext rfl (PiLp.ext fun i => ?_)
        fin_cases i <;> simp }

/-- The values of the reflection. -/
theorem flipMap_apply (w : Ambient) : flipMap w = (w.1, !₂[w.2 0, -w.2 1]) :=
  rfl

/-- The reflection twice. -/
theorem flipMap_flipMap (w : Ambient) : flipMap (flipMap w) = w := by
  refine Prod.ext rfl (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [flipMap_apply]

/-- The reflection has determinant `-1`. -/
theorem det_flipMap : LinearMap.det (flipMap : Ambient →ₗ[ℝ] Ambient) = -1 := by
  classical
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix (b.prod b)]
  have hM : LinearMap.toMatrix (b.prod b) (b.prod b) (flipMap : Ambient →ₗ[ℝ] Ambient) =
      Matrix.fromBlocks 1 0 0 !![1, 0; 0, -1] := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [b, LinearMap.toMatrix_apply, flipMap_apply]
  rw [hM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_fin_two]
  simp

/-- The reflection preserves the equation. -/
theorem spinFun_flipMap (f : Plane → ℝ) (w : Ambient) : spinFun f (flipMap w) = spinFun f w := by
  simp [spinFun, flipMap_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- The reflection of the spun disc with all the holes. -/
def flipDiffeomorph (g : ℕ) :
    (isDefining_profileFun g Finset.univ).Carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (isDefining_profileFun g Finset.univ).Carrier where
  toFun x := (isDefining_profileFun g Finset.univ).point (flipMap ((isDefining_profileFun g
      Finset.univ).val x)) ((spinFun_flipMap _ _).trans ((isDefining_profileFun g
      Finset.univ).spinFun_val x))
  invFun x := (isDefining_profileFun g Finset.univ).point (flipMap ((isDefining_profileFun g
      Finset.univ).val x)) ((spinFun_flipMap _ _).trans ((isDefining_profileFun g
      Finset.univ).spinFun_val x))
  left_inv _ := (isDefining_profileFun g Finset.univ).val_injective (flipMap_flipMap _)
  right_inv _ := (isDefining_profileFun g Finset.univ).val_injective (flipMap_flipMap _)
  contMDiff_toFun :=
    (isDefining_profileFun g Finset.univ).contMDiff_of_comp_val (flipMap.contDiff.contMDiff.comp
        (isDefining_profileFun g Finset.univ).contMDiff_val)
  contMDiff_invFun :=
    (isDefining_profileFun g Finset.univ).contMDiff_of_comp_val (flipMap.contDiff.contMDiff.comp
        (isDefining_profileFun g Finset.univ).contMDiff_val)

/-- The reflection reverses orientation. -/
theorem reverses_flipDiffeomorph (g : ℕ) :
    (isDefining_profileFun g Finset.univ).orientation.Reverses
      (isDefining_profileFun g Finset.univ).orientation (flipDiffeomorph g) :=
  fun x => Manifold.Orientation.preservesAt_neg_ofTransverse_of_det_neg _
    ((isDefining_profileFun g Finset.univ).contMDiff_val.of_le (by simp)) (isDefining_profileFun g
        Finset.univ).continuous_normal (isDefining_profileFun g Finset.univ).injective_mfderiv_val
    (isDefining_profileFun g Finset.univ).normal_notMem_range ((isDefining_profileFun g
        Finset.univ).contMDiff_val.of_le (by simp)) (isDefining_profileFun g
        Finset.univ).continuous_normal
    (isDefining_profileFun g Finset.univ).injective_mfderiv_val (isDefining_profileFun g
        Finset.univ).normal_notMem_range
    ((flipDiffeomorph g).mdifferentiable (by simp) x) flipMap (fun _ => rfl) rfl
    (by rw [det_flipMap]; norm_num)

/-- **The spun disc with all the holes is the double of the standard handlebody.** -/
theorem exists_double_splitting (g : ℕ) :
    ∃ (H₁ H₂ : Set (isDefining_profileFun g Finset.univ).Carrier)
      (R : (isDefining_profileFun g Finset.univ).Carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (isDefining_profileFun g Finset.univ).Carrier),
      IsSmoothHeegaardSplitting g H₁ H₂ ∧
      (isDefining_profileFun g Finset.univ).orientation.Reverses
        (isDefining_profileFun g Finset.univ).orientation R ∧
      R '' H₁ = H₂ ∧ (∀ x, R (R x) = x) ∧ ∀ x ∈ H₁ ∩ H₂, R x = x := by
  obtain ⟨ε, hε, L, -, hloc, hinj, hest⟩ := exists_push_constant g
  have himage := image_push hε hloc hest
  set R := flipDiffeomorph g
  set H₁ := {x : (isDefining_profileFun g Finset.univ).Carrier | 0 ≤ bPart ((isDefining_profileFun
      g Finset.univ).val x)}
  set H₂ := {x : (isDefining_profileFun g Finset.univ).Carrier | bPart ((isDefining_profileFun g
      Finset.univ).val x) ≤ 0}
  have hval : Continuous (isDefining_profileFun g Finset.univ).val := (isDefining_profileFun g
      Finset.univ).contMDiff_val.continuous
  have hbR : ∀ x, bPart ((isDefining_profileFun g Finset.univ).val (R x)) = -bPart
      ((isDefining_profileFun g Finset.univ).val x) := fun x => by
    change bPart (flipMap ((isDefining_profileFun g Finset.univ).val x)) = _
    simp [bPart_apply, flipMap_apply]
  have hRR : ∀ x, R (R x) = x := fun x => R.toEquiv.left_inv x
  have hR12 : R '' H₁ = H₂ := by
    ext x
    refine ⟨?_, fun hx => ⟨R x, ?_, hRR x⟩⟩
    · rintro ⟨z, hz, rfl⟩
      change bPart ((isDefining_profileFun g Finset.univ).val (R z)) ≤ 0
      rw [hbR]
      exact neg_nonpos.2 hz
    · change 0 ≤ bPart ((isDefining_profileFun g Finset.univ).val (R x))
      rw [hbR]
      exact neg_nonneg.2 hx
  have hfix : ∀ x ∈ H₁ ∩ H₂, R x = x := fun x hx => (isDefining_profileFun g
      Finset.univ).val_injective (by
    have hb : bPart ((isDefining_profileFun g Finset.univ).val x) = 0 := le_antisymm hx.2 hx.1
    change flipMap ((isDefining_profileFun g Finset.univ).val x) = _
    refine eq_of_qPart_eq ?_ ?_
    · simp [qPart_apply, flipMap_apply]
    · rw [hb]
      simpa [bPart_apply, flipMap_apply] using hb)
  -- a neighbourhood of the half on which the push is a diffeomorphism
  have hH₁ : IsCompact H₁ :=
    (isClosed_le continuous_const (bPart.continuous.comp hval)).isCompact
  obtain ⟨U, hUo, hHU, hUinj⟩ := hinj.exists_isOpen_superset hH₁
    (fun x _ => (contMDiff_push ε).continuous.continuousAt) fun x hx => by
      obtain ⟨Φ, hxΦ, heq⟩ := (hloc x hx).1
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, Φ.toPartialEquiv.injOn.congr heq.symm⟩
  set f := Function.invFunOn (push g ε) U
  have hf : ∀ x ∈ U, f (push g ε x) = x := fun x hx => hUinj.leftInvOn_invFunOn hx
  have hfld : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (smoothHandlebody g) := by
    rintro ⟨y, hy⟩
    rw [← himage] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨Φ, hxΦ, heq⟩ := (hloc x hx).1
    have hy' : push g ε x ∈ Φ.target := heq hxΦ ▸ Φ.toPartialEquiv.map_source hxΦ
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (f := Φ.symm)
      (Φ.symm.isLocalDiffeomorphAt (hx := hy')) ?_
    have hopen : IsOpen (Φ '' (Φ.source ∩ U)) :=
      Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hUo)
        inter_subset_left
    filter_upwards [hopen.mem_nhds ⟨x, ⟨hxΦ, hHU hx⟩, (heq hxΦ).symm⟩] with z hz
    obtain ⟨w, ⟨hw, hwU⟩, rfl⟩ := hz
    change Φ.toPartialEquiv.symm (Φ.toPartialEquiv w) = f (Φ w)
    rw [Φ.toPartialEquiv.left_inv hw, ← heq hw, hf w hwU]
  have hfimage : f '' smoothHandlebody g = H₁ := by
    rw [← himage, image_image]
    exact (Set.image_congr fun x hx => hf x (hHU hx)).trans (image_id' _)
  have hfinj : InjOn f (smoothHandlebody g) := by
    rw [← himage]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ h
    rw [hf x (hHU hx), hf z (hHU hz)] at h
    rw [h]
  have hh₁ : IsSmoothHandlebody g H₁ := ⟨f, hfld, hfinj, hfimage⟩
  have hh₂ : IsSmoothHandlebody g H₂ := by
    refine ⟨R ∘ f, fun y => ?_, R.injective.injOn.comp hfinj (mapsTo_univ _ _), ?_⟩
    · exact IsLocalDiffeomorphAt.comp (hf := hfld y) (hg := R.isLocalDiffeomorph _)
    · rw [image_comp, hfimage, hR12]
  have hfront : frontier H₁ = H₁ ∩ H₂ := by
    rw [← hfimage, IsSmoothHandlebody.frontier_eq hfld hfinj, hfimage]
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqH : q ∈ smoothHandlebody g := by
        rw [smoothHandlebody_eq]
        rw [carrier_eq_zeroSet] at hq
        exact le_of_eq hq
      rw [← himage] at hqH
      obtain ⟨z, hz, rfl⟩ := hqH
      rw [hf z (hHU hz)]
      refine ⟨hz, show bPart ((isDefining_profileFun g Finset.univ).val z) ≤ 0 from not_lt.1 fun
          hpos => ?_⟩
      have := (hloc z hz).2 hpos
      rw [carrier_eq_zeroSet, Set.mem_ofPred_eq] at hq
      simp [domainFun, hq] at this
    · rintro ⟨hx₁, hx₂⟩
      refine ⟨push g ε x, ?_, hf x (hHU hx₁)⟩
      have hb : bPart ((isDefining_profileFun g Finset.univ).val x) = 0 := le_antisymm hx₂ hx₁
      have := bPart_sq_val x
      rw [carrier_eq_zeroSet, Set.mem_ofPred_eq]
      simp [domainFun, hb] at this
      simp [push, pushAmbient, hb, this]
  refine ⟨H₁, H₂, R, ⟨hh₁, hh₂, ?_, hfront.symm, ?_⟩, reverses_flipDiffeomorph g, hR12, hRR, hfix⟩
  · exact eq_univ_of_forall fun x => le_total 0 (bPart ((isDefining_profileFun g Finset.univ).val
        x))
  · have h : frontier H₂ = R '' frontier H₁ := by
      rw [← hR12]
      exact (R.toHomeomorph.image_frontier H₁).symm
    rw [h, hfront]
    refine (Set.image_congr fun x hx => hfix x hx).trans (image_id' _) |>.symm

end Push

end Manifold3.GenusBound
