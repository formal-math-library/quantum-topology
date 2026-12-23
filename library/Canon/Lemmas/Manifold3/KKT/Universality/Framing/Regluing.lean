/-
Framings carried to the result of a surgery along parallels, read in the new solid tori.
-/
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.FrameCoefficient
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.Transfer

/-!
# Framings carried by a surgery

A framing of a manifold off the cores is carried to the complement of the new cores of a surgery
along parallels.  In a new solid torus it is read from the old solid torus and the differential of
the regluing, which exchanges the angles.

## Main definitions and results

* `Manifold3.KKT.gluedCoefficient`: the carried framing in a new solid torus, from the old one.
* `Manifold3.ParallelGluing.pushFraming`: the carried framing.
* `Manifold3.ParallelGluing.frameCoefficient_tube`: its coefficient in the new solid tori.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

open Manifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ


namespace KKT

/-- The differential of the regluing at the point of the old solid torus which goes to `(t, w)`,
as a map from old to new coordinates. -/
def regluingDeriv (t : ℝ) (w : ℂ) : V₃ →L[ℝ] V₃ :=
  let L : V₃ →L[ℝ] ℂ :=
    (Complex.exp (t * Complex.I) / (‖w‖ : ℂ)) • ContinuousLinearMap.snd ℝ ℝ ℂ
  (-(Complex.imCLM.comp L)).prod
    (w • (Complex.ofRealCLM.comp (Complex.reCLM.comp L) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)))

theorem regluingDeriv_apply (t : ℝ) (w : ℂ) (v : V₃) :
    regluingDeriv t w v = (-(Complex.exp (t * Complex.I) / (‖w‖ : ℂ) * v.2).im,
      w * (((Complex.exp (t * Complex.I) / (‖w‖ : ℂ) * v.2).re : ℂ) + Complex.I * v.1)) := by
  simp only [regluingDeriv]
  refine Prod.ext ?_ ?_ <;> simp [mul_comm Complex.I, mul_add]

/-- The differential of the regluing is injective. -/
theorem injective_regluingDeriv (t : ℝ) {w : ℂ} (hw : w ≠ 0) : Injective (regluingDeriv t w) := by
  intro a b h
  rw [regluingDeriv_apply, regluingDeriv_apply, Prod.ext_iff] at h
  obtain ⟨h1, h2⟩ := h
  set m : ℂ := Complex.exp (t * Complex.I) / (‖w‖ : ℂ)
  have h3 := mul_left_cancel₀ hw h2
  rw [Complex.ext_iff] at h3
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add,
    Complex.I_mul_re, Complex.I_mul_im, neg_zero, add_zero] at h3
  have hm : m ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) (by simpa using hw)
  exact Prod.ext h3.2 (mul_left_cancel₀ hm (Complex.ext h3.1 (neg_injective h1)))

/-- An endomorphism of three-space as an equivalence, the identity if it is none. -/
def frameOfLinear (L : E₃ →ₗ[ℝ] E₃) : E₃ ≃ₗ[ℝ] E₃ :=
  open Classical in if h : Bijective L then LinearEquiv.ofBijective L h else LinearEquiv.refl ℝ E₃

/-- A bijective endomorphism is the equivalence made of it. -/
theorem frameOfLinear_apply {L : E₃ →ₗ[ℝ] E₃} (h : Bijective L) (v : E₃) :
    frameOfLinear L v = L v := by
  rw [frameOfLinear, dif_pos h]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The coefficient in a new solid torus of a framing carried by a surgery, computed in the old
solid torus. -/
def gluedCoefficient (κ : V₃ → M) (σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (x : V₃) :
    V₃ →L[ℝ] V₃ :=
  (regluingDeriv x.1 x.2).comp
    (frameCoefficient κ σ (x.2.arg, Complex.exp ((Real.log ‖x.2‖ : ℝ) - (x.1 : ℝ) * Complex.I)))

end KKT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N}

namespace ParallelGluing

open KKT

variable (G : ParallelGluing oM κ I oN)

include G in
/-- The old solid tori are periodic along the cores, off the cores. -/
theorem old_periodic {c : ι} (hc : c ∈ I) (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    κ c (θ + 2 * Real.pi, z) = κ c (θ, z) := by
  have hz' : Complex.exp ((Real.log ‖z‖ : ℝ) - (-z.arg : ℝ) * Complex.I) = z := by
    conv_rhs => rw [← Complex.exp_log hz]
    congr 1
    rw [Complex.log]
    push_cast
    ring
  refine G.injOn_map (G.old_notMem c hc _ _ hz) (G.old_notMem c hc _ _ hz) ?_
  rw [← hz', G.map_old c hc, G.map_old c hc]
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by push_cast; ring⟩

/-- **The differential of the gluing.** -/
theorem mfderiv_map_old {c : ι} (hc : c ∈ I) (t θ u : ℝ) (v : V₃) :
    (mfderiv (𝓡 3) (𝓡 3) G.map (κ c (θ, Complex.exp (u - t * Complex.I)))
      (mfderiv 𝓘(ℝ, V₃) (𝓡 3) (κ c) (θ, Complex.exp (u - t * Complex.I)) v) : E₃) =
    mfderiv 𝓘(ℝ, V₃) (𝓡 3) (G.tube c) (t, Complex.exp (u + θ * Complex.I))
      (regluingDeriv t (Complex.exp (u + θ * Complex.I)) v) := by
  let P : V₃ → V₃ := fun q =>
    (q.2.im, Complex.exp ((q.2.re : ℂ) - q.1 * Complex.I))
  let Q : V₃ → V₃ := fun q => (q.1, Complex.exp q.2)
  have hcomp : G.map ∘ κ c ∘ P = G.tube c ∘ Q := funext fun q => by
    refine (G.map_old c hc q.1 q.2.im q.2.re).trans ?_
    show G.tube c (q.1, Complex.exp _) = G.tube c (q.1, Complex.exp q.2)
    rw [Complex.re_add_im]
  set ξ : ℂ := (u : ℂ) + θ * Complex.I
  set z := Complex.exp ((u : ℂ) - t * Complex.I) with hzdef
  have hP0 : P (t, ξ) = (θ, z) := by simp [P, ξ, z]
  have hQ : HasFDerivAt Q ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (Complex.exp ξ • ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, ξ) :=
    hasFDerivAt_fst.prodMk 
      (HasFDerivAt.cexp (f := fun q : V₃ => q.2) (x := ((t, ξ) : V₃)) hasFDerivAt_snd)
  have hPd : HasFDerivAt P ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
      (Complex.exp (((ξ.re : ℝ) : ℂ) - t * Complex.I) •
        (Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) -
          Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)))) (t, ξ) := by
    refine (Complex.imCLM.hasFDerivAt.comp ((t, ξ) : V₃)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))).prodMk ?_
    suffices h1 : HasFDerivAt (fun q : V₃ => ((q.2.re : ℝ) : ℂ) - q.1 * Complex.I)
        (Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) -
          Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) (t, ξ) from h1.cexp
    refine HasFDerivAt.sub
      ((Complex.ofRealCLM.comp (Complex.reCLM.comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))).hasFDerivAt) ?_
    refine ((Complex.I • Complex.ofRealCLM.comp
      (ContinuousLinearMap.fst ℝ ℝ ℂ)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)
    simp [mul_comm]
  have hnm : κ c (P (t, ξ)) ∉ coresOn κ I := G.old_notMem c hc _ _ (Complex.exp_ne_zero _)
  have hmd := (G.contMDiffOn_map.contMDiffAt
    (G.isClosed_cores.isOpen_compl.mem_nhds hnm)).mdifferentiableAt (n := ∞) (by simp)
  have hκd := (G.contMDiff_old c hc).mdifferentiableAt (n := ∞) (by simp) (x := P (t, ξ))
  have htd := (G.contMDiff_tube c hc).mdifferentiableAt (n := ∞) (by simp) (x := Q (t, ξ))
  have h : ∀ d : V₃, (mfderiv (𝓡 3) (𝓡 3) G.map (κ c (P (t, ξ)))
      (mfderiv 𝓘(ℝ, V₃) (𝓡 3) (κ c) (P (t, ξ)) (mfderiv 𝓘(ℝ, V₃) 𝓘(ℝ, V₃) P (t, ξ) d)) : E₃) =
      mfderiv 𝓘(ℝ, V₃) (𝓡 3) (G.tube c) (Q (t, ξ))
        (mfderiv 𝓘(ℝ, V₃) 𝓘(ℝ, V₃) Q (t, ξ) d) := fun d => by
    have hl := congrArg (fun f => (mfderiv 𝓘(ℝ, V₃) (𝓡 3) f (t, ξ) d : E₃)) hcomp
    rw [mfderiv_comp (t, ξ) hmd (hκd.comp _ hPd.differentiableAt.mdifferentiableAt),
      mfderiv_comp (t, ξ) hκd hPd.differentiableAt.mdifferentiableAt,
      mfderiv_comp (t, ξ) htd hQ.differentiableAt.mdifferentiableAt] at hl
    exact hl
  set m : ℂ := Complex.exp (t * Complex.I) / (‖Complex.exp ξ‖ : ℂ) with hm
  have hmz : z * m = 1 := by
    rw [hm, Complex.norm_exp, show ξ.re = u by simp [ξ], Complex.ofReal_exp, hzdef,
      ← Complex.exp_sub, ← Complex.exp_add]
    simp
  have hd := h (-(m * v.2).im, ((m * v.2).re : ℂ) + (v.1 : ℂ) * Complex.I)
  have eP : fderiv ℝ P (t, ξ) (-(m * v.2).im, ((m * v.2).re : ℂ) + (v.1 : ℂ) * Complex.I) = v := by
    rw [hPd.fderiv]
    refine Prod.ext ?_ ?_
    · simp
    · show Complex.exp (((ξ.re : ℝ) : ℂ) - t * Complex.I) *
        ((((((m * v.2).re : ℂ) + (v.1 : ℂ) * Complex.I).re : ℝ) : ℂ) -
          Complex.I * ((-(m * v.2).im : ℝ) : ℂ)) = v.2
      rw [show ξ.re = u by simp [ξ], ← hzdef, Complex.ofReal_neg]
      rw [show (((m * v.2).re : ℂ) + (v.1 : ℂ) * Complex.I).re = (m * v.2).re by simp]
      rw [show ((m * v.2).re : ℂ) - Complex.I * -((m * v.2).im : ℂ) =
          ((m * v.2).re : ℂ) + ((m * v.2).im : ℂ) * Complex.I by ring, Complex.re_add_im,
        ← mul_assoc, hmz, one_mul]
  have eQ : fderiv ℝ Q (t, ξ) (-(m * v.2).im, ((m * v.2).re : ℂ) + (v.1 : ℂ) * Complex.I) =
      regluingDeriv t (Complex.exp ξ) v := by
    rw [hQ.fderiv, regluingDeriv_apply]
    refine Prod.ext rfl ?_
    show Complex.exp ξ * (((m * v.2).re : ℂ) + (v.1 : ℂ) * Complex.I) = _
    rw [mul_comm (v.1 : ℂ) Complex.I]
  rw [hP0, mfderiv_eq_fderiv, mfderiv_eq_fderiv] at hd
  exact (congrArg (fun e : V₃ => (mfderiv (𝓡 3) (𝓡 3) G.map (κ c (θ, z))
      (mfderiv 𝓘(ℝ, V₃) (𝓡 3) (κ c) (θ, z) e) : E₃)) eP).symm.trans
    (hd.trans (congrArg (fun e : V₃ =>
      (mfderiv 𝓘(ℝ, V₃) (𝓡 3) (G.tube c) (Q (t, ξ)) e : E₃)) eQ))

include G in
/-- The old solid tori are local diffeomorphisms off the cores. -/
theorem bijective_mfderiv_old {c : ι} (hc : c ∈ I) (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    Bijective (mfderiv 𝓘(ℝ, V₃) (𝓡 3) (κ c) (θ, z)) := by
  have hz' : Complex.exp ((Real.log ‖z‖ : ℝ) - (-z.arg : ℝ) * Complex.I) = z := by
    conv_rhs => rw [← Complex.exp_log hz]
    congr 1
    rw [Complex.log]
    push_cast
    ring
  have hinj : Injective (mfderiv 𝓘(ℝ, V₃) (𝓡 3) (κ c) (θ, z)) := fun a b hab => by
    rw [← hz'] at hab
    have h := G.mfderiv_map_old hc (-z.arg) θ (Real.log ‖z‖)
    have hab' := ((h a).symm.trans (congrArg (fun y : E₃ => (mfderiv (𝓡 3) (𝓡 3) G.map _ y : E₃))
      hab)).trans (h b)
    have hR := (G.bijective_mfderiv_tube hc _).1 hab'
    exact injective_regluingDeriv _ (Complex.exp_ne_zero _) hR
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show V₃ →ₗ[ℝ] E₃ from (mfderiv 𝓘(ℝ, V₃) (𝓡 3) (κ c) (θ, z)).toLinearMap))
    (by rw [finrank_real_prod_complex, finrank_euclideanSpace_fin])).1 hinj⟩

open Classical in
/-- The framing carried to the result of the surgery off the new cores. -/
def pushFraming (σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (y : N) :
    E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) y :=
  if hy : y ∈ G.map '' (coresOn κ I)ᶜ then
    frameOfLinear ((show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) G.map hy.choose).toLinearMap ∘ₗ
      (show E₃ →ₗ[ℝ] E₃ from (σ hy.choose).toLinearMap))
  else LinearEquiv.refl ℝ E₃

/-- The carried framing is the image of the framing by the differential. -/
theorem pushFraming_map (σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) {x : M}
    (hx : x ∉ coresOn κ I) (v : E₃) :
    (G.pushFraming σ (G.map x) v : E₃) = mfderiv (𝓡 3) (𝓡 3) G.map x (σ x v) := by
  have hy : G.map x ∈ G.map '' (coresOn κ I)ᶜ := mem_image_of_mem _ hx
  have hb := G.bijective_mfderiv_map hx
  have e : G.pushFraming σ (G.map x) = frameOfLinear
      ((show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) G.map hy.choose).toLinearMap ∘ₗ
        (show E₃ →ₗ[ℝ] E₃ from (σ hy.choose).toLinearMap)) := dif_pos hy
  refine (congrArg (fun L : E₃ ≃ₗ[ℝ] E₃ => (L v : E₃)) e).trans ?_
  refine (frameOfLinear_apply ?_ v).trans ?_
  · rw [G.injOn_map hy.choose_spec.1 hx hy.choose_spec.2]
    exact hb.comp (σ x).bijective
  · show mfderiv (𝓡 3) (𝓡 3) G.map hy.choose (σ hy.choose v) = _
    rw [G.injOn_map hy.choose_spec.1 hx hy.choose_spec.2]

/-- **The coefficient of a carried framing in a new solid torus.** -/
theorem frameCoefficient_tube (σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) {c : ι} (hc : c ∈ I)
    (t θ u : ℝ) :
    frameCoefficient (G.tube c) (G.pushFraming σ) (t, Complex.exp (u + θ * Complex.I)) =
      (regluingDeriv t (Complex.exp (u + θ * Complex.I))).comp
        (frameCoefficient (κ c) σ (θ, Complex.exp (u - t * Complex.I))) := by
  refine frameCoefficient_eq_of_mfderiv (G.bijective_mfderiv_tube hc _) _ fun v => ?_
  refine (G.mfderiv_map_old hc t θ u _).symm.trans ?_
  refine (congrArg (fun e : E₃ => (mfderiv (𝓡 3) (𝓡 3) G.map
      (κ c (θ, Complex.exp (u - t * Complex.I))) e : E₃))
    (mfderiv_frameCoefficient (G.bijective_mfderiv_old hc θ (Complex.exp_ne_zero _)) v)).trans ?_
  rw [← G.map_old c hc t θ u]
  exact (G.pushFraming_map σ (G.old_notMem c hc _ _ (Complex.exp_ne_zero _)) _).symm

/-- The coefficient of a carried framing is the glued coefficient. -/
theorem frameCoefficient_tube_eq (σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) {c : ι}
    (hc : c ∈ I) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    frameCoefficient (G.tube c) (G.pushFraming σ) (t, w) = gluedCoefficient (κ c) σ (t, w) := by
  have h := G.frameCoefficient_tube σ hc t w.arg (Real.log ‖w‖)
  rwa [show Complex.exp ((Real.log ‖w‖ : ℝ) + w.arg * Complex.I) = w from Complex.exp_log hw] at h

end ParallelGluing

end Manifold3

end
