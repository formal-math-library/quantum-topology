/-
The radial vector field on the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscAlgebra
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode

/-!
# The radial vector field on normal discs

Let `σ` be a section of the line bundle which is a coordinate on the normal discs of a curve. There
is a vector field on the tube that is tangent to the discs and along which the derivative of `σ` is
`σ`. Its divergence is two up to a multiple of `|σ|`.

## Main results

* `SeibergWitten.VortexSurface.discField`: the vector field.
-/

open AngularForm Manifold Module MonopoleFloer FurtherProofs.InstantonKnot Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) {d : ℝ}
  (σ : ℝ → Y → ℍ[ℝ]) {foot : ℝ × Y → ℝ × Y} (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ])

/-- The derivative of `σ` as a linear map. -/
def derivMap (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (σ : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y) :
    ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ∑ k, (innerSL ℝ (unit k)).smulRight (pathDeriv e σ p.1 p.2 (unit k))

omit [IsManifold (𝓡 3) ∞ Y] in
theorem derivMap_apply (p : ℝ × Y) (h : ℍ[ℝ]) : derivMap e σ p h = pathDeriv e σ p.1 p.2 h := by
  rw [pathDeriv_eq_sum]
  simp [derivMap]

/-- The differential of the retraction and the derivative of `σ` in the line bundle. -/
def discMap (p : ℝ × Y) : ℍ[ℝ] →L[ℝ] SpinorPair :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm ∘L
    (R p.1 p.2).prod (alphaMap (v p.1 p.2) (direction he u p.2) ∘L derivMap e σ p)

theorem discMap_apply (p : ℝ × Y) (h : ℍ[ℝ]) : discMap he u v σ R p h = WithLp.toLp 2
    (R p.1 p.2 h, alphaPart (v p.1 p.2) (direction he u p.2) (pathDeriv e σ p.1 p.2 h)) := by
  rw [← derivMap_apply]
  rfl

/-- The radial vector field on normal discs. -/
def discField (p : ℝ × Y) : ℍ[ℝ] :=
  leftInv (discMap he u v σ R p) (WithLp.toLp 2 (0, σ p.1 p.2))

/-- The points where the derivative of `σ` has rank two at least. -/
def regularSet (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (σ : ℝ → Y → ℍ[ℝ]) : Set (ℝ × Y) :=
  {p | (2 : ℕ) ≤ (derivMap e σ p : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]).rank}

variable {he u v σ R}

section Smooth

variable (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
include hσ

include he in
/-- Derivatives of smooth functions are smooth. -/
theorem contMDiff_pathDeriv_unit (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun p : ℝ × Y => pathDeriv e σ p.1 p.2 (unit k) := by
  have h := contMDiff_frameDeriv (i := k)
    (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_product he) k) hσ
  refine h.congr fun p => pathDeriv_unit_eq_frameDeriv (hσ.mdifferentiable (by simp) p) k

include he in
theorem contMDiff_derivMap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
    (derivMap e σ) := by
  have h (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      (innerSL ℝ (unit k)).smulRight (pathDeriv e σ p.1 p.2 (unit k)) :=
    (ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] ℍ[ℝ] (innerSL ℝ (unit k))).contMDiff.comp
      (contMDiff_pathDeriv_unit (he := he) hσ k)
  exact ContMDiff.sum fun k _ => h k

include he in
theorem isOpen_regularSet : IsOpen (regularSet e σ) :=
  (isOpen_setOfPred_nat_le_rank 2).preimage (contMDiff_derivMap (he := he) hσ).continuous

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)

omit hσ in
include hn hv in
theorem contMDiff_alphaMap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
    fun p : ℝ × Y => alphaMap (v p.1 p.2) (direction he u p.2) := by
  refine fun p => contMDiffAt_clm_of_apply fun w => ?_
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (v p.1 p.2) :=
    imQCLM.contMDiff.comp hv
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => imQ (direction he u p.2) := imQCLM.contMDiff.comp (hn.comp contMDiff_snd)
  have h3 : ContDiff ℝ ∞ fun q : ℍ[ℝ] × ℍ[ℝ] => (1 / 2 : ℝ) • (w - q.1 * w * q.2) :=
    (contDiff_const.sub ((contDiff_fst.mul contDiff_const).mul contDiff_snd)).const_smul _
  exact (h3.comp_contMDiff (h1.prodMk_space h2)) p

variable (hd : IsRetraction e σ d foot R) {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d)
include hn hv hd hp

theorem contMDiffAt_discMap : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] SpinorPair) ∞
    (discMap he u v σ R) p := by
  refine contMDiffAt_clm_of_apply fun h => ?_
  have h1 := (hd.contMDiffAt he hσ.continuous hp).clm_apply (contMDiffAt_const (c := h))
  have h2 := (contMDiff_alphaMap (he := he) hn hv p).clm_apply
    ((contMDiff_derivMap (he := he) hσ p).clm_apply (contMDiffAt_const (c := h)))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.contMDiff.contMDiffAt.comp p
    (h1.prodMk_space h2)

end Smooth

/-- The differential of the retraction and of the coordinate control all vectors. -/
theorem exists_norm_le_discMap (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖)) :
    ∃ C, 0 ≤ C ∧ ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → ∀ h, ‖h‖ ≤ C * ‖discMap he u v σ R p h‖ := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨2 * |C|, by positivity, fun p hp h => (hC p.1 p.2 hp h).trans ?_⟩
  rw [discMap_apply]
  set w : SpinorPair := WithLp.toLp 2
    (R p.1 p.2 h, alphaPart (v p.1 p.2) (direction he u p.2) (pathDeriv e σ p.1 p.2 h))
  have h1 : ‖w.fst‖ ≤ ‖w‖ := WithLp.norm_fst_le _ w
  have h2 : ‖w.snd‖ ≤ ‖w‖ := WithLp.norm_snd_le _ w
  calc C * (‖w.fst‖ + ‖w.snd‖) ≤ |C| * (‖w‖ + ‖w‖) :=
        mul_le_mul (le_abs_self C) (add_le_add h1 h2) (by positivity) (abs_nonneg C)
    _ = _ := by ring

omit [IsManifold (𝓡 3) ∞ Y] in
/-- At regular points the tangent space of the curve and the line bundle are not too large. -/
theorem finrank_add_finrank_le {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) {q : ℝ × Y}
    (hq : q ∈ regularSet e σ) : finrank ℝ (LinearMap.ker (derivMap e σ q : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) +
      finrank ℝ (lineSpace a b) ≤ finrank ℝ ℍ[ℝ] := by
  rw [finrank_lineSpace ha hb]
  have h1 := LinearMap.finrank_range_add_finrank_ker (derivMap e σ q : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])
  have h2 : 2 ≤ finrank ℝ (LinearMap.range (derivMap e σ q : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) := by
    have h3 : ((2 : ℕ) : Cardinal) ≤
      Module.rank ℝ (LinearMap.range (derivMap e σ q : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) := hq
    rw [← finrank_eq_rank] at h3
    exact_mod_cast h3
  omega

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The retraction goes to the zeros of `σ`, so its differential goes to the kernel. -/
theorem derivMap_foot_apply
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hd : IsRetraction e σ d foot R) {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d) (h : ℍ[ℝ]) :
    derivMap e σ (foot p) (R p.1 p.2 h) = 0 := by
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.continuous.norm continuous_const
  have h1 : (fun p : ℝ × Y => σ p.1 p.2) ∘ foot =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact hd.eq_zero q hq
  have h2 := mfderiv_comp p (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) (hσ.mdifferentiable (by simp) (foot p))
    ((hd.contMDiffOn.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, mfderiv_const] at h2
  rw [derivMap_apply, pathDeriv_eq_mfderiv_apply (hσ.mdifferentiable (by simp) (foot p))]
  have h3 := congrArg (fun A => A (tangentVector e p h)) h2
  refine Eq.trans ?_ h3.symm
  exact congrArg _ (hd.mfderiv_apply p hp h).symm

section Field

variable (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hd : IsRetraction e σ d foot R) {C : ℝ} {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d)
  (hC : ∀ h, ‖h‖ ≤ C * ‖discMap he u v σ R p h‖)
include hC

theorem injective_discMap : Function.Injective (discMap he u v σ R p) :=
  (injective_iff_map_eq_zero _).2 fun x hx => by simpa [hx] using hC x

/-- The radial field is of the size of `σ`. -/
theorem norm_discField_le (hC0 : 0 ≤ C) : ‖discField he u v σ R p‖ ≤ C * ‖σ p.1 p.2‖ := by
  refine (norm_leftInv_le hC0 hC _).trans_eq ?_
  rw [WithLp.norm_toLp_snd]

include hσ hn hv hd hp

/-- The radial field is smooth on the tube. -/
theorem contMDiffAt_discField : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    (discField he u v σ R) p := by
  have h1 : ContDiffAt ℝ ∞ (leftInv : (ℍ[ℝ] →L[ℝ] SpinorPair) → SpinorPair →L[ℝ] ℍ[ℝ])
      (discMap he u v σ R p) :=
    contDiffOn_leftInv.contDiffAt
      (isOpen_immersive.mem_nhds (mem_immersive_of_injective (injective_discMap hC)))
  have h2 := h1.comp_contMDiffAt (contMDiffAt_discMap hσ hn hv hd hp)
  refine h2.clm_apply ?_
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.contMDiff.contMDiffAt.comp p
    ((contMDiffAt_const (c := (0 : ℍ[ℝ]))).prodMk_space (hσ p))

omit hn hv in
/-- The radial field is tangent to the discs, and along it the derivative of `σ` is `σ`. -/
theorem discMap_discField (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσm : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hf : foot p ∈ regularSet e σ) :
    discMap he u v σ R p (discField he u v σ R p) = WithLp.toLp 2 (0, σ p.1 p.2) := by
  refine apply_leftInv_toLp (injective_discMap hC) (K := LinearMap.ker (derivMap e σ (foot p) :
    ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) (L := lineSpace (v p.1 p.2) (direction he u p.2)) (fun x => ?_)
    (fun x => ?_) (finrank_add_finrank_le (hv1 _ _) (hn1 _) hf) (Submodule.zero_mem _) (hσm _ _)
  · rw [discMap_apply]
    exact derivMap_foot_apply hσ hd hp x
  · rw [discMap_apply]
    exact imQ_mul_alphaPart (hv1 _ _) (hn1 _)

end Field

end SeibergWitten.VortexSurface
