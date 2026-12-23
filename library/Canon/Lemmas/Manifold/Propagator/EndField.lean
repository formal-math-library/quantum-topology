/-
The field of the inverted coordinates near the point at infinity, and a matrix completing it to
the framing.
-/
import Canon.Lemmas.Manifold.Propagator.EndCoordinates
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The end field

Near the point at infinity of a framing standard at infinity the inverted coordinates are a map
to three-space whose differential is inverse to the framing.  Cut off, it is a map `J` of the
manifold; on an embedded compact manifold the defect of `dJ` is a matrix-valued function applied
to the differential of the embedding.

## Main definitions and results

* `Manifold.invertedEndField e r`: the map `J`.
* `Manifold.IsStandardAtInfinity.mfderiv_invertedEndField`: its differential near infinity.
* `Manifold.IsStandardAtInfinity.exists_completion`: the matrix.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]

/-- The cut-off inverted coordinate at a point of the ball: the inversion within `r / 4`, zero
outside `r / 2`. -/
def cutInversion (r : ℝ) (w : E₃) : E₃ :=
  Real.smoothTransition (((r / 2) ^ 2 - ‖w‖ ^ 2) / ((r / 2) ^ 2 - (r / 4) ^ 2)) •
    EuclideanGeometry.inversion 0 1 w

/-- The end field `J`: the cut-off inverted coordinates, extended by zero. -/
def invertedEndField (e : E₃ → M) (r : ℝ) : M → E₃ :=
  endExtension e (cutInversion r)

/-- The cut-off inversion is the inversion within `r / 4`. -/
theorem cutInversion_of_le {r : ℝ} (hr : 0 < r) {w : E₃} (hw : ‖w‖ ≤ r / 4) :
    cutInversion r w = EuclideanGeometry.inversion 0 1 w := by
  rw [cutInversion, Real.smoothTransition.one_of_one_le, one_smul]
  rw [one_le_div (by nlinarith)]
  nlinarith [norm_nonneg w]

/-- The cut-off inversion is smooth away from the origin. -/
theorem contDiffAt_cutInversion (r : ℝ) {w : E₃} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (cutInversion r) w :=
  ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp w
    ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).div_const _)).smul
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hw)

/-- The cut-off inversion vanishes outside `r / 2`. -/
theorem cutInversion_eq_zero {r : ℝ} (hr : 0 < r) {w : E₃} (hw : w ∉ closedBall (0 : E₃) (r / 2)) :
    cutInversion r w = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hw
  rw [cutInversion, Real.smoothTransition.zero_of_nonpos, zero_smul]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by nlinarith)
  nlinarith

variable [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

namespace IsStandardAtInfinity

/-- A point within the radius lies in the unit ball. -/
theorem mem_ball (h : IsStandardAtInfinity o e r τ) {w : E₃} (hw : ‖w‖ < r) :
    w ∈ ball (0 : E₃) 1 :=
  mem_ball_zero_iff.2 (hw.trans_le h.2.2.1)

/-- Within `r / 4` the end field is the inversion. -/
theorem invertedEndField_apply (h : IsStandardAtInfinity o e r τ) {w : E₃} (hw : ‖w‖ ≤ r / 4) :
    invertedEndField e r (e w) = EuclideanGeometry.inversion 0 1 w := by
  rw [invertedEndField, h.1.endExtension_apply _ (h.mem_ball (hw.trans_lt (by linarith [h.2.1]))),
    cutInversion_of_le h.2.1 hw]

/-- The end field is smooth away from infinity. -/
theorem contMDiffAt_invertedEndField [T2Space M] (h : IsStandardAtInfinity o e r τ) {x : M}
    (hx : x ≠ e 0) : ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃) ∞ (invertedEndField e r) x :=
  h.1.contMDiffAt_endExtension (R := r / 2) (by linarith [h.2.1, h.2.2.1])
    (fun _ _ hw => cutInversion_eq_zero h.2.1 hw) fun w _ hew =>
    contDiffAt_cutInversion r fun h0 => hx (by rw [← hew, h0])

/-- Within `r / 4` the differential of the end field inverts the framing. -/
theorem mfderiv_invertedEndField (h : IsStandardAtInfinity o e r τ) {w : E₃} (hw0 : w ≠ 0)
    (hw : ‖w‖ < r / 4) (v : E₃) :
    mfderiv (𝓡 3) 𝓘(ℝ, E₃) (invertedEndField e r) (e w) (τ (e w) v) = v := by
  set inv := EuclideanGeometry.inversion (0 : E₃) 1
  have hr := h.2.1
  have hwb : w ∈ ball (0 : E₃) 1 := h.mem_ball (hw.trans (by linarith))
  have hloc : invertedEndField e r =ᶠ[𝓝 (e w)] inv ∘ endCoord e := by
    have hs : ball (0 : E₃) (r / 4) ∈ 𝓝 w := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)
    filter_upwards [h.1.eventually_mem_image hwb hs] with z hz
    obtain ⟨u, hu, rfl⟩ := hz.1
    rw [Function.comp_apply, h.1.endCoord_apply (h.mem_ball
      ((mem_ball_zero_iff.1 hu).trans (by linarith))), h.invertedEndField_apply
      (mem_ball_zero_iff.1 hu).le]
  have hcw : endCoord e (e w) = w := h.1.endCoord_apply hwb
  have hinv : ∀ x : E₃, x ≠ 0 → DifferentiableAt ℝ inv x := fun x hx =>
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx :
      ContDiffAt ℝ ∞ inv x).differentiableAt (by simp)
  have hcomp : mfderiv (𝓡 3) 𝓘(ℝ, E₃) (inv ∘ endCoord e) (e w) (τ (e w) v) =
      fderiv ℝ inv w (fderiv ℝ inv (inv w) v) := by
    have hc := mfderiv_comp (e w) (I' := 𝓡 3) (I'' := 𝓘(ℝ, E₃)) (f := endCoord e) (g := inv)
      (by rw [hcw]; exact (hinv w hw0).mdifferentiableAt)
      ((h.1.contMDiffAt_endCoord hwb).mdifferentiableAt (by simp))
    rw [hc]
    show mfderiv (𝓡 3) 𝓘(ℝ, E₃) inv (endCoord e (e w))
      (mfderiv (𝓡 3) (𝓡 3) (endCoord e) (e w) (τ (e w) v)) = _
    rw [h.2.2.2.2.2 w hw0 (hw.trans (by linarith)) v, h.1.mfderiv_endCoord hwb, mfderiv_eq_fderiv,
      hcw]
    rfl
  rw [hloc.mfderiv_eq]
  refine hcomp.trans ?_
  have hiw : inv w ≠ 0 := fun h0 => hw0
    (EuclideanGeometry.inversion_injective (0 : E₃) one_ne_zero
      (h0.trans (EuclideanGeometry.inversion_self 0 1).symm))
  have hd : fderiv ℝ (inv ∘ inv) (inv w) = ContinuousLinearMap.id ℝ E₃ := by
    have hh : inv ∘ inv = id := funext fun x =>
      EuclideanGeometry.inversion_inversion 0 one_ne_zero x
    rw [hh, fderiv_id]
  have hii : inv (inv w) = w := EuclideanGeometry.inversion_inversion 0 one_ne_zero w
  rw [fderiv_comp _ (hinv _ (hii.symm ▸ hw0)) (hinv _ hiw), hii] at hd
  exact DFunLike.congr_fun hd v

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value of a smooth function on a smooth tangent field is smooth. -/
theorem _root_.Manifold.contMDiffOn_mfderiv_field [IsManifold (𝓡 3) ∞ M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set M} (hU : IsOpen U) {f : M → F}
    (hf : ∀ x ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, F) ∞ f x) {s : (x : M) → TangentSpace (𝓡 3) x}
    (hs : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) M)) U) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, F) ∞ (fun x => (mfderiv (𝓡 3) 𝓘(ℝ, F) f x (s x) : F)) U := by
  have hf' : ContMDiffOn (𝓡 3) 𝓘(ℝ, F) ∞ f U := fun x hx => (hf x hx).contMDiffWithinAt
  have h2 := (hf'.contMDiffOn_tangentMapWithin le_rfl hU.uniqueMDiffOn).comp hs fun x hx => hx
  refine (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F) |>.comp_contMDiffOn h2).congr
    fun x hx => ?_
  show _ = mfderivWithin (𝓡 3) 𝓘(ℝ, F) f U x (s x)
  rw [mfderivWithin_of_isOpen hU hx]

variable [T2Space M]

/-- **The completion of the end field to the framing**: a smooth matrix-valued function `C` with
`C x (dι (τ v)) = v - dJ (τ v)` away from infinity, for an immersion `ι`. -/
theorem exists_completion [CompactSpace M] (h : IsStandardAtInfinity o e r τ) {n : ℕ}
    {ι : M → EuclideanSpace ℝ (Fin n)} (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
    (hιd : ∀ x : M, Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x)) :
    ∃ C : M → EuclideanSpace ℝ (Fin n) →L[ℝ] E₃,
      ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] E₃) ∞ C ∧
      ∀ x, x ≠ e 0 → ∀ v : E₃,
        C x (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x (τ x v)) =
          v - (show E₃ from mfderiv (𝓡 3) 𝓘(ℝ, E₃) (invertedEndField e r) x (τ x v)) := by
  let t : M → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] E₃) := fun x => {C | x ≠ e 0 → ∀ v : E₃,
    C (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x (τ x v)) =
      v - (show E₃ from mfderiv (𝓡 3) 𝓘(ℝ, E₃) (invertedEndField e r) x (τ x v))}
  have hconv : ∀ x, Convex ℝ (t x) := by
    intro x A hA B hB a b _ _ hab hx v
    show a • A _ + b • B _ = _
    rw [hA hx v, hB hx v, ← add_smul, hab, one_smul]
  suffices hloc : ∀ x, ∃ U ∈ 𝓝 x, ∃ g : M → EuclideanSpace ℝ (Fin n) →L[ℝ] E₃,
      ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] E₃) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y by
    obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 3) hconv hloc
    exact ⟨g, g.contMDiff, fun x hx v => hg x hx v⟩
  intro x₀
  have hr := h.2.1
  by_cases hx₀ : x₀ = e 0
  · refine ⟨e '' ball 0 (r / 4), ?_, fun _ => 0, contMDiffOn_const, ?_⟩
    · rw [hx₀]
      exact (h.1.isOpen_image isOpen_ball (ball_subset_ball (by linarith [h.2.2.1]))).mem_nhds
        (mem_image_of_mem e (mem_ball_self (by linarith)))
    · rintro _ ⟨w, hw, rfl⟩ hne v
      rw [h.mfderiv_invertedEndField (fun h0 => hne (by rw [h0]))
        (mem_ball_zero_iff.1 hw), sub_self]
      rfl
  -- the matrices of the two derivatives in the frame
  have hU : IsOpen ({e 0}ᶜ : Set M) := isOpen_compl_singleton
  have hsec := fun i => h.2.2.2.1.contMDiffOn i
  let col : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F], (M → F) → M → E₃ →L[ℝ] F :=
    fun F _ _ f y => ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
      (mfderiv (𝓡 3) 𝓘(ℝ, F) f y (τ y (EuclideanSpace.single i 1)) : F)
  have hcol : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (f : M → F),
      (∀ y ∈ ({e 0}ᶜ : Set M), ContMDiffAt (𝓡 3) 𝓘(ℝ, F) ∞ f y) →
      ContMDiffOn (𝓡 3) 𝓘(ℝ, E₃ →L[ℝ] F) ∞ (col F f) {e 0}ᶜ ∧
        ∀ y v, col F f y v = (mfderiv (𝓡 3) 𝓘(ℝ, F) f y (τ y v) : F) := by
    intro F _ _ f hf
    refine ⟨contMDiffOn_finsetSum fun i _ => ?_, fun y v => ?_⟩
    · exact (ContinuousLinearMap.smulRightL ℝ E₃ F (EuclideanSpace.proj (𝕜 := ℝ) i)).contDiff
        |>.contMDiff.comp_contMDiffOn (contMDiffOn_mfderiv_field hU hf (hsec i))
    · let A : E₃ →ₗ[ℝ] F :=
        (show E₃ →ₗ[ℝ] F from (mfderiv (𝓡 3) 𝓘(ℝ, F) f y).toLinearMap.comp (τ y).toLinearMap)
      have hA : ((col F f y : E₃ →L[ℝ] F) : E₃ →ₗ[ℝ] F) = A := by
        refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun j => ?_
        rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        show (∑ i : Fin 3, ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
          (mfderiv (𝓡 3) 𝓘(ℝ, F) f y (τ y (EuclideanSpace.single i 1)) : F)) :
            E₃ →L[ℝ] F) (EuclideanSpace.single j 1) = _
        rw [sum_apply, Finset.sum_eq_single j (fun i _ hij => by
          show (EuclideanSpace.single j (1 : ℝ)) i • (mfderiv (𝓡 3) 𝓘(ℝ, F) f y
            (τ y (EuclideanSpace.single i 1)) : F) = 0
          rw [show (EuclideanSpace.single j (1 : ℝ)) i = 0 by simp [hij]]
          exact zero_smul ℝ _) (by simp)]
        show (EuclideanSpace.single j (1 : ℝ)) j • (mfderiv (𝓡 3) 𝓘(ℝ, F) f y
          (τ y (EuclideanSpace.single j 1)) : F) = _
        rw [show (EuclideanSpace.single j (1 : ℝ)) j = 1 by simp]
        exact one_smul ℝ _
      exact DFunLike.congr_fun hA v
  obtain ⟨hPs, hP⟩ := hcol _ ι fun y _ => hι y
  obtain ⟨hJs, hJ⟩ := hcol E₃ (invertedEndField e r) fun y hy => h.contMDiffAt_invertedEndField hy
  set P := col (EuclideanSpace ℝ (Fin n)) ι
  set Q := fun y => ContinuousLinearMap.id ℝ E₃ - col E₃ (invertedEndField e r) y
  have hPi : Injective (P x₀) := fun a b hab => (τ x₀).injective (hιd x₀ (by
    rw [← hP, ← hP]
    exact hab))
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective
    (P x₀ : E₃ →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (LinearMap.ker_eq_bot.2 hPi)
  set L := LinearMap.toContinuousLinearMap L₀
  set S := fun y => L.comp (P y)
  have hS₀ : S x₀ = ContinuousLinearMap.id ℝ E₃ :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL₀ v
  have hunit : ∀ᶠ y in 𝓝 x₀, IsUnit (S y) := by
    have hc : ContinuousAt S x₀ :=
      ((ContinuousLinearMap.compL ℝ E₃ (EuclideanSpace ℝ (Fin n)) E₃
        L).continuous.continuousAt).comp
        (hPs.continuousOn.continuousAt (hU.mem_nhds hx₀))
    exact hc.eventually (f := S) (Units.isOpen.mem_nhds (by rw [hS₀]; exact isUnit_one))
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hunit.and (hU.eventually_mem hx₀))
  refine ⟨V, hVo.mem_nhds hxV, fun y => (Q y).comp ((Ring.inverse (S y)).comp L), ?_, ?_⟩
  · intro y hy
    obtain ⟨⟨u, hu⟩, hy0⟩ := hV y hy
    have hPy := (hPs y hy0).contMDiffAt (hU.mem_nhds hy0)
    have hSy : ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃ →L[ℝ] E₃) ∞ S y :=
      (contMDiffAt_const (c := L)).clm_comp hPy
    have hinv : ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃ →L[ℝ] E₃) ∞ (fun y => Ring.inverse (S y)) y := by
      have hr : ContDiffAt ℝ ∞ (Ring.inverse : (E₃ →L[ℝ] E₃) → E₃ →L[ℝ] E₃) (S y) := by
        rw [← hu]
        exact contDiffAt_ringInverse ℝ u
      exact hr.comp_contMDiffAt hSy
    have hQy : ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃ →L[ℝ] E₃) ∞ Q y :=
      contMDiffAt_const.sub ((hJs y hy0).contMDiffAt (hU.mem_nhds hy0))
    exact (hQy.clm_comp (hinv.clm_comp contMDiffAt_const)).contMDiffWithinAt
  · intro y hy _ v
    obtain ⟨hu, -⟩ := hV y hy
    have hS : Ring.inverse (S y) (S y v) = v :=
      congrArg (fun T : E₃ →L[ℝ] E₃ => T v) (Ring.inverse_mul_cancel _ hu)
    show Q y (Ring.inverse (S y) (L (mfderiv (𝓡 3) 𝓘(ℝ, _) ι y (τ y v)))) = _
    rw [← hP, show L (P y v) = S y v from rfl, hS]
    show v - col E₃ (invertedEndField e r) y v = _
    rw [hJ]

end IsStandardAtInfinity

end Manifold

end
