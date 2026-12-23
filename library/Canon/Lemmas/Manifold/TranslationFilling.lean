/-
Fillings of the frame of translations of three-space over the point at infinity.
-/
import Canon.Manifold.FramingNumber
import Canon.Lemmas.Bordism.StableInvariance.SphereDisc
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SphereBall

/-!
# Filling the frame of translations at the point at infinity

Two parametrisations `φ`, `e` of the three-sphere without a point, glued by the inversion, make it
three-space with a point at infinity.  Seen from infinity the frame of translations is
`w ↦ |w|² - 2 w wᵀ`, which extends over the ball as `w ↦ (|w|² - a²) - 2 w wᵀ - 2 a [w]ₓ` for a
function `a` which is zero away from a small ball and does not vanish at zero: up to a factor
this is a rotation composed with the antipodal map.

## Main result

* `Manifold.exists_filledTranslations`.
-/

open Set Module Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold

namespace TranslationFilling

/-- Three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sphere of four-space. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The cross product of three-space. -/
def cross (w v : E3) : E3 :=
  !₂[w 1 * v 2 - w 2 * v 1, w 2 * v 0 - w 0 * v 2, w 0 * v 1 - w 1 * v 0]

/-- The map `(|w|² - a²) - 2 w wᵀ - 2 a [w]ₓ`. -/
def turn (a : ℝ) (w : E3) : E3 →ₗ[ℝ] E3 where
  toFun v := (‖w‖ ^ 2 - a ^ 2) • v - (2 * ⟪w, v⟫) • w - (2 * a) • cross w v
  map_add' u v := by
    ext i
    fin_cases i <;> simp [cross, inner_add_right] <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [cross, inner_smul_right] <;> ring

theorem turn_apply (a : ℝ) (w v : E3) :
    turn a w v = (‖w‖ ^ 2 - a ^ 2) • v - (2 * ⟪w, v⟫) • w - (2 * a) • cross w v :=
  rfl

theorem norm_sq_three (w : E3) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem inner_three (w v : E3) : ⟪w, v⟫ = w 0 * v 0 + w 1 * v 1 + w 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem det_turn (a : ℝ) (w : E3) : LinearMap.det (turn a w) = -(a ^ 2 + ‖w‖ ^ 2) ^ 3 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, turn_apply, cross, inner_three, norm_sq_three]
  ring

theorem det_turn_neg {a : ℝ} {w : E3} (h : 0 < a ^ 2 + ‖w‖ ^ 2) :
    LinearMap.det (turn a w) < 0 := by
  rw [det_turn]
  linarith [pow_pos h 3]

/-- A cutoff which is one at zero and zero outside the ball of radius `1 / 8`. -/
def cap (w : E3) : ℝ := Real.smoothTransition (1 - 128 * ‖w‖ ^ 2)

theorem contDiff_cap : ContDiff ℝ ∞ cap :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

theorem cap_pos (w : E3) : 0 < cap w ^ 2 + ‖w‖ ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [cap]
  · have := norm_pos_iff.2 hw
    positivity

theorem cap_eq_zero {w : E3} (hw : 1 / 8 ≤ ‖w‖) : cap w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem contDiff_turn_cap (v : E3) : ContDiff ℝ ∞ fun w => turn (cap w) w v := by
  have hc : ContDiff ℝ ∞ fun w : E3 => cross w v := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [cross] <;> fun_prop
  have hn : ContDiff ℝ ∞ fun w : E3 => ‖w‖ ^ 2 := contDiff_norm_sq ℝ
  have hi : ContDiff ℝ ∞ fun w : E3 => ⟪w, v⟫ := contDiff_id.inner ℝ contDiff_const
  simp only [turn_apply]
  exact (((hn.sub (contDiff_cap.pow 2)).smul contDiff_const).sub
    ((contDiff_const.mul hi).smul contDiff_id)).sub ((contDiff_const.mul contDiff_cap).smul hc)

/-- The filling of the frame of translations. -/
def fill (w : E3) : E3 ≃ₗ[ℝ] E3 :=
  LinearMap.equivOfDetNeZero (turn (cap w) w) (det_turn_neg (cap_pos w)).ne

theorem coe_fill (w : E3) : (fill w : E3 →ₗ[ℝ] E3) = turn (cap w) w := by
  unfold fill LinearMap.equivOfDetNeZero
  exact LinearEquiv.coe_ofIsUnitDet _

theorem fill_apply (w v : E3) : fill w v = turn (cap w) w v :=
  congrArg (fun L : E3 →ₗ[ℝ] E3 => L v) (coe_fill w)

/-- Away from zero the differential of the inversion is a turn without rotation. -/
theorem fderiv_inversion_eq_turn {x : E3} (hx : x ≠ 0) (v : E3) :
    fderiv ℝ (EuclideanGeometry.inversion (0 : E3) 1) x v =
      turn 0 (EuclideanGeometry.inversion (0 : E3) 1 x) v := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [(EuclideanGeometry.hasFDerivAt_inversion hx).fderiv, turn_apply, inversion_zero_one]
  simp [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    norm_smul, inner_smul_left, smul_smul, two_nsmul, mul_pow, smul_sub]
  match_scalars <;> field_simp
  ring

theorem turn_zero_eq_fill {w : E3} (hw : 1 / 8 ≤ ‖w‖) (v : E3) : turn 0 w v = fill w v := by
  rw [fill_apply, cap_eq_zero hw]

/-- The inversion reverses the orientation of three-space. -/
theorem preservesAt_neg_inversion {x : E3} (hx : x ≠ 0) :
    (Orientation.euclidean 3).PreservesAt (-Orientation.euclidean 3)
      (EuclideanGeometry.inversion (0 : E3) 1) x := by
  have hx' : EuclideanGeometry.inversion (0 : E3) 1 x ≠ 0 := by
    rw [Ne, EuclideanGeometry.inversion_eq_center one_ne_zero]
    exact hx
  have hd : LinearMap.det (turn 0 (EuclideanGeometry.inversion (0 : E3) 1 x)) < 0 :=
    det_turn_neg (by have := norm_pos_iff.2 hx'; positivity)
  obtain ⟨A, hA⟩ : ∃ A : E3 ≃ₗ[ℝ] E3,
      (A : E3 →ₗ[ℝ] E3) = turn 0 (EuclideanGeometry.inversion (0 : E3) 1 x) := by
    refine ⟨LinearMap.equivOfDetNeZero _ hd.ne, ?_⟩
    unfold LinearMap.equivOfDetNeZero
    exact LinearEquiv.coe_ofIsUnitDet _
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact (congrArg (fun L : E3 →ₗ[ℝ] E3 => L v) hA).trans (fderiv_inversion_eq_turn hx v).symm
  · refine (Orientation.reindex_finCongr_self _ _).trans ?_
    suffices h : _root_.Orientation.map (Fin (finrank ℝ E3)) A
        ((Orientation.euclidean 3).toFun x) = -(Orientation.euclidean 3).toFun x from h
    refine (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 ?_
    rw [hA]
    exact hd

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  {f : E3 → X} (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) (g : E3 → E3 ≃ₗ[ℝ] E3)

/-- The frame carried by `f` from the frame `g` of three-space. -/
def pushFrame (p : X) : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  (g (invFun f p)).trans
    (show E3 ≃ₗ[ℝ] E3 from
      ((hf (invFun f p)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv)

omit [IsManifold (𝓡 3) ∞ X] in
theorem pushFrame_apply (hi : Injective f) (x v : E3) :
    pushFrame hf g (f x) v = mfderiv (𝓡 3) (𝓡 3) f x (g x v) := by
  have h : ∀ y, y = x → (show E3 from ((hf y).mfderivToContinuousLinearEquiv
      (n := ∞) (by simp)) (g y v)) = (show E3 from mfderiv (𝓡 3) (𝓡 3) f x (g x v)) := by
    rintro y rfl
    exact DFunLike.congr_fun ((hf y).mfderivToContinuousLinearEquiv_coe (by simp)) _
  exact h _ (leftInverse_invFun hi x)

theorem contMDiffOn_pushFrame (hi : Injective f) (v : E3) {U : Set E3} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ (fun x => g x v) U) :
    ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E3)) ∞
      (fun p => (⟨p, pushFrame hf g p v⟩ : TangentBundle (𝓡 3) X)) (f '' U) := by
  obtain ⟨Φ, hΦs, hΦ⟩ := exists_partialDiffeomorph_of_injective hf hi
  have ht : ∀ p ∈ f '' U, p ∈ Φ.target ∧ Φ.invFun p ∈ U := by
    rintro _ ⟨x, hx, rfl⟩
    have hxs : x ∈ Φ.source := by rw [hΦs]; trivial
    rw [← congrFun hΦ x]
    refine ⟨Φ.toPartialEquiv.map_source hxs, ?_⟩
    show Φ.toPartialEquiv.symm (Φ.toPartialEquiv x) ∈ U
    rwa [Φ.toPartialEquiv.left_inv hxs]
  have hsec : ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E3)) ∞
      (fun x : E3 => (⟨x, g x v⟩ : TangentBundle (𝓡 3) E3)) U := fun x hx =>
    (contMDiffAt_vectorSpace_iff_contDiffAt.2
      (hg.contDiffAt (hU.mem_nhds hx))).contMDiffWithinAt
  refine (((hf.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hsec).comp
    (Φ.contMDiffOn_invFun.mono fun p hp => (ht p hp).1) fun p hp => (ht p hp).2).congr
      fun p hp => ?_
  have hp' : f (Φ.invFun p) = p :=
    (congrFun hΦ _).symm.trans (Φ.toPartialEquiv.right_inv' (ht p hp).1)
  show (⟨p, pushFrame hf g p v⟩ : TangentBundle (𝓡 3) X) =
    ⟨f (Φ.invFun p), mfderiv (𝓡 3) (𝓡 3) f (Φ.invFun p) (g (Φ.invFun p) v)⟩
  rw [← pushFrame_apply hf g hi, hp']

theorem map_pushFrame (hi : Injective f) {o' : Orientation (𝓡 3) X} {x : E3}
    (ho : (Orientation.euclidean 3).PreservesAt o' f x)
    {c : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3))}
    (hg : _root_.Orientation.map (Fin (finrank ℝ E3)) (g x) ((Orientation.euclidean 3).toFun 0) =
      c) :
    (c = (Orientation.euclidean 3).toFun 0 →
      _root_.Orientation.map (Fin (finrank ℝ E3)) (pushFrame hf g (f x))
        ((Orientation.euclidean 3).toFun 0) = o'.toFun (f x)) ∧
    (c = -(Orientation.euclidean 3).toFun 0 →
      _root_.Orientation.map (Fin (finrank ℝ E3)) (pushFrame hf g (f x))
        ((Orientation.euclidean 3).toFun 0) = -o'.toFun (f x)) := by
  obtain ⟨A, hA, hAo⟩ := ho
  have hAo' : _root_.Orientation.map (Fin (finrank ℝ E3)) A ((Orientation.euclidean 3).toFun x) =
      o'.toFun (f x) := (Orientation.reindex_finCongr_self _ _).symm.trans hAo
  have he : pushFrame hf g (f x) = (g x).trans A :=
    LinearEquiv.ext fun v => (pushFrame_apply hf g hi x v).trans (hA _).symm
  have hco : (Orientation.euclidean 3).toFun x = (Orientation.euclidean 3).toFun 0 := rfl
  rw [hco] at hAo'
  have htr : _root_.Orientation.map (Fin (finrank ℝ E3)) ((g x).trans A)
      ((Orientation.euclidean 3).toFun 0) =
      _root_.Orientation.map (Fin (finrank ℝ E3)) A c := by
    rw [← hg]
    induction ((Orientation.euclidean 3).toFun 0) using Module.Ray.ind with
    | h v hv => rfl
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [he, htr, hc, hAo']
  · rw [he, htr, hc]
    exact (_root_.Orientation.map_neg A _).trans (congrArg Neg.neg hAo')

theorem isLocalFrameOn_of_contMDiffOn {F : (p : X) → E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {s : Set X}
    (h : ∀ v, ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E3)) ∞
      (fun p => (⟨p, F p v⟩ : TangentBundle (𝓡 3) X)) s) :
    IsLocalFrameOn (𝓡 3) E3 ∞ (fun i p => F p (EuclideanSpace.single i 1)) s where
  linearIndependent {p} _ := by
    rw [show (fun i => F p (EuclideanSpace.single i 1)) =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (F p) : Fin 3 → _) from
        funext fun i => by simp]
    exact Basis.linearIndependent _
  generating {p} _ := by
    refine le_of_eq ?_
    rw [show (fun i => F p (EuclideanSpace.single i 1)) =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (F p) : Fin 3 → _) from
        funext fun i => by simp]
    exact (Basis.span_eq _).symm
  contMDiffOn i := h _

theorem continuous_frame_of_contMDiff {F : (p : X) → E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (h : ∀ v, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E3)) ∞
      (fun p => (⟨p, F p v⟩ : TangentBundle (𝓡 3) X))) :
    Continuous fun q : X × E3 => (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡 3) X) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_fst, ?_⟩
  let t := trivializationAt E3 (TangentSpace (𝓡 3) (M := X)) q₀.1
  have hc : ∀ v, ContinuousAt (fun p => (t ⟨p, F p v⟩).2) q₀.1 := fun v =>
    ((Bundle.contMDiffAt_section _).1 (h v q₀.1)).continuousAt
  have hlin : ∀ᶠ q : X × E3 in 𝓝 q₀, (t ⟨q.1, F q.1 q.2⟩).2 =
      ∑ i : Fin 3, q.2 i • (t ⟨q.1, F q.1 (EuclideanSpace.single i 1)⟩).2 := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      (t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' q₀.1))] with q hq
    have hl : ∀ u, (t ⟨q.1, u⟩).2 = t.linearMapAt ℝ q.1 u := fun u => by
      rw [t.coe_linearMapAt_of_mem hq]
    simp only [hl]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr q.2]
    simp [map_sum, map_smul]
  refine ContinuousAt.congr ?_ (EventuallyEq.symm hlin)
  exact tendsto_finsetSum _ fun i _ =>
    (((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousAt).smul
      (ContinuousAt.comp (f := Prod.fst) (hc _) continuousAt_fst)

variable {φ e : E3 → S3}

/-- A map of three-space which is a local diffeomorphism and preserves orientation at one point
does so everywhere. -/
theorem preservesAt_of_exists {o' : Orientation (𝓡 3) X}
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (h : ∃ x, (Orientation.euclidean 3).PreservesAt o' f x) (x : E3) :
    (Orientation.euclidean 3).PreservesAt o' f x := by
  let S : Set E3 := {x | (Orientation.euclidean 3).PreservesAt o' f x}
  have ho : ∀ o'' : Orientation (𝓡 3) X,
      IsOpen {x | (Orientation.euclidean 3).PreservesAt o'' f x} := fun o'' =>
    isOpen_iff_eventually.2 fun y hy => hy.eventually ((hf y).contMDiffAt.of_le (by simp))
  have hc : IsClopen S := by
    refine ⟨⟨?_⟩, ho o'⟩
    have : Sᶜ = {x | (Orientation.euclidean 3).PreservesAt (-o') f x} := by
      ext y
      exact ⟨fun hy => ((Orientation.preservesAt_or_neg _ o'
        ((hf y).mfderivToContinuousLinearEquiv (n := ∞) (by simp)).bijective)).resolve_left hy,
        fun hy hy' => hy'.not_neg hy⟩
    rw [this]
    exact ho _
  exact (IsClopen.eq_univ hc h).symm.subset (mem_univ x)

/-- The frame of translations carried by `φ`, with an arbitrary value at the point at
infinity. -/
abbrev translated (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (p : S3) :
    E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  pushFrame hφ (fun _ => LinearEquiv.refl ℝ E3) p

open scoped Classical in
/-- Its filling: the filling carried by `e` where `e` reaches, the translations elsewhere. -/
def filled (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    (p : S3) : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  if p ∈ range e then pushFrame he fill p else translated hφ p

end TranslationFilling

open TranslationFilling

/-- **The filled frame of translations.**  For parametrisations `φ`, `e` of the three-sphere
without a point glued by the inversion, `φ` preserving orientation at some point, the frame of
translations of `φ` is standard at infinity and has a smooth positive filling. -/
theorem exists_filledTranslations
    {φ e : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    (hφi : Injective φ) (hei : Injective e)
    (hφr : range φ = {e 0}ᶜ)
    (hglue : ∀ w, w ≠ 0 → φ (EuclideanGeometry.inversion 0 1 w) = e w)
    (ho : ∃ x, (Orientation.euclidean 3).PreservesAt (sphereOrientation 3) φ x) :
    ∃ (τ τ' : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
      (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ x v, τ (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x v) ∧
      IsStandardAtInfinity (sphereOrientation 3) e (1 / 2) τ ∧
      IsFilledFraming e (1 / 4) h τ τ' ∧ IsFraming (sphereOrientation 3) τ' ∧
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i p => τ' p (EuclideanSpace.single i 1)) univ := by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  let inv : E → E := EuclideanGeometry.inversion 0 1
  have hinv0 : ∀ {w : E}, w ≠ 0 → inv w ≠ 0 := fun {w} hw => by
    rw [Ne, EuclideanGeometry.inversion_eq_center one_ne_zero]
    exact hw
  have hinv2 : ∀ w : E, inv (inv w) = w := fun w =>
    EuclideanGeometry.inversion_inversion _ one_ne_zero w
  have hinvd : ∀ {w : E}, w ≠ 0 → MDifferentiableAt (𝓡 3) (𝓡 3) inv w := fun {w} hw =>
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hw (n := (1 : ℕ∞))
      ).differentiableAt (by simp) |>.mdifferentiableAt
  have hglue' : ∀ x, x ≠ 0 → φ x = e (inv x) := fun x hx => by
    rw [← hglue _ (hinv0 hx)]
    exact congrArg φ (hinv2 x).symm
  have hd : ∀ w : E, w ≠ 0 → ∀ v, mfderiv (𝓡 3) (𝓡 3) φ (inv w) v =
      mfderiv (𝓡 3) (𝓡 3) e w (fderiv ℝ inv (inv w) v) := fun w hw v => by
    have hev : φ =ᶠ[𝓝 (inv w)] e ∘ inv :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds (hinv0 hw)) hglue'
    rw [hev.mfderiv_eq, mfderiv_comp (inv w)
      ((he _).contMDiffAt.mdifferentiableAt (by simp)) (hinvd (hinv0 hw)), hinv2,
      ← mfderiv_eq_fderiv]
    rfl
  have hφo : ∀ x, (Orientation.euclidean 3).PreservesAt (sphereOrientation 3) φ x := fun x =>
    preservesAt_of_exists hφ ho x
  have heo : ∀ w, (Orientation.euclidean 3).PreservesAt (-sphereOrientation 3) e w := by
    obtain ⟨w, hw⟩ : ∃ w : E, w ≠ 0 := ⟨EuclideanSpace.single 0 1, fun h => by
      simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h⟩
    refine fun u => preservesAt_of_exists he ⟨w, ?_⟩ u
    refine Orientation.PreservesAt.congr_of_eventuallyEq
      (Orientation.PreservesAt.comp (g := φ) (f := inv) (hφo _).neg
        (preservesAt_neg_inversion hw) ((hφ _).contMDiffAt.mdifferentiableAt (by simp))
        (hinvd hw)) ?_
    exact Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hw) hglue
  let τ := translated hφ
  let τ' := filled hφ he
  have hτ : ∀ x v, τ (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x v := fun x v =>
    pushFrame_apply hφ _ hφi x v
  have hτe : ∀ w, w ≠ 0 → ∀ v, τ (e w) v =
      mfderiv (𝓡 3) (𝓡 3) e w (fderiv ℝ inv (inv w) v) := fun w hw v => by
    have h : ∀ p, p = φ (inv w) → (show E from τ p v) =
        (show E from mfderiv (𝓡 3) (𝓡 3) φ (inv w) v) := by
      rintro _ rfl
      exact hτ _ v
    exact (h _ (hglue w hw).symm).trans (hd w hw v)
  have hin : ∀ w, τ' (e w) = pushFrame he fill (e w) := fun w => if_pos ⟨w, rfl⟩
  have hout : ∀ p, p ∉ e '' Metric.closedBall 0 (1 / 4) → τ' p = τ p := fun p hp => by
    by_cases hr : p ∈ range e
    · obtain ⟨w, rfl⟩ := hr
      have hw : 1 / 4 < ‖w‖ := not_le.1 fun h => hp ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
      have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; linarith
      rw [hin]
      refine LinearEquiv.ext fun v => ?_
      rw [pushFrame_apply he _ hei, hτe w hw0, fderiv_inversion_eq_turn (hinv0 hw0)]
      refine congrArg (mfderiv (𝓡 3) (𝓡 3) e w) ?_
      exact ((congrArg (fun u => turn 0 u v) (hinv2 w)).trans
        (turn_zero_eq_fill (by linarith) v)).symm
    · exact if_neg hr
  have hmapτ : ∀ x, _root_.Orientation.map (Fin (finrank ℝ E)) (τ (φ x))
      ((Orientation.euclidean 3).toFun 0) = (sphereOrientation 3).toFun (φ x) := fun x => by
    refine (map_pushFrame hφ _ hφi (hφo x) (c := (Orientation.euclidean 3).toFun 0) ?_).1 rfl
    rw [_root_.Orientation.map_refl]
    rfl
  have hfill : ∀ w, _root_.Orientation.map (Fin (finrank ℝ E)) (fill w)
      ((Orientation.euclidean 3).toFun 0) = -(Orientation.euclidean 3).toFun 0 := fun w => by
    refine (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp [E])).2 ?_
    rw [coe_fill]
    exact det_turn_neg (cap_pos w)
  have hτ'o : ∀ p, _root_.Orientation.map (Fin (finrank ℝ E)) (τ' p)
      ((Orientation.euclidean 3).toFun 0) = (sphereOrientation 3).toFun p := fun p => by
    by_cases hr : p ∈ range e
    · obtain ⟨w, rfl⟩ := hr
      rw [hin, (map_pushFrame he _ hei (heo w) (hfill w)).2 rfl]
      exact neg_neg ((sphereOrientation 3).toFun (e w))
    · obtain ⟨x, rfl⟩ : p ∈ range φ := by
        rw [hφr]
        exact fun h => hr ⟨0, (mem_singleton_iff.1 h).symm⟩
      rw [hout _ (fun h => hr (image_subset_range _ _ h))]
      exact hmapτ x
  have hτs : ∀ v, ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E)) ∞
      (fun p => (⟨p, τ p v⟩ : TangentBundle (𝓡 3) _)) {e 0}ᶜ := fun v =>
    hφr ▸ image_univ (f := φ) ▸ contMDiffOn_pushFrame hφ _ hφi v isOpen_univ contDiffOn_const
  have hτ's : ∀ v, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E)) ∞
      (fun p => (⟨p, τ' p v⟩ : TangentBundle (𝓡 3) _)) := fun v p => by
    by_cases hr : p ∈ range e
    · refine ((contMDiffOn_pushFrame he fill hei v isOpen_univ
        (by simpa only [fill_apply] using (contDiff_turn_cap v).contDiffOn)).contMDiffAt
        (image_univ ▸ he.isOpenMap.isOpen_range.mem_nhds hr)).congr_of_eventuallyEq ?_
      filter_upwards [he.isOpenMap.isOpen_range.mem_nhds hr] with q hq
      rw [show τ' q = _ from if_pos hq]
    · have hne : p ∉ e '' Metric.closedBall 0 (1 / 4) := fun h => hr (image_subset_range _ _ h)
      have hp : p ≠ e 0 := fun h => hr ⟨0, h.symm⟩
      have hcl : IsClosed (e '' Metric.closedBall 0 (1 / 4)) :=
        ((isCompact_closedBall (0 : E) _).image he.contMDiff.continuous).isClosed
      refine ((hτs v).contMDiffAt (isOpen_compl_singleton.mem_nhds hp)).congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hne] with q hq
      rw [hout q hq]
  refine ⟨τ, τ', fill, hτ, ⟨⟨he.isLocalDiffeomorphOn _, hei.injOn, fun w _ => heo w⟩,
    by norm_num, by norm_num, isLocalFrameOn_of_contMDiffOn hτs, fun p hp => ?_,
    fun w hw _ v => hτe w hw v⟩, ⟨hout, fun w _ v => ?_⟩,
    ⟨continuous_frame_of_contMDiff hτ's, hτ'o⟩,
    isLocalFrameOn_of_contMDiffOn fun v => (hτ's v).contMDiffOn⟩
  · obtain ⟨x, rfl⟩ : p ∈ range φ := by rw [hφr]; exact hp
    exact hmapτ x
  · rw [hin]
    exact pushFrame_apply he fill hei w v

end Manifold

end
