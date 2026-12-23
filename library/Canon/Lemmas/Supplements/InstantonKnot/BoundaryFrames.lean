/-
Frames along the boundary of the fibre of an angle about a knot.
-/
import Canon.Lemmas.Supplements.InstantonKnot.FibreSurface
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Surface.FrameParity.Parity

/-!
# Frames along the boundary of a fibre

A smooth frame of a 3-manifold turns tangent vectors into triples.  So two independent vector fields
along a loop give a loop of orthonormal frames of space, which is null-homotopic or not.  Along the
boundary of the fibre of an angle about a knot it is not, for the fields of the disc coordinate of a
tube whose longitude is this boundary.  For the fibre is a compact surface with one boundary circle,
and its tangent planes, with a normal, make a formal immersion in space.

## Main definitions and results

* `Supplements.frameCoords he x`: the coordinates of tangent vectors in a frame.
* `Supplements.frameGrad e f x`: the gradient of a function in a frame.
* `Supplements.levelImmersion`: a surface in a level of a function, read in a frame.
* `Supplements.loopSign_disc`: the loop of the disc coordinate along the longitude.
-/

open Set Filter Function Topology Matrix Skein.FrameSign
open scoped Manifold ContDiff Real

noncomputable section

namespace Supplements

open GaugeAnalysis.KnotExterior

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The coordinates of tangent vectors in a frame. -/
def frameCoords (x : M) : TangentSpace (𝓡 3) x →ₗ[ℝ] Fin 3 → ℝ :=
  LinearMap.pi fun i => he.coeff i x

/-- The coordinates are continuous. -/
theorem continuous_frameCoords :
    Continuous fun v : TangentBundle (𝓡 3) M => frameCoords he v.1 v.2 :=
  (Manifold.contMDiff_frame_coeff_totalSpace he).continuous

/-- The gradient of a function in a frame. -/
def frameGrad (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (f : M → ℝ) (x : M) : Fin 3 → ℝ :=
  fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (e i x)

/-- The gradient gives the differential. -/
theorem frameGrad_dotProduct (f : M → ℝ) (x : M) (v : TangentSpace (𝓡 3) x) :
    frameGrad e f x ⬝ᵥ frameCoords he x v = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v := by
  let L : TangentSpace (𝓡 3) x →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x
  have h := congrArg L ((he.toBasisAt (mem_univ x)).sum_repr v)
  rw [map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [map_smul, he.toBasisAt_coe, smul_eq_mul, mul_comm]
  simp [frameGrad, frameCoords, IsLocalFrameOn.coeff, L]
  rfl

/-- The coordinates are injective. -/
theorem injective_frameCoords (x : M) : Injective (frameCoords he x) := fun v w h =>
  (he.toBasisAt (mem_univ x)).ext_elem fun i => by
    simpa [frameCoords, IsLocalFrameOn.coeff] using congrFun h i

include he in
/-- The gradient is continuous. -/
theorem continuousOn_frameGrad {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U) : ContinuousOn (frameGrad e f) U := by
  refine continuousOn_pi.2 fun i => ?_
  have h1 := (hf.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).comp
    ((he.contMDiffOn i).continuousOn.mono (subset_univ U)) fun x hx => hx
  have h2 := continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous
  refine (h2.comp_continuousOn h1).congr fun x hx => ?_
  simp [tangentMapWithin, mfderivWithin_of_isOpen hU hx, frameGrad]
  rfl

/-- A surface in a level of a function, read in a frame. -/
def levelImmersion {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] {j : F → M} (hj : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j)
    (hji : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j x)) {f : M → ℝ}
    (hf : Continuous fun x => frameGrad e f (j x))
    (hfd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (j x)) (h0 : ∀ x, f (j x) = 0)
    (hd : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (j x) ≠ 0) : Surface.FormalImmersion (𝓡∂ 2) F where
  map x := frameCoords he (j x) ∘ₗ (mfderiv (𝓡∂ 2) (𝓡 3) j x).toLinearMap
  normal x := frameGrad e f (j x)
  continuous_map := by
    have h1 : Continuous (tangentMap (𝓡∂ 2) (𝓡 3) j) := hj.continuous_tangentMap (by simp)
    have h2 := (continuous_frameCoords he).comp h1
    exact h2
  continuous_normal := hf
  injective x := (injective_frameCoords he _).comp (hji x)
  notMem_range := by
    rintro x ⟨v, hv⟩
    have h1 := frameGrad_dotProduct he f (j x) (mfderiv (𝓡∂ 2) (𝓡 3) j x v)
    have h2 := mfderiv_comp x (hfd x) ((hj x).mdifferentiableAt (by simp))
    rw [show f ∘ j = fun _ => 0 from funext h0, mfderiv_const] at h2
    have h3 : frameGrad e f (j x) = 0 := dotProduct_self_eq_zero.1
      ((congrArg (frameGrad e f (j x) ⬝ᵥ ·) hv.symm).trans
        (h1.trans (DFunLike.congr_fun h2 v).symm))
    refine hd x (ContinuousLinearMap.ext fun w => ?_)
    exact (frameGrad_dotProduct he f (j x) w).symm.trans (by rw [h3, zero_dotProduct]; rfl)

variable {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) {φ : ℂ → ℂ} {θ : M → ℂ}
  (hφ : HasFDerivAt (fun z => (φ z).im) Complex.imCLM 1) (hφ1 : ∀ z, ‖z‖ = 1 → (φ z = 1 ↔ z = 1))
  (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ) (hn : ∀ y ∉ K.carrier, ‖θ y‖ = 1)
  (hr : ∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0)
  (hT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = φ (w / ‖w‖))

include hφ hθ hT in
/-- The gradients of the radius and of the angle along the longitude. -/
theorem grad_dotProduct_tube [T2Space M] (t a b : ℝ) (v : ℝ × ℂ) :
    (a • frameGrad e (levelFn T) (T 0 (t, 1)) + b • frameGrad e (fun y => (θ y).im) (T 0 (t, 1))) ⬝ᵥ
      frameCoords he (T 0 (t, 1)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, 1) v) =
        2 * a * v.2.re + b * v.2.im := by
  have h1 := mfderiv_comp (t, (1 : ℂ)) (((contMDiff_levelFn T) (T 0 (t, 1))).mdifferentiableAt
    (by simp)) ((T.contMDiff_self 0 _).mdifferentiableAt (by simp))
  have h2 := mfderiv_levelFn_comp T (t := t) (w := 1) (by simp) v
  rw [h1] at h2
  have h3 : frameGrad e (levelFn T) (T 0 (t, 1)) ⬝ᵥ frameCoords he (T 0 (t, 1))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, 1) v) = 2 * v.2.re :=
    (frameGrad_dotProduct he _ _ _).trans (h2.trans (show (2 : ℝ) * ((1 : ℂ).re * v.2.re +
      (1 : ℂ).im * v.2.im) = 2 * v.2.re by simp))
  have h4 := (frameGrad_dotProduct he (fun y => (θ y).im) _ _).trans
    (mfderiv_im_angle T hφ hθ hT t v)
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, h3, h4, smul_eq_mul, smul_eq_mul]
  ring

include he hφ hθ hT in
/-- The gradients are independent along the longitude. -/
theorem eq_zero_of_grad_eq_zero [T2Space M] {t a b : ℝ} (h : a • frameGrad e (levelFn T)
    (T 0 (t, 1)) + b • frameGrad e (fun y => (θ y).im) (T 0 (t, 1)) = 0) : a = 0 ∧ b = 0 := by
  have h1 := grad_dotProduct_tube he T hφ hθ hT t a b (0, 1)
  have h2 := grad_dotProduct_tube he T hφ hθ hT t a b (0, Complex.I)
  rw [h, zero_dotProduct] at h1 h2
  simp at h1 h2
  exact ⟨h1, h2.symm⟩

/-- Pairs of vector fields along a circle that stay independent give frames of the same sign. -/
theorem loopSign_eq_of_segment {u u' v v' : C(Circle, Fin 3 → ℝ)} {κ κ' : C(Circle, Frame)}
    (hκ : ∀ z, κ z = flagFrame (u z) (v z)) (hκ' : ∀ z, κ' z = flagFrame (u' z) (v' z))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z (a b : ℝ), a • ((1 - s) • u z + s • u' z) +
      b • ((1 - s) • v z + s • v' z) = 0 → a = 0 ∧ b = 0) : loopSign κ = loopSign κ' := by
  refine loopSign_eq_of_homotopic ⟨⟨⟨fun p =>
    flagFrame ((1 - (p.1 : ℝ)) • u p.2 + (p.1 : ℝ) • u' p.2)
      ((1 - (p.1 : ℝ)) • v p.2 + (p.1 : ℝ) • v' p.2), ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · rw [← continuousOn_univ]
    refine continuousOn_flagFrame_comp (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun p _ => ?_
    rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
    exact h p.1 p.1.2 p.2
  · simp [hκ]
  · simp [hκ']

include he hφ hφ1 hθ hn hr hT in
/-- The gradients of the radius and of the angle are odd along the longitude. -/
theorem loopSign_grad [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    {κ : C(Circle, Frame)} (hκ : ∀ t : ℝ, κ (Circle.exp t) = flagFrame
      (frameGrad e (levelFn T) (T 0 (t, 1))) (frameGrad e (fun y => (θ y).im) (T 0 (t, 1)))) :
    loopSign κ = -1 := by
  obtain ⟨F, _, _, _, _, _, j, hj, hjr, hjs, hji, hjb⟩ := exists_fibreSurface T hφ hφ1 hθ hn hr hT o
  obtain ⟨γ, hγi, hγr, hγ⟩ := exists_longitude T hφ1 hT hj hjr
  have hK : ∀ x, j x ∉ K.carrier := fun x => GaugeAnalysis.KnotClosure.notMem_carrier
    ((mem_exterior_iff T _).2 (hjr.le ⟨x, rfl⟩).1)
  have hKo := K.isClosed_carrier.isOpen_compl
  have hθi : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (θ y).im) K.carrierᶜ :=
    Complex.imCLM.contMDiff.comp_contMDiffOn hθ
  have hθd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (θ y).im) (j x) := fun x =>
    (hθi.contMDiffAt (hKo.mem_nhds (hK x))).mdifferentiableAt (by simp)
  have hθ1 : ∀ x, θ (j x) = 1 := fun x => (hjr.le ⟨x, rfl⟩).2
  let S := levelImmersion he hjs hji
    ((continuousOn_frameGrad he hKo hθi).comp_continuous hjs.continuous hK) hθd
    (fun x => by simp [hθ1]) fun x => Manifold.mfderiv_im_ne_zero
      ((hθ.contMDiffAt (hKo.mem_nhds (hK x))).mdifferentiableAt (by simp)) (hθ1 x)
      (hr _ (hK x) (hθ1 x))
  have hVc : Continuous fun x => frameGrad e (levelFn T) (j x) := (continuousOn_univ.1
    (continuousOn_frameGrad he isOpen_univ (contMDiff_levelFn T).contMDiffOn)).comp hjs.continuous
  have key := S.prod_neg_loopSign_eq_one hVc (ι := Unit) (c := fun _ => γ) (κ := fun _ => κ)
    (fun p hp hpb t ht => ?_) (fun _ => hγi) (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    (by rw [iUnion_const, hγr, hjb]) fun _ z => ?_
  · simpa [neg_eq_iff_eq_neg] using key
  · obtain ⟨s, hs⟩ := exists_apply_one_eq T hφ1 hT (hjb.le (hpb t)) (hθ1 (p t))
    have hjd := (hjs (p t)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    let v : TangentSpace (𝓡∂ 2) (p t) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) p t (1 : ℝ)
    let a := frameCoords he (j (p t)) (mfderiv (𝓡∂ 2) (𝓡 3) j (p t) v)
    have ha : a ≠ 0 := fun h => ht (hji (p t) (injective_frameCoords he _
      (h.trans (map_zero _).symm) |>.trans (map_zero _).symm))
    have hN : frameGrad e (fun y => (θ y).im) (j (p t)) ⬝ᵥ a = 0 := by
      have h1 := mfderiv_comp (p t) (hθd (p t)) hjd
      rw [show (fun y => (θ y).im) ∘ j = fun _ => 0 from funext fun x => by simp [hθ1],
        mfderiv_const] at h1
      exact (frameGrad_dotProduct he _ _ _).trans (DFunLike.congr_fun h1 v).symm
    have hV : frameGrad e (levelFn T) (j (p t)) ⬝ᵥ a = 0 := by
      have h1 := mfderiv_comp t (((contMDiff_levelFn T).comp hjs (p t)).mdifferentiableAt (by simp))
        ((hp t).mdifferentiableAt (by simp))
      rw [mfderiv_comp (p t) ((contMDiff_levelFn T _).mdifferentiableAt (by simp)) hjd,
        show (levelFn T ∘ j) ∘ p = fun _ => 0 from funext fun t => hjb.le (hpb t),
        mfderiv_const] at h1
      exact (frameGrad_dotProduct he _ _ _).trans (DFunLike.congr_fun h1 (1 : ℝ)).symm
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fin.sum_univ_three] at hg
    change g 0 • a + g 1 • frameGrad e (levelFn T) (j (p t)) +
      g 2 • frameGrad e (fun y => (θ y).im) (j (p t)) = 0 at hg
    have h0 : g 0 = 0 := by
      have h1 := congrArg (· ⬝ᵥ a) hg
      simp only [add_dotProduct, smul_dotProduct, hV, hN, smul_zero, add_zero, zero_dotProduct,
        smul_eq_zero, dotProduct_self_eq_zero] at h1
      exact h1.resolve_right ha
    rw [h0, zero_smul, zero_add, ← hs] at hg
    obtain ⟨h1, h2⟩ := eq_zero_of_grad_eq_zero he T hφ hθ hT hg
    exact fun i => by fin_cases i <;> assumption
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hκ, ← hγ]
    rfl

include hφ hφ1 hθ hn hr hT in
/-- **The frames of the disc coordinate are odd along the longitude.** -/
theorem loopSign_disc [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    {R A : C(Circle, Fin 3 → ℝ)}
    (hR : ∀ t, R (Circle.exp t) = frameCoords he (T 0 (t, 1))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, 1) (((0 : ℝ), (1 : ℂ)) : ℝ × ℂ)))
    (hA : ∀ t, A (Circle.exp t) = frameCoords he (T 0 (t, 1))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, 1) (((0 : ℝ), Complex.I) : ℝ × ℂ)))
    {κ : C(Circle, Frame)} (hκ : ∀ z, κ z = flagFrame (R z) (A z)) : loopSign κ = -1 := by
  obtain ⟨l, hl⟩ := FurtherNotions.ClosureFrame.exists_circleMap (Y := Unit)
    (f := fun p => T 0 (p.1, 1)) ((T.contMDiff_self 0).continuous.comp (by fun_prop))
    fun t _ => T.periodic 0 t 1
  have hlc : Continuous fun z => l (z, ()) := by fun_prop
  have hlK : ∀ z, l (z, ()) ∉ K.carrier := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hl]
    exact GaugeAnalysis.KnotClosure.notMem_carrier ((mem_exterior_iff T _).2
      ((levelFn_eq_zero_iff T _).2 ⟨t, 1, by simp, rfl⟩).ge)
  let V : C(Circle, Fin 3 → ℝ) := ⟨fun z => frameGrad e (levelFn T) (l (z, ())),
    (continuousOn_univ.1 (continuousOn_frameGrad he isOpen_univ
      (contMDiff_levelFn T).contMDiffOn)).comp hlc⟩
  let N : C(Circle, Fin 3 → ℝ) := ⟨fun z => frameGrad e (fun y => (θ y).im) (l (z, ())),
    (continuousOn_frameGrad he K.isClosed_carrier.isOpen_compl
      (Complex.imCLM.contMDiff.comp_contMDiffOn hθ)).comp_continuous hlc hlK⟩
  have hVe : ∀ t, V (Circle.exp t) = frameGrad e (levelFn T) (T 0 (t, 1)) := fun t =>
    congrArg (frameGrad e (levelFn T)) (hl t ())
  have hNe : ∀ t, N (Circle.exp t) = frameGrad e (fun y => (θ y).im) (T 0 (t, 1)) := fun t =>
    congrArg (frameGrad e fun y => (θ y).im) (hl t ())
  have hind : ∀ z (a b : ℝ), a • V z + b • N z = 0 → a = 0 ∧ b = 0 := fun z a b h => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hVe, hNe] at h
    exact eq_zero_of_grad_eq_zero he T hφ hθ hT h
  let κ₀ : C(Circle, Frame) := ⟨fun z => flagFrame (V z) (N z), by
    rw [← continuousOn_univ]
    refine continuousOn_flagFrame_comp V.continuous.continuousOn N.continuous.continuousOn
      fun z _ => ?_
    rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
    exact hind z⟩
  rw [← loopSign_grad he T hφ hφ1 hθ hn hr hT o (κ := κ₀) fun t => by rw [← hVe, ← hNe]; rfl]
  refine loopSign_eq_of_segment hκ (fun _ => rfl) fun s hs z a b h => ?_
  obtain ⟨W, hW⟩ : ∃ W, W = a • V z + b • N z := ⟨_, rfl⟩
  have h1 : W ⬝ᵥ R z = 2 * a ∧ W ⬝ᵥ A z = b := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hW, hVe, hNe, hR, hA, grad_dotProduct_tube he T hφ hθ hT,
      grad_dotProduct_tube he T hφ hθ hT]
    simp
  have h2 : W ⬝ᵥ W = a * (W ⬝ᵥ V z) + b * (W ⬝ᵥ N z) := by
    nth_rewrite 2 [hW]
    simp [dotProduct_add, dotProduct_smul]
  have h3 : (1 - s) * (2 * a ^ 2 + b ^ 2) + s * (W ⬝ᵥ W) = 0 := by
    have h4 := congrArg (W ⬝ᵥ ·) h
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h1, dotProduct_zero] at h4
    rw [h2]
    linear_combination h4
  by_contra hab
  have h4 : 0 < W ⬝ᵥ W := (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne fun h0 =>
    hab (hind z a b (hW.symm.trans (dotProduct_self_eq_zero.1 h0.symm)))
  have h5 : 0 < 2 * a ^ 2 + b ^ 2 := by rcases not_and_or.1 hab with h | h <;> positivity
  nlinarith [hs.1, hs.2, mul_nonneg hs.1 h4.le, mul_nonneg (sub_nonneg.2 hs.2) h5.le]

end Supplements

end
