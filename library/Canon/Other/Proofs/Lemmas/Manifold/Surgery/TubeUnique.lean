import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.IsotopicTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGerm

/-!
# Uniqueness of tubes with given framings

Tubes around one link with the same framings agree near the cores after an isotopy with compact
support at its end and, possibly, conjugation of the discs of some of them.

## Main results

* `Canon.Link.HasTubeFramings.framingNumber_eq`
* `Canon.Link.HasTubeFramings.exists_hasTubeGerm`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Link

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {L : Link} {τ τ' : Fin L.numComponents → ℝ × ℂ → E}

/-- The determinant of three vectors of space. -/
def frameDet (a b c : E) : ℝ := Matrix.det (Matrix.of ![a.ofLp, b.ofLp, c.ofLp])

/-- The determinant is linear in its last vector. -/
lemma frameDet_add_smul (a b c c' : E) (x y : ℝ) :
    frameDet a b (x • c + y • c') = x * frameDet a b c + y * frameDet a b c' := by
  simp [frameDet, Matrix.det_fin_three]
  ring

/-- With the normal vector of the first two the determinant is positive. -/
lemma frameDet_normalVector_pos {a b : E} (ha : a ≠ 0) (hb : ∀ c : ℝ, b ≠ c • a) :
    0 < frameDet a b (normalVector a b) := by
  have hn : normalVector a b ≠ 0 := fun h =>
    one_ne_zero (frame_independent ha hb (a := 0) (b := 0) (c := 1) (by simp [h])).2.2
  have : frameDet a b (normalVector a b) = normalVector a b 0 ^ 2 + normalVector a b 1 ^ 2 +
      normalVector a b 2 ^ 2 := by
    simp [frameDet, normalVector, Matrix.det_fin_three, cross_apply]
    ring
  rw [this]
  by_contra h
  refine hn ?_
  ext i
  have h0 := sq_nonneg (normalVector a b 0)
  have h1 := sq_nonneg (normalVector a b 1)
  have h2 := sq_nonneg (normalVector a b 2)
  fin_cases i <;> refine (pow_eq_zero_iff two_ne_zero).1 ?_ <;> simp <;> nlinarith

/-- The linear map of `ℝ × ℂ` sending the coordinate vectors to three given vectors. -/
def frameMap (a b c : E) : ℝ × ℂ →L[ℝ] E :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℂ) E (ContinuousLinearMap.fst ℝ ℝ ℂ) a +
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℂ) E
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) b +
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℂ) E
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) c

/-- The value of `frameMap`. -/
lemma frameMap_apply (a b c : E) (p : ℝ × ℂ) :
    frameMap a b c p = p.1 • a + p.2.re • b + p.2.im • c := by simp [frameMap]

/-- A linear map of `ℝ × ℂ` is given by the images of the coordinate vectors. -/
lemma eq_frameMap (A : ℝ × ℂ →L[ℝ] E) :
    A = frameMap (A (1, 0)) (A (0, 1)) (A (0, Complex.I)) := by
  refine ContinuousLinearMap.ext fun p => ?_
  rw [frameMap_apply, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  ext <;> simp

/-- Three vectors span space exactly when their determinant is non-zero. -/
lemma injective_frameMap_iff (a b c : E) :
    Injective (frameMap a b c) ↔ frameDet a b c ≠ 0 := by
  have hvec : ∀ w : Fin 3 → ℝ, Matrix.vecMul w (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]) = 0 ↔
      frameMap a b c (w 0, ⟨w 1, w 2⟩) = 0 := fun w => by
    rw [frameMap_apply]
    constructor
    · intro h
      ext j
      have := congrFun h j
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
    · intro h
      funext j
      have := congrArg (fun x : E => x j) h
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  refine ⟨fun hi h => ?_, fun h => (injective_iff_map_eq_zero (frameMap a b c)).2 fun p hp => ?_⟩
  · obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    have := (injective_iff_map_eq_zero _).1 hi _ ((hvec w).1 hw0)
    refine hw ?_
    funext i
    simp [Complex.ext_iff] at this
    fin_cases i
    exacts [this.1, this.2.1, this.2.2]
  · have := Matrix.eq_zero_of_vecMul_eq_zero h ((hvec ![p.1, p.2.re, p.2.im]).2 (by simpa using hp))
    refine Prod.ext (congrFun this 0) (Complex.ext (congrFun this 1) (congrFun this 2))

/-- The map of the solid torus that is affine on each disc, with the two given fields. -/
def frameTube (γ V W : ℝ → E) (p : ℝ × ℂ) : E := γ p.1 + p.2.re • V p.1 + p.2.im • W p.1

/-- The derivative of `frameTube` on the core. -/
lemma hasFDerivAt_frameTube {γ V W : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (t : ℝ) :
    HasFDerivAt (frameTube γ V W) (frameMap (deriv γ t) (V t) (W t)) (t, 0) := by
  have hf : ∀ {u : ℝ → E}, ContDiff ℝ ∞ u → HasFDerivAt (fun p : ℝ × ℂ => u p.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv u t)) (t, 0) := fun hu => by
    refine ((hu.differentiable (by simp) t).hasDerivAt.hasFDerivAt.comp ((t, 0) : ℝ × ℂ)
      hasFDerivAt_fst).congr_fderiv ?_
    ext p <;> simp
  have hR : HasFDerivAt (fun p : ℝ × ℂ => p.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  have hI : HasFDerivAt (fun p : ℝ × ℂ => p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  exact (((hf hγ).add (hR.fun_smul (hf hV))).add (hI.fun_smul (hf hW))).congr_fderiv
    (by ext p <;> simp [frameMap_apply])

/-- The maps `frameTube` are smooth. -/
lemma contDiff_frameTube {γ V W : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (frameTube γ V W) :=
  ((hγ.comp contDiff_fst).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul (hV.comp contDiff_fst))).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul (hW.comp contDiff_fst))

/-- The image of the first unit normal vector under the derivative of tubes along the cores. -/
def normalField (τ : Fin L.numComponents → ℝ × ℂ → E) (z : ℂ) (i : Fin L.numComponents)
    (t : ℝ) : E := fderiv ℝ (τ i) (t, 0) (0, z)

namespace IsOpenTubeFamily

/-- The fields of derivatives of tubes are smooth. -/
lemma contDiff_normalField (hτ : L.IsOpenTubeFamily τ) (z : ℂ) (i : Fin L.numComponents) :
    ContDiff ℝ ∞ (normalField τ z i) :=
  (((hτ.smooth i).fderiv_right (by simp)).comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

/-- The fields of derivatives of tubes are periodic. -/
lemma periodic_normalField (hτ : L.IsOpenTubeFamily τ) (z : ℂ) (i : Fin L.numComponents) :
    Periodic (normalField τ z i) 1 := fun t => by
  simp only [normalField, fderiv_periodic_fst (hτ.periodic i)]

/-- The derivative of tubes on the cores in terms of the velocity and the two fields. -/
lemma fderiv_core (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) (t : ℝ) :
    fderiv ℝ (τ i) (t, 0) =
      frameMap (deriv (L.curve i) t) (normalField τ 1 i t) (normalField τ Complex.I i t) := by
  have h : HasDerivAt (L.curve i) (fderiv ℝ (τ i) (t, 0) (1, 0)) t := by
    refine (((hτ.smooth i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))).congr_of_eventuallyEq
      (.of_forall fun s => (hτ.core i s).symm)
  rw [h.deriv]
  exact eq_frameMap _

/-- The velocity and the two fields of tubes span space. -/
lemma frameDet_ne_zero (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) (t : ℝ) :
    frameDet (deriv (L.curve i) t) (normalField τ 1 i t) (normalField τ Complex.I i t) ≠ 0 :=
  (injective_frameMap_iff _ _ _).1 (hτ.fderiv_core i t ▸ (hτ.deriv_bijective i (t, 0)).1)

/-- The first field of tubes is a framing. -/
lemma isFraming_normalField (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) :
    IsFraming (L.curve i) (normalField τ 1 i) where
  smooth := hτ.contDiff_normalField 1 i
  periodic := hτ.periodic_normalField 1 i
  ne_smul_deriv t c h := by
    have h0 := (injective_frameMap_iff _ _ _).2 (hτ.frameDet_ne_zero i t)
      (a₁ := (c, (0 : ℂ))) (a₂ := (0, 1)) (by simp [frameMap_apply, h])
    simp at h0

/-- A map agreeing with given tubes to first order on the cores has the same germ. -/
theorem hasTubeGerm_of_fderiv_eq (hτ : L.IsOpenTubeFamily τ)
    {Γ Γ' : Fin L.numComponents → ℝ × ℂ → E} (hg : HasTubeGerm τ Γ)
    (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (hΓp : ∀ i t z, Γ i (t + 1, z) = Γ i (t, z))
    (hΓc : ∀ i t, Γ i (t, 0) = L.curve i t) (hΓ' : ∀ i, ContDiff ℝ ∞ (Γ' i))
    (hΓ'p : ∀ i t z, Γ' i (t + 1, z) = Γ' i (t, z)) (hΓ'c : ∀ i t, Γ' i (t, 0) = L.curve i t)
    (hinj : ∀ i t, Injective (fderiv ℝ (Γ i) (t, 0)))
    (heq : ∀ i t, fderiv ℝ (Γ' i) (t, 0) = fderiv ℝ (Γ i) (t, 0)) : HasTubeGerm τ Γ' := by
  have hd : ∀ (s : ℝ) i t, fderiv ℝ (fun p => (1 - s) • Γ i p + s • Γ' i p) (t, 0) =
      fderiv ℝ (Γ i) (t, 0) := fun s i t => by
    refine HasFDerivAt.fderiv ?_
    refine (((((hΓ i).differentiable (by simp)) _).hasFDerivAt.const_smul (1 - s)).add
      ((((hΓ' i).differentiable (by simp)) _).hasFDerivAt.const_smul s)).congr_fderiv ?_
    rw [heq, ← add_smul, sub_add_cancel, one_smul]
  have := hτ.hasTubeGerm_of_path (Γ := fun s i p => (1 - s) • Γ i p + s • Γ' i p)
    (fun s i => ((hΓ i).const_smul (1 - s)).add ((hΓ' i).const_smul s))
    (fun s i t z => by simp [hΓp, hΓ'p])
    (fun s i t => by simp [hΓc, hΓ'c, ← add_smul])
    (fun i => by
      simp only [hd]
      exact ((hΓ i).continuous_fderiv (by simp)).comp (continuous_snd.prodMk continuous_const))
    (fun s _ i t => by rw [hd]; exact hinj i t) (by simpa using hg)
  simpa using this

/-- Tubes are carried to the affine maps with their fields. -/
theorem hasTubeGerm_frameTube (hτ : L.IsOpenTubeFamily τ) :
    HasTubeGerm τ fun i => frameTube (L.curve i) (normalField τ 1 i)
      (normalField τ Complex.I i) := by
  refine hτ.hasTubeGerm_of_fderiv_eq (Γ := τ) ⟨.refl, .of_forall fun _ => rfl,
    fun i => .of_forall fun z t => rfl⟩ hτ.smooth hτ.periodic hτ.core
    (fun i => contDiff_frameTube (L.smooth i) (hτ.contDiff_normalField 1 i)
      (hτ.contDiff_normalField Complex.I i))
    (fun i t z => by simp [frameTube, L.periodic i t, hτ.periodic_normalField 1 i t,
      hτ.periodic_normalField Complex.I i t])
    (fun i t => by simp [frameTube]) (fun i t => (hτ.deriv_bijective i (t, 0)).1) fun i t => ?_
  rw [(hasFDerivAt_frameTube (L.smooth i) (hτ.contDiff_normalField 1 i)
    (hτ.contDiff_normalField Complex.I i) t).fderiv, hτ.fderiv_core]

/-- Germs of affine tubes are carried along families of spanning fields. -/
theorem hasTubeGerm_frame_path (hτ : L.IsOpenTubeFamily τ)
    {V W : ℝ → Fin L.numComponents → ℝ → E}
    (hV : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => V q.1 i q.2)
    (hW : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => W q.1 i q.2)
    (hVp : ∀ s i, Periodic (V s i) 1) (hWp : ∀ s i, Periodic (W s i) 1)
    (hdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i t,
      frameDet (deriv (L.curve i) t) (V s i t) (W s i t) ≠ 0)
    (h0 : HasTubeGerm τ fun i => frameTube (L.curve i) (V 0 i) (W 0 i)) :
    HasTubeGerm τ fun i => frameTube (L.curve i) (V 1 i) (W 1 i) := by
  have hVs : ∀ s i, ContDiff ℝ ∞ (V s i) := fun s i => (hV i).comp (contDiff_prodMk_right s)
  have hWs : ∀ s i, ContDiff ℝ ∞ (W s i) := fun s i => (hW i).comp (contDiff_prodMk_right s)
  refine hτ.hasTubeGerm_of_path (Γ := fun s i => frameTube (L.curve i) (V s i) (W s i))
    (fun s i => contDiff_frameTube (L.smooth i) (hVs s i) (hWs s i))
    (fun s i t z => by simp [frameTube, L.periodic i t, hVp s i t, hWp s i t])
    (fun s i t => by simp [frameTube]) (fun i => ?_) (fun s hs i t => ?_) h0
  · simp only [(hasFDerivAt_frameTube (L.smooth i) (hVs _ i) (hWs _ i) _).fderiv, frameMap]
    exact ((((ContinuousLinearMap.smulRightL ℝ (ℝ × ℂ) E _).continuous.comp
      (((L.smooth i).continuous_deriv (by simp)).comp continuous_snd))).add
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℂ) E _).continuous.comp (hV i).continuous)).add
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℂ) E _).continuous.comp (hW i).continuous)
  · rw [(hasFDerivAt_frameTube (L.smooth i) (hVs s i) (hWs s i) t).fderiv]
    exact (injective_frameMap_iff _ _ _).2 (hdet s hs i t)

/-- The sign of the frame of tubes is constant along a component. -/
lemma frameDet_mul_pos (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) (t : ℝ) :
    0 < frameDet (deriv (L.curve i) 0) (normalField τ 1 i 0) (normalField τ Complex.I i 0) *
      frameDet (deriv (L.curve i) t) (normalField τ 1 i t) (normalField τ Complex.I i t) := by
  set d := fun t => frameDet (deriv (L.curve i) t) (normalField τ 1 i t)
    (normalField τ Complex.I i t) with hd
  have hc : Continuous d := by
    have h := (L.smooth i).continuous_deriv (by simp)
    have h1 := (hτ.contDiff_normalField 1 i).continuous
    have h2 := (hτ.contDiff_normalField Complex.I i).continuous
    simp only [hd, frameDet, Matrix.det_fin_three]
    fun_prop
  show 0 < d 0 * d t
  by_contra h
  obtain ⟨s, hs⟩ : (0 : ℝ) ∈ range d := by
    rcases mul_nonpos_iff.1 (not_lt.1 h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_univ t 0 hc ⟨h2, h1⟩
    · exact intermediate_value_univ 0 t hc ⟨h1, h2⟩
  exact hτ.frameDet_ne_zero i s hs

end IsOpenTubeFamily

/-- The first field of tubes has the framing numbers of the tubes. -/
theorem HasTubeFramings.framingNumber_eq {f : Fin L.numComponents → ℤ}
    (h : L.HasTubeFramings τ f) (i : Fin L.numComponents) :
    (⟨L, normalField τ 1, h.1.isFraming_normalField⟩ : SpatialFramedLink).framingNumber i = f i := by
  refine SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ _ ?_
  obtain ⟨ψ, -, hψ⟩ := h.1.hasTubeGerm_frameTube
  obtain ⟨hd, hlk⟩ := h.2 i
  have hreal : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [hreal.eventually (hψ i), self_mem_nhdsWithin] with ε hε hpos
  let Δ : ℝ → ℝ → E := fun u t => τ i (t, (Real.exp u : ℂ))
  have hΔ : ContDiff ℝ ∞ (uncurry Δ) := (h.1.smooth i).comp (contDiff_snd.prodMk
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_fst)))
  have hdis : ∀ u, AreDisjointLoops (L.curve i) (Δ u) := fun u =>
    ⟨(L.smooth i).of_le (by simp), ((hΔ.comp (contDiff_prodMk_right u))).of_le (by simp),
      L.periodic i, fun t => h.1.periodic i t _, fun s t e => by
        rw [← h.1.core i s] at e
        have h0 := (h.1.eq_imp _ _ _ _ e).2.1
        exact Real.exp_ne_zero u (Complex.ofReal_eq_zero.1 h0.symm)⟩
  have hhom := gaussLinkingIntegral_eq_of_homotopy (X := ℝ)
    (Γ := fun _ => L.curve i) (Δ := Δ) ((L.smooth i).continuous.comp continuous_snd)
    (((L.smooth i).continuous_deriv (by simp)).comp continuous_snd) hΔ.continuous
    (contDiff_deriv_snd hΔ).continuous hdis 0 (Real.log ε)
  have h1 : Δ 0 = fun t => τ i (t, 1) := by simp [Δ]
  have hl : Δ (Real.log ε) = fun t => τ i (t, (ε : ℂ)) := by
    funext t
    show τ i (t, (Real.exp (Real.log ε) : ℂ)) = _
    rw [Real.exp_log (show 0 < ε from hpos)]
  rw [h1, hl] at hhom
  have hiso := gaussLinkingIntegral_isotopy_comp ψ .id (L.smooth i)
    ((h.1.smooth i).comp (contDiff_id.prodMk contDiff_const)) (hl ▸ hdis (Real.log ε))
  have hcore : ∀ t, ψ.toFun 1 (L.curve i t) = L.curve i t := fun t => by
    conv_lhs => rw [← h.1.core i t]
    rw [(hψ i).self_of_nhds t]
    simp [frameTube]
  simp only [comp_def, id_eq, CircleReparam.id, hcore] at hiso
  calc _ = gaussLinkingIntegral (L.curve i) fun t => ψ.toFun 1 (τ i (t, (ε : ℂ))) := by
        congr 1
        funext t
        simp [hε t, frameTube]
    _ = gaussLinkingIntegral (L.curve i) fun t => τ i (t, (ε : ℂ)) := hiso
    _ = _ := by rw [← hhom, ← linkingNumber_cast hd, hlk]

/-- Tubes around one link with the same framings agree near the cores after an isotopy with
compactly supported end, up to conjugation of the discs. -/
theorem HasTubeFramings.exists_hasTubeGerm {f : Fin L.numComponents → ℤ}
    (h : L.HasTubeFramings τ f) (h' : L.HasTubeFramings τ' f) :
    ∃ b : Fin L.numComponents → Bool,
      HasTubeGerm τ fun i p => τ' i (p.1, if b i then (starRingEnd ℂ) p.2 else p.2) := by
  set d : Fin L.numComponents → ℝ → ℝ := fun i t =>
    frameDet (deriv (L.curve i) t) (normalField τ 1 i t) (normalField τ Complex.I i t) with hd
  set d' : Fin L.numComponents → ℝ → ℝ := fun i t =>
    frameDet (deriv (L.curve i) t) (normalField τ' 1 i t) (normalField τ' Complex.I i t) with hd'
  let b : Fin L.numComponents → Bool := fun i => decide (d i 0 * d' i 0 < 0)
  let σ : Fin L.numComponents → ℝ := fun i => if b i then -1 else 1
  have hsign : ∀ i t, 0 < d i 0 * (σ i * d' i t) := fun i t => by
    have h1 : 0 < d' i 0 * d' i t := h'.1.frameDet_mul_pos i t
    have hne : d i 0 ≠ 0 := h.1.frameDet_ne_zero i 0
    have hne' : d' i 0 ≠ 0 := h'.1.frameDet_ne_zero i 0
    by_cases hb : d i 0 * d' i 0 < 0
    · simp only [σ, b, hb, decide_true, if_true]
      nlinarith [mul_pos (neg_pos.2 hb) h1, sq_pos_of_ne_zero hne']
    · have hb' : 0 < d i 0 * d' i 0 :=
        lt_of_le_of_ne (not_lt.1 hb) (mul_ne_zero hne hne').symm
      simp only [σ, b, hb, decide_false, Bool.false_eq_true, if_false]
      nlinarith [mul_pos hb' h1, sq_pos_of_ne_zero hne']
  have hF : ∀ i, ∃ F : ℝ → ℝ → E, ContDiff ℝ ∞ (uncurry F) ∧
      (∀ u, IsFraming (L.curve i) (F u)) ∧ F 0 = normalField τ 1 i ∧ F 1 = normalField τ' 1 i :=
    fun i => SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq
      (L := L) h.1.isFraming_normalField
      h'.1.isFraming_normalField i ((h.framingNumber_eq i).trans (h'.framingNumber_eq i).symm)
  choose F hFs hFf hF0 hF1 using hF
  let N : ℝ → Fin L.numComponents → ℝ → E := fun s i t =>
    d i 0 • normalVector (deriv (L.curve i) t) (F i s t)
  have hN : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => N q.1 i q.2 := fun i => by
    refine ContDiff.const_smul (d i 0) (contDiff_euclidean.2 fun j => ?_)
    have hT := contDiff_euclidean.1 ((contDiff_infty_iff_deriv.1 (L.smooth i)).2.comp
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
    have hv := contDiff_euclidean.1 (hFs i)
    fin_cases j <;> simp [normalVector, cross_apply]
    · exact ((hT 1).mul (hv 2)).sub ((hT 2).mul (hv 1))
    · exact ((hT 2).mul (hv 0)).sub ((hT 0).mul (hv 2))
    · exact ((hT 0).mul (hv 1)).sub ((hT 1).mul (hv 0))
  have hNp : ∀ s i, Periodic (N s i) 1 := fun s i t => by
    have hper : deriv (L.curve i) (t + 1) = deriv (L.curve i) t := by
      rw [← deriv_comp_add_const, funext (L.periodic i)]
    simp [N, hper, (hFf i s).periodic t]
  have hNpos : ∀ s i t,
      0 < d i 0 * frameDet (deriv (L.curve i) t) (F i s t) (N s i t) := fun s i t => by
    have hn := frameDet_normalVector_pos (L.deriv_ne_zero i t) ((hFf i s).ne_smul_deriv t)
    have := frameDet_add_smul (deriv (L.curve i) t) (F i s t)
      (normalVector (deriv (L.curve i) t) (F i s t)) 0 (d i 0) 0
    simp only [zero_smul, add_zero, zero_mul] at this
    rw [this, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 (h.1.frameDet_ne_zero i 0)) hn
  have hmix : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ i (a b : E) (c c' : E),
      0 < d i 0 * frameDet a b c → 0 < d i 0 * frameDet a b c' →
        frameDet a b ((1 - s) • c + s • c') ≠ 0 := fun {s} hs i a b c c' h1 h2 h0 => by
    rw [frameDet_add_smul] at h0
    have : (1 - s) * (d i 0 * frameDet a b c) + s * (d i 0 * frameDet a b c') = 0 := by
      linear_combination d i 0 * h0
    rcases hs.1.lt_or_eq with hs0 | hs0
    · nlinarith [mul_pos hs0 h2, mul_nonneg (sub_nonneg.2 hs.2) h1.le]
    · subst hs0
      linarith
  have hV := fun (τ : Fin L.numComponents → ℝ × ℂ → E) (hτ : L.IsOpenTubeFamily τ) (z : ℂ) i =>
    (hτ.contDiff_normalField z i).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  -- turn the second field normal, deform the first, turn the second back
  have g₁ := h.1.hasTubeGerm_frame_path (V := fun _ i => normalField τ 1 i)
    (W := fun s i t => (1 - s) • normalField τ Complex.I i t + s • N 0 i t)
    (hV τ h.1 1) (fun i => ((contDiff_const.sub contDiff_fst).smul (hV τ h.1 Complex.I i)).add
      (contDiff_fst.smul ((hN i).comp (contDiff_const.prodMk contDiff_snd))))
    (fun _ i => h.1.periodic_normalField 1 i)
    (fun s i t => by simp [hNp 0 i t, h.1.periodic_normalField Complex.I i t])
    (fun s hs i t => hmix hs i _ _ _ _ (h.1.frameDet_mul_pos i t)
      (by have := hNpos 0 i t; rwa [hF0] at this))
    (by simpa using h.1.hasTubeGerm_frameTube)
  have g₂ := h.1.hasTubeGerm_frame_path (V := fun s i => F i s) (W := N)
    (fun i => hFs i) hN (fun s i => (hFf i s).periodic) hNp
    (fun s _ i t h0 => by simpa [h0] using hNpos s i t)
    (by simpa [hF0] using g₁)
  have g₃ := h.1.hasTubeGerm_frame_path (V := fun _ i => normalField τ' 1 i)
    (W := fun s i t => (1 - s) • N 1 i t + s • σ i • normalField τ' Complex.I i t)
    (hV τ' h'.1 1) (fun i => ((contDiff_const.sub contDiff_fst).smul
      ((hN i).comp (contDiff_const.prodMk contDiff_snd))).add
      (contDiff_fst.smul ((hV τ' h'.1 Complex.I i).const_smul (σ i))))
    (fun _ i => h'.1.periodic_normalField 1 i)
    (fun s i t => by simp [hNp 1 i t, h'.1.periodic_normalField Complex.I i t])
    (fun s hs i t => hmix hs i _ _ _ _ (by have := hNpos 1 i t; rwa [hF1] at this) (by
      have := frameDet_add_smul (deriv (L.curve i) t) (normalField τ' 1 i t)
        (normalField τ' Complex.I i t) 0 (σ i) 0
      simp only [zero_smul, add_zero, zero_mul] at this
      rw [this]
      exact hsign i t))
    (by simpa [hF1] using g₂)
  simp only [sub_self, zero_smul, zero_add, one_smul] at g₃
  -- replace the affine maps by the flipped second tubes
  let c : Fin L.numComponents → ℂ →L[ℝ] ℂ := fun i =>
    if b i then Complex.conjCLE.toContinuousLinearMap else .id ℝ ℂ
  have hc : ∀ i p, c i p = if b i then (starRingEnd ℂ) p else p := fun i p => by
    cases hb : b i <;> simp [c, hb]
  have hσs : ∀ i, ContDiff ℝ ∞ fun t => σ i • normalField τ' Complex.I i t := fun i =>
    (h'.1.contDiff_normalField Complex.I i).const_smul (σ i)
  refine ⟨b, ?_⟩
  rw [show (fun i (p : ℝ × ℂ) => τ' i (p.1, if b i then (starRingEnd ℂ) p.2 else p.2)) =
    fun i p => τ' i (p.1, c i p.2) from funext fun i => funext fun p => by rw [hc]]
  refine h.1.hasTubeGerm_of_fderiv_eq g₃
    (fun i => contDiff_frameTube (L.smooth i) (h'.1.contDiff_normalField 1 i) (hσs i))
    (fun i t z => by simp [frameTube, L.periodic i t, h'.1.periodic_normalField 1 i t,
      h'.1.periodic_normalField Complex.I i t])
    (fun i t => by simp [frameTube])
    (fun i => (h'.1.smooth i).comp (contDiff_fst.prodMk ((c i).contDiff.comp contDiff_snd)))
    (fun i t z => h'.1.periodic i t _) (fun i t => by simp [h'.1.core]) (fun i t => ?_)
    fun i t => ?_
  · rw [(hasFDerivAt_frameTube (L.smooth i) (h'.1.contDiff_normalField 1 i) (hσs i) t).fderiv]
    refine (injective_frameMap_iff _ _ _).2 fun h0 => ?_
    have := frameDet_add_smul (deriv (L.curve i) t) (normalField τ' 1 i t)
      (normalField τ' Complex.I i t) 0 (σ i) 0
    simp only [zero_smul, add_zero, zero_mul] at this
    have hs := hsign i t
    simp only [hd'] at hs
    rw [← this, h0] at hs
    simp at hs
  · rw [(hasFDerivAt_frameTube (L.smooth i) (h'.1.contDiff_normalField 1 i) (hσs i) t).fderiv]
    have hh : HasFDerivAt (fun p : ℝ × ℂ => τ' i (p.1, c i p.2))
        ((fderiv ℝ (τ' i) (t, 0)).comp ((ContinuousLinearMap.id ℝ ℝ).prodMap (c i))) (t, 0) := by
      refine HasFDerivAt.comp ((t, 0) : ℝ × ℂ) ?_
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (c i)).hasFDerivAt
      simpa using ((h'.1.smooth i).differentiable (by simp) _).hasFDerivAt (x := ((t, 0) : ℝ × ℂ))
    rw [hh.fderiv, h'.1.fderiv_core]
    refine ContinuousLinearMap.ext fun p => ?_
    cases hb : b i <;> simp [frameMap_apply, c, σ, hb]

end Canon.Link

end
