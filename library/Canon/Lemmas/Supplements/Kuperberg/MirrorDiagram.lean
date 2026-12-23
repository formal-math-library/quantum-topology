/-
Framed Heegaard diagrams of a 3-manifold with the opposite orientation.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Kuperberg.FramedParaboloid
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# Framed Heegaard diagrams and the opposite orientation

Let `(b₁, b₂, b₃)` be a framing of an oriented 3-manifold. Then `(b₁, b₂, -b₃)` is a framing for
the opposite orientation. A Heegaard diagram framed by the one is framed by the other, and all
rotations and twists change their sign.

## Main definitions

* `Supplements.MirrorImage.reflect`: the reflection `(x, y, z) ↦ (x, -y, z)` of `ℝ³`, which makes
  the charts of a framed diagram fit the opposite orientation.

## Main results

* `Supplements.MirrorImage.isFramedHeegaardCode_neg`: the numbers of the diagram for the opposite
  orientation.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Kuperberg Manifold3

namespace Supplements.MirrorImage

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- The coordinates of a tangent vector in the frame `(b₁, b₂, -b₃)`. -/
theorem frame_symm_apply (hF : ∀ p v, F' p v = F p !₂[v 0, v 1, -v 2]) (p : M)
    (w : TangentSpace I p) :
    (F' p).symm w = !₂[(F p).symm w 0, (F p).symm w 1, -(F p).symm w 2] := by
  rw [LinearEquiv.symm_apply_eq, hF, ← LinearEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp

/-- The coordinates of a differential in the frame `(b₁, b₂, -b₃)`. -/
theorem frameGradient_eq (hF : ∀ p v, F' p v = F p !₂[v 0, v 1, -v 2]) (h : M → ℝ) (p : M)
    (i : Fin 3) :
    frameGradient F' h p i = if i = 2 then -frameGradient F h p 2 else frameGradient F h p i := by
  have h2 : !₂[(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0,
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 1,
      -(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2] =
      if i = 2 then -EuclideanSpace.single 2 (1 : ℝ) else EuclideanSpace.single i (1 : ℝ) := by
    ext j
    fin_cases i <;> fin_cases j <;> simp
  rw [frameGradient, hF, h2]
  split_ifs
  · rw [map_neg, map_neg]
    rfl
  · rfl

/-- The velocity of a closed curve in the frame `(b₁, b₂, -b₃)`. -/
theorem frameVelocity_eq (hF : ∀ p v, F' p v = F p !₂[v 0, v 1, -v 2]) (c : Circle → M) (τ : ℝ) :
    frameVelocity F' c τ =
      !₂[frameVelocity F c τ 0, frameVelocity F c τ 1, -frameVelocity F c τ 2] :=
  frame_symm_apply hF _ _

/-- The zeros of the projection of `b₁` to the surface do not depend on the sign of `b₃`. -/
theorem isCombingZero_iff (hF : ∀ p v, F' p v = F p !₂[v 0, v 1, -v 2]) (h : M → ℝ) (p : M) :
    IsCombingZero F' h p ↔ IsCombingZero F h p := by
  simp [IsCombingZero, frameGradient_eq hF]

/-- In the frame `(b₁, b₂, -b₃)` the rotation and the twist along a circle have the opposite
sign. -/
theorem isCircleRotation_neg (hF : ∀ p v, F' p v = F p !₂[v 0, v 1, -v 2]) {h : M → ℝ}
    {c : Circle → M} {σ : ℝ} {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ} (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) :
    IsCircleRotation F' h c σ (fun s => -ϑ s) (fun s => -ψ s) (-θ) (-ψ₀) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hc
  refine ⟨h1, h2.neg, h3.neg, fun τ hτ => ?_, by simpa using h5.neg, h6.neg, h7.neg, ?_, ?_, ?_,
    ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := h4 τ hτ
    have hs : ∑ i, frameGradient F' h (c (Circle.exp τ)) i ^ 2 =
        ∑ i, frameGradient F h (c (Circle.exp τ)) i ^ 2 := by
      simp [Fin.sum_univ_three, frameGradient_eq hF]
    have h1 (p : M) : frameGradient F' h p 1 = frameGradient F h p 1 := by
      simp [frameGradient_eq hF]
    have h2 (p : M) : frameGradient F' h p 2 = -frameGradient F h p 2 := by
      simp [frameGradient_eq hF]
    have e : frameVelocity F c τ 1 * -frameGradient F h (c (Circle.exp τ)) 2 -
        -frameVelocity F c τ 2 * frameGradient F h (c (Circle.exp τ)) 1 =
        -(frameVelocity F c τ 1 * frameGradient F h (c (Circle.exp τ)) 2 -
          frameVelocity F c τ 2 * frameGradient F h (c (Circle.exp τ)) 1) := by
      ring
    rw [hs, frameVelocity_eq hF, h1, h2]
    exact ⟨e ▸ a1.neg_right, a2.neg_right⟩
  · convert h8.neg using 2
    ring
  · intro z hz
    exact h9 (-z) (by push_cast; linarith)
  · simpa [frameGradient_eq hF] using h10
  · simpa [frameGradient_eq hF] using h11
  · simpa [frameGradient_eq hF] using h12

/-- The reflection `(x, y, z) ↦ (x, -y, z)` of `ℝ³`. -/
noncomputable def reflect : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  axisScale (p := 1) (q := -1) (by norm_num) (by norm_num)

/-- The reflection in coordinates. -/
theorem reflect_apply (v : EuclideanSpace ℝ (Fin 3)) : reflect v = !₂[v 0, -v 1, v 2] := by
  rw [reflect, axisScale_apply, one_mul, neg_one_mul]

/-- The reflection is an involution. -/
theorem reflect_reflect (v : EuclideanSpace ℝ (Fin 3)) : reflect (reflect v) = v := by
  rw [reflect_apply, reflect_apply]
  ext i
  fin_cases i <;> simp

/-- The reflection keeps the unit disc of the plane of the first two coordinates. -/
theorem reflect_mem_unitDisc {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ unitDisc) :
    reflect v ∈ unitDisc := by
  refine ⟨by simpa [reflect_apply] using hv.1, le_of_eq_of_le ?_ hv.2⟩
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, reflect_apply]

/-- The reflection takes the unit disc of a chart to itself. -/
theorem image_reflect_unitDisc {X : Type*} (χ : EuclideanSpace ℝ (Fin 3) → X) :
    (fun v => χ (reflect v)) '' unitDisc = χ '' unitDisc := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, reflect_mem_unitDisc hv, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, reflect_mem_unitDisc hv, by simp only [reflect_reflect]⟩

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {h : M → ℝ}
  {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- A chart which straightens a surface, after the reflection, straightens it for the opposite
orientation. -/
theorem isSurfaceChart_reflect (hχ : IsSurfaceChart o h χ) :
    IsSurfaceChart (-o) h fun v => χ (reflect v) := by
  obtain ⟨h1, h2, h3, h4⟩ := hχ
  have hr : ContMDiff (𝓡 3) (𝓡 3) ∞ reflect := contMDiff_axisScale _ _
  refine ⟨h1.comp hr, h2.comp reflect.injective, fun v => ?_, fun v => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h3 _))
      (axisScale_preservesAt_neg (p := 1) (q := -1) _ _ (by norm_num) v)
      (h1.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))
  · simp [h4, reflect_apply]

omit [IsManifold I ∞ M] in
/-- The differential of a chart after the reflection. -/
theorem mfderiv_comp_reflect (hχ : MDifferentiable (𝓡 3) I χ) (v w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) I (fun v => χ (reflect v)) v w = mfderiv (𝓡 3) I χ (reflect v) (reflect w) := by
  have e := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := I) (f := reflect) (g := χ) v (hχ _)
    (reflect.differentiableAt.mdifferentiableAt)
  rw [mfderiv_eq_fderiv, reflect.fderiv] at e
  exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace I (χ (reflect v)) => A w) e

omit [IsManifold I ∞ M] in
/-- The first frame coordinates of the first two coordinate directions of a chart after the
reflection, in the frame `(b₁, b₂, -b₃)`: the second one changes its sign. -/
theorem combing_reflect (hF : ∀ p v, F' p v = F p !₂[v 0, v 1, -v 2])
    (hχ : MDifferentiable (𝓡 3) I χ) {v w : EuclideanSpace ℝ (Fin 3)} (hw : reflect v = w) :
    (F' (χ (reflect v))).symm (mfderiv (𝓡 3) I (fun v => χ (reflect v)) v
        (EuclideanSpace.single 0 (1 : ℝ))) 0 =
      (F (χ w)).symm (mfderiv (𝓡 3) I χ w (EuclideanSpace.single 0 (1 : ℝ))) 0 ∧
    (F' (χ (reflect v))).symm (mfderiv (𝓡 3) I (fun v => χ (reflect v)) v
        (EuclideanSpace.single 1 (1 : ℝ))) 0 =
      -(F (χ w)).symm (mfderiv (𝓡 3) I χ w (EuclideanSpace.single 1 (1 : ℝ))) 0 := by
  subst hw
  have h0 : reflect (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [reflect_apply]
    ext i
    fin_cases i <;> simp
  have h1 : reflect (EuclideanSpace.single 1 (1 : ℝ)) = -EuclideanSpace.single 1 (1 : ℝ) := by
    rw [reflect_apply]
    ext i
    fin_cases i <;> simp
  have k0 := (mfderiv_comp_reflect hχ v _).trans (congrArg (mfderiv (𝓡 3) I χ (reflect v)) h0)
  have k1 := (mfderiv_comp_reflect hχ v _).trans
    ((congrArg (mfderiv (𝓡 3) I χ (reflect v)) h1).trans (map_neg _ _))
  refine ⟨?_, ?_⟩
  · rw [k0, frame_symm_apply hF]
    rfl
  · rw [k1, map_neg, frame_symm_apply hF]
    rfl

omit [IsManifold I ∞ M] in
/-- The index of the combing around the unit circle of a chart does not change under the
reflection: the loop is run backwards, and the angle of the combing changes its sign. -/
theorem hasCombingIndex_reflect (hF : ∀ p v, F' p v = F p !₂[v 0, v 1, -v 2])
    (hχ : MDifferentiable (𝓡 3) I χ) {w : ℤ} (hw : HasCombingIndex F χ w) :
    HasCombingIndex F' (fun v => χ (reflect v)) w := by
  obtain ⟨a, ha, hper, hang⟩ := hw
  refine ⟨fun s => -a (-s), by fun_prop, fun s => ?_, fun s => ?_⟩
  · have e := hper (-(s + 2 * π))
    have e' : -(s + 2 * π) + 2 * π = -s := by ring
    rw [e'] at e
    change -a (-(s + 2 * π)) = -a (-s) + w
    linarith
  · have hr : reflect !₂[Real.cos s, Real.sin s, 0] = !₂[Real.cos (-s), Real.sin (-s), 0] := by
      simp [reflect_apply]
    obtain ⟨e0, e1⟩ := combing_reflect hF hχ hr
    rw [e0, e1]
    exact (hang (-s)).neg_right

/-- A chart which shows a zero of the combing, after the reflection, shows a zero of the same index
for the opposite orientation and the frame `(b₁, b₂, -b₃)`. -/
theorem isZeroChart_reflect (hF : ∀ p v, F' p v = F p !₂[v 0, v 1, -v 2]) {w : ℤ}
    (hχ : IsZeroChart o F h χ w) : IsZeroChart (-o) F' h (fun v => χ (reflect v)) w := by
  obtain ⟨h1, h2, h3⟩ := hχ
  refine ⟨isSurfaceChart_reflect h1, fun v hv hz => ?_,
    hasCombingIndex_reflect hF (h1.1.mdifferentiable (by simp)) h3⟩
  have e := h2 _ (reflect_mem_unitDisc hv) ((isCombingZero_iff hF h _).1 hz)
  rwa [map_eq_zero_iff _ reflect.injective] at e

/-- A chart which shows the singularity of index `2` of the combing, after the reflection, shows it
for the opposite orientation and the frame `(b₁, b₂, -b₃)`. -/
theorem isIndexTwoChart_reflect (hF : ∀ p v, F' p v = F p !₂[v 0, v 1, -v 2])
    (hχ : IsIndexTwoChart o F h χ) : IsIndexTwoChart (-o) F' h fun v => χ (reflect v) := by
  obtain ⟨h1, ⟨combing, hc1, hc2, hc3⟩, h3, χu, χl, hu, hl, hup, hdown, heq⟩ := hχ
  refine ⟨isSurfaceChart_reflect h1,
    ⟨fun v => ((combing (reflect v)).1, -(combing (reflect v)).2), ?_, fun v hv => ?_, fun s => ?_⟩,
    hasCombingIndex_reflect hF (h1.1.mdifferentiable (by simp)) h3,
    fun v => χu (reflect v), fun v => χl (reflect v), isZeroChart_reflect hF hu,
    isZeroChart_reflect hF hl, ?_, ?_, ?_⟩
  · have e := hc1.comp reflect.continuous.continuousOn fun v hv => reflect_mem_unitDisc hv
    exact e.fst.prodMk e.snd.neg
  · rw [← map_eq_zero_iff _ reflect.injective, ← hc2 _ (reflect_mem_unitDisc hv), Prod.ext_iff,
      Prod.ext_iff]
    simp
  · have hr : reflect !₂[Real.cos s, Real.sin s, 0] = !₂[Real.cos (-s), Real.sin (-s), 0] := by
      simp [reflect_apply]
    obtain ⟨e0, e1⟩ := combing_reflect hF (h1.1.mdifferentiable (by simp)) hr
    rw [e0, e1]
    change ((combing (reflect _)).1, -(combing (reflect _)).2) = _
    rw [hr, hc3]
  · simpa [frameGradient_eq hF] using hup
  · simpa [frameGradient_eq hF] using hdown
  · simp only [image_reflect_unitDisc, isCombingZero_iff hF, map_zero]
    exact heq

/-- If one angle of a plane vector is no integer, then no other angle of it is. -/
theorem ne_intCast_of_isAngle {x y a b : ℝ} (ha : IsAngle x y a) (hb : IsAngle x y b)
    (h : ∀ z : ℤ, a ≠ z) (z : ℤ) : b ≠ z := by
  rintro rfl
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  have hc : Real.cos (2 * π * z) = 1 := (Real.cos_eq_one_iff _).2 ⟨z, mul_comm _ _⟩
  have hs : Real.sin (2 * π * z) = 0 := Real.sin_eq_zero_iff_cos_eq.2 (Or.inl hc)
  rw [hs, hc, mul_zero, mul_one] at h3
  rw [hs, hc, mul_one, mul_zero, add_zero] at h4
  rw [← h3, zero_mul, mul_eq_zero, or_iff_right h4.ne'] at h1
  rw [h1, mul_zero, add_zero] at h2
  obtain h5 | h5 := Real.sin_eq_zero_iff_cos_eq.1 h1
  · obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h5
    refine h m (mul_left_cancel₀ Real.two_pi_pos.ne' ?_)
    rw [← hm, mul_comm]
  · rw [h5] at h2
    linarith

/-- The two integers of a crossing when all rotations and twists change their sign. -/
theorem isCrossingCount_neg {ϑl ϑu ψl ψl₀ ψu ψu₀ : ℝ} {n t : ℤ}
    (h : IsCrossingCount ϑl ϑu ψl ψl₀ ψu ψu₀ n t) (hl : ∀ z : ℤ, ψl₀ ≠ z) (hu : ∀ z : ℤ, ψu ≠ z)
    (hu₀ : ∀ z : ℤ, ψu₀ ≠ z) :
    IsCrossingCount (-ϑl) (-ϑu) (-ψl) (-ψl₀) (-ψu) (-ψu₀) (-1 - n) (-t) := by
  obtain ⟨h1, h2, h3⟩ := h
  have key {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) : ⌊x⌋ = -⌊-x⌋ - 1 := by
    rw [Int.floor_neg, neg_neg, eq_sub_iff_add_eq, eq_comm, Int.ceil_eq_iff]
    push_cast
    exact ⟨by linarith [(Int.floor_le x).lt_of_ne (hx ⌊x⌋).symm], (Int.lt_floor_add_one x).le⟩
  refine ⟨by push_cast; linarith, fun z hz => h2 (-z) (by push_cast; linarith), ?_⟩
  rw [neg_neg, neg_neg, neg_neg, neg_neg, key h2, key hl, key hu, key hu₀, h3]
  ring

/-- The frame field `(b₁, b₂, -b₃)` is a framing for the opposite orientation. -/
theorem isFraming_neg (hF : ∀ p v, F' p v = F p !₂[v 0, v 1, -v 2])
    (h : Manifold.IsFraming o F) : Manifold.IsFraming (-o) F' := by
  let N : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, -1]
  have hN v : Matrix.toEuclideanLin N v = !₂[v 0, v 1, -v 2] := by
    ext i
    fin_cases i <;> simp [N, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  let A := LinearEquiv.ofInvolutive (Matrix.toEuclideanLin N) fun v => by
    rw [hN, hN]
    ext i
    fin_cases i <;> simp
  have hA : LinearMap.det (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
    have e : (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis N := rfl
    rw [e, LinearMap.det_toLin, Matrix.det_fin_three]
    simp [N]
  have hFA : F' = fun p => A.trans (F p) :=
    funext fun p => LinearEquiv.ext fun v => (hF p v).trans (congrArg (F p) (hN v).symm)
  rw [hFA]
  refine ⟨h.1.comp (continuous_fst.prodMk
    (A.toContinuousLinearEquiv.continuous.comp continuous_snd)), fun p => ?_⟩
  refine (Manifold.Orientation.map_trans_apply A (F p) _).trans ?_
  refine (congrArg _ ((Orientation.map_eq_neg_iff_det_neg _ A (Fintype.card_fin _)).2 hA)).trans ?_
  exact (Orientation.map_neg _ _).trans (congrArg Neg.neg (h.2 p))

/-- A Heegaard diagram framed by `(b₁, b₂, b₃)` is, for the opposite orientation, framed by
`(b₁, b₂, -b₃)`. All rotations and twists change their sign, so the integers `n` and `t` of a
crossing become `-1 - n` and `-t`. -/
theorem isFramedHeegaardCode_neg [T2Space M] (hF : ∀ p v, F' p v = F p !₂[v 0, v 1, -v 2]) {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
    {n t : X → ℤ} (hcode : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    IsFramedHeegaardCode (-o) F' H₁ H₂ α β (fun i => (-(lower i).1, (lower i).2))
      (fun j => (-(upper j).1, (upper j).2)) (fun x => -1 - n x) (-t) := by
  obtain ⟨hf, hd, h, hh, hH₁, hH₂, hreg, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu,
    ⟨ε, i, j, s, u, hx, hinj, hall, hlow, hupp⟩, χ, hχ, hoff, hzero⟩ := hcode
  have half {θ : ℝ} (hθ : ∃ m : ℤ, θ = m + 1 / 2) : ∃ m : ℤ, -θ = m + 1 / 2 := by
    obtain ⟨m, rfl⟩ := hθ
    exact ⟨-1 - m, by push_cast; ring⟩
  have hχ0 (χ : EuclideanSpace ℝ (Fin 3) → M) : χ (reflect 0) = χ 0 := congrArg χ (map_zero _)
  refine ⟨isFraming_neg hF hf, hd, h, hh, hH₁, hH₂, fun p hp => ?_, fun i s => -ϑl i s,
    fun i s => -ψl i s, fun j s => -ϑu j s, fun j s => -ψu j s, fun i => -ψl₀ i, fun j => -ψu₀ j,
    fun i₀ => ?_, fun j₀ => ?_, ⟨fun x => -ε x, i, j, s, u, fun x => ?_, hinj, hall, hlow, hupp⟩,
    fun v => χ (reflect v), isIndexTwoChart_reflect hF hχ,
    fun v hv => hoff _ (reflect_mem_unitDisc hv), fun p hp hz => ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hreg p hp
    refine ⟨i₀, ?_⟩
    rw [frameGradient_eq hF]
    split_ifs with h2
    · exact neg_ne_zero.2 (h2 ▸ hi₀)
    · exact hi₀
  · obtain ⟨h1, h2, χ₀, h3, h4⟩ := hl i₀
    exact ⟨isCircleRotation_neg hF h1, half h2, _, isZeroChart_reflect hF h3, (hχ0 χ₀).trans h4⟩
  · obtain ⟨h1, h2, χ₀, h3, h4⟩ := hu j₀
    exact ⟨isCircleRotation_neg hF h1, half h2, _, isZeroChart_reflect hF h3, (hχ0 χ₀).trans h4⟩
  · obtain ⟨⟨p, hp₁, hp₂⟩, hcross, hperp, hcount⟩ := hx x
    refine ⟨⟨p, hp₁, hp₂⟩, hcross.neg_orientation, ?_, ?_⟩
    · rw [frameVelocity_eq hF, frameVelocity_eq hF, ← hperp]
      simp [PiLp.inner_apply, Fin.sum_univ_three]
    · obtain ⟨-, -, -, h4, -, -, -, -, h9, -⟩ := (hl (i x)).1
      obtain ⟨-, -, -, h4', -, -, -, -, h9', -⟩ := (hu (j x)).1
      have a := (h4 _ hp₁.1).2
      have b := (h4' _ hp₂.1).2
      rw [hp₁.2] at a
      rw [hp₂.2] at b
      exact isCrossingCount_neg hcount h9 (ne_intCast_of_isAngle a b hcount.2.1) h9'
  · rw [image_reflect_unitDisc]
    exact hzero p hp ((isCombingZero_iff hF h p).1 hz)

end Supplements.MirrorImage
