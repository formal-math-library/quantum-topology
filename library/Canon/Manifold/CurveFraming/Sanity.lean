/-
Tests for framings of one-dimensional submanifolds: an unknot and a segment of three-space with
fields that are framings and fields that are not, embedded curves of a normed space, and a ray
that ends on the boundary of a half-plane.
-/
import Canon.Manifold.CurveFraming
import Canon.Lemmas.Manifold.CurveFraming
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Tests for framings of one-dimensional submanifolds

The unknot here is the unit circle of the horizontal plane of three-space.  The vertical field
and the radial field along it are framings; the field of its velocities, the zero field and a
field that jumps from up to down are not.  On a segment, a field that is tangent at an end point
only is not a framing.  For an embedded curve of a normed space the framings are the continuous
fields that are nowhere a multiple of the velocity.  In a half-plane, a manifold with boundary,
a field along a ray that ends on the boundary is not a framing when, at the end point, it is the
vector with which the ray leaves the boundary; a field across the ray is one.  On arbitrary
manifolds, a framing is carried to a framing by a diffeomorphism, and the derivative of a
differentiable function along a framing is continuous.
-/

namespace Manifold

open scoped Manifold Topology

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']

/-! ### General properties -/

/-- A framing vanishes nowhere. -/
theorem IsCurveFraming.ne_zero {K : Set M} {v : (p : K) → TangentSpace I (p : M)}
    (h : IsCurveFraming I K v) (p : K) : v p ≠ 0 := by
  have h1 := h.2 (fun _ => (p : M)) (Eventually.of_forall fun _ => p.2)
    mdifferentiableWithinAt_const 0
  rwa [zero_smul] at h1

/-- A framing of `K` restricts to a framing of every part of `K`, for instance of the components
of a link. -/
theorem IsCurveFraming.mono {K K' : Set M} {v : (p : K) → TangentSpace I (p : M)}
    (h : IsCurveFraming I K v) (hK : K' ⊆ K) :
    IsCurveFraming I K' fun p => v ⟨p, hK p.2⟩ :=
  ⟨h.1.comp (continuous_inclusion hK), fun γ hγ hd c => h.2 γ (hγ.mono fun _ ht => hK ht) hd c⟩

/-- The derivative of a function of class `C¹` on `M` along a framing depends continuously on the
point: the continuity of a framing is that of a field of tangent vectors of the manifold, seen
through every differentiable function, and not that of its components in chosen charts. -/
theorem IsCurveFraming.continuous_mfderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set M} {v : (p : K) → TangentSpace I (p : M)} (h : IsCurveFraming I K v) {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) :
    Continuous fun p : K => (mfderiv I 𝓘(ℝ, F) f (p : M) (v p) : F) := by
  have h1 : Continuous fun p : K => tangentMap I 𝓘(ℝ, F) f ⟨p, v p⟩ :=
    (hf.continuous_tangentMap le_rfl).comp h.1
  exact (continuous_tangentBundle_mk_iff.1 h1).2

/-- Framings are carried along by diffeomorphisms.  Let `Φ` be a diffeomorphism of class `C¹`
from `M` onto `M'` and `v` a framing of `K`.  The image of `K` is the set of the points `q` with
`Φ⁻¹ q` in `K`, and the field that gives to `q` the image of the vector `v (Φ⁻¹ q)` under the
differential of `Φ` is a framing of it.  The manifolds are arbitrary: the continuity of the new
field is continuity in the tangent bundle of `M'`. -/
theorem IsCurveFraming.map_diffeomorph (Φ : M ≃ₘ^1⟮I, I'⟯ M') {K : Set M}
    {v : (p : K) → TangentSpace I (p : M)} (h : IsCurveFraming I K v) :
    IsCurveFraming I' (Φ.symm ⁻¹' K) fun q =>
      (mfderiv I I' Φ (Φ.symm q) (v ⟨Φ.symm q, q.2⟩) : TangentSpace I' (q : M')) := by
  refine ⟨?_, fun γ' hγ' hd c heq => ?_⟩
  · have hg : Continuous fun q : Φ.symm ⁻¹' K => (⟨Φ.symm q, q.2⟩ : K) :=
      (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _
    refine ((Φ.contMDiff.continuous_tangentMap le_rfl).comp (h.1.comp hg)).congr fun q => ?_
    exact congrArg (fun b : M' => (⟨b, (mfderiv I I' Φ (Φ.symm q) (v ⟨Φ.symm q, q.2⟩) :
      TangentSpace I' b)⟩ : TangentBundle I' M')) (Φ.apply_symm_apply q)
  · have hdγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (Φ.symm ∘ γ') (Ici 0) 0 :=
      ((Φ.symm.mdifferentiable one_ne_zero) (γ' 0)).comp_mdifferentiableWithinAt 0 hd
    have hΦ : MDifferentiableAt I I' Φ ((Φ.symm ∘ γ') 0) := Φ.mdifferentiable one_ne_zero _
    have hcomp : γ' = Φ ∘ (Φ.symm ∘ γ') := funext fun t => (Φ.apply_symm_apply (γ' t)).symm
    have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Ici (0 : ℝ)) 0 :=
      (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).uniqueMDiffWithinAt
    have hvel : mfderivWithin 𝓘(ℝ, ℝ) I' γ' (Ici 0) 0 (1 : ℝ) =
        mfderiv I I' Φ (Φ.symm (γ' 0))
          (mfderivWithin 𝓘(ℝ, ℝ) I (Φ.symm ∘ γ') (Ici 0) 0 (1 : ℝ)) := by
      conv_lhs => rw [hcomp]
      rw [mfderiv_comp_mfderivWithin 0 hΦ hdγ huniq]
      rfl
    refine h.2 (Φ.symm ∘ γ') hγ' hdγ c ?_
    apply (Φ.mfderivToContinuousLinearEquiv one_ne_zero (Φ.symm (γ' 0))).injective
    rw [map_smul]
    exact heq.trans (congrArg (c • ·) hvel)

/-- In a real normed space: a field along `K` is a framing if and only if it is continuous and
at no point of `K` a real multiple of the derivative of a curve that starts at the point and
stays in `K`. -/
theorem isCurveFraming_iff_hasDerivAt {K : Set E} {v : (p : K) → TangentSpace 𝓘(ℝ, E) (p : E)} :
    IsCurveFraming 𝓘(ℝ, E) K v ↔ Continuous (fun p : K => (v p : E)) ∧
      ∀ (γ : ℝ → E) (h : ∀ᶠ t in 𝓝[≥] 0, γ t ∈ K) (w : E), HasDerivAt γ w 0 →
        ∀ c : ℝ, (v ⟨γ 0, h.self_of_nhdsWithin self_mem_Ici⟩ : E) ≠ c • w := by
  unfold IsCurveFraming
  refine and_congr ?_ ?_
  · exact ⟨fun h => (continuous_tangentBundle_mk_iff.1 h).2,
      fun h => continuous_tangentBundle_mk_iff.2 ⟨continuous_subtype_val, h⟩⟩
  · constructor
    · intro h γ hγ w hw c hc
      obtain ⟨hd, hw'⟩ := mfderivWithin_one_eq_of_hasDerivAt hw
      exact h γ hγ hd c (hc.trans (congrArg (c • ·) hw'.symm))
    · intro h γ hγ hd c hc
      obtain ⟨γ', w, hw, hγ', hc'⟩ := exists_hasDerivAt_of_eq_smul_mfderivWithin hd hc
      have hK : ∀ᶠ t in 𝓝[≥] 0, γ' t ∈ K := by
        filter_upwards [hγ, self_mem_nhdsWithin] with t ht ht0
        rw [hγ' t ht0]
        exact ht
      refine h γ' hK w hw c ?_
      rw [← hc']
      exact congrArg (fun q : K => (v q : E)) (Subtype.ext (hγ' 0 le_rfl))

/-- The notion for an embedded curve.  Let `f : ℝ → E` be a topological embedding with nonzero
derivative `f' t` at every `t`.  A field along the image of `f` is a framing if and only if it is
continuous along the curve and at no parameter a real multiple of the velocity of the curve. -/
theorem isCurveFraming_range_iff {f f' : ℝ → E} (hf : Topology.IsEmbedding f)
    (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : ∀ t, f' t ≠ 0)
    (v : (p : range f) → TangentSpace 𝓘(ℝ, E) (p : E)) :
    IsCurveFraming 𝓘(ℝ, E) (range f) v ↔
      Continuous (fun t => (v ⟨f t, mem_range_self t⟩ : E)) ∧
        ∀ t (c : ℝ), (v ⟨f t, mem_range_self t⟩ : E) ≠ c • f' t := by
  rw [isCurveFraming_iff_hasDerivAt]
  refine and_congr ?_ ?_
  · constructor
    · intro h
      exact (h.comp hf.toHomeomorph.continuous).congr fun t =>
        congrArg (fun q : range f => (v q : E)) (Subtype.ext (hf.toHomeomorph_apply_coe t))
    · intro h
      refine (h.comp hf.toHomeomorph.symm.continuous).congr fun p => ?_
      refine congrArg (fun q : range f => (v q : E)) (Subtype.ext ?_)
      show f (hf.toHomeomorph.symm p) = p
      rw [← hf.toHomeomorph_apply_coe, Homeomorph.apply_symm_apply]
  · constructor
    · intro h t c
      have h1 : HasDerivAt (fun s => f (t + s)) (f' t) 0 := by
        have h2 : HasDerivAt f (f' t) (t + 0) := by rw [add_zero]; exact hd t
        simpa using h2.comp_const_add t 0
      have h3 := h (fun s => f (t + s)) (Eventually.of_forall fun s => mem_range_self _) _ h1 c
      have h4 : (⟨f (t + 0), mem_range_self _⟩ : range f) = ⟨f t, mem_range_self t⟩ :=
        Subtype.ext (by rw [add_zero])
      intro h5
      apply h3
      rw [← h5]
      exact congrArg (fun p : range f => (v p : E)) h4
    · intro h γ hγ w hw c hc
      obtain ⟨t₀, ht₀⟩ := hγ.self_of_nhdsWithin self_mem_Ici
      obtain ⟨c', rfl⟩ := exists_smul_eq_of_isEmbedding hf (hd t₀) (h0 t₀) hw hγ ht₀.symm
      have h4 : (⟨γ 0, hγ.self_of_nhdsWithin self_mem_Ici⟩ : range f) =
          ⟨f t₀, mem_range_self t₀⟩ := Subtype.ext ht₀.symm
      apply h t₀ (c * c')
      rw [mul_smul, ← hc]
      exact congrArg (fun p : range f => (v p : E)) h4.symm

/-! ### An unknot and a segment in three-space -/

/-- The vertical field along the unit circle of the horizontal plane is a framing of this
unknot: the field of the blackboard framing. -/
theorem isCurveFraming_planarCircle_vertical :
    IsCurveFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) planarCircle fun _ => vertical := by
  refine isCurveFraming_iff_hasDerivAt.2 ⟨continuous_const, fun γ hγ w hw c hc => ?_⟩
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hc
  simp [vertical_apply_two, (planarCircle_velocity hw hγ).1] at h1

/-- The radial field along the unit circle of the horizontal plane is a framing of it. -/
theorem isCurveFraming_planarCircle_radial :
    IsCurveFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) planarCircle
      fun p => (p : EuclideanSpace ℝ (Fin 3)) := by
  refine isCurveFraming_iff_hasDerivAt.2 ⟨continuous_subtype_val, fun γ hγ w hw c hc => ?_⟩
  have h0 : γ 0 0 ^ 2 + γ 0 1 ^ 2 = 1 := (hγ.self_of_nhdsWithin self_mem_Ici).1
  have h1 : γ 0 0 = c * w 0 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hc
    simpa using this
  have h2 : γ 0 1 = c * w 1 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hc
    simpa using this
  have h3 := (planarCircle_velocity hw hγ).2
  have h4 : (1 : ℝ) = 0 := by
    linear_combination (-1 : ℝ) * h0 + γ 0 0 * h1 + γ 0 1 * h2 + c * h3
  exact one_ne_zero h4

/-- The vertical field along a segment, end points included, is a framing of it. -/
theorem isCurveFraming_planarArc_vertical :
    IsCurveFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) planarArc fun _ => vertical := by
  refine isCurveFraming_iff_hasDerivAt.2 ⟨continuous_const, fun γ hγ w hw c hc => ?_⟩
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hc
  simp [vertical_apply_two, (planarArc_velocity hw hγ).2] at h1

/-- The field of the velocities of the unit circle, run at unit speed, is continuous and vanishes
nowhere, but it is tangent to the circle: it is not a framing. -/
theorem not_isCurveFraming_quarterTurn :
    ¬ IsCurveFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) planarCircle fun p => quarterTurn p := by
  intro hv
  obtain ⟨-, h⟩ := isCurveFraming_iff_hasDerivAt.1 hv
  refine h (rotCurve (EuclideanSpace.single 0 1))
    (Eventually.of_forall fun t => rotCurve_mem single_zero_mem_planarCircle t) _
    (hasDerivAt_rotCurve _) 1 ?_
  rw [one_smul]
  exact congrArg quarterTurn (rotCurve_zero _)

/-- The zero field is not a framing. -/
theorem not_isCurveFraming_zero :
    ¬ IsCurveFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) planarCircle fun _ => 0 := fun h =>
  h.ne_zero ⟨EuclideanSpace.single 0 1, single_zero_mem_planarCircle⟩ rfl

/-- A field along the unit circle that is vertical everywhere, hence nowhere tangent, but points
up on one half of the circle and down on the other is not a framing: it is not continuous. -/
theorem not_isCurveFraming_flipField :
    ¬ IsCurveFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) planarCircle fun p => flipField p := by
  intro hv
  obtain ⟨h, -⟩ := isCurveFraming_iff_hasDerivAt.1 hv
  have hc : Continuous fun t : ℝ =>
      (⟨rotCurve (EuclideanSpace.single 0 1) t, rotCurve_mem single_zero_mem_planarCircle t⟩ :
        planarCircle) :=
    (continuous_rotCurve _).subtype_mk _
  have hg : Continuous fun t : ℝ => flipField (rotCurve (EuclideanSpace.single 0 1) t) 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (h.comp hc)
  have h0 : (0 : ℝ) ∈ Icc (flipField (rotCurve (EuclideanSpace.single 0 1) Real.pi) 2)
      (flipField (rotCurve (EuclideanSpace.single 0 1) 0) 2) := by
    rw [flipField_apply_two, flipField_apply_two, rotCurve_single_apply_zero,
      rotCurve_single_apply_zero, Real.cos_pi, Real.cos_zero]
    norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ Real.pi 0 hg h0
  simp only [flipField_apply_two] at ht
  split_ifs at ht <;> norm_num at ht

/-- A field along a segment that is transverse to the segment except at one end point, where it
points backwards along the segment, is not a framing: at an end point too the tangent line is
the whole line of the segment. -/
theorem not_isCurveFraming_endField :
    ¬ IsCurveFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) planarArc fun p => endField p := by
  intro hv
  obtain ⟨-, h⟩ := isCurveFraming_iff_hasDerivAt.1 hv
  refine h axisCurve eventually_axisCurve_mem _ hasDerivAt_axisCurve (-1) ?_
  show endField (axisCurve 0) = (-1 : ℝ) • EuclideanSpace.single 0 1
  rw [axisCurve_zero]
  simp [endField]

/-! ### A ray that ends on the boundary of a half-plane -/

/-- In the half-plane `x₀ ≥ 0`, a manifold with boundary, the ray `x₁ = 0` ends on the boundary
at the origin.  The field `(1, x₀)` along the ray is continuous and transverse to the ray away
from the origin, but at the origin it is the vector `(1, 0)`, with which the ray leaves the
boundary: it is not a framing.  At a point of the boundary of the manifold too, the tangent line
of the ray is read through the right velocities of the curves that start there. -/
theorem not_isCurveFraming_halfPlane_ray_inward :
    ¬ IsCurveFraming (𝓡∂ 2) {p : EuclideanHalfSpace 2 | p.val 1 = 0}
      fun p => (!₂[1, p.val.val 0] : EuclideanSpace ℝ (Fin 2)) := by
  intro hv
  let γ : ℝ → EuclideanHalfSpace 2 := fun t => ⟨!₂[|t|, 0], by simp⟩
  have hK : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ {p : EuclideanHalfSpace 2 | p.val 1 = 0} :=
    Eventually.of_forall fun t => by simp [γ]
  have hder : HasDerivWithinAt (fun t => (γ t).val) (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
      (Ici 0) 0 := by
    have h1 : HasDerivWithinAt (fun t : ℝ => t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
        ((1 : ℝ) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) (Ici 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const _).hasDerivWithinAt
    rw [one_smul] at h1
    refine h1.congr (fun t ht => ?_) ?_
    · ext i
      fin_cases i <;> simp [γ, abs_of_nonneg (mem_Ici.1 ht)]
    · ext i
      fin_cases i <;> simp [γ]
  obtain ⟨hd, hw⟩ := mfderivWithin_halfSpace_one_eq hder
  refine hv.2 γ hK hd 1 ?_
  rw [one_smul]
  have e : (!₂[1, (γ 0).val 0] : EuclideanSpace ℝ (Fin 2)) = !₂[1, 0] := by
    ext i
    fin_cases i <;> simp [γ]
  exact e.trans hw.symm

/-- The field `(0, 1)` along the same ray, which is tangent to the boundary of the half-plane at
the origin and transverse to the ray, is a framing of the ray. -/
theorem isCurveFraming_halfPlane_ray_normal :
    IsCurveFraming (𝓡∂ 2) {p : EuclideanHalfSpace 2 | p.val 1 = 0}
      fun _ => (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨continuous_tangentBundle_mk_iff.2 ⟨continuous_subtype_val, continuous_const⟩,
    fun γ hγ hd c hc => ?_⟩
  have key : ∀ w : EuclideanSpace ℝ (Fin 2), HasDerivWithinAt (fun t => (γ t).val) w (Ici 0) 0 →
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ c • w := fun w h1 hw => by
    have h2 : HasDerivWithinAt (fun t => (γ t).val 1) (w 1) (Ici 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt 0 h1
    have h3 : w 1 = 0 := hasDerivWithinAt_eq_zero_of_eventually h2 hγ
    have h4 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hw
    simp [h3] at h4
  exact key _ (hasDerivWithinAt_halfSpace_mfderivWithin_one hd) hc

end Manifold
