/-
Velocities of curves that stay in a subset of a real normed space or of a half-space, and a
circle and a segment of three-space with vector fields along them, for the framings of
one-dimensional submanifolds.
-/
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curves in a subset of a normed space and their velocities

A field of tangent vectors along a one-dimensional submanifold `K` is a framing when it is
continuous and nowhere tangent to `K`; tangency is tested on the right velocities, at the time
`0`, of the curves that stay in `K` at the small times `t ≥ 0`.  This file collects what is
needed to handle these velocities in a real normed space and in a half-space.

* `Manifold.continuous_tangentBundle_mk_iff`: a map into the tangent bundle of a model space is
  continuous if and only if its base point and its vector are.
* `Manifold.hasDerivWithinAt_mfderivWithin_one`, `Manifold.mfderivWithin_one_eq_of_hasDerivAt`:
  the right velocity of a curve of a normed space, as the derivative of maps of manifolds within
  the times `t ≥ 0` applied to `1`, is its right derivative.
* `Manifold.exists_hasDerivAt_of_hasDerivWithinAt_Ici`: a curve with a right derivative at the
  time `0` agrees at the times `t ≥ 0` with a curve that is differentiable at the time `0`.
* `Manifold.exists_hasDerivAt_of_eq_smul_mfderivWithin`: a multiple of a right velocity is the
  same multiple of the derivative of such a curve.
* `Manifold.hasDerivWithinAt_halfSpace_mfderivWithin_one`,
  `Manifold.mfderivWithin_halfSpace_one_eq`, `Manifold.hasDerivAt_halfSpace_mfderiv_one`: the
  velocities of a curve of the half-space `EuclideanHalfSpace n` are the derivatives of the curve
  read in the ambient Euclidean space.
* `Manifold.hasDerivWithinAt_eq_zero_of_eventually`, `Manifold.hasDerivAt_eq_zero_of_eventually`,
  `Manifold.hasDerivAt_nonneg_of_eventually`: the derivative at `0` of a function that vanishes,
  or is nonnegative and vanishes at `0`, at all small nonnegative times.
* `Manifold.exists_smul_eq_of_isEmbedding`: the velocity of a curve that stays on an embedded
  curve is a multiple of the velocity of the embedded curve.
* `Manifold.planarCircle`, `Manifold.planarArc`: the unit circle and a segment of the horizontal
  plane of three-space, with the fields `Manifold.vertical`, `Manifold.quarterTurn`,
  `Manifold.flipField` and `Manifold.endField` along them.
-/

open scoped Manifold Topology

namespace Manifold

open Set Filter Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map into the tangent bundle of a model space, for instance of a real normed space or of a
half-space, is continuous if and only if its base point and its vector depend continuously on
the parameter. -/
theorem continuous_tangentBundle_mk_iff {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] {f : X → H} {g : X → E} :
    Continuous (fun x => (⟨f x, g x⟩ : TangentBundle I H)) ↔ Continuous f ∧ Continuous g := by
  rw [← (tangentBundleModelSpaceHomeomorph I).comp_continuous_iff]
  constructor
  · intro h
    exact ⟨continuous_fst.comp h, continuous_snd.comp h⟩
  · rintro ⟨hf, hg⟩
    exact hf.prodMk hg

/-- The right velocity of a curve of a real normed space at the time `0`, read as the derivative
of a map of manifolds within the times `t ≥ 0` applied to the unit vector of the line, is the
right derivative of the curve. -/
theorem hasDerivWithinAt_mfderivWithin_one {γ : ℝ → E}
    (h : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Ici 0) 0) :
    HasDerivWithinAt γ (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Ici 0) 0 (1 : ℝ)) (Ici 0) 0 := by
  have hd : DifferentiableWithinAt ℝ γ (Ici 0) 0 :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.1 h
  rw [mfderivWithin_eq_fderivWithin]
  exact hd.hasDerivWithinAt

/-- A curve of a real normed space with derivative `w` at the time `0` has the right velocity
`w` at that time. -/
theorem mfderivWithin_one_eq_of_hasDerivAt {γ : ℝ → E} {w : E} (hw : HasDerivAt γ w 0) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Ici 0) 0 ∧
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Ici 0) 0 (1 : ℝ) : E) = w := by
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Ici 0) 0 :=
    (mdifferentiableAt_iff_differentiableAt.2 hw.differentiableAt).mdifferentiableWithinAt
  exact ⟨hd, UniqueDiffWithinAt.eq_deriv (F := E) _ (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici)
    (hasDerivWithinAt_mfderivWithin_one hd) hw.hasDerivWithinAt⟩

/-- A curve with a right derivative `w` at the time `0` agrees at the times `t ≥ 0` with a curve
that has the derivative `w` at the time `0`: before the time `0`, the second curve runs along
the line through the starting point with the velocity `w`. -/
theorem exists_hasDerivAt_of_hasDerivWithinAt_Ici {γ : ℝ → E} {w : E}
    (h : HasDerivWithinAt γ w (Ici 0) 0) :
    ∃ γ' : ℝ → E, HasDerivAt γ' w 0 ∧ ∀ t, 0 ≤ t → γ' t = γ t := by
  refine ⟨fun t => if 0 ≤ t then γ t else γ 0 + t • w, ?_, fun t ht => if_pos ht⟩
  have h1 : HasDerivWithinAt (fun t : ℝ => if 0 ≤ t then γ t else γ 0 + t • w) w (Ici 0) 0 :=
    h.congr (fun t ht => if_pos ht) (if_pos le_rfl)
  have h2 : HasDerivWithinAt (fun t : ℝ => if 0 ≤ t then γ t else γ 0 + t • w) w (Iic 0) 0 := by
    have h3 : HasDerivWithinAt (fun t : ℝ => γ 0 + t • w) w (Iic 0) 0 := by
      have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (γ 0)
      simpa using h4.hasDerivWithinAt
    refine h3.congr (fun t ht => ?_) ?_
    · by_cases h0 : 0 ≤ t
      · have ht0 : t = 0 := le_antisymm ht h0
        subst ht0
        simp
      · exact if_neg h0
    · simp
  have h5 := h2.union h1
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h5

/-- A vector of a real normed space that is a multiple of the right velocity of a curve at the
time `0` is the same multiple of the derivative at the time `0` of a curve that agrees with the
given one at the times `t ≥ 0`. -/
theorem exists_hasDerivAt_of_eq_smul_mfderivWithin {γ : ℝ → E}
    (hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Ici 0) 0) {v : E} {c : ℝ}
    (hc : v = c • (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Ici 0) 0 (1 : ℝ) : E)) :
    ∃ (γ' : ℝ → E) (w : E), HasDerivAt γ' w 0 ∧ (∀ t, 0 ≤ t → γ' t = γ t) ∧ v = c • w := by
  obtain ⟨γ', h1, h2⟩ :=
    exists_hasDerivAt_of_hasDerivWithinAt_Ici (hasDerivWithinAt_mfderivWithin_one hd)
  exact ⟨γ', _, h1, h2, hc⟩

/-- The set of the times `t ≥ 0`, read in the chart of the line at the time `0`. -/
theorem preimage_Ici_inter_range_modelSelf :
    (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm ⁻¹' Ici 0 ∩ range 𝓘(ℝ, ℝ) = Ici (0 : ℝ) := by
  simp only [modelWithCornersSelf_coe, range_id, inter_univ]
  rfl

/-- The right velocity of a curve of a half-space at the time `0` is the right derivative of the
curve read in the ambient Euclidean space. -/
theorem hasDerivWithinAt_halfSpace_mfderivWithin_one {n : ℕ} [NeZero n]
    {γ : ℝ → EuclideanHalfSpace n}
    (h : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ n) γ (Ici 0) 0) :
    HasDerivWithinAt (fun t => (γ t).val)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ n) γ (Ici 0) 0 (1 : ℝ)) (Ici 0) 0 := by
  have key : ∀ f' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivWithinAt (fun t => (γ t).val) f' (Ici 0) 0 →
        HasDerivWithinAt (fun t => (γ t).val) (f' 1) (Ici 0) 0 := fun f' hf' =>
    hf'.hasDerivWithinAt
  have h1 := h.hasMFDerivWithinAt.2
  rw [preimage_Ici_inter_range_modelSelf] at h1
  exact key _ h1

/-- A curve of a half-space which, read in the ambient Euclidean space, has the right derivative
`w` at the time `0` is differentiable from the right there as a map of manifolds, with the right
velocity `w`. -/
theorem mfderivWithin_halfSpace_one_eq {n : ℕ} [NeZero n]
    {γ : ℝ → EuclideanHalfSpace n} {w : EuclideanSpace ℝ (Fin n)}
    (h : HasDerivWithinAt (fun t => (γ t).val) w (Ici 0) 0) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ n) γ (Ici 0) 0 ∧
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ n) γ (Ici 0) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin n)) = w := by
  have hc : ContinuousWithinAt γ (Ici 0) 0 :=
    Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 h.continuousWithinAt
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ n) γ (Ici 0) 0 := by
    rw [mdifferentiableWithinAt_iff, preimage_Ici_inter_range_modelSelf]
    exact ⟨hc, h.differentiableWithinAt⟩
  exact ⟨hd, UniqueDiffWithinAt.eq_deriv (F := EuclideanSpace ℝ (Fin n)) _
    (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici)
    (hasDerivWithinAt_halfSpace_mfderivWithin_one hd) h⟩

/-- The velocity at the time `0` of a curve of a half-space that is differentiable there, before
and after, is the derivative of the curve read in the ambient Euclidean space. -/
theorem hasDerivAt_halfSpace_mfderiv_one {n : ℕ} [NeZero n]
    {γ : ℝ → EuclideanHalfSpace n} (h : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ n) γ 0) :
    HasDerivAt (fun t => (γ t).val) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ n) γ 0 (1 : ℝ)) 0 := by
  have key : ∀ f' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivWithinAt (fun t => (γ t).val) f' univ 0 →
        HasDerivAt (fun t => (γ t).val) (f' 1) 0 := fun f' hf' =>
    (hasFDerivWithinAt_univ.1 hf').hasDerivAt
  have h1 := h.hasMFDerivAt.2
  rw [modelWithCornersSelf_coe, range_id] at h1
  exact key _ h1

/-- A function that vanishes at all small nonnegative times has the right derivative `0` at the
time `0`. -/
theorem hasDerivWithinAt_eq_zero_of_eventually {g : ℝ → ℝ} {d : ℝ}
    (hg : HasDerivWithinAt g d (Ici 0) 0) (h : ∀ᶠ t in 𝓝[≥] 0, g t = 0) : d = 0 := by
  have h2 : HasDerivWithinAt g 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq h
      (h.self_of_nhdsWithin self_mem_Ici)
  exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ hg h2

/-- A function that vanishes at all small nonnegative times has derivative `0` at the time `0`. -/
theorem hasDerivAt_eq_zero_of_eventually {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0)
    (h : ∀ᶠ t in 𝓝[≥] 0, g t = 0) : d = 0 :=
  hasDerivWithinAt_eq_zero_of_eventually hg.hasDerivWithinAt h

/-- A function that vanishes at the time `0` and is nonnegative at all small nonnegative times
has a nonnegative derivative at the time `0`. -/
theorem hasDerivAt_nonneg_of_eventually {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0)
    (h0 : g 0 = 0) (h : ∀ᶠ t in 𝓝[≥] 0, 0 ≤ g t) : 0 ≤ d := by
  by_contra hd
  rw [not_le] at hd
  have h1 : Tendsto (fun t => t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 d) := by
    have := hg.tendsto_slope_zero_right
    simpa using this
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * (g t - g 0) := by
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ g t :=
      h.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
    filter_upwards [h3, self_mem_nhdsWithin] with t ht htpos
    rw [h0, sub_zero]
    exact mul_nonneg (inv_nonneg.2 (le_of_lt htpos)) ht
  exact absurd (ge_of_tendsto h1 h2) (not_le.2 hd)

/-- A vector `d` such that `t • d` is negligible against `t` as `t` decreases to `0` is zero. -/
theorem eq_zero_of_isLittleO_smul {d : E}
    (h : (fun t : ℝ => t • d) =o[𝓝[>] 0] fun t : ℝ => t) : d = 0 := by
  by_contra hd
  have hpos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have h1 := h.def (half_pos hpos)
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htpos⟩ := (h1.and h2).exists
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos] at ht
  nlinarith

/-- The velocity of a curve that stays on an embedded curve is a multiple of the velocity of the
embedded curve.  Let `f : ℝ → E` be a topological embedding with nonzero derivative `u` at `t₀`,
and let `γ` be a curve with derivative `w` at the time `0` which passes through `f t₀` at that
time and lies in the image of `f` at all small nonnegative times.  Then `w` is a real multiple
of `u`. -/
theorem exists_smul_eq_of_isEmbedding {f : ℝ → E} (hf : Topology.IsEmbedding f) {t₀ : ℝ} {u : E}
    (hu : HasDerivAt f u t₀) (hu0 : u ≠ 0) {γ : ℝ → E} {w : E} (hγ : HasDerivAt γ w 0)
    (hK : ∀ᶠ t in 𝓝[≥] 0, γ t ∈ range f) (h0 : γ 0 = f t₀) : ∃ c : ℝ, w = c • u := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu0
  refine ⟨ℓ w, ?_⟩
  -- the parameter of the point `γ t`
  set τ : ℝ → ℝ := fun t => Function.invFun f (γ t) with hτ
  have hfτ : ∀ᶠ t in 𝓝[≥] 0, f (τ t) = γ t := by
    filter_upwards [hK] with t ht
    exact Function.invFun_eq ht
  have hτt : Tendsto τ (𝓝[≥] 0) (𝓝 t₀) := by
    rw [hf.tendsto_nhds_iff]
    have h1 : Tendsto γ (𝓝[≥] 0) (𝓝 (f t₀)) := by
      rw [← h0]
      exact hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact h1.congr' (hfτ.mono fun t ht => ht.symm)
  -- first-order expansions along the parameter
  have e1 : (fun t => f (τ t) - f t₀ - (τ t - t₀) • u) =o[𝓝[≥] 0] fun t => τ t - t₀ :=
    (hasDerivAt_iff_isLittleO.1 hu).comp_tendsto hτt
  have hφ : HasDerivAt (fun s => ℓ (f s)) 1 t₀ := by
    have := ℓ.hasFDerivAt.comp_hasDerivAt t₀ hu
    rwa [hℓ] at this
  have e2 : (fun t => ℓ (f (τ t)) - ℓ (f t₀) - (τ t - t₀) • (1 : ℝ)) =o[𝓝[≥] 0]
      fun t => τ t - t₀ :=
    (hasDerivAt_iff_isLittleO.1 hφ).comp_tendsto hτt
  have e3 : (fun t => τ t - t₀) =O[𝓝[≥] 0] fun t => ℓ (f (τ t)) - ℓ (f t₀) := by
    have := e2.right_isBigO_add
    refine this.congr_right fun t => ?_
    simp
  have e4 : (fun t => ℓ (f (τ t)) - ℓ (f t₀)) =O[𝓝[≥] 0] fun t : ℝ => t := by
    have hψ : HasDerivAt (fun t => ℓ (γ t)) (ℓ w) 0 := ℓ.hasFDerivAt.comp_hasDerivAt 0 hγ
    have h1 : (fun t => ℓ (γ t) - ℓ (γ 0)) =O[𝓝[≥] 0] fun t : ℝ => t - 0 :=
      hψ.isBigO_sub.mono nhdsWithin_le_nhds
    refine h1.congr' ?_ ?_
    · filter_upwards [hfτ] with t ht
      rw [ht, h0]
    · exact Eventually.of_forall fun t => sub_zero t
  have e5 : (fun t => τ t - t₀) =O[𝓝[≥] 0] fun t : ℝ => t := e3.trans e4
  -- the part of `γ t - γ 0` across the direction `u` is negligible
  have e6 : (fun t => γ t - γ 0 - (ℓ (γ t) - ℓ (γ 0)) • u) =o[𝓝[≥] 0] fun t : ℝ => t := by
    have h1 : (fun t => (f (τ t) - f t₀ - (τ t - t₀) • u) -
        (ℓ (f (τ t)) - ℓ (f t₀) - (τ t - t₀) • (1 : ℝ)) • u) =o[𝓝[≥] 0] fun t => τ t - t₀ :=
      e1.sub (e2.smul_isBigO (isBigO_const_const u one_ne_zero _) |>.congr_right (by simp))
    refine (h1.trans_isBigO e5).congr' ?_ EventuallyEq.rfl
    filter_upwards [hfτ] with t ht
    rw [ht, h0]
    simp only [smul_eq_mul, mul_one, sub_smul]
    abel
  have e7 : HasDerivAt (fun t => γ t - γ 0 - (ℓ (γ t) - ℓ (γ 0)) • u) (w - ℓ w • u) 0 := by
    have hψ : HasDerivAt (fun t => ℓ (γ t)) (ℓ w) 0 := ℓ.hasFDerivAt.comp_hasDerivAt 0 hγ
    exact (hγ.sub_const _).sub ((hψ.sub_const _).smul_const u)
  have e8 : (fun t : ℝ => t • (w - ℓ w • u)) =o[𝓝[>] 0] fun t : ℝ => t := by
    have h1 := (hasDerivAt_iff_isLittleO.1 e7).mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have h2 := e6.mono (nhdsWithin_mono _ Ioi_subset_Ici_self : 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] 0)
    have h3 := h2.sub (h1.congr_right fun t => sub_zero t)
    refine h3.congr_left fun t => ?_
    simp
  exact sub_eq_zero.1 (eq_zero_of_isLittleO_smul e8)

/-! ### A circle and a segment in three-space -/

/-- The unit circle of the horizontal plane of three-space, an unknot. -/
def planarCircle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0}

/-- The segment from the origin to the first unit vector of three-space. -/
def planarArc : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ x 2 = 0}

/-- The unit vector of the third coordinate axis of three-space. -/
noncomputable def vertical : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 2 1

/-- The horizontal part of a vector of three-space turned by a quarter of a turn: `(x, y, z)`
goes to `(-y, x, 0)`. -/
noncomputable def quarterTurn (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-p 1) • EuclideanSpace.single 0 1 + p 0 • EuclideanSpace.single 1 1

/-- The field that points down over the half-space of negative first coordinate and up
elsewhere. -/
noncomputable def flipField (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if p 0 < 0 then -vertical else vertical

/-- The field `(x, y, z) ↦ (x - 1, x, 0)`: at the origin it points backwards along the first
coordinate axis. -/
noncomputable def endField (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (p 0 - 1) • EuclideanSpace.single 0 1 + p 0 • EuclideanSpace.single 1 1

/-- The circle through `p` about the third coordinate axis, run at unit angular speed: the
horizontal part of `p` turns and its height stays. -/
noncomputable def rotCurve (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos t • (p - p 2 • vertical) + Real.sin t • quarterTurn p + p 2 • vertical

/-- The first coordinate axis, run at unit speed from the origin. -/
noncomputable def axisCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  t • EuclideanSpace.single 0 1

/-- The coordinates of a curve of three-space are differentiable where the curve is. -/
theorem hasDerivAt_coord {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hγ : HasDerivAt γ w t) (i : Fin 3) : HasDerivAt (fun s => γ s i) (w i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ

/-- The velocity of a curve that stays on the circle is horizontal and perpendicular to the
position. -/
theorem planarCircle_velocity {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : HasDerivAt γ w 0) (hK : ∀ᶠ t in 𝓝[≥] 0, γ t ∈ planarCircle) :
    w 2 = 0 ∧ γ 0 0 * w 0 + γ 0 1 * w 1 = 0 := by
  refine ⟨hasDerivAt_eq_zero_of_eventually (hasDerivAt_coord hγ 2) (hK.mono fun _ ht => ht.2), ?_⟩
  have h1 : HasDerivAt (fun t => γ t 0 ^ 2 + γ t 1 ^ 2 - 1)
      (2 * γ 0 0 ^ 1 * w 0 + 2 * γ 0 1 ^ 1 * w 1) 0 :=
    (((hasDerivAt_coord hγ 0).pow 2).add ((hasDerivAt_coord hγ 1).pow 2)).sub_const 1
  have h2 := hasDerivAt_eq_zero_of_eventually h1 (hK.mono fun t ht => by rw [ht.1, sub_self])
  linarith

/-- The velocity of a curve that stays on the segment points along the first coordinate axis. -/
theorem planarArc_velocity {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : HasDerivAt γ w 0) (hK : ∀ᶠ t in 𝓝[≥] 0, γ t ∈ planarArc) : w 1 = 0 ∧ w 2 = 0 :=
  ⟨hasDerivAt_eq_zero_of_eventually (hasDerivAt_coord hγ 1) (hK.mono fun _ ht => ht.2.2.1),
    hasDerivAt_eq_zero_of_eventually (hasDerivAt_coord hγ 2) (hK.mono fun _ ht => ht.2.2.2)⟩

/-- A curve that starts at the origin and stays on the segment leaves it forwards. -/
theorem planarArc_velocity_nonneg {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : HasDerivAt γ w 0)
    (hK : ∀ᶠ t in 𝓝[≥] 0, γ t ∈ planarArc) (h0 : γ 0 0 = 0) : 0 ≤ w 0 :=
  hasDerivAt_nonneg_of_eventually (hasDerivAt_coord hγ 0) h0 (hK.mono fun _ ht => ht.1)

/-- The third coordinate of the vertical unit vector is `1`. -/
theorem vertical_apply_two : vertical 2 = 1 := by
  simp [vertical]

/-- The first coordinate of the quarter turn of `p` is `-p 1`. -/
theorem quarterTurn_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : quarterTurn p 0 = -p 1 := by
  simp [quarterTurn]

/-- The second coordinate of the quarter turn of `p` is `p 0`. -/
theorem quarterTurn_apply_one (p : EuclideanSpace ℝ (Fin 3)) : quarterTurn p 1 = p 0 := by
  simp [quarterTurn]

/-- The quarter turn of a vector is horizontal. -/
theorem quarterTurn_apply_two (p : EuclideanSpace ℝ (Fin 3)) : quarterTurn p 2 = 0 := by
  simp [quarterTurn]

/-- The first coordinate of the field `endField` at `p` is `p 0 - 1`. -/
theorem endField_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : endField p 0 = p 0 - 1 := by
  simp [endField]

/-- The second coordinate of the field `endField` at `p` is `p 0`. -/
theorem endField_apply_one (p : EuclideanSpace ℝ (Fin 3)) : endField p 1 = p 0 := by
  simp [endField]

/-- The third coordinate of the field `flipField` is `-1` over the half-space of negative first
coordinate and `1` elsewhere. -/
theorem flipField_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    flipField p 2 = if p 0 < 0 then -1 else 1 := by
  unfold flipField
  split_ifs <;> simp [vertical]

/-- The quarter turn is continuous. -/
theorem continuous_quarterTurn : Continuous quarterTurn := by
  unfold quarterTurn
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.neg).smul continuous_const).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.smul continuous_const)

/-- The field `endField` is continuous. -/
theorem continuous_endField : Continuous endField := by
  unfold endField
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.sub continuous_const).smul
    continuous_const).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.smul continuous_const)

/-- The circle through `p` about the third axis passes through `p` at the time `0`. -/
theorem rotCurve_zero (p : EuclideanSpace ℝ (Fin 3)) : rotCurve p 0 = p := by
  simp [rotCurve]

/-- The circle through `p` about the third axis stays at the distance of `p` from that axis. -/
theorem rotCurve_sq_add_sq (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rotCurve p t 0 ^ 2 + rotCurve p t 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  have h0 : rotCurve p t 0 = Real.cos t * p 0 - Real.sin t * p 1 := by
    simp [rotCurve, vertical, quarterTurn_apply_zero, sub_eq_add_neg]
  have h1 : rotCurve p t 1 = Real.cos t * p 1 + Real.sin t * p 0 := by
    simp [rotCurve, vertical, quarterTurn_apply_one]
  rw [h0, h1]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq t

/-- The circle through `p` about the third axis stays at the height of `p`. -/
theorem rotCurve_apply_two (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : rotCurve p t 2 = p 2 := by
  simp [rotCurve, vertical_apply_two, quarterTurn_apply_two]

/-- The circle about the third axis through a point of the unit circle of the horizontal plane
stays on that circle. -/
theorem rotCurve_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ planarCircle) (t : ℝ) :
    rotCurve p t ∈ planarCircle :=
  ⟨(rotCurve_sq_add_sq p t).trans hp.1, (rotCurve_apply_two p t).trans hp.2⟩

/-- The velocity at the time `0` of the circle through `p` about the third axis is the quarter
turn of `p`. -/
theorem hasDerivAt_rotCurve (p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (rotCurve p) (quarterTurn p) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos t • (p - p 2 • vertical))
      ((-Real.sin 0) • (p - p 2 • vertical)) 0 :=
    (Real.hasDerivAt_cos 0).smul_const _
  have h2 : HasDerivAt (fun t : ℝ => Real.sin t • quarterTurn p) (Real.cos 0 • quarterTurn p) 0 :=
    (Real.hasDerivAt_sin 0).smul_const (quarterTurn p)
  have h3 : HasDerivAt (rotCurve p)
      ((-Real.sin 0) • (p - p 2 • vertical) + Real.cos 0 • quarterTurn p) 0 :=
    (h1.add h2).add_const _
  simpa using h3

/-- The circle through `p` about the third axis is a continuous curve. -/
theorem continuous_rotCurve (p : EuclideanSpace ℝ (Fin 3)) : Continuous (rotCurve p) := by
  unfold rotCurve
  exact ((Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)).add continuous_const

/-- The first unit vector lies on the unit circle of the horizontal plane. -/
theorem single_zero_mem_planarCircle :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ∈ planarCircle := by
  simp [planarCircle]

/-- The first coordinate of the circle through the first unit vector about the third axis, at the
time `t`, is `cos t`. -/
theorem rotCurve_single_apply_zero (t : ℝ) :
    rotCurve (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) t 0 = Real.cos t := by
  simp [rotCurve, quarterTurn, vertical]

/-- The first coordinate axis, run at unit speed, is at the origin at the time `0`. -/
theorem axisCurve_zero : axisCurve 0 = 0 := by
  simp [axisCurve]

/-- The first coordinate axis, run at unit speed, is on the segment at the times `0 ≤ t ≤ 1`. -/
theorem axisCurve_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : axisCurve t ∈ planarArc := by
  simp [axisCurve, planarArc, h0, h1]

/-- The velocity of the first coordinate axis, run at unit speed, is the first unit vector. -/
theorem hasDerivAt_axisCurve : HasDerivAt axisCurve (EuclideanSpace.single 0 1) 0 := by
  have h : HasDerivAt axisCurve
      ((1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))
  simpa using h

/-- The first coordinate axis, run at unit speed, is on the segment at all small times `t ≥ 0`. -/
theorem eventually_axisCurve_mem : ∀ᶠ t in 𝓝[≥] (0 : ℝ), axisCurve t ∈ planarArc := by
  have h1 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), t ≤ 1 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
  exact axisCurve_mem ht0 ht

end Manifold
