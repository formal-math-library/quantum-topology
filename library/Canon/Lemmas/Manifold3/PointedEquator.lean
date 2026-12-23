/-
The equator two-sphere of the three-sphere with two great circles: a pointed Heegaard diagram
of genus zero with two basepoints.
-/
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.Manifold3.PointedSphere
import Canon.Lemmas.Manifold3.Heegaard

/-!
# A pointed Heegaard diagram of genus zero with two basepoints

The hyperplane `x 3 = 0` cuts the unit sphere of `EuclideanSpace ℝ (Fin 4)` into two closed
hemispheres, a Heegaard splitting of genus zero whose Heegaard surface is the equator
two-sphere. On it the great circle `x 1 = 0` bounds a disc in each hemisphere, and so does the
great circle `x 0 = 0`; the two circles cross at the two points `(0, 0, ±1, 0)`. Each circle cuts
the equator two-sphere into two open half spheres, so one lower circle, one upper circle and
two basepoints in opposite quarters form a pointed Heegaard diagram with two basepoints.

## Main results

* `Manifold3.isPointedHeegaardDiagram_greatCircles`,
  `Manifold3.exists_isPointedHeegaardDiagram_greatCircles`: the pointed Heegaard diagram of genus
  zero with two basepoints.
-/

open Set Topology Metric Complex HeegaardFloer
open scoped RealInnerProductSpace

namespace Manifold3

/-! ### The equator two-sphere of the three-sphere -/

/-- The squared coordinates of a point of the unit sphere of `EuclideanSpace ℝ (Fin 4)` add up
to one. -/
theorem sphere_fin_four_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- A point of `EuclideanSpace ℝ (Fin 4)` whose squared coordinates add up to one lies on the
unit sphere. -/
theorem mem_sphere_fin_four {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (!₂[a, b, c, d] : EuclideanSpace ℝ (Fin 4)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h

/-- The point `(Re ζ, Im ζ, t, 0)` of the unit sphere of `EuclideanSpace ℝ (Fin 4)` over the
point `(ζ, t)` of the two-sphere: the equator two-sphere of the three-sphere. -/
noncomputable def sphereEquatorMap (q : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[q.1.1.re, q.1.1.im, q.1.2, 0], mem_sphere_fin_four (by
    have h : ‖q.1.1‖ ^ 2 + q.1.2 ^ 2 = 1 := q.2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    nlinarith)⟩

theorem continuous_sphereEquatorMap : Continuous sphereEquatorMap := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)
  · exact Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val)
  · exact continuous_snd.comp continuous_subtype_val
  · exact continuous_const

/-- The coordinates of the three-sphere are continuous. -/
theorem continuous_sphere_fin_four_apply (i : Fin 4) :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

/-- The equator map is an embedding of the two-sphere into the three-sphere. -/
theorem isEmbedding_sphereEquatorMap : IsEmbedding sphereEquatorMap := by
  have hg : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (((x.1 0 : ℂ) + (x.1 1 : ℂ) * I, x.1 2) : ℂ × ℝ) :=
    ((continuous_ofReal.comp (continuous_sphere_fin_four_apply 0)).add
      ((continuous_ofReal.comp (continuous_sphere_fin_four_apply 1)).mul
        continuous_const)).prodMk (continuous_sphere_fin_four_apply 2)
  refine IsEmbedding.of_comp continuous_sphereEquatorMap hg ?_
  have h : (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (((x.1 0 : ℂ) + (x.1 1 : ℂ) * I, x.1 2) : ℂ × ℝ)) ∘ sphereEquatorMap =
        Subtype.val := by
    funext q
    exact Prod.ext (Complex.re_add_im _) rfl
  rw [h]
  exact IsEmbedding.subtypeVal

/-- The equator two-sphere consists of the points of the three-sphere with `x 3 = 0`. -/
theorem mem_range_sphereEquatorMap (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ range sphereEquatorMap ↔ x.1 3 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rfl
  · intro h3
    have hx := sphere_fin_four_sq x
    rw [h3] at hx
    refine ⟨⟨((x.1 0 : ℂ) + (x.1 1 : ℂ) * I, x.1 2), ?_⟩, Subtype.ext ?_⟩
    · change ‖(x.1 0 : ℂ) + (x.1 1 : ℂ) * I‖ ^ 2 + x.1 2 ^ 2 = 1
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
      linarith
    · ext i
      fin_cases i
      · change ((x.1 0 : ℂ) + (x.1 1 : ℂ) * I).re = x.1 0
        simp
      · change ((x.1 0 : ℂ) + (x.1 1 : ℂ) * I).im = x.1 1
        simp
      · rfl
      · exact h3.symm

/-! ### Great circles of the equator two-sphere -/

section Circles

variable {ι : Type*} {γ : ι → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {a b : ℝ}

/-- The great circle `u ↦ (a Re u, b Re u, Im u, 0)` of the equator two-sphere, for a unit
vector `(a, b)`, consists of the points with `b x 0 = a x 1` and `x 3 = 0`. -/
theorem mem_circleSet_equator [Nonempty ι] (hab : a ^ 2 + b ^ 2 = 1)
    (hγ : ∀ i u, (γ i u).1 = !₂[a * (u : ℂ).re, b * (u : ℂ).re, (u : ℂ).im, 0])
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ circleSet γ ↔ b * x.1 0 = a * x.1 1 ∧ x.1 3 = 0 := by
  constructor
  · intro h
    obtain ⟨i, u, rfl⟩ := mem_circleSet.1 h
    rw [hγ]
    exact ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring, rfl⟩
  · rintro ⟨h01, h3⟩
    have hx := sphere_fin_four_sq x
    rw [h3] at hx
    have h0 : a * (a * x.1 0 + b * x.1 1) = x.1 0 := by
      linear_combination x.1 0 * hab - b * h01
    have h1 : b * (a * x.1 0 + b * x.1 1) = x.1 1 := by
      linear_combination x.1 1 * hab + a * h01
    have hr : (a * x.1 0 + b * x.1 1) ^ 2 + x.1 2 ^ 2 = 1 := by
      have : (a * x.1 0 + b * x.1 1) ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
        nlinarith [h0, h1]
      linarith
    have hu : ‖(⟨a * x.1 0 + b * x.1 1, x.1 2⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      linarith
    refine mem_circleSet.2 ⟨Classical.arbitrary ι,
      (⟨⟨_, _⟩, mem_sphere_zero_iff_norm.2 hu⟩ : Circle), Subtype.ext ((hγ _ _).trans ?_)⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · rfl
    · exact h3.symm

/-- The great circle `u ↦ (a Re u, b Re u, Im u, 0)` is a simple closed curve. -/
theorem isEmbedding_equator_circle (hab : a ^ 2 + b ^ 2 = 1)
    {γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hγ : ∀ u, (γ u).1 = !₂[a * (u : ℂ).re, b * (u : ℂ).re, (u : ℂ).im, 0]) :
    IsEmbedding γ := by
  have hcont : Continuous γ := by
    refine continuous_induced_rng.2 ?_
    rw [show Subtype.val ∘ γ = fun u : Circle =>
      (!₂[a * (u : ℂ).re, b * (u : ℂ).re, (u : ℂ).im, 0] : EuclideanSpace ℝ (Fin 4)) from funext hγ]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)
    · exact continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const
  refine (hcont.isClosedEmbedding fun u u' h => ?_).isEmbedding
  have h' := congrArg Subtype.val h
  rw [hγ, hγ] at h'
  have h0 : a * (u : ℂ).re = a * (u' : ℂ).re :=
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 0) h'
  have h1 : b * (u : ℂ).re = b * (u' : ℂ).re :=
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) h'
  have h2 : (u : ℂ).im = (u' : ℂ).im :=
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) h'
  refine Subtype.ext (Complex.ext ?_ h2)
  linear_combination ((u' : ℂ).re - (u : ℂ).re) * hab + a * h0 + b * h1

/-- The great circle `u ↦ (a Re u, b Re u, Im u, 0)` bounds an embedded disc in the hemisphere
`0 ≤ σ x 3`, for `σ = 1` or `σ = -1`: the disc `z ↦ (a Re z, b Re z, Im z, σ √(1 - ‖z‖ ^ 2))`. -/
theorem exists_equator_disc (hab : a ^ 2 + b ^ 2 = 1) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hγ : ∀ u, (γ u).1 = !₂[a * (u : ℂ).re, b * (u : ℂ).re, (u : ℂ).im, 0]) :
    ∃ F : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding F ∧
      (∀ z, (F z).1 3 = σ * √(1 - ‖(z : ℂ)‖ ^ 2)) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u := by
  have hmem : ∀ z : closedBall (0 : ℂ) 1,
      (!₂[a * (z : ℂ).re, b * (z : ℂ).re, (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)] :
        EuclideanSpace ℝ (Fin 4)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun z => by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h1 : (0 : ℝ) ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
    have h2 := Real.sq_sqrt h1
    have h3 : ‖(z : ℂ)‖ ^ 2 = (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    refine mem_sphere_fin_four ?_
    rw [mul_pow σ, h2, hσ, h3]
    linear_combination (z : ℂ).re ^ 2 * hab
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcont : Continuous fun z : closedBall (0 : ℂ) 1 =>
      (⟨_, hmem z⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)
    · exact continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)))
  refine ⟨fun z => ⟨_, hmem z⟩, (hcont.isClosedEmbedding fun z z' h => ?_).isEmbedding,
    fun z => rfl, fun z u hzu => Subtype.ext ((hγ u).symm ▸ ?_)⟩
  · have h' := congrArg Subtype.val h
    have h0 : a * (z : ℂ).re = a * (z' : ℂ).re :=
      congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 0) h'
    have h1 : b * (z : ℂ).re = b * (z' : ℂ).re :=
      congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) h'
    have h2 : (z : ℂ).im = (z' : ℂ).im :=
      congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) h'
    refine Subtype.ext (Complex.ext ?_ h2)
    linear_combination ((z' : ℂ).re - (z : ℂ).re) * hab + a * h0 + b * h1
  · change (!₂[a * (z : ℂ).re, b * (z : ℂ).re, (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)] :
      EuclideanSpace ℝ (Fin 4)) = _
    rw [hzu, Circle.norm_coe]
    simp

end Circles

/-! ### The two open half spheres cut out by a great circle -/

/-- The part `0 < σ x c` of the equator two-sphere is connected. -/
theorem isPreconnected_equator_half (c : Fin 4) (σ : ℝ) :
    IsPreconnected {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 3 = 0 ∧ 0 < σ * x.1 c} := by
  have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin 4) | y 3 = 0 ∧ 0 < σ * y c} :=
    (convex_hyperplane (f := fun y : EuclideanSpace ℝ (Fin 4) => y 3)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).inter
      (convex_halfSpace_gt (f := fun y : EuclideanSpace ℝ (Fin 4) => σ * y c)
        ⟨fun y y' => mul_add σ (y c) (y' c), fun r y => mul_left_comm σ r (y c)⟩ 0)
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y)
      {y : EuclideanSpace ℝ (Fin 4) | y 3 = 0 ∧ 0 < σ * y c} := by
    refine ContinuousOn.smul (continuous_norm.continuousOn.inv₀ fun y hy => ?_) continuousOn_id
    refine norm_ne_zero_iff.2 fun h0 => ?_
    rw [h0] at hy
    simp at hy
  have himage :
      (Subtype.val '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 3 = 0 ∧ 0 < σ * x.1 c}) =
        (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) ''
          {y : EuclideanSpace ℝ (Fin 4) | y 3 = 0 ∧ 0 < σ * y c} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.1, hx, ?_⟩
      change ‖x.1‖⁻¹ • x.1 = x.1
      rw [mem_sphere_zero_iff_norm.1 x.2, inv_one, one_smul]
    · rintro ⟨y, ⟨h3, hc⟩, rfl⟩
      have hy : 0 < ‖y‖ := norm_pos_iff.2 fun h0 => by
        rw [h0] at hc
        simp at hc
      refine ⟨⟨‖y‖⁻¹ • y, ?_⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy.ne']
      · change ‖y‖⁻¹ * y 3 = 0
        rw [h3, mul_zero]
      · change 0 < σ * (‖y‖⁻¹ * y c)
        rw [mul_left_comm]
        exact mul_pos (inv_pos.2 hy) hc
  rw [← IsInducing.subtypeVal.isPreconnected_image, himage]
  exact hconv.isPreconnected.image _ hcont

/-- Two points of the equator two-sphere on the two sides `0 < x c` and `x c < 0` of a great
circle: every component of the complement of the circle holds exactly one of them. -/
theorem existsUnique_mem_connectedComponentIn_equator
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {c : Fin 4}
    (hF : ∀ x, x ∈ F ↔ x.1 3 = 0 ∧ x.1 c ≠ 0)
    {w : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hw0 : (w 0).1 3 = 0 ∧ 0 < (w 0).1 c) (hw1 : (w 1).1 3 = 0 ∧ (w 1).1 c < 0) :
    ∀ x ∈ F, ∃! i, w i ∈ connectedComponentIn F x := by
  intro x hx
  obtain ⟨h3, hc⟩ := (hF x).1 hx
  -- two points on the same side lie in one component
  have hsame : ∀ (σ : ℝ) (y z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      y.1 3 = 0 → 0 < σ * y.1 c → z.1 3 = 0 → 0 < σ * z.1 c →
        z ∈ connectedComponentIn F y := by
    intro σ y z hy3 hyc hz3 hzc
    refine (isPreconnected_equator_half c σ).subset_connectedComponentIn ⟨hy3, hyc⟩
      (fun p hp => (hF p).2 ⟨hp.1, fun h0 => ?_⟩) ⟨hz3, hzc⟩
    have h := hp.2
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  -- a component lies on one side
  have hside : ∀ z ∈ connectedComponentIn F x, (0 < x.1 c ↔ 0 < z.1 c) := by
    intro z hz
    have hpre := isPreconnected_connectedComponentIn (F := F) (x := x)
    have hne : ∀ p ∈ connectedComponentIn F x, p.1 c ≠ 0 :=
      fun p hp => ((hF p).1 (connectedComponentIn_subset _ _ hp)).2
    have hxc := mem_connectedComponentIn hx
    exact ⟨fun h => pos_of_isPreconnected_of_ne_zero hpre
        (continuous_sphere_fin_four_apply c).continuousOn hne hxc hz h,
      fun h => pos_of_isPreconnected_of_ne_zero hpre
        (continuous_sphere_fin_four_apply c).continuousOn hne hz hxc h⟩
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · refine ⟨1, hsame (-1) x (w 1) h3 (by linarith) hw1.1 (by linarith [hw1.2]), fun j hj => ?_⟩
    have h := hside (w j) hj
    fin_cases j
    · exact absurd (h.2 hw0.2) (not_lt.2 hneg.le)
    · rfl
  · refine ⟨0, hsame 1 x (w 0) h3 (by linarith) hw0.1 (by linarith [hw0.2]), fun j hj => ?_⟩
    have h := hside (w j) hj
    fin_cases j
    · rfl
    · exact absurd (h.1 hpos) (not_lt.2 hw1.2.le)

/-- Two points of the equator two-sphere on opposite sides of a great circle `x c = 0`: every
component of the complement of the circle holds exactly one of them. -/
theorem existsUnique_mem_connectedComponentIn_equator_of_mul_neg
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {c : Fin 4}
    (hF : ∀ x, x ∈ F ↔ x.1 3 = 0 ∧ x.1 c ≠ 0)
    {w : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h3 : ∀ i, (w i).1 3 = 0) (hw : (w 0).1 c * (w 1).1 c < 0) :
    ∀ x ∈ F, ∃! i, w i ∈ connectedComponentIn F x := by
  rcases mul_neg_iff.1 hw with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact existsUnique_mem_connectedComponentIn_equator hF ⟨h3 0, h0⟩ ⟨h3 1, h1⟩
  · intro x hx
    obtain ⟨i, hi, huniq⟩ := existsUnique_mem_connectedComponentIn_equator hF
      (w := fun i => w (Fin.rev i)) ⟨h3 1, h1⟩ ⟨h3 0, h0⟩ x hx
    refine ⟨Fin.rev i, hi, fun j hj => ?_⟩
    have hj' : w (Fin.rev (Fin.rev j)) ∈ connectedComponentIn F x := by
      rwa [Fin.rev_rev]
    rw [← huniq (Fin.rev j) hj', Fin.rev_rev]

/-! ### The pointed Heegaard diagram -/

/-- The square root `√(1 - r ^ 2)` vanishes for `0 ≤ r ≤ 1` exactly when `r = 1`. -/
theorem sqrt_one_sub_sq_le_zero_iff {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    √(1 - r ^ 2) ≤ 0 ↔ r = 1 := by
  rw [← not_lt, Real.sqrt_pos, not_lt]
  constructor
  · intro h
    nlinarith
  · rintro rfl
    norm_num

/-- The two closed hemispheres `0 ≤ x 3` and `x 3 ≤ 0` of the three-sphere, the great circle
`x 1 = 0` of the equator two-sphere as lower circle, the great circle `x 0 = 0` as upper circle,
and two basepoints on the equator two-sphere that lie on opposite sides of each of the two great
circles, form a pointed Heegaard diagram of genus zero with two basepoints. -/
theorem isPointedHeegaardDiagram_greatCircles_of_mul_neg
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u).1 = !₂[(u : ℂ).re, 0, (u : ℂ).im, 0])
    (hβ : ∀ j u, (β j u).1 = !₂[0, (u : ℂ).re, (u : ℂ).im, 0])
    (h3 : ∀ i, (w i).1 3 = 0) (h0 : (w 0).1 0 * (w 1).1 0 < 0)
    (h1 : (w 0).1 1 * (w 1).1 1 < 0) :
    IsPointedHeegaardDiagram 0 2
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫ ≤ 0}
      α β w := by
  have hv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫ = x.1 3 :=
    fun x => by rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  have hS : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x ∈
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫ ≤ 0} ↔ x.1 3 = 0 := fun x => by
    rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, hv]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  have hα' : ∀ i u, (α i u).1 = !₂[1 * (u : ℂ).re, 0 * (u : ℂ).re, (u : ℂ).im, 0] :=
    fun i u => by rw [hα, one_mul, zero_mul]
  have hβ' : ∀ j u, (β j u).1 = !₂[0 * (u : ℂ).re, 1 * (u : ℂ).re, (u : ℂ).im, 0] :=
    fun j u => by rw [hβ, one_mul, zero_mul]
  have hA : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x ∈ circleSet α ↔ x.1 1 = 0 ∧ x.1 3 = 0 := fun x => by
    rw [mem_circleSet_equator (a := 1) (b := 0) (by norm_num) hα', zero_mul, one_mul, eq_comm]
  have hB : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x ∈ circleSet β ↔ x.1 0 = 0 ∧ x.1 3 = 0 := fun x => by
    rw [mem_circleSet_equator (a := 0) (b := 1) (by norm_num) hβ', zero_mul, one_mul]
  -- the crossing charts, carried over from the two-sphere
  obtain ⟨αY, βY, hαY, hβY⟩ := exists_sphere_great_circles
  have e1 : sphereEquatorMap '' univ =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫ ≤ 0} := by
    ext x
    rw [image_univ, mem_range_sphereEquatorMap, hS]
  have e2 : sphereEquatorMap '' circleSet αY = circleSet α := by
    ext x
    rw [hA]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(mem_circleSet_sphere_lower hαY q).1 hq, rfl⟩
    · rintro ⟨h1, h3⟩
      obtain ⟨q, rfl⟩ := (mem_range_sphereEquatorMap x).2 h3
      exact ⟨q, (mem_circleSet_sphere_lower hαY q).2 h1, rfl⟩
  have e3 : sphereEquatorMap '' circleSet βY = circleSet β := by
    ext x
    rw [hB]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(mem_circleSet_sphere_upper hβY q).1 hq, rfl⟩
    · rintro ⟨h0, h3⟩
      obtain ⟨q, rfl⟩ := (mem_range_sphereEquatorMap x).2 h3
      exact ⟨q, (mem_circleSet_sphere_upper hβY q).2 h0, rfl⟩
  have hchart : ∀ n : ℕ, ∃ c, IsCrossingChart
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫ ≤ 0})
      (circleSet α) (circleSet β) (sphereEquatorMap (sphereFlip^[n] (polePoint 0))) c := by
    intro n
    have h : ∃ c, IsCrossingChart (sphereEquatorMap '' univ) (sphereEquatorMap '' circleSet αY)
        (sphereEquatorMap '' circleSet βY) (sphereEquatorMap (sphereFlip^[n] (polePoint 0))) c :=
      ⟨_, (isCrossingChart_sphereChart hαY hβY n).imageChart isEmbedding_sphereEquatorMap⟩
    rwa [e1, e2, e3] at h
  have hw01 : w 0 ≠ w 1 := fun h => by
    rw [h] at h0
    exact not_lt.2 (mul_self_nonneg _) h0
  refine
    { isHeegaardSplitting := isHeegaardSplitting_hemispheres (by simp) _ (by simp)
      lower_isEmbedding := fun i =>
        isEmbedding_equator_circle (a := 1) (b := 0) (by norm_num) (hα' i)
      upper_isEmbedding := fun j =>
        isEmbedding_equator_circle (a := 0) (b := 1) (by norm_num) (hβ' j)
      lower_subset := fun i => ?_
      upper_subset := fun j => ?_
      lower_disjoint := fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij
      upper_disjoint := fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij
      lower_bounds := fun i => ?_
      upper_bounds := fun j => ?_
      transverse := fun p hp => ?_
      basepoint_pos := two_pos
      basepoint_injective := fun i j h => ?_
      basepoint_mem := fun i => ?_
      lower_component := existsUnique_mem_connectedComponentIn_equator_of_mul_neg (c := 1)
        (fun x => by rw [mem_sdiff, hS, hA]; tauto) h3 h1
      upper_component := existsUnique_mem_connectedComponentIn_equator_of_mul_neg (c := 0)
        (fun x => by rw [mem_sdiff, hS, hB]; tauto) h3 h0 }
  · rintro _ ⟨u, rfl⟩
    exact (hS _).2 (by rw [hα]; rfl)
  · rintro _ ⟨u, rfl⟩
    exact (hS _).2 (by rw [hβ]; rfl)
  · obtain ⟨F, hF, h3, hFu⟩ := exists_equator_disc (a := 1) (b := 0) (σ := 1) (by norm_num)
      (by norm_num) (hα' i)
    refine ⟨F, hF, ?_, fun z => ?_, hFu⟩
    · rintro _ ⟨z, rfl⟩
      change 0 ≤ ⟪(F z).1, EuclideanSpace.single 3 (1 : ℝ)⟫
      rw [hv, h3, one_mul]
      exact Real.sqrt_nonneg _
    · change ⟪(F z).1, EuclideanSpace.single 3 (1 : ℝ)⟫ ≤ 0 ↔ _
      rw [hv, h3, one_mul]
      exact sqrt_one_sub_sq_le_zero_iff (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)
  · obtain ⟨F, hF, h3, hFu⟩ := exists_equator_disc (a := 0) (b := 1) (σ := -1) (by norm_num)
      (by norm_num) (hβ' j)
    refine ⟨F, hF, ?_, fun z => ?_, hFu⟩
    · rintro _ ⟨z, rfl⟩
      change ⟪(F z).1, EuclideanSpace.single 3 (1 : ℝ)⟫ ≤ 0
      rw [hv, h3]
      linarith [Real.sqrt_nonneg (1 - ‖(z : ℂ)‖ ^ 2)]
    · change 0 ≤ ⟪(F z).1, EuclideanSpace.single 3 (1 : ℝ)⟫ ↔ _
      rw [hv, h3, ← sqrt_one_sub_sq_le_zero_iff (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)]
      constructor <;> intro h <;> linarith
  · obtain ⟨h1, h3⟩ := (hA p).1 hp.1
    obtain ⟨h0, -⟩ := (hB p).1 hp.2
    obtain ⟨q, rfl⟩ := (mem_range_sphereEquatorMap p).2 h3
    rcases (fst_eq_zero_iff q).1 (Complex.ext h0 h1) with rfl | rfl
    · exact hchart 0
    · exact hchart 1
  · fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h hw01
    · exact absurd h.symm hw01
    · rfl
  · refine ⟨(hS _).2 (h3 i), fun h => ?_⟩
    rcases h with h | h
    · have hi := ((hA _).1 h).1
      fin_cases i
      · rw [show (w 0).1 1 = 0 from hi, zero_mul] at h1
        exact lt_irrefl _ h1
      · rw [show (w 1).1 1 = 0 from hi, mul_zero] at h1
        exact lt_irrefl _ h1
    · have hi := ((hB _).1 h).1
      fin_cases i
      · rw [show (w 0).1 0 = 0 from hi, zero_mul] at h0
        exact lt_irrefl _ h0
      · rw [show (w 1).1 0 = 0 from hi, mul_zero] at h0
        exact lt_irrefl _ h0

/-- The two closed hemispheres `0 ≤ x 3` and `x 3 ≤ 0` of the three-sphere, the great circle
`x 1 = 0` of the equator two-sphere as lower circle, the great circle `x 0 = 0` as upper circle,
and two basepoints on the equator two-sphere, one with `0 < x 0` and `0 < x 1` and one with
`x 0 < 0` and `x 1 < 0`, form a pointed Heegaard diagram of genus zero with two basepoints. -/
theorem isPointedHeegaardDiagram_greatCircles
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u).1 = !₂[(u : ℂ).re, 0, (u : ℂ).im, 0])
    (hβ : ∀ j u, (β j u).1 = !₂[0, (u : ℂ).re, (u : ℂ).im, 0])
    (hw0 : (w 0).1 3 = 0 ∧ 0 < (w 0).1 0 ∧ 0 < (w 0).1 1)
    (hw1 : (w 1).1 3 = 0 ∧ (w 1).1 0 < 0 ∧ (w 1).1 1 < 0) :
    IsPointedHeegaardDiagram 0 2
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫ ≤ 0}
      α β w := by
  refine isPointedHeegaardDiagram_greatCircles_of_mul_neg hα hβ (fun i => ?_)
    (mul_neg_of_pos_of_neg hw0.2.1 hw1.2.1) (mul_neg_of_pos_of_neg hw0.2.2 hw1.2.2)
  fin_cases i
  · exact hw0.1
  · exact hw1.1

/-- A pointed Heegaard diagram of genus zero with two basepoints exists on the three-sphere:
the two great circles of the equator two-sphere, with the basepoints `(3 / 5, 4 / 5, 0, 0)` and
`(-3 / 5, -4 / 5, 0, 0)`. -/
theorem exists_isPointedHeegaardDiagram_greatCircles :
    ∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i u, (α i u).1 = !₂[(u : ℂ).re, 0, (u : ℂ).im, 0]) ∧
      (∀ j u, (β j u).1 = !₂[0, (u : ℂ).re, (u : ℂ).im, 0]) ∧
      (w 0).1 = !₂[3 / 5, 4 / 5, 0, 0] ∧ (w 1).1 = !₂[-3 / 5, -4 / 5, 0, 0] ∧
      IsPointedHeegaardDiagram 0 2
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫ ≤ 0}
        α β w := by
  have h : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    intro u
    have h1 := Complex.sq_norm (u : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h1
    linarith
  have ha : ∀ u : Circle, (!₂[(u : ℂ).re, 0, (u : ℂ).im, 0] : EuclideanSpace ℝ (Fin 4)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun u => mem_sphere_fin_four (by linarith [h u])
  have hb : ∀ u : Circle, (!₂[0, (u : ℂ).re, (u : ℂ).im, 0] : EuclideanSpace ℝ (Fin 4)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun u => mem_sphere_fin_four (by linarith [h u])
  have h0 : (!₂[3 / 5, 4 / 5, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_sphere_fin_four (by norm_num)
  have h1 : (!₂[-3 / 5, -4 / 5, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_sphere_fin_four (by norm_num)
  refine ⟨fun _ u => ⟨_, ha u⟩, fun _ u => ⟨_, hb u⟩, ![⟨_, h0⟩, ⟨_, h1⟩], fun _ _ => rfl,
    fun _ _ => rfl, rfl, rfl,
    isPointedHeegaardDiagram_greatCircles (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl, ?_, ?_⟩
      ⟨rfl, ?_, ?_⟩⟩
  · change (0 : ℝ) < 3 / 5
    norm_num
  · change (0 : ℝ) < 4 / 5
    norm_num
  · change (-3 / 5 : ℝ) < 0
    norm_num
  · change (-4 / 5 : ℝ) < 0
    norm_num

end Manifold3
