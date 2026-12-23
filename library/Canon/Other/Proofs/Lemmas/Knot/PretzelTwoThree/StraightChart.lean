import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.LevelShear
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Crossings in straight coordinates

The straight coordinates `(u, w, θ)` are negatively oriented. A small box in them whose third edge
points along `θ` up or down is therefore a positive chart of the complement once the first edge
points back or forth along `u`. So three sets of straight coordinates that are the crossing and
its two smoothings in such a box and agree outside it give the skein relation beside every link
that misses the box.

## Main definitions

* `Canon.PretzelTwoThree.IsWindow`
* `Canon.PretzelTwoThree.straightFrames`

## Main results

* `Canon.PretzelTwoThree.det_straightPoint_neg`
* `Canon.PretzelTwoThree.IsWindow.mk_union_eq`
* `Canon.PretzelTwoThree.isIsotopic_union_scaledField`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℤ}

/-- A vector of space as three coordinates. -/
def spaceTriple : E →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod
    ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3)))

@[simp] lemma spaceTriple_apply (p : E) : spaceTriple p = (p 0, p 1, p 2) := rfl

lemma spaceTriple_injective : Injective spaceTriple := fun p q h => by
  simp only [spaceTriple_apply, Prod.mk.injEq] at h
  ext i
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

lemma continuous_det_straightPoint : Continuous fun x : ℝ × ℝ × ℝ =>
    LinearMap.det ((fderiv ℝ (straightPoint n) x).comp spaceTriple).toLinearMap :=
  ContinuousLinearMap.continuous_det.comp
    (((contDiff_straightPoint.continuous_fderiv (by simp)).clm_comp continuous_const))

lemma det_straightPoint_ne_zero {x : ℝ × ℝ × ℝ} (hx : x.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20)) :
    LinearMap.det ((fderiv ℝ (straightPoint n) x).comp spaceTriple).toLinearMap ≠ 0 := fun h => by
  obtain ⟨v, hv, hv0⟩ :=
    (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
  exact hv0 (spaceTriple_injective ((fderiv_straightPoint_eq_zero hx hv).trans (map_zero _).symm))

lemma det_straightPoint_top :
    LinearMap.det ((fderiv ℝ (straightPoint n) (0, 0, 3 / 20)).comp spaceTriple).toLinearMap <
      0 := by
  set x₀ : ℝ × ℝ × ℝ := (0, 0, 3 / 20)
  set r := knotRadius (3 / 20)
  have hr := knotRadius_mem_Ioo (θ := 3 / 20) ⟨le_rfl, by norm_num⟩
  set S := √(1 - r ^ 2)
  have hS : 0 < S := sqrt_pos.2 (by nlinarith [hr.1, hr.2])
  set r' := 19 / 20 * (cos (π * (3 / 20)) * π) with hr'
  have hr'0 : 0 < r' := mul_pos (by norm_num) (mul_pos
    (cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩) pi_pos)
  have hcoord : ∀ (v : ℝ × ℝ × ℝ) (i : Fin 3), HasDerivAt
      (fun t : ℝ => straightPoint n (x₀ + t • v) i) ((fderiv ℝ (straightPoint n) x₀ v) i)
      (0 : ℝ) := by
    intro v i
    have hl : HasDerivAt (fun t : ℝ => x₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0
      (((contDiff_straightPoint (n := n)).differentiable (by simp) x₀).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
    simpa [comp_def] using h
  have hid : ∀ {u w θ : ℝ}, θ ≤ 22 / 100 →
      straightPoint n (u, w, θ) = torusPoint (u, w, knotRadius θ) := fun hθ => by
    simp only [straightPoint, levelShear_top hθ]
  have hπ : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * π)
  -- along the inner circle
  have du : ∀ i : Fin 3, (fderiv ℝ (straightPoint n) x₀ (1, 0, 0)) i = ![0, 2 * π * S, 0] i := by
    intro i
    refine (hcoord _ i).unique ?_
    have e : (fun t : ℝ => straightPoint n (x₀ + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) i) =
        fun t => ![S * cos (2 * π * t), S * sin (2 * π * t), r] i := funext fun t => by
      rw [show x₀ + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (t, 0, 3 / 20) by simp [x₀],
        hid (by norm_num)]
      fin_cases i <;> simp [torusPoint, stereographicExtension, torusVector, S, r]
    rw [e]
    fin_cases i
    · simpa using hπ.cos.const_mul S
    · have := hπ.sin.const_mul S
      simp only [mul_zero, cos_zero, one_mul] at this
      simpa [mul_comm S] using this
    · exact hasDerivAt_const _ _
  -- around it
  have dw : ∀ i : Fin 3, (fderiv ℝ (straightPoint n) x₀ (0, 1, 0)) i =
      ![2 * π * r * S, 0, 2 * π * r ^ 2] i := by
    intro i
    refine (hcoord _ i).unique ?_
    have e : (fun t : ℝ => straightPoint n (x₀ + t • ((0 : ℝ), (1 : ℝ), (0 : ℝ))) i) =
        fun t => ![S / (1 - r * sin (2 * π * t)), 0,
          r * cos (2 * π * t) / (1 - r * sin (2 * π * t))] i := funext fun t => by
      rw [show x₀ + t • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = (0, t, 3 / 20) by simp [x₀],
        hid (by norm_num)]
      fin_cases i <;> simp [torusPoint, stereographicExtension, torusVector, S, r]
    rw [e]
    have hden : HasDerivAt (fun t : ℝ => 1 - r * sin (2 * π * t)) (-(r * (2 * π))) 0 := by
      simpa using (hπ.sin.const_mul r).const_sub 1
    fin_cases i
    · exact ((hasDerivAt_const (0 : ℝ) S).div hden (by simp)).congr_deriv (by simp; ring)
    · exact hasDerivAt_const _ _
    · exact ((hπ.cos.const_mul r).div hden (by simp)).congr_deriv (by simp; ring)
  -- across the levels
  have dθ : ∀ i : Fin 3, (fderiv ℝ (straightPoint n) x₀ (0, 0, 1)) i =
      ![-(r * r') / S, 0, r'] i := by
    intro i
    refine (hcoord _ i).unique ?_
    have e : (fun t : ℝ => straightPoint n (x₀ + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) i) =ᶠ[𝓝 0]
        fun t => ![√(1 - knotRadius (3 / 20 + t) ^ 2), 0, knotRadius (3 / 20 + t)] i := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 7 / 100 by norm_num)] with t ht
      have hle : 3 / 20 + t ≤ 22 / 100 := by have := Set.mem_Iio.1 ht; linarith
      rw [show x₀ + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = (0, 0, 3 / 20 + t) by simp [x₀], hid hle]
      fin_cases i <;> simp [torusPoint, stereographicExtension, torusVector]
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    have hR : HasDerivAt (fun t => knotRadius (3 / 20 + t)) r' 0 := by
      have := (hasDerivAt_knotRadius (3 / 20 + 0)).comp_const_add (3 / 20) 0
      simpa [hr'] using this
    fin_cases i
    · exact (((hR.pow 2).const_sub 1).sqrt (by simp; nlinarith [hr.1, hr.2])).congr_deriv
        (by simp [S, r]; ring)
    · exact hasDerivAt_const _ _
    · exact hR
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, du, dw, dθ]
  rw [show 2 * π * r * S = 2 * π * S * r by ring]
  have hq : 0 < 2 * π * r ^ 2 * (r * r') / S + 2 * π * S * r * r' := by
    have := hr.1
    positivity
  have h2 : 0 < 2 * π * S := by positivity
  have h3 := mul_pos h2 hq
  linarith [h3, show -(r * r') / S * (2 * π * S) * (2 * π * r ^ 2) - 2 * π * S * r * (2 * π * S) * r' =
    -(2 * π * S * (2 * π * r ^ 2 * (r * r') / S + 2 * π * S * r * r')) by ring]

/-- Straight coordinates are negatively oriented. -/
theorem det_straightPoint_neg {x : ℝ × ℝ × ℝ} (hx : x.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20)) :
    LinearMap.det ((fderiv ℝ (straightPoint n) x).comp spaceTriple).toLinearMap < 0 := by
  by_contra h
  have hconv : IsPreconnected {y : ℝ × ℝ × ℝ | y.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20)} :=
    (((convex_Icc (3 / 20 : ℝ) (9 / 20)).linear_preimage
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))))).isPreconnected
  obtain ⟨y, hy, e⟩ := hconv.intermediate_value
    (show ((0, 0, 3 / 20) : ℝ × ℝ × ℝ) ∈ {y : ℝ × ℝ × ℝ | y.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20)} from
      ⟨le_rfl, by norm_num⟩) hx continuous_det_straightPoint.continuousOn
    ⟨det_straightPoint_top.le, not_lt.1 h⟩
  exact det_straightPoint_ne_zero hy e

/-- A box in straight coordinates round `x`, with edges `κ s` along the inner circle, `s` around
it and `δ` along the time, that gives a positive chart: `κ δ < 0`, and nearby the starting points
and the ends of the levels stay away. -/
structure IsWindow (x : ℝ × ℝ × ℝ) (κ s δ : ℝ) : Prop where
  sign : κ = 1 ∨ κ = -1
  positive : κ * δ < 0
  width_pos : 0 < s
  width_lt : 6 * s < 1
  low : 3 / 20 ≤ x.2.2 - 3 * |δ|
  high : x.2.2 + 3 * |δ| ≤ 9 / 20
  free : ∀ a b : ℝ, |a| ≤ 3 * s → |b| ≤ 3 * s → ∀ k l : ℤ,
    (x.1 + a, x.2.1 + b) ≠ (3 / 4 + (k : ℝ), 1 / 4 + (l : ℝ)) ∧
      (x.1 + a, x.2.1 + b) ≠ (1 / 4 + (k : ℝ), 3 / 4 + (l : ℝ))

/-- The point with the coordinates `p` in a window. -/
def windowPoint (x : ℝ × ℝ × ℝ) (κ s δ : ℝ) (p : E) : ℝ × ℝ × ℝ :=
  x + (κ * s * p 0, s * p 1, δ * p 2)

/-- The diagonal scaling of a window. -/
def windowScale (κ s δ : ℝ) : E →L[ℝ] E :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single 0 (κ * s)) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 1 s) +
      (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single 2 δ)

lemma spaceTriple_windowScale (κ s δ : ℝ) (p : E) :
    spaceTriple (windowScale κ s δ p) = (κ * s * p 0, s * p 1, δ * p 2) := by
  simp [windowScale, mul_comm]

/-- The chart of a window, from all of space. -/
def windowSpace (n : ℤ) (x : ℝ × ℝ × ℝ) (κ s δ : ℝ) (p : E) : E :=
  straightPoint n (windowPoint x κ s δ (Skein.boxMap 1 1 p))

lemma contDiff_windowPoint (x : ℝ × ℝ × ℝ) (κ s δ : ℝ) : ContDiff ℝ ∞ (windowPoint x κ s δ) := by
  have : windowPoint x κ s δ = fun p => x + spaceTriple (windowScale κ s δ p) :=
    funext fun p => by rw [spaceTriple_windowScale]; rfl
  rw [this]
  exact contDiff_const.add (spaceTriple.contDiff.comp (windowScale κ s δ).contDiff)

variable {x : ℝ × ℝ × ℝ} {κ s δ : ℝ} (h : IsWindow x κ s δ)
include h

lemma IsWindow.bounds (p : E) :
    |(windowPoint x κ s δ (Skein.boxMap 1 1 p)).1 - x.1| ≤ 3 * s ∧
      |(windowPoint x κ s δ (Skein.boxMap 1 1 p)).2.1 - x.2.1| ≤ 3 * s ∧
      (windowPoint x κ s δ (Skein.boxMap 1 1 p)).2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20) := by
  obtain ⟨b0, b1, b2⟩ := Skein.abs_boxMap_lt (δ := 1) (μ := 1) one_ne_zero one_ne_zero p
  rw [abs_one, mul_one] at b0 b1 b2
  set q := Skein.boxMap 1 1 p
  have hκ : |κ| = 1 := by rcases h.sign with e | e <;> simp [e]
  simp only [windowPoint, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, abs_mul, hκ, one_mul,
    abs_of_pos h.width_pos, mul_comm (3 : ℝ) s]
  refine ⟨mul_le_mul_of_nonneg_left b0.le h.width_pos.le,
    mul_le_mul_of_nonneg_left b1.le h.width_pos.le, ?_⟩
  have hd : |δ * q 2| ≤ 3 * |δ| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right b2.le (abs_nonneg δ)
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  exact ⟨by linarith [h.low], by linarith [h.high]⟩

lemma IsWindow.injective_windowSpace : Injective (windowSpace n x κ s δ) := fun p q e => by
  obtain ⟨p1, p2, p3⟩ := h.bounds p
  obtain ⟨q1, q2, q3⟩ := h.bounds q
  set a := windowPoint x κ s δ (Skein.boxMap 1 1 p) with ha
  set b := windowPoint x κ s δ (Skein.boxMap 1 1 q) with hb
  obtain ⟨hθ, k, l, hk, hl⟩ := eq_of_straightPoint_eq p3 q3 e
  have hz : ∀ {u v c : ℝ} {m : ℤ}, |u - c| ≤ 3 * s → |v - c| ≤ 3 * s → u = v + m → m = 0 := by
    intro u v c m hu hv e
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    obtain ⟨v1, v2⟩ := abs_le.1 hv
    have h1 : (-1 : ℝ) < m := by linarith [h.width_lt]
    have h2 : (m : ℝ) < 1 := by linarith [h.width_lt]
    have : -1 < m ∧ m < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    omega
  rw [hz p1 q1 hk, Int.cast_zero, add_zero] at hk
  rw [hz p2 q2 hl, Int.cast_zero, add_zero] at hl
  have e' : a = b := Prod.ext hk (Prod.ext hl hθ)
  have hκ : κ ≠ 0 := left_ne_zero_of_mul h.positive.ne
  have hδ : δ ≠ 0 := right_ne_zero_of_mul h.positive.ne
  simp only [ha, hb, windowPoint, add_right_inj, Prod.mk.injEq, mul_eq_mul_left_iff, mul_eq_zero,
    hκ, h.width_pos.ne', hδ, or_false] at e'
  refine Skein.injective_boxMap one_ne_zero one_ne_zero ?_
  ext i
  fin_cases i
  exacts [e'.1, e'.2.1, e'.2.2]

lemma IsWindow.windowSpace_notMem (p : E) : windowSpace n x κ s δ p ∉ (modelKnot n).1.image := by
  obtain ⟨p1, p2, p3⟩ := h.bounds p
  refine straightPoint_notMem (c := fun _ : ℝ => windowPoint x κ s δ (Skein.boxMap 1 1 p))
    (fun _ k l => ?_) (t := 0) p3
  have := h.free _ _ p1 p2 k l
  simpa only [add_sub_cancel] using this

omit h in
/-- The chart of a window in the complement of the model knot. -/
def IsWindow.chart (h : IsWindow x κ s δ) (n : ℤ) (p : E) : (modelKnot n).sphereComplement :=
  ⟨toSphereThree (windowSpace n x κ s δ p), fun ⟨_, hq, he⟩ =>
    h.windowSpace_notMem p (toSphereThree_injective he ▸ hq)⟩

omit h in
lemma contDiff_windowSpace : ContDiff ℝ ∞ (windowSpace n x κ s δ) :=
  contDiff_straightPoint.comp ((contDiff_windowPoint x κ s δ).comp (Skein.contDiff_boxMap 1 1))

lemma IsWindow.contMDiff_chart : ContMDiff (𝓡 3) (𝓡 3) ∞ (h.chart n) := fun u =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ u).1
    ((contMDiff_toSphereThree.comp contDiff_windowSpace.contMDiff) u)

/-- The chart of a window preserves the orientations. -/
theorem IsWindow.isPositiveEmbedding_chart :
    Skein.IsPositiveEmbedding (modelKnot n).complementOrientation (h.chart n) := by
  have hg := contDiff_windowSpace (n := n) (x := x) (κ := κ) (s := s) (δ := δ)
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving h.contMDiff_chart
    (fun u v e => h.injective_windowSpace (toSphereThree_injective (congrArg Subtype.val e)))
    fun u => ?_
  have hG : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (windowSpace n x κ s δ) u := by
    unfold PreservesOrientationAt
    rw [Skein.Closure.differential_eq_fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    have hd : fderiv ℝ (windowSpace n x κ s δ) u =
        (((fderiv ℝ (straightPoint n) (windowPoint x κ s δ (Skein.boxMap 1 1 u))).comp
          spaceTriple).comp (windowScale κ s δ)).comp (fderiv ℝ (Skein.boxMap 1 1) u) := by
      have hw : HasFDerivAt (windowPoint x κ s δ) (spaceTriple.comp (windowScale κ s δ))
          (Skein.boxMap 1 1 u) := by
        have e : windowPoint x κ s δ = fun p => x + spaceTriple.comp (windowScale κ s δ) p :=
          funext fun p => by
            rw [ContinuousLinearMap.comp_apply, spaceTriple_windowScale]; rfl
        rw [e]
        exact (spaceTriple.comp (windowScale κ s δ)).hasFDerivAt.const_add x
      exact ((contDiff_straightPoint.differentiable (by simp) _).hasFDerivAt.comp u
        (hw.comp u ((Skein.contDiff_boxMap 1 1).differentiable (by simp) u).hasFDerivAt)).fderiv
    rw [hd, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos (mul_pos_of_neg_of_neg (det_straightPoint_neg (h.bounds u).2.2) ?_) ?_
    · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, windowScale]
      nlinarith [h.positive, mul_self_pos.2 h.width_pos.ne']
    · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, Skein.fderiv_boxMap_apply]
      exact mul_pos (mul_pos (Skein.Torus.deriv_squash_pos _) (Skein.Torus.deriv_squash_pos _))
        (Skein.Torus.deriv_squash_pos _)
  exact PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
    ((preservesOrientationAt_toSphereThree _).comp hG
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      (hg.contMDiff.mdifferentiableAt (by simp)))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (h.contMDiff_chart.mdifferentiableAt (by simp))

omit h

/-- The framed points of the sphere at straight coordinates, with `δ` times the field. -/
def straightFrames (n : ℤ) (δ : ℝ) (X : Set (ℝ × ℝ × ℝ)) : Set (TangentBundle (𝓡 3) SphereThree) :=
  (fun y => tangentMap (𝓡 3) (𝓡 3) toSphereThree
    (Skein.spaceFramedPoint (straightPoint n y) (δ • straightField n y))) '' X

/-- The coordinates equal to one of `X` up to periods. -/
def periodShifts (X : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {y | ∃ k l : ℤ, y + ((k : ℝ), (l : ℝ), 0) ∈ X}

lemma straightFrames_periodShifts (X : Set (ℝ × ℝ × ℝ)) :
    straightFrames n δ (periodShifts X) = straightFrames n δ X := by
  refine subset_antisymm ?_ (image_mono fun y hy => ⟨0, 0, by
    rwa [Int.cast_zero, Prod.mk_zero_zero, Prod.mk_zero_zero, add_zero]⟩)
  rintro _ ⟨y, ⟨k, l, hy⟩, rfl⟩
  exact ⟨_, hy, by simp only [straightPoint_add_int, straightField_add_int]⟩

/-- A framed point pushed by a map into the complement that is locally a map into space. -/
private lemma tangentMap_val_eq {K : Knot} {c : E → K.sphereComplement}
    (hc : ContMDiff (𝓡 3) (𝓡 3) ∞ c) {g : E → E} (hg : ContDiff ℝ ∞ g) {p : E}
    (he : (Subtype.val ∘ c) =ᶠ[𝓝 p] toSphereThree ∘ g) (v : E) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val (tangentMap (𝓡 3) (𝓡 3) c ⟨p, v⟩) =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (Skein.spaceFramedPoint (g p) (fderiv ℝ g p v)) := by
  rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)),
    show tangentMap (𝓡 3) (𝓡 3) (Subtype.val ∘ c) ⟨p, v⟩ =
      tangentMap (𝓡 3) (𝓡 3) (toSphereThree ∘ g) ⟨p, v⟩ from
      Bundle.TotalSpace.ext he.self_of_nhds
        (heq_of_eq (by simp only [tangentMap]; rw [he.mfderiv_eq]; rfl)),
    tangentMap_comp_at _ (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      (hg.contMDiff.mdifferentiableAt (by simp))]
  congr 1
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) g p v = _
  rw [mfderiv_eq_fderiv]
  rfl

lemma IsWindow.localPiece_chart (h : IsWindow x κ s δ) (S : Set E) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val '' Skein.localPiece (h.chart n) S =
      straightFrames n δ (windowPoint x κ s δ '' (S ∩ Skein.modelBox)) := by
  rw [Skein.localPiece, image_image, straightFrames, image_image]
  refine image_congr fun p hp => ?_
  have hU : IsOpen Skein.modelBox := by
    simp only [Skein.modelBox, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hid : ∀ q ∈ Skein.modelBox, Skein.boxMap 1 1 q = q := fun q hq => by
    rw [Skein.boxMap_of_mem hq]
    ext i; fin_cases i <;> simp
  have he : (Subtype.val ∘ h.chart n) =ᶠ[𝓝 p]
      toSphereThree ∘ fun q => straightPoint n (windowPoint x κ s δ q) := by
    filter_upwards [hU.mem_nhds hp.2] with q hq
    show toSphereThree (windowSpace n x κ s δ q) = _
    rw [windowSpace, hid q hq]
    rfl
  have hg : ContDiff ℝ ∞ fun q => straightPoint n (windowPoint x κ s δ q) :=
    contDiff_straightPoint.comp (contDiff_windowPoint x κ s δ)
  have hfield : fderiv ℝ (fun q => straightPoint n (windowPoint x κ s δ q)) p Skein.vertical =
      δ • straightField n (windowPoint x κ s δ p) := by
    have hl : HasDerivAt (fun t : ℝ => windowPoint x κ s δ (p + t • Skein.vertical))
        ((0, 0, δ) : ℝ × ℝ × ℝ) 0 := by
      have e : (fun t : ℝ => windowPoint x κ s δ (p + t • Skein.vertical)) =
          fun t => windowPoint x κ s δ p + t • ((0, 0, δ) : ℝ × ℝ × ℝ) := funext fun t => by
        simp [windowPoint, Skein.vertical, add_assoc, mul_comm δ]
        ring
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 0, δ) : ℝ × ℝ × ℝ)).const_add
        (windowPoint x κ s δ p)
    have h1 := (contDiff_straightPoint (n := n)).differentiable (by simp)
      (windowPoint x κ s δ p) |>.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h2 := (hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const Skein.vertical).const_add p) (by simp)
    simp only [id, one_smul] at h2
    rw [h2.unique h1, straightField, show ((0, 0, δ) : ℝ × ℝ × ℝ) = δ • (0, 0, 1) by simp,
      map_smul]
  rw [tangentMap_val_eq h.contMDiff_chart hg he, hfield]

/-- Beside a link that misses a window, three links in straight coordinates that are the crossing
and its smoothings in the window, and agree outside it, satisfy the skein relation. -/
theorem IsWindow.mk_union_eq (h : IsWindow x κ s δ)
    {L M MA MB : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (X XA XB Y : Set (ℝ × ℝ × ℝ))
    (hM : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' M.support = straightFrames n δ X)
    (hMA : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' MA.support = straightFrames n δ XA)
    (hMB : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' MB.support = straightFrames n δ XB)
    (hX : periodShifts X =
      Y ∪ periodShifts (windowPoint x κ s δ '' (Skein.crossingModel ∩ Skein.modelBox)))
    (hXA : periodShifts XA =
      Y ∪ periodShifts (windowPoint x κ s δ '' (Skein.smoothingModelA ∩ Skein.modelBox)))
    (hXB : periodShifts XB =
      Y ∪ periodShifts (windowPoint x κ s δ '' (Skein.smoothingModelB ∩ Skein.modelBox)))
    (hY : Disjoint Y (periodShifts (windowPoint x κ s δ '' Skein.modelBox)))
    (hYt : ∀ y ∈ Y, y.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20))
    (hL : ∀ p ∈ L.image, ∀ q ∈ Skein.modelBox,
      toSphereThree (straightPoint n (windowPoint x κ s δ q)) ≠ p.1)
    (hd : Disjoint L.image M.image) (hdA : Disjoint L.image MA.image)
    (hdB : Disjoint L.image MB.image) {R : Type*} [CommRing R] (A : Rˣ) :
    SkeinModule.mk (modelKnot n).complementOrientation R A (L.union M hd) =
      (A : R) • SkeinModule.mk (modelKnot n).complementOrientation R A (L.union MA hdA) +
        (↑A⁻¹ : R) •
          SkeinModule.mk (modelKnot n).complementOrientation R A (L.union MB hdB) := by
  have hinj := (injective_tangentMap (I := 𝓡 3) (J := 𝓡 3)
    (f := (Subtype.val : (modelKnot n).sphereComplement → SphereThree)) Subtype.val_injective
    (Knot.injective_mfderiv_val _))
  set K := L.support ∪
    tangentMap (𝓡 3) (𝓡 3) Subtype.val ⁻¹' straightFrames n δ Y
  have hid : ∀ q ∈ Skein.modelBox, Skein.boxMap 1 1 q = q := fun q hq => by
    rw [Skein.boxMap_of_mem hq]
    ext i; fin_cases i <;> simp
  have hK : Disjoint (Bundle.TotalSpace.proj '' K) (h.chart n '' Skein.modelBox) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨q, hq, e⟩
    have e' : toSphereThree (straightPoint n (windowPoint x κ s δ q)) = v.proj.1 := by
      rw [← e]
      show _ = toSphereThree (straightPoint n (windowPoint x κ s δ (Skein.boxMap 1 1 q)))
      rw [hid q hq]
    rcases hv with hv | ⟨y, hy, hyv⟩
    · exact hL v.proj ⟨v, hv, rfl⟩ q hq e'
    · have e2 : toSphereThree (straightPoint n y) = v.proj.1 :=
        congrArg Bundle.TotalSpace.proj hyv
      obtain ⟨hθ, k, l, hk, hl⟩ := eq_of_straightPoint_eq (hYt y hy)
        (by have := (h.bounds q).2.2; rwa [hid q hq] at this)
        (toSphereThree_injective (e2.trans e'.symm))
      refine disjoint_left.1 hY hy ⟨-k, -l, q, hq, ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hk, hl, hθ]
  have key : ∀ {N : FramedLink (𝓡 3) (modelKnot n).sphereComplement} (hN : Disjoint L.image N.image)
      (Z : Set (ℝ × ℝ × ℝ)) (S : Set E),
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' N.support = straightFrames n δ Z →
      periodShifts Z = Y ∪ periodShifts (windowPoint x κ s δ '' (S ∩ Skein.modelBox)) →
      Skein.AgreesWith (h.chart n) K S (L.union N hN) := by
    intro N hN Z S hs hZ
    refine ⟨hK, ?_⟩
    rw [FramedLink.support_union, union_assoc]
    congr 1
    rw [← hinj.preimage_image N.support, hs, ← straightFrames_periodShifts, hZ, straightFrames,
      image_union, preimage_union]
    congr 1
    rw [← straightFrames, straightFrames_periodShifts, ← h.localPiece_chart, hinj.preimage_image]
  exact SkeinModule.mk_kauffmanTriple ⟨h.chart n, K, h.isPositiveEmbedding_chart,
    key hd X _ hM hX, key hdA XA _ hMA hXA, key hdB XB _ hMB hXB⟩

/-- A curve framed by a multiple of the field is beside every link isotopic to the straight band. -/
theorem isIsotopic_union_scaledField {c : ℝ → ℝ × ℝ × ℝ} (hc : IsStraightKnot c)
    (ha : AvoidsSides c) (hδ : δ ≠ 0) {L ν ν' : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hν : (modelKnot n).IsSpaceBand ν (fun t => straightPoint n (c t))
      fun t => δ • straightField n (c t))
    (hν' : IsStraightBand n ν' c) (hd : Disjoint L.image ν.image)
    (hd' : Disjoint L.image ν'.image) : (L.union ν hd).IsIsotopic (L.union ν' hd') := by
  set P := fun t => straightPoint n (c t)
  have hcd := hc.smooth.differentiable (by simp)
  have hP : ∀ t, deriv P t = fderiv ℝ (straightPoint n) (c t) (deriv c t) := fun t =>
    ((contDiff_straightPoint.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hcd t).hasDerivAt).deriv
  have hper : ∀ t, fderiv ℝ (straightPoint n) (c (t + 1)) = fderiv ℝ (straightPoint n) (c t) ∧
      deriv c (t + 1) = deriv c t := fun t => by
    obtain ⟨k, l, e⟩ := hc.periodic t
    have e1 : fderiv ℝ (straightPoint n) (c (t + 1)) = fderiv ℝ (straightPoint n) (c t) := by
      rw [e, ← fderiv_comp_add_right ((k : ℝ), (l : ℝ), (0 : ℝ))]
      simp only [straightPoint_add_int]
    refine ⟨e1, sub_eq_zero.1 (fderiv_straightPoint_eq_zero (n := n) (hc.time_mem t) ?_)⟩
    have e2 : deriv P (t + 1) = deriv P t := by
      rw [← deriv_comp_add_const]
      congr 1
      funext u
      obtain ⟨k, l, e⟩ := hc.periodic u
      simp only [P, e, straightPoint_add_int]
    rw [hP, hP, e1] at e2
    rw [map_sub, e2, sub_self]
  set a : ℝ → ℝ := fun r => (1 - r) * δ + r
  set b : ℝ → ℝ := fun r => r * (1 - r)
  set W : ℝ × ℝ → E := fun y => fderiv ℝ (straightPoint n) (c y.2)
    (-(b y.1) * (deriv c y.2).2.1, b y.1 * (deriv c y.2).1, a y.1)
  have hfield : ∀ (y : ℝ × ℝ × ℝ) (r : ℝ),
      fderiv ℝ (straightPoint n) y (0, 0, r) = r • straightField n y := fun y r => by
    rw [straightField, ← map_smul]
    simp
  have hdc : ContDiff ℝ ∞ fun y : ℝ × ℝ => deriv c y.2 := by
    simp only [← fderiv_apply_one_eq_deriv]
    exact ((hc.smooth.fderiv_right le_rfl).clm_apply contDiff_const).comp contDiff_snd
  have hab : ContDiff ℝ ∞ fun y : ℝ × ℝ => (a y.1, b y.1) :=
    (((contDiff_const.sub contDiff_fst).mul contDiff_const).add contDiff_fst).prodMk
      (contDiff_fst.mul (contDiff_const.sub contDiff_fst))
  refine (modelKnot n).isIsotopic_union_of_family (fun y => straightPoint n (c y.2)) W
    (contDiff_straightPoint.comp (hc.smooth.comp contDiff_snd))
    (((contDiff_straightPoint.fderiv_right le_rfl).comp (hc.smooth.comp contDiff_snd)).clm_apply
      ((hab.snd.neg.mul hdc.snd.fst).prodMk ((hab.snd.mul hdc.fst).prodMk hab.fst)))
    (fun r hr => ?_) (fun r _ t => straightPoint_notMem ha (hc.time_mem t))
    (fun r _ t p hp e => ?_) ?_ ?_ hd hd'
  · have hab0 : a r ≠ 0 ∨ b r ≠ 0 := by
      rcases hr.1.eq_or_lt with rfl | h0
      · exact .inl (by simpa [a] using hδ)
      rcases hr.2.eq_or_lt with rfl | h1
      · exact .inl (by simp [a])
      exact .inr (mul_pos h0 (sub_pos.2 h1)).ne'
    have hr' : ContDiff ℝ ∞ fun t : ℝ => (r, t) := contDiff_const.prodMk contDiff_id
    refine ⟨contDiff_straightPoint.comp hc.smooth,
      ((contDiff_straightPoint.fderiv_right le_rfl).comp hc.smooth).clm_apply
        (((hab.snd.neg.mul hdc.snd.fst).prodMk ((hab.snd.mul hdc.fst).prodMk hab.fst)).comp hr'),
      fun t => ⟨?_, ?_⟩, fun p q e => ?_, fun t => ?_⟩
    · obtain ⟨k, l, e⟩ := hc.periodic t
      simp only [e, straightPoint_add_int]
    · simp only [W, (hper t).1, (hper t).2]
    · exact hc.injective p q (by
        obtain ⟨hθ, k, l, hk, hl⟩ := eq_of_straightPoint_eq (hc.time_mem p) (hc.time_mem q) e
        exact ⟨k, l, Prod.ext hk (Prod.ext hl (by simp [hθ]))⟩)
    · show LinearIndependent ℝ ![deriv P t, W (r, t)]
      rw [hP, LinearIndependent.pair_iff]
      intro X Y hXY
      rw [← map_smul, ← map_smul, ← map_add] at hXY
      have hv := fderiv_straightPoint_eq_zero (hc.time_mem t) hXY
      have h1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) hv
      have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hv
      have h3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hv
      simp at h1 h2 h3
      set u := (deriv c t).1
      set w := (deriv c t).2.1
      have hn : 0 < u ^ 2 + w ^ 2 := by
        rcases hc.moving t with e | e <;> positivity
      have hX : X = 0 := by
        have : X * (u ^ 2 + w ^ 2) = 0 := by linear_combination u * h1 + w * h2
        exact (mul_eq_zero.1 this).resolve_right hn.ne'
      subst hX
      refine ⟨rfl, ?_⟩
      rcases hab0 with e | e
      · simpa [e] using h3
      · have : Y * b r * (u ^ 2 + w ^ 2) = 0 := by linear_combination -w * h1 + u * h2
        simpa [e, hn.ne'] using this
  · exact disjoint_left.1 hd hp (by
      obtain ⟨q, hq, e'⟩ := hν.image_val.symm.le ⟨t, rfl⟩
      rwa [← Subtype.ext (e'.trans e)])
  · simpa [W, a, b, hfield] using hν
  · simpa [W, a, b, hfield, IsStraightBand] using hν'

end Canon.PretzelTwoThree

end
