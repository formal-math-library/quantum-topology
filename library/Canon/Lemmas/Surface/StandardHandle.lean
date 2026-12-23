/-
The standard closed surface of genus `g + 1` as the standard surface of genus `g` with two discs
removed and a tube attached.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.HoledTorus
import Canon.Lemmas.Surface.RoundDouble
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Topology.CircleDegree

/-!
# The standard surface of genus `g + 1` as a surface of genus `g` with a handle

* `Surface.planeConj`: the reflection `(x, y) ↦ (x, -y)` of the plane.
* `Surface.IsCoherentPair E₁ E₂`: two disc charts of a space with disjoint closed discs which
  are *coherently parametrised*: some circle-valued map defined off the two open discs has degree
  one along both boundary circles `z ↦ E₁ z`, `z ↦ E₂ z`, and some homeomorphism of the space
  reflects both charts.
* `Surface.exists_isCoherentPair_sheets`: on a double `z² = Φ (x, y)`, the upper and the lower
  sheet over a round disc on which `Φ` is positive form a coherent pair (the circle-valued map is
  the direction from the centre of the disc, the homeomorphism is `y ↦ -y`).
* `Surface.exists_homeomorph_double`: a homeomorphism between parts of the bases of two doubles
  lifts to the parts of the doubles over them, when the profiles differ by a square.
* `Surface.HasHandle M₁ M₀ N`: the space `M₁` is the union of two closed subsets which meet in two
  circles, one of them the complement of the open discs of a coherent pair in `M₀` and the other
  one the complement of the open discs of a coherent pair in `N`, with the circles parametrised
  by the charts on both sides.
* `Surface.hasHandle_double`: drilling a round hole in the base of a double attaches a handle
  cut from the round sphere.
* `Surface.exists_handle_standard`: the standard surface of genus `g + 1` is the standard surface
  of genus `g` with such a handle.

The model: take `g` round holes on the negative first axis of the unit disc and drill one more,
of centre `a = (1 / 2, 0)` and radius `1 / 8`.  The two doubles are `Surface.standard g` and
`Surface.standard (g + 1)`, by `Surface.nonempty_homeomorph_doubleSet_roundProfile`.  The part of
the bigger double over `1 / 8 ≤ ‖w - a‖ ≤ 1 / 4` is the tube: the direction from `a` and a height
make it the band `1 / 2 ≤ ‖w‖` of the round sphere, between two parallels.  The part over
`1 / 4 ≤ ‖w - a‖` is, after rescaling the height, the smaller double without the two sheets over
the open disc of radius `1 / 4` about `a`.
-/

open Set Metric Topology Function

noncomputable section

namespace Surface

/-- The reflection `(x, y) ↦ (x, -y)` of the plane. -/
def planeConj (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[v 0, -v 1]

/-- Two disc charts `E₁`, `E₂` of a space with disjoint closed discs, *coherently
parametrised*: some circle-valued map defined off the two open discs has degree one along both
boundary circles `z ↦ E₁ z` and `z ↦ E₂ z`, and some homeomorphism of the space reflects both
charts. -/
structure IsCoherentPair {M : Type*} [TopologicalSpace M]
    (E₁ E₂ : EuclideanSpace ℝ (Fin 2) → M) : Prop where
  isOpenEmbedding₁ : IsOpenEmbedding E₁
  isOpenEmbedding₂ : IsOpenEmbedding E₂
  disjoint : Disjoint (E₁ '' closedBall 0 1) (E₂ '' closedBall 0 1)
  exists_degree : ∃ u : M → Circle, ContinuousOn u (E₁ '' ball 0 1 ∪ E₂ '' ball 0 1)ᶜ ∧
    ∃ (h₁ : Continuous fun z : Circle => u (E₁ (circlePlane z)))
      (h₂ : Continuous fun z : Circle => u (E₂ (circlePlane z))),
      Circle.degree ⟨_, h₁⟩ = 1 ∧ Circle.degree ⟨_, h₂⟩ = 1
  exists_mirror : ∃ m : M ≃ₜ M, ∀ v, m (E₁ v) = E₁ (planeConj v) ∧ m (E₂ v) = E₂ (planeConj v)

/-- A coherent pair of disc charts stays one after a homeomorphism of the space. -/
theorem IsCoherentPair.comp_homeomorph {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2) → M} (h : IsCoherentPair E₁ E₂) (e : M ≃ₜ M') :
    IsCoherentPair (e ∘ E₁) (e ∘ E₂) := by
  obtain ⟨h1, h2, hd, ⟨u, hu, hc1, hc2, hd1, hd2⟩, ⟨m, hm⟩⟩ := h
  refine ⟨e.isOpenEmbedding.comp h1, e.isOpenEmbedding.comp h2, ?_, ?_, ?_⟩
  · rw [image_comp, image_comp]
    exact (disjoint_image_iff e.injective).2 hd
  · refine ⟨u ∘ e.symm, ?_, ?_⟩
    · refine hu.comp e.symm.continuous.continuousOn fun x hx hx' => hx ?_
      rw [image_comp, image_comp, ← image_union]
      exact ⟨_, hx', e.apply_symm_apply x⟩
    · have e1 : ∀ z : Circle, (u ∘ e.symm) ((e ∘ E₁) (circlePlane z)) = u (E₁ (circlePlane z)) :=
        fun z => congrArg u (e.symm_apply_apply _)
      have e2 : ∀ z : Circle, (u ∘ e.symm) ((e ∘ E₂) (circlePlane z)) = u (E₂ (circlePlane z)) :=
        fun z => congrArg u (e.symm_apply_apply _)
      refine ⟨hc1.congr fun z => (e1 z).symm, hc2.congr fun z => (e2 z).symm, ?_, ?_⟩
      · exact (congrArg Circle.degree (ContinuousMap.ext e1)).trans hd1
      · exact (congrArg Circle.degree (ContinuousMap.ext e2)).trans hd2
  · refine ⟨(e.symm.trans m).trans e, fun v => ⟨?_, ?_⟩⟩
    · show e (m (e.symm (e (E₁ v)))) = e (E₁ (planeConj v))
      rw [e.symm_apply_apply, (hm v).1]
    · show e (m (e.symm (e (E₂ v)))) = e (E₂ (planeConj v))
      rw [e.symm_apply_apply, (hm v).2]

/-- The space `M₁` is the space `M₀` with a handle attached, the handle being cut from the space
`N`: `M₁` is the union of two closed subsets `Sg` and `T` which meet in two circles `cu` and
`cd`; `Sg` is homeomorphic to the complement of the open discs of a coherent pair `Eu`, `Ed` in
`M₀`, and `T` to the complement of the open discs of a coherent pair `Pn`, `Ps` in `N`, in such
a way that the circle `cu` is parametrised by `Eu` on one side and by `Pn` on the other, and
`cd` by `Ed` and by `Ps`. -/
def HasHandle (M₁ M₀ N : Type*) [TopologicalSpace M₁] [TopologicalSpace M₀]
    [TopologicalSpace N] : Prop :=
  ∃ (Eu Ed : EuclideanSpace ℝ (Fin 2) → M₀) (Pn Ps : EuclideanSpace ℝ (Fin 2) → N)
    (Sg T : Set M₁) (cu cd : Circle → M₁)
    (lam : ↥Sg ≃ₜ ↥(Eu '' ball 0 1 ∪ Ed '' ball 0 1)ᶜ)
    (tau : ↥T ≃ₜ ↥(Pn '' ball 0 1 ∪ Ps '' ball 0 1)ᶜ),
    IsCoherentPair Eu Ed ∧ IsCoherentPair Pn Ps ∧ IsClosed Sg ∧ IsClosed T ∧ Sg ∪ T = univ ∧
      Sg ∩ T = range cu ∪ range cd ∧
      (∀ x : ↥Sg, ∀ z, (x : M₁) = cu z → (lam x : M₀) = Eu (circlePlane z)) ∧
      (∀ x : ↥Sg, ∀ z, (x : M₁) = cd z → (lam x : M₀) = Ed (circlePlane z)) ∧
      (∀ x : ↥T, ∀ z, (x : M₁) = cu z → (tau x : N) = Pn (circlePlane z)) ∧
      (∀ x : ↥T, ∀ z, (x : M₁) = cd z → (tau x : N) = Ps (circlePlane z))

/-- A handle decomposition can be carried along homeomorphisms of the two surfaces. -/
theorem HasHandle.of_homeomorph {M₁ M₁' M₀ M₀' N : Type*} [TopologicalSpace M₁]
    [TopologicalSpace M₁'] [TopologicalSpace M₀] [TopologicalSpace M₀'] [TopologicalSpace N]
    (h : HasHandle M₁ M₀ N) (e₁ : M₁ ≃ₜ M₁') (e₀ : M₀ ≃ₜ M₀') : HasHandle M₁' M₀' N := by
  obtain ⟨Eu, Ed, Pn, Ps, Sg, T, cu, cd, lam, tau, hE, hP, hSg, hT, hcov, hint, h1, h2, h3, h4⟩ :=
    h
  have hc : ∀ x : M₀, x ∈ (Eu '' ball 0 1 ∪ Ed '' ball 0 1)ᶜ ↔
      e₀ x ∈ ((e₀ ∘ Eu) '' ball 0 1 ∪ (e₀ ∘ Ed) '' ball 0 1)ᶜ := by
    intro x
    rw [image_comp, image_comp, ← image_union, mem_compl_iff, mem_compl_iff,
      e₀.injective.mem_set_image]
  let a : ↥(e₁.symm ⁻¹' Sg) ≃ₜ ↥Sg := e₁.symm.subtype fun _ => Iff.rfl
  let b : ↥(e₁.symm ⁻¹' T) ≃ₜ ↥T := e₁.symm.subtype fun _ => Iff.rfl
  let c : ↥(Eu '' ball 0 1 ∪ Ed '' ball 0 1)ᶜ ≃ₜ
      ↥((e₀ ∘ Eu) '' ball 0 1 ∪ (e₀ ∘ Ed) '' ball 0 1)ᶜ := e₀.subtype hc
  have hrange : ∀ γ : Circle → M₁, e₁.symm ⁻¹' range γ = range (e₁ ∘ γ) := by
    intro γ
    ext x
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [comp_apply, hz, e₁.apply_symm_apply]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, (e₁.symm_apply_apply _).symm⟩
  have hsymm : ∀ (x : M₁') (y : M₁), x = e₁ y → e₁.symm x = y := by
    rintro x y rfl
    exact e₁.symm_apply_apply y
  refine ⟨e₀ ∘ Eu, e₀ ∘ Ed, Pn, Ps, e₁.symm ⁻¹' Sg, e₁.symm ⁻¹' T, e₁ ∘ cu, e₁ ∘ cd,
    a.trans (lam.trans c), b.trans tau, hE.comp_homeomorph e₀, hP, hSg.preimage e₁.symm.continuous,
    hT.preimage e₁.symm.continuous, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← preimage_union, hcov, preimage_univ]
  · rw [← preimage_inter, hint, preimage_union, hrange, hrange]
  · intro x z hx
    exact congrArg e₀ (h1 (a x) z (hsymm _ _ hx))
  · intro x z hx
    exact congrArg e₀ (h2 (a x) z (hsymm _ _ hx))
  · intro x z hx
    exact h3 (b x) z (hsymm _ _ hx)
  · intro x z hx
    exact h4 (b x) z (hsymm _ _ hx)

/-! ### The reflection of the plane -/

/-- The reflection of the plane preserves the norm. -/
theorem norm_planeConj (v : EuclideanSpace ℝ (Fin 2)) : ‖planeConj v‖ = ‖v‖ := by
  have h : ‖planeConj v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_fin_two, norm_sq_fin_two]
    show v 0 ^ 2 + (-v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The reflection of the plane is an involution. -/
theorem planeConj_planeConj (v : EuclideanSpace ℝ (Fin 2)) : planeConj (planeConj v) = v := by
  ext i
  fin_cases i
  · rfl
  · show - -v 1 = v 1
    ring

/-- The reflection of the plane commutes with multiplication by scalars. -/
theorem planeConj_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planeConj (c • v) = c • planeConj v := by
  ext i
  fin_cases i
  · rfl
  · show -(c * v 1) = c * -v 1
    ring

/-- The reflection of the plane is additive. -/
theorem planeConj_add (v w : EuclideanSpace ℝ (Fin 2)) :
    planeConj (v + w) = planeConj v + planeConj w := by
  ext i
  fin_cases i
  · rfl
  · show -(v 1 + w 1) = -v 1 + -w 1
    ring

/-- The reflection of the plane commutes with differences. -/
theorem planeConj_sub (v w : EuclideanSpace ℝ (Fin 2)) :
    planeConj (v - w) = planeConj v - planeConj w := by
  ext i
  fin_cases i
  · rfl
  · show -(v 1 - w 1) = -v 1 - -w 1
    ring

/-- The reflection of the plane fixes the points of the first axis. -/
theorem planeConj_of_apply_one_eq_zero {a : EuclideanSpace ℝ (Fin 2)} (ha : a 1 = 0) :
    planeConj a = a := by
  ext i
  fin_cases i
  · rfl
  · show -a 1 = a 1
    rw [ha, neg_zero]

/-- The reflection of the plane is continuous. -/
theorem continuous_planeConj : Continuous planeConj := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 _ 0)
  · exact (PiLp.continuous_apply 2 _ 1).neg

/-- The radial contraction commutes with the reflection of the plane. -/
theorem radialShrink_planeConj (v : EuclideanSpace ℝ (Fin 2)) :
    radialShrink (planeConj v) = planeConj (radialShrink v) := by
  rw [radialShrink, radialShrink, norm_planeConj, planeConj_smul]

/-- The radial contraction fixes the points of the unit sphere. -/
theorem radialShrink_of_norm_eq_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : V}
    (hv : ‖v‖ = 1) : radialShrink v = v := by
  rw [radialShrink, hv]
  norm_num

/-! ### Points of the plane and of space -/

/-- The first two coordinates of a point of `ℝ³`, as a point of the plane. -/
def planePart (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := !₂[q 0, q 1]

/-- The point of `ℝ³` over the point `w` of the plane at the height `h`. -/
def overPlane (w : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w 0, w 1, h]

/-- The point over `w` projects to `w`. -/
@[simp] theorem planePart_overPlane (w : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    planePart (overPlane w h) = w := by
  ext i
  fin_cases i <;> rfl

/-- The height of the point over `w` at the height `h`. -/
@[simp] theorem overPlane_apply_two (w : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    overPlane w h 2 = h := rfl

/-- A point of `ℝ³` is the point over its projection at its own height. -/
theorem overPlane_planePart (q : EuclideanSpace ℝ (Fin 3)) :
    overPlane (planePart q) (q 2) = q := by
  ext i
  fin_cases i <;> rfl

/-- The projection of `ℝ³` to the plane is continuous. -/
theorem continuous_planePart : Continuous planePart := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 _ 0)
  · exact (PiLp.continuous_apply 2 _ 1)

/-- The point over `w` at the height `h` depends continuously on a parameter when `w` and `h`
do. -/
theorem continuous_overPlane {X : Type*} [TopologicalSpace X]
    {w : X → EuclideanSpace ℝ (Fin 2)} {h : X → ℝ} (hw : Continuous w) (hh : Continuous h) :
    Continuous fun x => overPlane (w x) (h x) :=
  continuous_point₃ ((PiLp.continuous_apply 2 _ 0).comp hw) ((PiLp.continuous_apply 2 _ 1).comp hw)
    hh

/-- The direction of a vector of the plane, as a point of the circle (`1` for the zero
vector). -/
def planeDir (v : EuclideanSpace ℝ (Fin 2)) : Circle := Jordan.dir ⟨v 0, v 1⟩

/-- The direction of a positive multiple of a point of the unit circle is that point. -/
theorem planeDir_smul_circlePlane {c : ℝ} (hc : 0 < c) (z : Circle) :
    planeDir (c • circlePlane z) = z := by
  have h : (⟨(c • circlePlane z) 0, (c • circlePlane z) 1⟩ : ℂ) = (c : ℂ) * z := by
    apply Complex.ext
    · show c * (z : ℂ).re = _
      simp
    · show c * (z : ℂ).im = _
      simp
  rw [planeDir, h, Jordan.dir_ofReal_mul hc]

/-- The direction of a non-zero vector, as a point of the plane, is the vector divided by its
norm. -/
theorem circlePlane_planeDir {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    circlePlane (planeDir v) = ‖v‖⁻¹ • v := by
  have hz : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := by
    intro h
    apply hv
    ext i
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  have hn : ‖(⟨v 0, v 1⟩ : ℂ)‖ = ‖v‖ := by
    have h : ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_fin_two]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have hc : (planeDir v : ℂ) = (⟨v 0, v 1⟩ : ℂ) / (‖v‖ : ℂ) := by
    rw [planeDir, Jordan.coe_dir hz, hn]
  ext i
  fin_cases i
  · show (planeDir v : ℂ).re = ‖v‖⁻¹ * v 0
    rw [hc, Complex.div_ofReal_re]
    ring
  · show (planeDir v : ℂ).im = ‖v‖⁻¹ * v 1
    rw [hc, Complex.div_ofReal_im]
    ring

/-- The direction is continuous away from the zero vector. -/
theorem continuousOn_planeDir : ContinuousOn planeDir {0}ᶜ := by
  have h : Continuous fun v : EuclideanSpace ℝ (Fin 2) => (⟨v 0, v 1⟩ : ℂ) := by
    have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) =>
        ((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
        ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const)
    exact h1.congr fun v => (Complex.mk_eq_add_mul_I _ _).symm
  refine Jordan.continuousOn_dir.comp h.continuousOn fun v hv => ?_
  intro h0
  apply hv
  have h0' : (⟨v 0, v 1⟩ : ℂ) = 0 := h0
  ext i
  fin_cases i
  · exact congrArg Complex.re h0'
  · exact congrArg Complex.im h0'

/-! ### The two sheets of a double over a round disc -/

/-- The chart `v ↦ a + ϱ s(v)` of the plane around the point `a`, where `s` is the radial
contraction of the plane onto the open disc of radius `3 / 2`: it maps the plane onto the open
disc of radius `3 ϱ / 2` about `a` and the unit disc onto the disc of radius `ϱ`. -/
def discChart (a : EuclideanSpace ℝ (Fin 2)) (ϱ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  a + ϱ • radialShrink v

/-- The chart around `a` is continuous. -/
theorem continuous_discChart (a : EuclideanSpace ℝ (Fin 2)) (ϱ : ℝ) :
    Continuous (discChart a ϱ) :=
  continuous_const.add (continuous_radialShrink.const_smul ϱ)

/-- The distance from `a` to a point of the chart around `a`. -/
theorem norm_discChart_sub (a : EuclideanSpace ℝ (Fin 2)) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (v : EuclideanSpace ℝ (Fin 2)) : ‖discChart a ϱ v - a‖ = ϱ * ‖radialShrink v‖ := by
  rw [discChart, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hϱ]

/-- The chart around `a` takes its values in the open disc of radius `3 ϱ / 2` about `a`. -/
theorem norm_discChart_sub_lt (a : EuclideanSpace ℝ (Fin 2)) {ϱ : ℝ} (hϱ : 0 < ϱ)
    (v : EuclideanSpace ℝ (Fin 2)) : ‖discChart a ϱ v - a‖ < 3 / 2 * ϱ := by
  rw [norm_discChart_sub a hϱ.le]
  nlinarith [norm_radialShrink_lt v]

/-- On the unit circle the chart around `a` is `z ↦ a + ϱ z`. -/
theorem discChart_circlePlane (a : EuclideanSpace ℝ (Fin 2)) (ϱ : ℝ) (z : Circle) :
    discChart a ϱ (circlePlane z) = a + ϱ • circlePlane z := by
  rw [discChart, radialShrink_of_norm_eq_one (norm_circlePlane z)]

/-- The chart around a point of the first axis commutes with the reflection of the plane. -/
theorem discChart_planeConj {a : EuclideanSpace ℝ (Fin 2)} (ha : a 1 = 0) (ϱ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : discChart a ϱ (planeConj v) = planeConj (discChart a ϱ v) := by
  rw [discChart, discChart, radialShrink_planeConj, planeConj_add, planeConj_smul,
    planeConj_of_apply_one_eq_zero ha]

/-- Rescaling a vector of norm less than `c ϱ` by `ϱ⁻¹` gives a vector of norm less than `c`. -/
theorem norm_inv_smul_sub_lt {a : EuclideanSpace ℝ (Fin 2)} {ϱ : ℝ} (hϱ : 0 < ϱ)
    {w : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hw : ‖w - a‖ < c * ϱ) : ‖ϱ⁻¹ • (w - a)‖ < c := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hϱ.le, inv_mul_lt_iff₀ hϱ]
  linarith

/-- The inverse of the chart around `a` on the open disc of radius `3 ϱ / 2` about `a`. -/
theorem discChart_radialStretch (a : EuclideanSpace ℝ (Fin 2)) {ϱ : ℝ} (hϱ : 0 < ϱ)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w - a‖ < 3 / 2 * ϱ) :
    discChart a ϱ (radialStretch (ϱ⁻¹ • (w - a))) = w := by
  rw [discChart, radialShrink_radialStretch (norm_inv_smul_sub_lt hϱ hw), smul_smul,
    mul_inv_cancel₀ hϱ.ne', one_smul, add_sub_cancel]

/-- A sheet of a double over a round disc of the plane: the point over `discChart a ϱ v` at the
height `s` times the square root of the profile. -/
def sheetMap (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (a : EuclideanSpace ℝ (Fin 2)) (ϱ s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  overPlane (discChart a ϱ v) (s * Real.sqrt (Φ (discChart a ϱ v)))

/-- The sheets with `s = ± 1` lie on the double when the profile is positive on the disc. -/
theorem sheetMap_mem {Z : Set (EuclideanSpace ℝ (Fin 3))} {Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hZ : ∀ q, q ∈ Z ↔ q 2 ^ 2 = Φ (planePart q)) (a : EuclideanSpace ℝ (Fin 2)) {ϱ : ℝ}
    (hϱ : 0 < ϱ) (hpos : ∀ w, ‖w - a‖ < 3 / 2 * ϱ → 0 < Φ w) {s : ℝ} (hs : s ^ 2 = 1)
    (v : EuclideanSpace ℝ (Fin 2)) : sheetMap Φ a ϱ s v ∈ Z := by
  rw [hZ, sheetMap, overPlane_apply_two, planePart_overPlane, mul_pow, hs, one_mul,
    Real.sq_sqrt (hpos _ (norm_discChart_sub_lt a hϱ v)).le]

/-- A point of the double over the open disc of radius `3 ϱ / 2` about `a` whose height has the
sign `s` lies on the sheet with that sign. -/
theorem sheetMap_radialStretch {Z : Set (EuclideanSpace ℝ (Fin 3))}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hZ : ∀ q, q ∈ Z ↔ q 2 ^ 2 = Φ (planePart q))
    (a : EuclideanSpace ℝ (Fin 2)) {ϱ : ℝ} (hϱ : 0 < ϱ) {s : ℝ} (hs : s ^ 2 = 1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Z) (hlt : ‖planePart q - a‖ < 3 / 2 * ϱ)
    (hsq : 0 < s * q 2) : sheetMap Φ a ϱ s (radialStretch (ϱ⁻¹ • (planePart q - a))) = q := by
  have h : s * Real.sqrt (q 2 ^ 2) = q 2 := by
    have hs1 : |s| = 1 := by
      have h2 : |s| ^ 2 = 1 ^ 2 := by rw [sq_abs, hs, one_pow]
      exact (sq_eq_sq₀ (abs_nonneg s) zero_le_one).1 h2
    have h1 : |q 2| = s * q 2 := by
      rw [← abs_of_pos hsq, abs_mul, hs1, one_mul]
    rw [Real.sqrt_sq_eq_abs, h1, ← mul_assoc, ← sq, hs, one_mul]
  rw [sheetMap, discChart_radialStretch a hϱ hlt, ← (hZ q).1 hq, h, overPlane_planePart]

/-- A sheet of a double over a round disc on which the profile is positive is an open embedding
of the plane into the double. -/
theorem isOpenEmbedding_sheetMap {Z : Set (EuclideanSpace ℝ (Fin 3))}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hZ : ∀ q, q ∈ Z ↔ q 2 ^ 2 = Φ (planePart q))
    (hΦ : Continuous Φ) (a : EuclideanSpace ℝ (Fin 2)) {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hpos : ∀ w, ‖w - a‖ < 3 / 2 * ϱ → 0 < Φ w) {s : ℝ} (hs : s ^ 2 = 1)
    (hmem : ∀ v, sheetMap Φ a ϱ s v ∈ Z) :
    IsOpenEmbedding fun v => (⟨sheetMap Φ a ϱ s v, hmem v⟩ : Z) := by
  have hpl : Continuous fun x : Z => planePart x - a :=
    (continuous_planePart.comp continuous_subtype_val).sub continuous_const
  have hW : IsOpen {x : Z | 0 < s * x.1 2 ∧ ‖planePart x - a‖ < 3 / 2 * ϱ} :=
    (isOpen_lt continuous_const (continuous_const.mul
      ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val))).inter
      (isOpen_lt hpl.norm continuous_const)
  refine isOpenEmbedding_of_continuousOn_leftInverse
    (g := fun x : Z => radialStretch (ϱ⁻¹ • (planePart x - a))) hW ?_ ?_ ?_ ?_ ?_
  · refine Continuous.subtype_mk (continuous_overPlane (continuous_discChart a ϱ) ?_) _
    exact continuous_const.mul (Real.continuous_sqrt.comp (hΦ.comp (continuous_discChart a ϱ)))
  · refine continuousOn_radialStretch.comp (hpl.const_smul ϱ⁻¹).continuousOn fun x hx => ?_
    exact norm_inv_smul_sub_lt hϱ hx.2
  · intro v
    refine ⟨?_, ?_⟩
    · show 0 < s * (s * Real.sqrt (Φ (discChart a ϱ v)))
      rw [← mul_assoc, ← sq, hs, one_mul]
      exact Real.sqrt_pos.2 (hpos _ (norm_discChart_sub_lt a hϱ v))
    · show ‖planePart (sheetMap Φ a ϱ s v) - a‖ < 3 / 2 * ϱ
      rw [sheetMap, planePart_overPlane]
      exact norm_discChart_sub_lt a hϱ v
  · intro v
    show radialStretch (ϱ⁻¹ • (planePart (sheetMap Φ a ϱ s v) - a)) = v
    rw [sheetMap, planePart_overPlane, discChart, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hϱ.ne', one_smul, radialStretch_radialShrink]
  · rintro x ⟨hx1, hx2⟩
    exact Subtype.ext (sheetMap_radialStretch hZ a hϱ hs x.2 hx2 hx1)

/-- **The two sheets of a double over a round disc form a coherent pair.**  Let the profile `Φ`
be continuous, positive on the open disc of radius `3 ϱ / 2` about a point `a` of the first axis,
and symmetric in the first axis.  Then the upper and the lower sheet of the double over that disc
give two disc charts which form a coherent pair; the complement of their open discs is the part
of the double over `ϱ ≤ ‖w - a‖`, and the boundary circles are the two lifts of the circle of
radius `ϱ` about `a`. -/
theorem exists_isCoherentPair_sheets {Z : Set (EuclideanSpace ℝ (Fin 3))}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hZ : ∀ q, q ∈ Z ↔ q 2 ^ 2 = Φ (planePart q))
    (hΦ : Continuous Φ) {a : EuclideanSpace ℝ (Fin 2)} (ha : a 1 = 0) {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hpos : ∀ w, ‖w - a‖ < 3 / 2 * ϱ → 0 < Φ w) (hconj : ∀ w, Φ (planeConj w) = Φ w) :
    ∃ Eu Ed : EuclideanSpace ℝ (Fin 2) → Z, IsCoherentPair Eu Ed ∧
      (∀ x : Z, x ∈ (Eu '' ball 0 1 ∪ Ed '' ball 0 1)ᶜ ↔ ϱ ≤ ‖planePart x - a‖) ∧
      (∀ z : Circle, (Eu (circlePlane z)).1 =
        overPlane (a + ϱ • circlePlane z) (Real.sqrt (Φ (a + ϱ • circlePlane z)))) ∧
      ∀ z : Circle, (Ed (circlePlane z)).1 =
        overPlane (a + ϱ • circlePlane z) (-Real.sqrt (Φ (a + ϱ • circlePlane z))) := by
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hm1 := sheetMap_mem hZ a hϱ hpos h1
  have hm2 := sheetMap_mem hZ a hϱ hpos h2
  have hsqrt : ∀ v, 0 < Real.sqrt (Φ (discChart a ϱ v)) := fun v =>
    Real.sqrt_pos.2 (hpos _ (norm_discChart_sub_lt a hϱ v))
  set Eu : EuclideanSpace ℝ (Fin 2) → Z := fun v => ⟨sheetMap Φ a ϱ 1 v, hm1 v⟩ with hEu
  set Ed : EuclideanSpace ℝ (Fin 2) → Z := fun v => ⟨sheetMap Φ a ϱ (-1) v, hm2 v⟩ with hEd
  have hin : ∀ x : Z, x ∈ Eu '' ball 0 1 ∪ Ed '' ball 0 1 ↔ ‖planePart x - a‖ < ϱ := by
    intro x
    constructor
    · have key : ∀ s : ℝ, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖planePart (sheetMap Φ a ϱ s v) - a‖ < ϱ := by
        intro s v hv
        rw [sheetMap, planePart_overPlane, norm_discChart_sub a hϱ.le]
        have := (norm_radialShrink_lt_one_iff v).2 (mem_ball_zero_iff.1 hv)
        nlinarith
      rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact key 1 v hv
      · exact key (-1) v hv
    · intro hx
      have hlt : ‖planePart x - a‖ < 3 / 2 * ϱ := by linarith
      have hΦpos := hpos _ hlt
      have hx2 : x.1 2 ^ 2 = Φ (planePart x) := (hZ _).1 x.2
      have hne : x.1 2 ≠ 0 := by
        intro h0
        rw [h0] at hx2
        norm_num at hx2
        linarith
      have hv : radialStretch (ϱ⁻¹ • (planePart x - a)) ∈
          ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        have h32 : ‖ϱ⁻¹ • (planePart x - a)‖ < 3 / 2 := norm_inv_smul_sub_lt hϱ hlt
        have h11 : ‖ϱ⁻¹ • (planePart x - a)‖ < 1 :=
          norm_inv_smul_sub_lt hϱ (by linarith)
        rw [mem_ball_zero_iff, ← norm_radialShrink_lt_one_iff, radialShrink_radialStretch h32]
        exact h11
      rcases lt_or_gt_of_ne hne with hneg | hpos'
      · right
        exact ⟨_, hv, Subtype.ext (sheetMap_radialStretch hZ a hϱ h2 x.2 hlt (by linarith))⟩
      · left
        exact ⟨_, hv, Subtype.ext (sheetMap_radialStretch hZ a hϱ h1 x.2 hlt (by linarith))⟩
  have hcompl : ∀ x : Z, x ∈ (Eu '' ball 0 1 ∪ Ed '' ball 0 1)ᶜ ↔ ϱ ≤ ‖planePart x - a‖ := by
    intro x
    rw [mem_compl_iff, hin, not_lt]
  have hEuc : ∀ z : Circle, (Eu (circlePlane z)).1 =
      overPlane (a + ϱ • circlePlane z) (Real.sqrt (Φ (a + ϱ • circlePlane z))) := by
    intro z
    show sheetMap Φ a ϱ 1 (circlePlane z) = _
    rw [sheetMap, discChart_circlePlane, one_mul]
  have hEdc : ∀ z : Circle, (Ed (circlePlane z)).1 =
      overPlane (a + ϱ • circlePlane z) (-Real.sqrt (Φ (a + ϱ • circlePlane z))) := by
    intro z
    show sheetMap Φ a ϱ (-1) (circlePlane z) = _
    rw [sheetMap, discChart_circlePlane, neg_one_mul]
  refine ⟨Eu, Ed, ⟨isOpenEmbedding_sheetMap hZ hΦ a hϱ hpos h1 hm1,
    isOpenEmbedding_sheetMap hZ hΦ a hϱ hpos h2 hm2, ?_, ?_, ?_⟩, hcompl, hEuc, hEdc⟩
  · refine Set.disjoint_left.2 ?_
    rintro x ⟨v, -, rfl⟩ ⟨v', -, h⟩
    have h' : (-1 : ℝ) * Real.sqrt (Φ (discChart a ϱ v')) =
        1 * Real.sqrt (Φ (discChart a ϱ v)) :=
      congrArg (fun y : Z => y.1 2) h
    linarith [hsqrt v, hsqrt v']
  · refine ⟨fun x => planeDir (planePart x - a), ?_, ?_⟩
    · refine continuousOn_planeDir.comp (Continuous.continuousOn ?_) fun x hx => ?_
      · exact (continuous_planePart.comp continuous_subtype_val).sub continuous_const
      · have hge := (hcompl x).1 hx
        intro h0
        rw [mem_singleton_iff] at h0
        rw [h0, norm_zero] at hge
        linarith
    · have hu : ∀ z : Circle, planeDir (planePart (Eu (circlePlane z)).1 - a) = z := by
        intro z
        rw [hEuc, planePart_overPlane, add_sub_cancel_left, planeDir_smul_circlePlane hϱ]
      have hd : ∀ z : Circle, planeDir (planePart (Ed (circlePlane z)).1 - a) = z := by
        intro z
        rw [hEdc, planePart_overPlane, add_sub_cancel_left, planeDir_smul_circlePlane hϱ]
      refine ⟨continuous_id.congr fun z => (hu z).symm, continuous_id.congr fun z => (hd z).symm,
        ?_, ?_⟩
      · exact (congrArg Circle.degree (ContinuousMap.ext hu)).trans Circle.degree_id
      · exact (congrArg Circle.degree (ContinuousMap.ext hd)).trans Circle.degree_id
  · have hmir : ∀ q : EuclideanSpace ℝ (Fin 3), q ∈ Z →
        overPlane (planeConj (planePart q)) (q 2) ∈ Z := by
      intro q hq
      rw [hZ, overPlane_apply_two, planePart_overPlane, hconj]
      exact (hZ q).1 hq
    have hcont : Continuous fun x : Z => overPlane (planeConj (planePart x)) (x.1 2) :=
      continuous_overPlane (continuous_planeConj.comp
        (continuous_planePart.comp continuous_subtype_val))
        ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    have hinv : ∀ q : EuclideanSpace ℝ (Fin 3), overPlane (planeConj (planePart
        (overPlane (planeConj (planePart q)) (q 2)))) (overPlane (planeConj (planePart q)) (q 2) 2)
          = q := by
      intro q
      rw [planePart_overPlane, overPlane_apply_two, planeConj_planeConj, overPlane_planePart]
    let m : Z ≃ₜ Z :=
      { toFun := fun x => ⟨overPlane (planeConj (planePart x)) (x.1 2), hmir x x.2⟩
        invFun := fun x => ⟨overPlane (planeConj (planePart x)) (x.1 2), hmir x x.2⟩
        left_inv := fun x => Subtype.ext (hinv x)
        right_inv := fun x => Subtype.ext (hinv x)
        continuous_toFun := hcont.subtype_mk _
        continuous_invFun := hcont.subtype_mk _ }
    have key : ∀ s : ℝ, ∀ v, overPlane (planeConj (planePart (sheetMap Φ a ϱ s v)))
        (sheetMap Φ a ϱ s v 2) = sheetMap Φ a ϱ s (planeConj v) := by
      intro s v
      rw [sheetMap, sheetMap, planePart_overPlane, overPlane_apply_two, discChart_planeConj ha,
        hconj]
    exact ⟨m, fun v => ⟨Subtype.ext (key 1 v), Subtype.ext (key (-1) v)⟩⟩

/-! ### Lifting homeomorphisms of the bases -/

/-- **Lifting a homeomorphism between parts of the bases to the doubles.**  Let `φ` map the
part `A` of the plane homeomorphically onto the part `A'`, with inverse `φ'`, and let the
profile `Φ'` of a second double satisfy `Φ' (φ w) = c w ^ 2 * Φ w` on `A` for a continuous
function `c` without zeros on `A`.  Then `(w, h) ↦ (φ w, c w * h)` is a homeomorphism from the
part of the first double over `A` onto the part of the second double over `A'`. -/
theorem exists_homeomorph_double {Z Z' : Set (EuclideanSpace ℝ (Fin 3))}
    {Φ Φ' : EuclideanSpace ℝ (Fin 2) → ℝ} (hZ : ∀ q, q ∈ Z ↔ q 2 ^ 2 = Φ (planePart q))
    (hZ' : ∀ q, q ∈ Z' ↔ q 2 ^ 2 = Φ' (planePart q)) {A A' : Set (EuclideanSpace ℝ (Fin 2))}
    {φ φ' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContinuousOn φ A) (hφ' : ContinuousOn φ' A')
    (hAA' : MapsTo φ A A') (hA'A : MapsTo φ' A' A) (hinv : ∀ w ∈ A, φ' (φ w) = w)
    (hinv' : ∀ w ∈ A', φ (φ' w) = w) (hc : ContinuousOn c A) (hc0 : ∀ w ∈ A, c w ≠ 0)
    (hΦ : ∀ w ∈ A, Φ' (φ w) = c w ^ 2 * Φ w) {S : Set Z} {S' : Set Z'}
    (hS : ∀ x : Z, x ∈ S ↔ planePart x ∈ A) (hS' : ∀ y : Z', y ∈ S' ↔ planePart y ∈ A') :
    ∃ e : S ≃ₜ S', ∀ x : S, (e x).1.1 =
      overPlane (φ (planePart x.1.1)) (c (planePart x.1.1) * x.1.1 2) := by
  have hpS : ∀ x : S, planePart x.1.1 ∈ A := fun x => (hS x).1 x.2
  have hpS' : ∀ y : S', planePart y.1.1 ∈ A' := fun y => (hS' y).1 y.2
  have hmem : ∀ x : S, overPlane (φ (planePart x.1.1))
      (c (planePart x.1.1) * x.1.1 2) ∈ Z' := by
    intro x
    rw [hZ', overPlane_apply_two, planePart_overPlane, hΦ _ (hpS x), mul_pow, (hZ _).1 x.1.2]
  have hmem' : ∀ y : S', overPlane (φ' (planePart y.1.1))
      (y.1.1 2 / c (φ' (planePart y.1.1))) ∈ Z := by
    intro y
    have hA := hA'A (hpS' y)
    have h1 := hΦ _ hA
    rw [hinv' _ (hpS' y)] at h1
    have hc0' := hc0 _ hA
    rw [hZ, overPlane_apply_two, planePart_overPlane, div_pow, (hZ' _).1 y.1.2, h1]
    field_simp
  have hpl : Continuous fun x : S => planePart x.1.1 :=
    continuous_planePart.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hpl' : Continuous fun y : S' => planePart y.1.1 :=
    continuous_planePart.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hh : Continuous fun x : S => x.1.1 2 :=
    (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hh' : Continuous fun y : S' => y.1.1 2 :=
    (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hφc : Continuous fun y : S' => φ' (planePart y.1.1) :=
    hφ'.comp_continuous hpl' hpS'
  let e : S ≃ₜ S' :=
    { toFun := fun x => ⟨⟨_, hmem x⟩, (hS' _).2 (by
        show planePart (overPlane _ _) ∈ A'
        rw [planePart_overPlane]
        exact hAA' (hpS x))⟩
      invFun := fun y => ⟨⟨_, hmem' y⟩, (hS _).2 (by
        show planePart (overPlane _ _) ∈ A
        rw [planePart_overPlane]
        exact hA'A (hpS' y))⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by
        show overPlane (φ' (planePart (overPlane _ _))) (overPlane _ _ 2 /
          c (φ' (planePart (overPlane _ _)))) = _
        rw [planePart_overPlane, overPlane_apply_two, hinv _ (hpS x),
          mul_div_cancel_left₀ _ (hc0 _ (hpS x)), overPlane_planePart]))
      right_inv := fun y => Subtype.ext (Subtype.ext (by
        show overPlane (φ (planePart (overPlane _ _))) (c (planePart (overPlane _ _)) *
          overPlane _ _ 2) = _
        rw [planePart_overPlane, overPlane_apply_two, hinv' _ (hpS' y),
          mul_div_cancel₀ _ (hc0 _ (hA'A (hpS' y))), overPlane_planePart]))
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_overPlane
        (hφ.comp_continuous hpl hpS) ((hc.comp_continuous hpl hpS).mul hh)) _) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_overPlane hφc
        (hh'.div (hc.comp_continuous hφc fun y => hA'A (hpS' y))
          fun y => hc0 _ (hA'A (hpS' y)))) _) _ }
  exact ⟨e, fun x => rfl⟩

/-! ### The tube -/

/-- The radial map of the plane which turns the round annulus `1 / 8 ≤ ‖w - a‖ ≤ 1 / 4` inside
out onto the round annulus `1 / 2 ≤ ‖w‖ ≤ 1`: the point at the distance `t` from `a` goes to the
point in the same direction at the distance `3 / 2 - 4 t` from the origin. -/
def tubeMap (a w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((3 / 2 - 4 * ‖w - a‖) / ‖w - a‖) • (w - a)

/-- The radial map of the plane inverse to `tubeMap a` on the round annulus
`1 / 2 ≤ ‖w‖ ≤ 1`. -/
def tubeInv (a w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  a + ((3 / 8 - ‖w‖ / 4) / ‖w‖) • w

/-- The point at the distance `t` from `a` goes to a point at the distance `3 / 2 - 4 t` from
the origin. -/
theorem norm_tubeMap (a : EuclideanSpace ℝ (Fin 2)) {w : EuclideanSpace ℝ (Fin 2)}
    (h1 : 1 / 8 ≤ ‖w - a‖) (h2 : ‖w - a‖ ≤ 1 / 4) : ‖tubeMap a w‖ = 3 / 2 - 4 * ‖w - a‖ := by
  have ht : 0 < ‖w - a‖ := by linarith
  rw [tubeMap, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) ht.le),
    div_mul_cancel₀ _ ht.ne']

/-- The point at the distance `s` from the origin goes to a point at the distance
`3 / 8 - s / 4` from `a`. -/
theorem norm_tubeInv_sub (a : EuclideanSpace ℝ (Fin 2)) {w : EuclideanSpace ℝ (Fin 2)}
    (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 1) : ‖tubeInv a w - a‖ = 3 / 8 - ‖w‖ / 4 := by
  have hs : 0 < ‖w‖ := by linarith
  rw [tubeInv, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hs.le),
    div_mul_cancel₀ _ hs.ne']

/-- `tubeInv a` undoes `tubeMap a` on the annulus about `a`. -/
theorem tubeInv_tubeMap (a : EuclideanSpace ℝ (Fin 2)) {w : EuclideanSpace ℝ (Fin 2)}
    (h1 : 1 / 8 ≤ ‖w - a‖) (h2 : ‖w - a‖ ≤ 1 / 4) : tubeInv a (tubeMap a w) = w := by
  have ht : 0 < ‖w - a‖ := by linarith
  have hs : 0 < 3 / 2 - 4 * ‖w - a‖ := by linarith
  have h : (3 / 8 - (3 / 2 - 4 * ‖w - a‖) / 4) / (3 / 2 - 4 * ‖w - a‖) *
      ((3 / 2 - 4 * ‖w - a‖) / ‖w - a‖) = 1 := by
    have hA : 3 / 8 - (3 / 2 - 4 * ‖w - a‖) / 4 = ‖w - a‖ := by ring
    rw [hA, div_mul_div_comm, mul_comm, div_self (mul_ne_zero hs.ne' ht.ne')]
  rw [tubeInv, norm_tubeMap a h1 h2, tubeMap, smul_smul, h, one_smul, add_sub_cancel]

/-- `tubeMap a` undoes `tubeInv a` on the annulus about the origin. -/
theorem tubeMap_tubeInv (a : EuclideanSpace ℝ (Fin 2)) {w : EuclideanSpace ℝ (Fin 2)}
    (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 1) : tubeMap a (tubeInv a w) = w := by
  have hs : 0 < ‖w‖ := by linarith
  have hτ : 0 < 3 / 8 - ‖w‖ / 4 := by linarith
  have h : (3 / 2 - 4 * (3 / 8 - ‖w‖ / 4)) / (3 / 8 - ‖w‖ / 4) *
      ((3 / 8 - ‖w‖ / 4) / ‖w‖) = 1 := by
    have hA : 3 / 2 - 4 * (3 / 8 - ‖w‖ / 4) = ‖w‖ := by ring
    rw [hA, div_mul_div_comm, mul_comm, div_self (mul_ne_zero hτ.ne' hs.ne')]
  rw [tubeMap, norm_tubeInv_sub a h1 h2, tubeInv, add_sub_cancel_left, smul_smul, h, one_smul]

/-- `tubeMap a` is continuous on the annulus about `a`. -/
theorem continuousOn_tubeMap (a : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (tubeMap a) {w | 1 / 8 ≤ ‖w - a‖ ∧ ‖w - a‖ ≤ 1 / 4} := by
  have hn : Continuous fun w : EuclideanSpace ℝ (Fin 2) => ‖w - a‖ :=
    (continuous_id.sub continuous_const).norm
  refine ContinuousOn.smul (ContinuousOn.div (Continuous.continuousOn ?_) hn.continuousOn
    fun w hw => ?_) (continuous_id.sub continuous_const).continuousOn
  · exact continuous_const.sub (continuous_const.mul hn)
  · have h1 : 1 / 8 ≤ ‖w - a‖ := hw.1
    exact ne_of_gt (by linarith)

/-- `tubeInv a` is continuous on the annulus about the origin. -/
theorem continuousOn_tubeInv (a : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (tubeInv a) {w | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
  refine continuousOn_const.add (ContinuousOn.smul (ContinuousOn.div (Continuous.continuousOn ?_)
    continuous_norm.continuousOn fun w hw => ?_) continuousOn_id)
  · exact continuous_const.sub (continuous_norm.div_const 4)
  · have h1 : 1 / 2 ≤ ‖w‖ := hw.1
    exact ne_of_gt (by linarith)

/-- **The handle in a double.**  Let `Z₀` be the double with a continuous profile `P` which is
symmetric in the first axis and positive on the open disc of radius `3 / 8` about a point `a` of
the first axis, and let `Z₁` be the double with the profile `(‖w - a‖ ^ 2 - (1 / 8) ^ 2) * P w`,
so that one more round hole of radius `1 / 8` has been drilled about `a`.  Then `Z₁` is `Z₀` with
a handle: the part of `Z₁` over `1 / 4 ≤ ‖w - a‖` is, after rescaling the height, `Z₀` without
the two sheets over the open disc of radius `1 / 4` about `a`, and the part over
`‖w - a‖ ≤ 1 / 4` is the band `1 / 2 ≤ ‖w‖` of the round sphere. -/
theorem hasHandle_double {Z₁ Z₀ : Set (EuclideanSpace ℝ (Fin 3))}
    {P : EuclideanSpace ℝ (Fin 2) → ℝ} (hP : Continuous P) {a : EuclideanSpace ℝ (Fin 2)}
    (ha : a 1 = 0) (hZ₀ : ∀ q, q ∈ Z₀ ↔ q 2 ^ 2 = P (planePart q))
    (hZ₁ : ∀ q, q ∈ Z₁ ↔ q 2 ^ 2 = (‖planePart q - a‖ ^ 2 - (1 / 8) ^ 2) * P (planePart q))
    (hpos : ∀ w, ‖w - a‖ < 3 / 8 → 0 < P w) (hconj : ∀ w, P (planeConj w) = P w) :
    HasHandle Z₁ Z₀ (standard 0) := by
  -- the two sheets of `Z₀` over the disc of radius `1 / 4` about `a`
  obtain ⟨Eu, Ed, hE, hEc, hEu, hEd⟩ := exists_isCoherentPair_sheets hZ₀ hP ha
    (ϱ := 1 / 4) (by norm_num) (fun w hw => hpos w (by linarith)) hconj
  -- the polar caps of the sphere
  have hN : ∀ q : EuclideanSpace ℝ (Fin 3), q ∈ standard 0 ↔
      q 2 ^ 2 = 1 - ‖planePart q‖ ^ 2 := by
    intro q
    rw [mem_standard_zero, norm_sq_fin_two]
    show _ ↔ q 2 ^ 2 = 1 - (q 0 ^ 2 + q 1 ^ 2)
    constructor <;> intro h <;> linarith
  obtain ⟨Pn, Ps, hPc, hPcompl, hPn, hPs⟩ := exists_isCoherentPair_sheets
    (Φ := fun w => 1 - ‖w‖ ^ 2) hN (by fun_prop) (a := 0) rfl (ϱ := 1 / 2) (by norm_num)
    (fun w hw => by
      rw [sub_zero] at hw
      nlinarith [norm_nonneg w])
    (fun w => by rw [norm_planeConj])
  -- the circle of radius `1 / 4` about `a` and its two lifts
  have hn : ∀ z : Circle, ‖a + (1 / 4 : ℝ) • circlePlane z - a‖ = 1 / 4 := by
    intro z
    rw [add_sub_cancel_left, norm_smul, norm_circlePlane]
    norm_num
  have hPc4 : ∀ z : Circle, 0 < P (a + (1 / 4 : ℝ) • circlePlane z) := fun z =>
    hpos _ (by rw [hn z]; norm_num)
  have hcirc : ∀ s : ℝ, s ^ 2 = 1 → ∀ z : Circle, overPlane (a + (1 / 4 : ℝ) • circlePlane z)
      (s * Real.sqrt (3 / 64 * P (a + (1 / 4 : ℝ) • circlePlane z))) ∈ Z₁ := by
    intro s hs z
    rw [hZ₁, overPlane_apply_two, planePart_overPlane, hn z, mul_pow, hs, one_mul,
      Real.sq_sqrt (mul_nonneg (by norm_num) (hPc4 z).le)]
    norm_num
  set cu : Circle → Z₁ := fun z => ⟨_, hcirc 1 (one_pow 2) z⟩ with hcu
  set cd : Circle → Z₁ := fun z => ⟨_, hcirc (-1) (by norm_num) z⟩ with hcd
  have hcu' : ∀ z : Circle, (cu z).1 = overPlane (a + (1 / 4 : ℝ) • circlePlane z)
      (Real.sqrt (3 / 64 * P (a + (1 / 4 : ℝ) • circlePlane z))) := by
    intro z
    show overPlane _ (1 * _) = _
    rw [one_mul]
  have hcd' : ∀ z : Circle, (cd z).1 = overPlane (a + (1 / 4 : ℝ) • circlePlane z)
      (-Real.sqrt (3 / 64 * P (a + (1 / 4 : ℝ) • circlePlane z))) := by
    intro z
    show overPlane _ (-1 * _) = _
    rw [neg_one_mul]
  -- the two parts
  set Sg : Set Z₁ := {x | 1 / 4 ≤ ‖planePart x - a‖} with hSg
  set T : Set Z₁ := {x | 1 / 8 ≤ ‖planePart x - a‖ ∧ ‖planePart x - a‖ ≤ 1 / 4} with hT
  have hnorm : Continuous fun x : Z₁ => ‖planePart x - a‖ :=
    ((continuous_planePart.comp continuous_subtype_val).sub continuous_const).norm
  have hSgc : IsClosed Sg := isClosed_le continuous_const hnorm
  have hTc : IsClosed T :=
    (isClosed_le continuous_const hnorm).inter (isClosed_le hnorm continuous_const)
  have hcov : Sg ∪ T = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases h : 1 / 4 ≤ ‖planePart x - a‖
    · exact Or.inl h
    · right
      rw [not_le] at h
      refine ⟨?_, h.le⟩
      have hPpos := hpos (planePart x) (by linarith)
      have hx := (hZ₁ _).1 x.2
      by_contra hlt
      rw [not_le] at hlt
      have h1 : ‖planePart x - a‖ ^ 2 - (1 / 8) ^ 2 < 0 := by
        nlinarith [norm_nonneg (planePart x - a)]
      have h2 := mul_neg_of_neg_of_pos h1 hPpos
      linarith [sq_nonneg (x.1 2)]
  have hint : Sg ∩ T = range cu ∪ range cd := by
    ext x
    constructor
    · rintro ⟨h1, -, h2⟩
      have ht : ‖planePart x - a‖ = 1 / 4 := le_antisymm h2 h1
      have hv : planePart x - a ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at ht
        norm_num at ht
      have hpz : a + (1 / 4 : ℝ) • circlePlane (planeDir (planePart x - a)) = planePart x := by
        rw [circlePlane_planeDir hv, ht, smul_smul]
        norm_num
      have hx : x.1 2 ^ 2 = 3 / 64 * P (planePart x) := by
        rw [(hZ₁ _).1 x.2, ht]
        norm_num
      rcases le_total 0 (x.1 2) with h0 | h0
      · left
        refine ⟨planeDir (planePart x - a), Subtype.ext ?_⟩
        rw [hcu', hpz, ← hx, Real.sqrt_sq h0, overPlane_planePart]
      · right
        refine ⟨planeDir (planePart x - a), Subtype.ext ?_⟩
        rw [hcd', hpz, ← hx, ← neg_sq, Real.sqrt_sq (neg_nonneg.2 h0), neg_neg,
          overPlane_planePart]
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · have h : ‖planePart (cu z).1 - a‖ = 1 / 4 := by
          rw [hcu', planePart_overPlane, hn z]
        exact ⟨h.ge, by rw [h]; norm_num, h.le⟩
      · have h : ‖planePart (cd z).1 - a‖ = 1 / 4 := by
          rw [hcd', planePart_overPlane, hn z]
        exact ⟨h.ge, by rw [h]; norm_num, h.le⟩
  -- the part over `1 / 4 ≤ ‖w - a‖` and the double `Z₀`
  have hq : ∀ w : EuclideanSpace ℝ (Fin 2), 1 / 4 ≤ ‖w - a‖ →
      0 < ‖w - a‖ ^ 2 - (1 / 8) ^ 2 := by
    intro w hw
    nlinarith
  obtain ⟨lam, hlam⟩ := exists_homeomorph_double (Z := Z₁) (Z' := Z₀)
    (Φ := fun w => (‖w - a‖ ^ 2 - (1 / 8) ^ 2) * P w) (Φ' := P) hZ₁ hZ₀
    (A := {w | 1 / 4 ≤ ‖w - a‖}) (A' := {w | 1 / 4 ≤ ‖w - a‖}) (φ := id) (φ' := id)
    (c := fun w => (Real.sqrt (‖w - a‖ ^ 2 - (1 / 8) ^ 2))⁻¹)
    continuousOn_id continuousOn_id (fun w hw => hw) (fun w hw => hw) (fun w _ => rfl)
    (fun w _ => rfl)
    (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop))
      fun w hw => (Real.sqrt_pos.2 (hq w hw)).ne')
    (fun w hw => inv_ne_zero (Real.sqrt_pos.2 (hq w hw)).ne')
    (fun w hw => by
      have h := (hq w hw).ne'
      rw [inv_pow, Real.sq_sqrt (hq w hw).le, id, inv_mul_cancel_left₀ h])
    (S := Sg) (S' := (Eu '' ball 0 1 ∪ Ed '' ball 0 1)ᶜ) (fun x => Iff.rfl) hEc
  -- the part over `‖w - a‖ ≤ 1 / 4` and the band of the sphere
  have hPA : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w - a‖ ≤ 1 / 4 → 0 < P w := fun w hw =>
    hpos w (by linarith)
  have hden : ∀ w : EuclideanSpace ℝ (Fin 2), 1 / 8 ≤ ‖w - a‖ → ‖w - a‖ ≤ 1 / 4 →
      0 < 4 * (5 / 2 - 4 * ‖w - a‖) / ((‖w - a‖ + 1 / 8) * P w) := by
    intro w h1 h2
    have := hPA w h2
    exact div_pos (by linarith) (mul_pos (by linarith) this)
  obtain ⟨tau, htau⟩ := exists_homeomorph_double (Z := Z₁) (Z' := standard 0)
    (Φ := fun w => (‖w - a‖ ^ 2 - (1 / 8) ^ 2) * P w) (Φ' := fun w => 1 - ‖w‖ ^ 2) hZ₁ hN
    (A := {w | 1 / 8 ≤ ‖w - a‖ ∧ ‖w - a‖ ≤ 1 / 4}) (A' := {w | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 1})
    (φ := tubeMap a) (φ' := tubeInv a)
    (c := fun w => Real.sqrt (4 * (5 / 2 - 4 * ‖w - a‖) / ((‖w - a‖ + 1 / 8) * P w)))
    (continuousOn_tubeMap a) (continuousOn_tubeInv a)
    (fun w hw => by
      have h := norm_tubeMap a hw.1 hw.2
      have h1 : 1 / 8 ≤ ‖w - a‖ := hw.1
      have h2 : ‖w - a‖ ≤ 1 / 4 := hw.2
      exact ⟨by rw [h]; linarith, by rw [h]; linarith⟩)
    (fun w hw => by
      have h := norm_tubeInv_sub a hw.1 hw.2
      have h1 : 1 / 2 ≤ ‖w‖ := hw.1
      have h2 : ‖w‖ ≤ 1 := hw.2
      exact ⟨by rw [h]; linarith, by rw [h]; linarith⟩)
    (fun w hw => tubeInv_tubeMap a hw.1 hw.2) (fun w hw => tubeMap_tubeInv a hw.1 hw.2)
    (by
      refine Real.continuous_sqrt.comp_continuousOn (ContinuousOn.div
        (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
        fun w hw => ?_)
      have h1 : 1 / 8 ≤ ‖w - a‖ := hw.1
      exact (mul_pos (by linarith) (hPA w hw.2)).ne')
    (fun w hw => (Real.sqrt_pos.2 (hden w hw.1 hw.2)).ne')
    (fun w hw => by
      have h1 : 1 / 8 ≤ ‖w - a‖ := hw.1
      have h2 : ‖w - a‖ ≤ 1 / 4 := hw.2
      have hP0 := (hPA w h2).ne'
      have ht : ‖w - a‖ + 1 / 8 ≠ 0 := by linarith
      show 1 - ‖tubeMap a w‖ ^ 2 = _
      rw [norm_tubeMap a h1 h2, Real.sq_sqrt (hden w h1 h2).le]
      field_simp
      ring)
    (S := T) (S' := (Pn '' ball 0 1 ∪ Ps '' ball 0 1)ᶜ) (fun x => Iff.rfl)
    (fun y => by
      rw [hPcompl, sub_zero]
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      have hy := (hN _).1 y.2
      nlinarith [sq_nonneg (y.1 2), norm_nonneg (planePart y)])
  -- the two circles in the four charts
  have h364 : (1 / 4 : ℝ) ^ 2 - (1 / 8) ^ 2 = 3 / 64 := by norm_num
  have hs364 : Real.sqrt (3 / 64) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have htm : ∀ z : Circle, tubeMap a (a + (1 / 4 : ℝ) • circlePlane z) =
      0 + (1 / 2 : ℝ) • circlePlane z := by
    intro z
    rw [tubeMap, hn z, add_sub_cancel_left, smul_smul, zero_add]
    norm_num
  have hht : ∀ z : Circle, Real.sqrt (4 * (5 / 2 - 4 * (1 / 4)) /
      ((1 / 4 + 1 / 8) * P (a + (1 / 4 : ℝ) • circlePlane z))) *
        Real.sqrt (3 / 64 * P (a + (1 / 4 : ℝ) • circlePlane z)) =
      Real.sqrt (1 - ‖(0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • circlePlane z‖ ^ 2) := by
    intro z
    have hP0 := (hPc4 z).ne'
    rw [← Real.sqrt_mul (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (hPc4 z).le)),
      zero_add, norm_smul, norm_circlePlane, Real.norm_of_nonneg (by norm_num)]
    congr 1
    field_simp
    norm_num
  refine ⟨Eu, Ed, Pn, Ps, Sg, T, cu, cd, lam, tau, hE, hPc, hSgc, hTc, hcov, hint, ?_, ?_, ?_, ?_⟩
  · intro x z hx
    apply Subtype.ext
    rw [hlam x, hx, hEu z, hcu' z, planePart_overPlane, overPlane_apply_two, hn z, h364, id,
      Real.sqrt_mul (by norm_num), inv_mul_cancel_left₀ hs364]
  · intro x z hx
    apply Subtype.ext
    rw [hlam x, hx, hEd z, hcd' z, planePart_overPlane, overPlane_apply_two, hn z, h364, id,
      Real.sqrt_mul (by norm_num), mul_neg, inv_mul_cancel_left₀ hs364]
  · intro x z hx
    apply Subtype.ext
    rw [htau x, hx, hPn z, hcu' z, planePart_overPlane, overPlane_apply_two, htm z, hn z, hht z]
  · intro x z hx
    apply Subtype.ext
    rw [htau x, hx, hPs z, hcd' z, planePart_overPlane, overPlane_apply_two, htm z, hn z, mul_neg,
      hht z]

/-! ### The round-holed discs -/

/-- The point `(x, 0)` of the first axis of the plane. -/
def axisPoint (x : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, 0]

/-- The norm of the point `(x, 0)`. -/
theorem norm_axisPoint (x : ℝ) : ‖axisPoint x‖ = |x| :=
  norm_axis_point x

/-- The distance between two points of the first axis. -/
theorem dist_axisPoint (x y : ℝ) : dist (axisPoint x) (axisPoint y) = |x - y| := by
  have h : axisPoint x - axisPoint y = axisPoint (x - y) := by
    ext i
    fin_cases i
    · rfl
    · show (0 : ℝ) - 0 = 0
      ring
  rw [dist_eq_norm, h, norm_axisPoint]

/-- The profile of a round-holed disc with the centres of the holes on the first axis is
symmetric in that axis. -/
theorem roundProfile_planeConj {g : ℕ} {a : Fin g → EuclideanSpace ℝ (Fin 2)}
    (ha : ∀ i, a i 1 = 0) (r : Fin g → ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    roundProfile a r (planeConj w) = roundProfile a r w := by
  unfold roundProfile
  rw [norm_planeConj]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : planeConj w - a i = planeConj (w - a i) := by
    rw [planeConj_sub, planeConj_of_apply_one_eq_zero (ha i)]
  rw [h, norm_planeConj]

/-- Drilling one more round hole multiplies the profile by the defining function of the hole. -/
theorem roundProfile_cons {g : ℕ} (a : Fin g → EuclideanSpace ℝ (Fin 2)) (r : Fin g → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin 2)) (r₀ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    roundProfile (Fin.cons a₀ a : Fin (g + 1) → EuclideanSpace ℝ (Fin 2))
      (Fin.cons r₀ r : Fin (g + 1) → ℝ) w = (‖w - a₀‖ ^ 2 - r₀ ^ 2) * roundProfile a r w := by
  simp only [roundProfile, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The centre of the `i`-th of `g` round holes placed on the negative first axis. -/
def handleCentre (g : ℕ) (i : Fin g) : EuclideanSpace ℝ (Fin 2) :=
  axisPoint (-(((i : ℝ) + 1) / ((g : ℝ) + 2)))

/-- The common radius of the `g` round holes placed on the negative first axis. -/
def handleRadius (g : ℕ) : ℝ := 1 / (4 * ((g : ℝ) + 2))

/-- The radius of the holes is positive. -/
theorem handleRadius_pos (g : ℕ) : 0 < handleRadius g := by
  unfold handleRadius
  positivity

/-- The radius of the holes is at most `1 / 8`. -/
theorem handleRadius_le (g : ℕ) : handleRadius g ≤ 1 / 8 := by
  unfold handleRadius
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The distance of the centre of the `i`-th hole from the origin. -/
theorem norm_handleCentre (g : ℕ) (i : Fin g) :
    ‖handleCentre g i‖ = ((i : ℝ) + 1) / ((g : ℝ) + 2) := by
  rw [handleCentre, norm_axisPoint, abs_neg, abs_of_nonneg (by positivity)]

/-- The closed holes lie in the open unit disc. -/
theorem norm_handleCentre_add_lt (g : ℕ) (i : Fin g) :
    ‖handleCentre g i‖ + handleRadius g < 1 := by
  have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  have hG : (0 : ℝ) < (g : ℝ) + 2 := by positivity
  have h : ((i : ℝ) + 1) / ((g : ℝ) + 2) + 1 / (4 * ((g : ℝ) + 2)) =
      (4 * ((i : ℝ) + 1) + 1) / (4 * ((g : ℝ) + 2)) := by
    field_simp
  rw [norm_handleCentre, handleRadius, h, div_lt_one (by positivity)]
  linarith

/-- The closed holes are pairwise disjoint. -/
theorem handleRadius_add_lt_dist (g : ℕ) {i j : Fin g} (hij : i ≠ j) :
    handleRadius g + handleRadius g < dist (handleCentre g i) (handleCentre g j) := by
  have hG : (0 : ℝ) < (g : ℝ) + 2 := by positivity
  have h1 : (1 : ℝ) ≤ |(j : ℝ) - i| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
  have h2 : -(((i : ℝ) + 1) / ((g : ℝ) + 2)) - -(((j : ℝ) + 1) / ((g : ℝ) + 2)) =
      ((j : ℝ) - i) / ((g : ℝ) + 2) := by
    field_simp
    ring
  have h3 : handleRadius g + handleRadius g = (1 / 2) / ((g : ℝ) + 2) := by
    unfold handleRadius
    field_simp
    ring
  rw [handleCentre, handleCentre, dist_axisPoint, h2, abs_div, abs_of_pos hG, h3,
    div_lt_div_iff_of_pos_right hG]
  linarith

/-- The distance of the centre of the `i`-th hole from the point `(1 / 2, 0)`. -/
theorem dist_axisPoint_handleCentre (g : ℕ) (i : Fin g) :
    dist (axisPoint (1 / 2)) (handleCentre g i) = 1 / 2 + ((i : ℝ) + 1) / ((g : ℝ) + 2) := by
  have h : (0 : ℝ) ≤ ((i : ℝ) + 1) / ((g : ℝ) + 2) := by positivity
  rw [handleCentre, dist_axisPoint, sub_neg_eq_add, abs_of_nonneg (by linarith)]

/-- The profile of the disc with the `g` holes on the negative first axis is positive near the
point `(1 / 2, 0)`. -/
theorem roundProfile_handle_pos (g : ℕ) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ‖w - axisPoint (1 / 2)‖ < 3 / 8) :
    0 < roundProfile (handleCentre g) (fun _ => handleRadius g) w := by
  have h0 : ‖axisPoint (1 / 2)‖ = 1 / 2 := by
    rw [norm_axisPoint]
    norm_num
  have hw1 : ‖w‖ < 7 / 8 := by
    have h := norm_add_le (w - axisPoint (1 / 2)) (axisPoint (1 / 2))
    rw [sub_add_cancel] at h
    linarith
  refine mul_pos (by nlinarith [norm_nonneg w]) (Finset.prod_pos fun i _ => ?_)
  have hd := dist_axisPoint_handleCentre g i
  have htri : dist (axisPoint (1 / 2)) (handleCentre g i) ≤
      ‖w - axisPoint (1 / 2)‖ + ‖w - handleCentre g i‖ := by
    have h := dist_triangle_right (axisPoint (1 / 2)) (handleCentre g i) w
    rwa [dist_comm (axisPoint (1 / 2)) w, dist_comm (handleCentre g i) w,
      dist_eq_norm w (axisPoint (1 / 2)), dist_eq_norm w (handleCentre g i)] at h
  have hpos : (0 : ℝ) ≤ ((i : ℝ) + 1) / ((g : ℝ) + 2) := by positivity
  have hr := handleRadius_le g
  have hr0 := handleRadius_pos g
  nlinarith

/-- **The standard surface of genus `g + 1` is the standard surface of genus `g` with a
handle.**  It is the union of two closed subsets `Sg` and `T` which meet in two circles `cu` and
`cd`; `Sg` is homeomorphic to the complement of the open discs of a coherent pair `Eu`, `Ed` on
the standard surface of genus `g`, and the tube `T` to the complement of the open discs of a
coherent pair `Pn`, `Ps` on the sphere, in such a way that the circle `cu` is parametrised by
`Eu` on one side and by `Pn` on the other, and `cd` by `Ed` and by `Ps`. -/
theorem exists_handle_standard (g : ℕ) :
    ∃ (Eu Ed : EuclideanSpace ℝ (Fin 2) → standard g)
      (Pn Ps : EuclideanSpace ℝ (Fin 2) → standard 0)
      (Sg T : Set (standard (g + 1))) (cu cd : Circle → standard (g + 1))
      (lam : ↥Sg ≃ₜ ↥(Eu '' ball 0 1 ∪ Ed '' ball 0 1)ᶜ)
      (tau : ↥T ≃ₜ ↥(Pn '' ball 0 1 ∪ Ps '' ball 0 1)ᶜ),
      IsCoherentPair Eu Ed ∧ IsCoherentPair Pn Ps ∧ IsClosed Sg ∧ IsClosed T ∧ Sg ∪ T = univ ∧
        Sg ∩ T = range cu ∪ range cd ∧
        (∀ x : ↥Sg, ∀ z, (x : standard (g + 1)) = cu z →
          (lam x : standard g) = Eu (circlePlane z)) ∧
        (∀ x : ↥Sg, ∀ z, (x : standard (g + 1)) = cd z →
          (lam x : standard g) = Ed (circlePlane z)) ∧
        (∀ x : ↥T, ∀ z, (x : standard (g + 1)) = cu z →
          (tau x : standard 0) = Pn (circlePlane z)) ∧
        (∀ x : ↥T, ∀ z, (x : standard (g + 1)) = cd z →
          (tau x : standard 0) = Ps (circlePlane z)) := by
  -- the round-holed disc with `g` holes on the negative first axis, and its double
  obtain ⟨e₀⟩ := nonempty_homeomorph_doubleSet_roundProfile (handleCentre g)
    (fun _ => handleRadius g) (fun _ => handleRadius_pos g) (norm_handleCentre_add_lt g)
    (fun i j hij => handleRadius_add_lt_dist g hij)
  -- one more hole, of radius `1 / 8` about `(1 / 2, 0)`
  have hr' : ∀ i : Fin (g + 1),
      0 < (Fin.cons (1 / 8) (fun _ => handleRadius g) : Fin (g + 1) → ℝ) i := by
    refine Fin.cases ?_ fun i => ?_
    · rw [Fin.cons_zero]
      norm_num
    · rw [Fin.cons_succ]
      exact handleRadius_pos g
  have hin' : ∀ i : Fin (g + 1),
      ‖(Fin.cons (axisPoint (1 / 2)) (handleCentre g) :
        Fin (g + 1) → EuclideanSpace ℝ (Fin 2)) i‖ +
        (Fin.cons (1 / 8) (fun _ => handleRadius g) : Fin (g + 1) → ℝ) i < 1 := by
    refine Fin.cases ?_ fun i => ?_
    · rw [Fin.cons_zero, Fin.cons_zero, norm_axisPoint]
      norm_num
    · rw [Fin.cons_succ, Fin.cons_succ]
      exact norm_handleCentre_add_lt g i
  have key : ∀ k : Fin g,
      1 / 8 + handleRadius g < dist (axisPoint (1 / 2)) (handleCentre g k) := by
    intro k
    have h1 := handleRadius_le g
    have h2 : (0 : ℝ) ≤ ((k : ℝ) + 1) / ((g : ℝ) + 2) := by positivity
    rw [dist_axisPoint_handleCentre]
    linarith
  have hdisj' : Pairwise fun i j : Fin (g + 1) =>
      (Fin.cons (1 / 8) (fun _ => handleRadius g) : Fin (g + 1) → ℝ) i +
        (Fin.cons (1 / 8) (fun _ => handleRadius g) : Fin (g + 1) → ℝ) j <
      dist ((Fin.cons (axisPoint (1 / 2)) (handleCentre g) :
        Fin (g + 1) → EuclideanSpace ℝ (Fin 2)) i)
        ((Fin.cons (axisPoint (1 / 2)) (handleCentre g) :
          Fin (g + 1) → EuclideanSpace ℝ (Fin 2)) j) := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact key j
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [dist_comm, add_comm]
        exact key i
      | succ j =>
        simp only [Fin.cons_succ]
        exact handleRadius_add_lt_dist g fun h => hij (congrArg Fin.succ h)
  obtain ⟨e₁⟩ := nonempty_homeomorph_doubleSet_roundProfile _ _ hr' hin' hdisj'
  -- the handle in the double, carried to the standard surfaces
  have h := hasHandle_double
    (Z₁ := doubleSet (roundProfile (Fin.cons (axisPoint (1 / 2)) (handleCentre g) :
      Fin (g + 1) → EuclideanSpace ℝ (Fin 2)) (Fin.cons (1 / 8) (fun _ => handleRadius g))))
    (Z₀ := doubleSet (roundProfile (handleCentre g) (fun _ => handleRadius g)))
    (continuous_roundProfile _ _) (a := axisPoint (1 / 2)) rfl (fun q => Iff.rfl)
    (fun q => by
      show q 2 ^ 2 = roundProfile _ _ (planePart q) ↔ _
      rw [roundProfile_cons])
    (fun w hw => roundProfile_handle_pos g hw) (roundProfile_planeConj (fun i => rfl) _)
  exact h.of_homeomorph e₁ e₀

end Surface
