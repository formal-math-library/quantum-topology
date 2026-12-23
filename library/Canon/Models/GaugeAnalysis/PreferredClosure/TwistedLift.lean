/-
Lifting the solid torus and the thickened annulus to the reglued three-torus.
-/
import Canon.Models.GaugeAnalysis.PreferredClosure.TwistedTorus

/-!
# The two pieces in the twisted three-torus

The solid torus and the thickened annulus go to the reglued three-torus as they go to the
three-torus, each point at the height it has, so that the bottom surface goes through the twist.

## Main definitions and results

* `GaugeAnalysis.PreferredClosure.IsOver`: a point of the three-torus over a height.
* `GaugeAnalysis.PreferredClosure.inclM`, `GaugeAnalysis.PreferredClosure.inclT`: the two maps.
* `GaugeAnalysis.PreferredClosure.image_top`, `GaugeAnalysis.PreferredClosure.image_bottom`: the top and
  the bottom surfaces have one image.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

noncomputable section

namespace GaugeAnalysis.PreferredClosure

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- The closure on the three-torus. -/
abbrev straight : SolidTorus.sutures.Closure torusOrientation := EuclideanTorus.torusClosure

/-- The three angles of a point of the solid torus in the three-torus. -/
theorem co_inclM (p : Sutured.SolidTorus) :
    co (straight.inclM p) = (Circle.exp (Real.pi * SolidTorus.height p),
      Circle.exp (Real.pi / 2 * SolidTorus.width p), SolidTorus.longitude p) := by
  show co (EuclideanTorus.toTorus (SolidTorus.inclM p)) = _
  simp [co, SolidTorus.inclM]

/-- The three angles of a point of the thickened annulus in the three-torus. -/
theorem co_inclT (q : Icc (-1 : ℝ) 1 × (Circle × unitInterval)) :
    co (straight.inclT q) = (Circle.exp (Real.pi * (q.1 : ℝ)),
      Circle.exp (Real.pi / 2 * (1 + 2 * (q.2.2 : ℝ))), q.2.1) := by
  show co (EuclideanTorus.toTorus (SolidTorus.inclT q)) = _
  simp [co, SolidTorus.inclT]

/-- The surface of the straight closure is the torus of height `±1`. -/
theorem mem_surface_iff (x : Torus) : x ∈ straight.surface ↔ heightAngle x = -1 := by
  rw [show straight.surface = EuclideanTorus.toTorus '' SolidTorus.closure.surface from
    SolidTorus.closure.surface_transport EuclideanTorus.toTorus
      (Manifold.ModelChange.preserves_equiv _ _ _), EuclideanTorus.surface_closure]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp [heightAngle, co, show (SolidTorus.coord3 y).1 = Circle.exp Real.pi from hy]
  · intro h
    refine ⟨EuclideanTorus.toTorus.symm x, Circle.ext ?_, by simp⟩
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    exact h

/-- The height of a point over the height angle of `h`. -/
def IsOver (h : ℝ) (x : Torus) : Prop := |h| ≤ 1 ∧ (co x).1 = Circle.exp (Real.pi * h)

/-- A point of the solid torus lies over its height. -/
theorem isOver_inclM (p : Sutured.SolidTorus) : IsOver (SolidTorus.height p) (straight.inclM p) :=
  ⟨SolidTorus.abs_height_le p, by rw [co_inclM]⟩

/-- A point of the thickened annulus lies over its height. -/
theorem isOver_inclT (q : Icc (-1 : ℝ) 1 × (Circle × unitInterval)) :
    IsOver (q.1 : ℝ) (straight.inclT q) :=
  ⟨abs_le.2 q.1.2, by rw [co_inclT]⟩

variable {h h' : ℝ} {x x' : Torus}

/-- A point over a height lies on the surface just when the height is `±1`. -/
theorem IsOver.heightAngle_eq_neg_one_iff (hx : IsOver h x) : heightAngle x = -1 ↔ |h| = 1 := by
  have e : heightAngle x = Complex.exp ((Real.pi * h : ℝ) * Complex.I) := by
    rw [heightAngle, hx.2, Circle.coe_exp]
  constructor
  · intro h1
    by_contra hne
    have hl : |h| < 1 := lt_of_le_of_ne hx.1 hne
    obtain ⟨h0, h2⟩ := abs_lt.1 hl
    have := congrArg Complex.arg (e.symm.trans h1)
    rw [← Circle.coe_exp, Circle.arg_exp (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]), Complex.arg_neg_one] at this
    nlinarith [Real.pi_pos]
  · intro h1
    rcases (abs_eq zero_le_one).1 h1 with rfl | rfl <;>
      simp [e, Complex.exp_neg]

/-- A point over a height strictly between `-1` and `1` is away from the surface. -/
theorem IsOver.mem_awayTop (hx : IsOver h x) (hl : |h| < 1) : x ∈ awayTop :=
  fun e => hl.ne ((hx.heightAngle_eq_neg_one_iff).1 e)

/-- Over a positive height below `1` the height angle is in the upper half plane. -/
theorem IsOver.im_pos (hx : IsOver h x) (h0 : 0 < h) (h1 : h < 1) : 0 < (heightAngle x).im := by
  rw [heightAngle, hx.2, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- Over a negative height above `-1` the height angle is in the lower half plane. -/
theorem IsOver.im_neg (hx : IsOver h x) (h0 : h < 0) (h1 : -1 < h) : (heightAngle x).im < 0 := by
  rw [heightAngle, hx.2, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

/-- The surface is away from height `0`. -/
theorem mem_awayZero_of_surface (e : heightAngle x = -1) : x ∈ awayZero := fun e' => by
  norm_num [e] at e'

/-- A point of positive height in the part away from height zero. -/
theorem IsOver.lift_of_pos (hx : IsOver h x) (h0 : 0 < h) :
    lift h x = gluing.inr (toZero x) ∧ x ∈ awayZero := by
  rcases hx.1.lt_or_eq with hl | hl
  · have hi := hx.im_pos h0 (abs_lt.1 hl).2
    have hz := mem_awayZero_of_im hi.ne'
    have hU : (toTop x : awayTop) ∈ gluing.U := by
      show (heightAngle (toTop x : Torus)).im ≠ 0
      rw [coe_toTop (hx.mem_awayTop hl)]
      exact hi.ne'
    refine ⟨?_, hz⟩
    rw [lift, if_pos hl, ← gluing.inr_σ hU]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_σ hU, coe_toTop (hx.mem_awayTop hl), coe_toZero hz, seamMap, if_pos hi]
  · refine ⟨?_, mem_awayZero_of_surface (hx.heightAngle_eq_neg_one_iff.2 hl)⟩
    rw [lift, if_neg hl.not_lt, if_pos h0]

/-- A point of negative height in the part away from height zero. -/
theorem IsOver.lift_of_neg (hx : IsOver h x) (h0 : h < 0) :
    lift h x = gluing.inr (toZero (twist x)) ∧ twist x ∈ awayZero := by
  rcases hx.1.lt_or_eq with hl | hl
  · have hi := hx.im_neg h0 (abs_lt.1 hl).1
    have hz : twist x ∈ awayZero := mem_awayZero_of_im (by rw [heightAngle_twist]; exact hi.ne)
    have hU : (toTop x : awayTop) ∈ gluing.U := by
      show (heightAngle (toTop x : Torus)).im ≠ 0
      rw [coe_toTop (hx.mem_awayTop hl)]
      exact hi.ne
    refine ⟨?_, hz⟩
    rw [lift, if_pos hl, ← gluing.inr_σ hU]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_σ hU, coe_toTop (hx.mem_awayTop hl), coe_toZero hz, seamMap, if_neg hi.le.not_gt]
  · refine ⟨?_, mem_awayZero_of_surface ?_⟩
    · rw [lift, if_neg hl.not_lt, if_neg h0.le.not_gt]
    · rw [heightAngle_twist]; exact hx.heightAngle_eq_neg_one_iff.2 hl

/-- Two lifts agree only at one point of the torus, or at the two ends. -/
theorem eq_of_lift_eq {s : ℝ} (hs : s ^ 2 = 1) (hx : IsOver h x) (hx' : IsOver h' x')
    (hne : h ≠ s) (hne' : h' ≠ s) (e : lift h x = lift h' x') : x = x' := by
  have key : ∀ {u : ℝ} {y : Torus}, IsOver u y → |u| = 1 → ∀ {z : awayTop},
      lift u y ≠ gluing.inl z ∨ heightAngle z.1 = -1 := fun {u y} hy hu {z} => by
    refine or_iff_not_imp_left.2 fun he => ?_
    have hy1 := hy.heightAngle_eq_neg_one_iff.2 hu
    rw [lift, if_neg hu.not_lt] at he
    obtain ⟨hz, hσ⟩ := gluing.inl_eq_inr_iff.1 (not_not.1 he).symm
    have := congrArg (fun w : awayZero => heightAngle w.1) hσ
    simp only [coe_σ hz, heightAngle_seamMap] at this
    rw [this, coe_toZero (mem_awayZero_of_surface (by split_ifs <;> simp [hy1]))]
    split_ifs <;> simp [hy1]
  rcases hx.1.lt_or_eq with hl | hl <;> rcases hx'.1.lt_or_eq with hl' | hl'
  · rw [lift, lift, if_pos hl, if_pos hl'] at e
    simpa [coe_toTop (hx.mem_awayTop hl), coe_toTop (hx'.mem_awayTop hl')] using
      congrArg Subtype.val (gluing.inl_injective e)
  · refine absurd ?_ (toTop x).2
    refine (key hx' hl').resolve_left fun h1 => h1 ?_
    rw [← e, lift, if_pos hl]
  · refine absurd ?_ (toTop x').2
    refine (key hx hl).resolve_left fun h1 => h1 ?_
    rw [e, lift, if_pos hl']
  · have hh : h = h' := by
      rcases (abs_eq zero_le_one).1 hl with a | a <;>
        rcases (abs_eq zero_le_one).1 hl' with b | b <;>
        rcases sq_eq_one_iff.1 hs with c | c <;> simp_all
    subst hh
    rcases (abs_eq zero_le_one).1 hl with a | a
    · obtain ⟨e1, m1⟩ := hx.lift_of_pos (by linarith)
      obtain ⟨e2, m2⟩ := hx'.lift_of_pos (by linarith)
      rw [e1, e2] at e
      simpa [coe_toZero m1, coe_toZero m2] using congrArg Subtype.val (gluing.inr_injective e)
    · obtain ⟨e1, m1⟩ := hx.lift_of_neg (by linarith)
      obtain ⟨e2, m2⟩ := hx'.lift_of_neg (by linarith)
      rw [e1, e2] at e
      exact twist.injective <| by
        simpa [coe_toZero m1, coe_toZero m2] using congrArg Subtype.val (gluing.inr_injective e)

/-- A glued function at a lift is the function at the point. -/
theorem glueFun_lift {β : Type*} {g : Torus → β} (hg : ∀ x, g (twist x) = g x) (hx : IsOver h x) :
    glueFun g (lift h x) = g x := by
  rcases lt_trichotomy h 0 with h0 | h0 | h0
  · rw [(hx.lift_of_neg h0).1, glueFun_inr hg, coe_toZero (hx.lift_of_neg h0).2, hg]
  · have hl : |h| < 1 := by simp [h0]
    rw [lift, if_pos hl, glueFun_inl, coe_toTop (hx.mem_awayTop hl)]
  · rw [(hx.lift_of_pos h0).1, glueFun_inr hg, coe_toZero (hx.lift_of_pos h0).2]

/-- A map into the reglued torus that preserves orientation, read near one height. -/
theorem exists_local_model (h₀ : ℝ) {x₀ : Torus} (hx : IsOver h₀ x₀) :
    ∃ j : Torus → Twisted, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j x₀ ∧
      torusOrientation.PreservesAt orientation j x₀ ∧
      ∃ ε > 0, ∀ h x, IsOver h x → |h - h₀| < ε → lift h x = j x := by
  have hsm : ∀ (U : TopologicalSpace.Opens Torus) (k : U → Twisted) (e : Torus → U) (p : Torus),
      p ∈ U → (∀ z ∈ U, (e z : Torus) = z) →
      (∀ z : U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k z) →
      (torusOrientation.restrictOpens U).Preserves orientation k →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (k ∘ e) p ∧
        torusOrientation.PreservesAt orientation (k ∘ e) p := by
    intro U k e p hp he hk hko
    have hev : (fun z => (e z : Torus)) =ᶠ[𝓝 p] id := by
      filter_upwards [U.isOpen.mem_nhds hp] with z hz
      exact he z hz
    have hes : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e p :=
      Manifold.contMDiffWithinAt_opens_iff.2 (contMDiffAt_id.congr_of_eventuallyEq hev)
    refine ⟨(hk _).contMDiffAt.comp p hes, Manifold.Orientation.PreservesAt.comp (hko _) ?_
      ((hk _).contMDiffAt.mdifferentiableAt (by simp)) (hes.mdifferentiableAt (by simp))⟩
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : U → Torus))
      (torusOrientation.restrictOpens_preserves U _) ?_
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hes.mdifferentiableAt (by simp))
    exact (torusOrientation.preservesAt_id p).congr_of_eventuallyEq hev.symm
  rcases hx.1.lt_or_eq with hl | hl
  · obtain ⟨h1, h2⟩ := hsm awayTop gluing.inl toTop x₀ (hx.mem_awayTop hl) (fun z => coe_toTop)
      (gluing.isLocalDiffeomorphAt_inl isSmooth_gluing) exists_twistedOrientation.choose_spec.1
    refine ⟨_, h1, h2, 1 - |h₀|, by linarith, fun h x hxo hd => ?_⟩
    have : |h| < 1 := lt_of_le_of_lt
      (by simpa using abs_add_le (h - h₀) h₀) (by linarith : |h - h₀| + |h₀| < 1)
    rw [lift, if_pos this]
    rfl
  rcases (abs_eq zero_le_one).1 hl with rfl | rfl
  · obtain ⟨h1, h2⟩ := hsm awayZero gluing.inr toZero x₀ (hx.lift_of_pos one_pos).2
      (fun z => coe_toZero) (gluing.isLocalDiffeomorphAt_inr isSmooth_gluing)
      exists_twistedOrientation.choose_spec.2
    exact ⟨_, h1, h2, 1, one_pos, fun h x hxo hd =>
      (hxo.lift_of_pos (by linarith [(abs_lt.1 hd).1])).1⟩
  · obtain ⟨h1, h2⟩ := hsm awayZero gluing.inr toZero (twist x₀)
      (hx.lift_of_neg (by norm_num)).2
      (fun z => coe_toZero) (gluing.isLocalDiffeomorphAt_inr isSmooth_gluing)
      exists_twistedOrientation.choose_spec.2
    refine ⟨(gluing.inr ∘ toZero) ∘ twist, h1.comp x₀ twist.contMDiff.contMDiffAt,
      Manifold.Orientation.PreservesAt.comp h2 (preserves_twist x₀)
        (h1.mdifferentiableAt (by simp)) (twist.mdifferentiable (by simp) _), 1, one_pos,
      fun h x hxo hd => (hxo.lift_of_neg (by linarith [(abs_lt.1 hd).2])).1⟩

/-- A lift of a continuous family of points is continuous. -/
theorem continuous_lift {X : Type*} [TopologicalSpace X] {f : X → Torus} {u : X → ℝ}
    (hf : Continuous f) (hu : Continuous u) (hX : ∀ p, IsOver (u p) (f p)) :
    Continuous fun p => lift (u p) (f p) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨j, hj, -, ε, hε, he⟩ := exists_local_model (u p) (hX p)
  refine (hj.continuousAt.comp hf.continuousAt).congr ?_
  filter_upwards [hu.continuousAt.eventually (Metric.ball_mem_nhds (u p) hε)] with q hq
  exact (he _ _ (hX q) (by simpa [Real.dist_eq] using hq)).symm

/-- The map of the solid torus. -/
def inclM (p : Sutured.SolidTorus) : Twisted := lift (SolidTorus.height p) (straight.inclM p)

/-- The map of the thickened annulus. -/
def inclT (q : Icc (-1 : ℝ) 1 × (Circle × unitInterval)) : Twisted :=
  lift (q.1 : ℝ) (straight.inclT q)

/-- The map of the solid torus is continuous. -/
theorem continuous_inclM : Continuous inclM :=
  continuous_lift straight.inclM.continuous SolidTorus.continuous_height isOver_inclM

/-- The map of the thickened annulus is continuous. -/
theorem continuous_inclT : Continuous inclT :=
  continuous_lift straight.inclT.continuous (continuous_subtype_val.comp continuous_fst)
    isOver_inclT

/-- The torus of height `±1` in the reglued torus. -/
def surfaceMap (x : Torus) : Twisted := gluing.inr (toZero x)

/-- The surface is embedded in the reglued torus. -/
theorem injOn_surfaceMap : InjOn surfaceMap straight.surface := fun x hx y hy e => by
  simpa [coe_toZero (mem_awayZero_of_surface ((mem_surface_iff x).1 hx)),
    coe_toZero (mem_awayZero_of_surface ((mem_surface_iff y).1 hy))] using
    congrArg Subtype.val (gluing.inr_injective e)

/-- The twist keeps the surface. -/
theorem image_twist_surface : twist '' straight.surface = straight.surface := by
  refine Subset.antisymm ?_ fun x hx => ⟨twist.symm x, ?_, twist.apply_symm_apply x⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_surface_iff, heightAngle_twist]
    exact (mem_surface_iff x).1 hx
  · rw [mem_surface_iff, heightAngle_twist_symm]
    exact (mem_surface_iff x).1 hx

/-- The top of the solid torus goes to the surface directly. -/
theorem inclM_of_top {p : Sutured.SolidTorus} (hp : p ∈ SolidTorus.sutures.rPlus) :
    inclM p = surfaceMap (straight.inclM p) :=
  ((isOver_inclM p).lift_of_pos (by rw [(SolidTorus.height_eq_one_iff p).2 hp]; norm_num)).1

/-- The bottom of the solid torus goes to the surface through the twist. -/
theorem inclM_of_bottom {p : Sutured.SolidTorus} (hp : p ∈ SolidTorus.sutures.rMinus) :
    inclM p = surfaceMap (twist (straight.inclM p)) :=
  ((isOver_inclM p).lift_of_neg (by rw [(SolidTorus.height_eq_neg_one_iff p).2 hp]; norm_num)).1

/-- The top of the thickened annulus goes to the surface directly. -/
theorem inclT_of_top {q : Icc (-1 : ℝ) 1 × (Circle × unitInterval)} (hq : (q.1 : ℝ) = 1) :
    inclT q = surfaceMap (straight.inclT q) :=
  ((isOver_inclT q).lift_of_pos (by rw [hq]; norm_num)).1

/-- The bottom of the thickened annulus goes to the surface through the twist. -/
theorem inclT_of_bottom {q : Icc (-1 : ℝ) 1 × (Circle × unitInterval)} (hq : (q.1 : ℝ) = -1) :
    inclT q = surfaceMap (twist (straight.inclT q)) :=
  ((isOver_inclT q).lift_of_neg (by rw [hq]; norm_num)).1

/-- The top surfaces fill the surface of the reglued torus. -/
theorem image_top :
    inclM '' SolidTorus.sutures.rPlus ∪ inclT '' {q | (q.1 : ℝ) = 1} =
      surfaceMap '' straight.surface := by
  rw [SuturedManifold.Closure.surface, image_union, image_image, image_image]
  exact congrArg₂ (· ∪ ·) (image_congr fun p hp => inclM_of_top hp)
    (image_congr fun q hq => inclT_of_top hq)

/-- The bottom surfaces fill the surface of the reglued torus. -/
theorem image_bottom :
    inclM '' SolidTorus.sutures.rMinus ∪ inclT '' {q | (q.1 : ℝ) = -1} =
      surfaceMap '' straight.surface := by
  conv_rhs => rw [← image_twist_surface, SuturedManifold.Closure.surface, straight.top_eq_bottom,
    image_union, image_image, image_image, image_union, image_image, image_image]
  exact congrArg₂ (· ∪ ·) (image_congr fun p hp => inclM_of_bottom hp)
    (image_congr fun q hq => inclT_of_bottom hq)

/-- The solid torus and the thickened annulus fill the reglued torus. -/
theorem range_union : range inclM ∪ range inclT = univ := by
  refine eq_univ_of_forall fun y => ?_
  have top : ∀ x : Torus, heightAngle x = -1 → surfaceMap x ∈ range inclM ∪ range inclT :=
    fun x hx => by
      have h : surfaceMap x ∈ surfaceMap '' straight.surface :=
        mem_image_of_mem _ ((mem_surface_iff x).2 hx)
      rw [← image_top] at h
      exact h.imp (fun ⟨p, _, hp⟩ => ⟨p, hp⟩) (fun ⟨q, _, hq⟩ => ⟨q, hq⟩)
  obtain ⟨x | z, rfl⟩ := gluing.surjective_proj y
  · have hlift : ∀ u, IsOver u x.1 → lift u x.1 = gluing.inl x := fun u hu => by
      have hl : |u| < 1 := hu.1.lt_of_ne fun e => x.2 (hu.heightAngle_eq_neg_one_iff.2 e)
      rw [lift, if_pos hl]
      exact congrArg _ (Subtype.ext (coe_toTop x.2))
    rcases (show (x.1 : Torus) ∈ range straight.inclM ∪ range straight.inclT by
      rw [straight.cover]; trivial) with ⟨p, hp⟩ | ⟨q, hq⟩
    · exact Or.inl ⟨p, by rw [inclM, hp, hlift _ (hp ▸ isOver_inclM p)]; rfl⟩
    · exact Or.inr ⟨q, (congrArg (lift _) hq).trans (hlift _ (hq ▸ isOver_inclT q))⟩
  · show gluing.inr z ∈ _
    by_cases hV : z ∈ gluing.V
    · rw [gluing.inr_of_mem hV]
      set x := gluing.τ z
      have hlift : ∀ u, IsOver u x.1 → lift u x.1 = gluing.inl x := fun u hu => by
        have hl : |u| < 1 := hu.1.lt_of_ne fun e => x.2 (hu.heightAngle_eq_neg_one_iff.2 e)
        rw [lift, if_pos hl]
        exact congrArg _ (Subtype.ext (coe_toTop x.2))
      rcases (show (x.1 : Torus) ∈ range straight.inclM ∪ range straight.inclT by
        rw [straight.cover]; trivial) with ⟨p, hp⟩ | ⟨q, hq⟩
      · exact Or.inl ⟨p, by rw [inclM, hp, hlift _ (hp ▸ isOver_inclM p)]⟩
      · exact Or.inr ⟨q, (congrArg (lift _) hq).trans (hlift _ (hq ▸ isOver_inclT q))⟩
    · have hz : heightAngle z.1 = -1 :=
        ((im_eq_zero_iff z.1).1 (not_not.1 hV)).resolve_left z.2
      have h := top z.1 hz
      rwa [surfaceMap, show toZero z.1 = z from Subtype.ext (coe_toZero z.2)] at h

end GaugeAnalysis.PreferredClosure

end
