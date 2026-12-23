/-
The arcs in which two annuli of the solid torus meet.
-/
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Published5.SolidTorusLevels.Collar

/-!
# Arcs of two annuli of the solid torus

The annulus where `Published5.SolidTorusLevels.diameterHeight` vanishes and the one where
`Published5.SolidTorusLevels.collarHeight` vanishes meet in two arcs.

## Main results

* `Published5.SolidTorusLevels.isBoundaryParallelRel_diameter`: each arc cuts a half disc from the
  first annulus.
* `Published5.SolidTorusLevels.not_isBoundaryParallelRel_collar`: each arc joins the two boundary
  circles of the second annulus.
-/

open Metric Set Topology TopManifold
open scoped Real

noncomputable section

namespace Published5.SolidTorusLevels

/-- The common points of the two annuli. -/
def commonPoints : Set SolidTorus := {x | diameterHeight x = 0} ∩ {x | collarHeight x = 0}

/-- A common point of the two annuli on the boundary torus. -/
theorem boundaryTorus_mem_commonPoints :
    (boundaryTorus (Circle.exp (π / 2), Circle.exp (π / 2)) : SolidTorus) ∈ commonPoints := by
  have h : (Circle.exp (π / 2) : ℂ).re = 0 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]
  refine ⟨h, collarHeight_eq_zero_iff.2 ((Circle.norm_coe _).trans ?_)⟩
  show 1 = Real.exp (-(Circle.exp (π / 2) : ℂ).re)
  rw [h, neg_zero, Real.exp_zero]

theorem exists_diameterHeight_eq_zero : ∃ p, diameterHeight (boundaryTorus p) = 0 :=
  ⟨_, boundaryTorus_mem_commonPoints.1⟩

theorem exists_collarHeight_eq_zero : ∃ p, collarHeight (exchangedTorus p) = 0 :=
  ⟨(_, _), boundaryTorus_mem_commonPoints.2⟩

/-- The map `(t, θ) ↦ ((1 - t) cos θ, (1 - t / 2) θ)` is injective for `|θ| ≤ π / 2`. -/
theorem eq_of_cos_eq {t t' θ θ' : ℝ} (ht : t ∈ Icc 0 1) (ht' : t' ∈ Icc 0 1) (hθ : |θ| ≤ π / 2)
    (hθ' : |θ'| ≤ π / 2) (h₁ : (1 - t) * Real.cos θ = (1 - t') * Real.cos θ')
    (h₂ : (1 - t / 2) * θ = (1 - t' / 2) * θ') : t = t' ∧ θ = θ' := by
  have hle : ∀ {t t' θ θ' : ℝ}, t ∈ Icc 0 1 → t' ∈ Icc 0 1 → |θ| ≤ π / 2 → |θ'| ≤ π / 2 →
      (1 - t) * Real.cos θ = (1 - t') * Real.cos θ' → (1 - t / 2) * θ = (1 - t' / 2) * θ' →
        t' ≤ t := by
    intro t t' θ θ' ht ht' hθ hθ' h₁ h₂
    by_contra hlt
    rw [not_le] at hlt
    have h3 : (1 - t / 2) * |θ| = (1 - t' / 2) * |θ'| := by
      have h4 := congrArg abs h₂
      rwa [abs_mul, abs_mul, abs_of_pos (a := 1 - t / 2) (by linarith [ht.2]),
        abs_of_pos (a := 1 - t' / 2) (by linarith [ht'.2])] at h4
    have h4 : |θ| ≤ |θ'| := by
      by_contra h5
      nlinarith [abs_nonneg θ, abs_nonneg θ', ht.1, ht.2, ht'.2]
    have h5 : Real.cos θ' ≤ Real.cos θ := by
      rw [← Real.cos_abs θ, ← Real.cos_abs θ']
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h4
    have h6 : 0 ≤ Real.cos θ' := Real.cos_nonneg_of_mem_Icc (abs_le.1 hθ')
    have h7 : Real.cos θ = 0 := by
      by_contra h8
      have h9 : 0 < Real.cos θ := lt_of_le_of_ne (h6.trans h5) (Ne.symm h8)
      nlinarith [ht'.2]
    have h8 : |θ| = π / 2 := by
      by_contra h9
      refine (Real.cos_pos_of_mem_Ioo (abs_lt.1 (lt_of_le_of_ne hθ h9))).ne' h7
    have h9 : |θ'| = π / 2 := le_antisymm hθ' (h8 ▸ h4)
    rw [h8, h9] at h3
    nlinarith [Real.pi_pos]
  have h3 : t = t' := le_antisymm (hle ht' ht hθ' hθ h₁.symm h₂.symm) (hle ht ht' hθ hθ' h₁ h₂)
  rw [h3] at h₂
  exact ⟨h3, mul_left_cancel₀ (show 0 < 1 - t' / 2 by linarith [ht'.2]).ne' h₂⟩

theorem abs_arg_le {x : SolidTorus} (hx : collarHeight x = 0) : |(x.2 : ℂ).arg| ≤ π / 2 :=
  Complex.abs_arg_le_pi_div_two_iff.2 (re_nonneg_of_collarHeight hx)

theorem norm_exp_mul {x : SolidTorus} (hx : collarHeight x = 0) (t : ℝ) :
    ‖(Real.exp (t * (x.2 : ℂ).re) : ℂ) * (x.1 : ℂ)‖ = Real.exp (-((1 - t) * (x.2 : ℂ).re)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    collarHeight_eq_zero_iff.1 hx, ← Real.exp_add]
  congr 1
  ring

/-- The arcs are pushed into the boundary, away from the core and towards the middle of the boundary
torus. -/
def push (q : {x | collarHeight x = 0} × unitInterval) : SolidTorus :=
  (⟨(Real.exp ((q.2 : ℝ) * (q.1.1.2 : ℂ).re) : ℂ) * (q.1.1.1 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_exp_mul q.1.2, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (sub_nonneg.2 q.2.2.2) (re_nonneg_of_collarHeight q.1.2)⟩,
    Circle.exp ((1 - (q.2 : ℝ) / 2) * (q.1.1.2 : ℂ).arg))

theorem continuous_push : Continuous push := by
  have h1 : Continuous fun x : {x | collarHeight x = 0} => (x.1.2 : ℂ).arg := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    refine ContinuousAt.comp (f := fun x : {x | collarHeight x = 0} => (x.1.2 : ℂ))
      (g := Complex.arg) (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 ?_)) (by fun_prop)
    refine (re_nonneg_of_collarHeight x.2).lt_or_eq.imp id fun h h' => ?_
    exact Circle.coe_ne_zero x.1.2 (Complex.ext h.symm h')
  have h2 : Continuous fun q : {x | collarHeight x = 0} × unitInterval => 1 - (q.2 : ℝ) / 2 := by
    fun_prop
  exact (Continuous.subtype_mk (by fun_prop) _).prodMk
    (Circle.exp.continuous.comp (h2.mul (h1.comp continuous_fst)))

theorem injective_push : Function.Injective push := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ h
  have hsmall : ∀ (x : {x | collarHeight x = 0}) (t : unitInterval),
      ((push (x, t)).2 : ℂ).arg = (1 - (t : ℝ) / 2) * (x.1.2 : ℂ).arg := fun x t => by
    have h1 := abs_le.1 (abs_arg_le x.2)
    have ht := t.2
    refine Circle.arg_exp ?_ ?_ <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  have h1 : (1 - (t : ℝ) / 2) * (x.1.2 : ℂ).arg = (1 - (t' : ℝ) / 2) * (x'.1.2 : ℂ).arg := by
    rw [← hsmall, ← hsmall, h]
  have h2 : (1 - (t : ℝ)) * Real.cos (x.1.2 : ℂ).arg =
      (1 - (t' : ℝ)) * Real.cos (x'.1.2 : ℂ).arg := by
    have h3 : ‖((push (x, t)).1 : ℂ)‖ = ‖((push (x', t')).1 : ℂ)‖ := by rw [h]
    have h4 := (norm_exp_mul x.2 t).symm.trans (h3.trans (norm_exp_mul x'.2 t'))
    rwa [Real.exp_eq_exp, neg_inj, re_eq_cos_arg, re_eq_cos_arg] at h4
  obtain ⟨ht, hθ⟩ := eq_of_cos_eq t.2 t'.2 (abs_arg_le x.2) (abs_arg_le x'.2) h2 h1
  have hu : x.1.2 = x'.1.2 := by rw [← Circle.exp_arg x.1.2, hθ, Circle.exp_arg]
  have hd : (Real.exp ((t : ℝ) * (x.1.2 : ℂ).re) : ℂ) * (x.1.1 : ℂ) =
      (Real.exp ((t' : ℝ) * (x'.1.2 : ℂ).re) : ℂ) * (x'.1.1 : ℂ) :=
    congrArg (fun y : SolidTorus => (y.1 : ℂ)) h
  rw [ht, hu] at hd
  exact Prod.ext (Subtype.ext (Prod.ext (Subtype.ext
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) hd)) hu)) (Subtype.ext ht)

/-- In the annulus `re d = 0`, a set of common points is parallel into the boundary. -/
theorem isBoundaryParallelRel_diameter {A : Set SolidTorus} (hA : A ⊆ commonPoints) :
    Manifold3.IsBoundaryParallelRel (M := {x | diameterHeight x = 0})
      {x | (x : SolidTorus) ∈ boundary 3 SolidTorus} {x | (x : SolidTorus) ∈ A} := by
  have : CompactSpace {x | collarHeight x = 0} := isCompact_iff_compactSpace.1
    (isClosed_eq collarHeight.continuous continuous_const).isCompact
  let j : {x : {x | diameterHeight x = 0} | (x : SolidTorus) ∈ A} → {x | collarHeight x = 0} :=
    fun x => ⟨x.1.1, (hA x.2).2⟩
  have hval : IsEmbedding fun x : {x : {x | diameterHeight x = 0} | (x : SolidTorus) ∈ A} =>
      (x : SolidTorus) := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hj : IsEmbedding j := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val hval
  have hre : ∀ q : {x : {x | diameterHeight x = 0} | (x : SolidTorus) ∈ A} × unitInterval,
      diameterHeight (push (j q.1, q.2)) = 0 := fun q => by
    show ((Real.exp _ : ℂ) * _).re = 0
    rw [Complex.re_ofReal_mul, show (q.1.1.1.1 : ℂ).re = 0 from q.1.1.2, mul_zero]
  have hemb := (continuous_push.isClosedEmbedding injective_push).isEmbedding.comp
    (hj.prodMap IsEmbedding.id)
  refine ⟨fun q => ⟨push (j q.1, q.2), hre q⟩, IsEmbedding.of_comp
    (Continuous.subtype_mk hemb.continuous _) continuous_subtype_val hemb, fun s => Subtype.ext ?_,
    fun s => ?_, fun s hs t => ?_⟩
  · refine Prod.ext (Subtype.ext ?_) ?_
    · show (Real.exp (0 * _) : ℂ) * _ = _
      rw [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
    · show Circle.exp ((1 - 0 / 2) * _) = _
      rw [zero_div, sub_zero, one_mul, Circle.exp_arg]
  · refine boundary_solidTorus.ge ((norm_exp_mul (hA s.2).2 1).trans ?_)
    rw [sub_self, zero_mul, neg_zero, Real.exp_zero]
  · have h1 : ‖(s.1.1.1 : ℂ)‖ = 1 := boundary_solidTorus.le hs
    have h2 : (s.1.1.2 : ℂ).re = 0 := by
      rwa [collarHeight_eq_zero_iff.1 (hA s.2).2, Real.exp_eq_one_iff, neg_eq_zero] at h1
    refine boundary_solidTorus.ge ((norm_exp_mul (hA s.2).2 t).trans ?_)
    rw [h2, mul_zero, neg_zero, Real.exp_zero]

theorem re_eq_zero_of_mem_boundary {x : SolidTorus} (hx : collarHeight x = 0)
    (hb : x ∈ boundary 3 SolidTorus) : (x.2 : ℂ).re = 0 := by
  have h1 : ‖(x.1 : ℂ)‖ = 1 := boundary_solidTorus.le hb
  rwa [collarHeight_eq_zero_iff.1 hx, Real.exp_eq_one_iff, neg_eq_zero] at h1

/-- An arc leads from a common point on the boundary to the opposite boundary circle of the annulus
near the boundary. -/
theorem exists_path {x : SolidTorus} (hx : x ∈ commonPoints) (hb : x ∈ boundary 3 SolidTorus) :
    ∃ γ : Path x (x.1, -x.2), ∀ t, γ t ∈ commonPoints := by
  have hxb : ‖(x.1 : ℂ)‖ = 1 := boundary_solidTorus.le hb
  have hre := re_eq_zero_of_mem_boundary hx.2 hb
  have hx0 : Real.cos (x.2 : ℂ).arg = 0 := (re_eq_cos_arg x.2).symm.trans hre
  let θ (t : unitInterval) : ℝ := (1 - 2 * (t : ℝ)) * (x.2 : ℂ).arg
  have hcos : ∀ t, 0 ≤ Real.cos (θ t) := fun t => Real.cos_nonneg_of_mem_Icc <| abs_le.1 <| by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_arg_le hx.2)
    rw [abs_le]
    constructor <;> linarith [t.2.1, t.2.2]
  have hnorm : ∀ t, ‖(Real.exp (-Real.cos (θ t)) : ℂ) * (x.1 : ℂ)‖ = Real.exp (-Real.cos (θ t)) :=
    fun t => by
      rw [norm_mul, hxb, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨{ toFun := fun t => (⟨(Real.exp (-Real.cos (θ t)) : ℂ) * (x.1 : ℂ), by
              rw [mem_closedBall_zero_iff, hnorm, Real.exp_le_one_iff, neg_nonpos]
              exact hcos t⟩, Circle.exp (θ t))
            continuous_toFun := by fun_prop
            source' := ?_
            target' := ?_ }, fun t => ⟨?_, collarHeight_eq_zero_iff.2 ((hnorm t).trans ?_)⟩⟩
  · refine Prod.ext (Subtype.ext ?_) ?_
    · show (Real.exp (-Real.cos ((1 - 2 * 0) * (x.2 : ℂ).arg)) : ℂ) * (x.1 : ℂ) = x.1
      rw [mul_zero, sub_zero, one_mul, hx0, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
    · show Circle.exp ((1 - 2 * 0) * (x.2 : ℂ).arg) = x.2
      rw [mul_zero, sub_zero, one_mul, Circle.exp_arg]
  · have h1 : (1 - 2 * 1) * (x.2 : ℂ).arg = -(x.2 : ℂ).arg := by ring
    refine Prod.ext (Subtype.ext ?_) (Circle.ext ?_)
    · show (Real.exp (-Real.cos ((1 - 2 * 1) * (x.2 : ℂ).arg)) : ℂ) * (x.1 : ℂ) = x.1
      rw [h1, Real.cos_neg, hx0, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
    · show (Circle.exp ((1 - 2 * 1) * (x.2 : ℂ).arg) : ℂ) = -(x.2 : ℂ)
      rw [h1, Circle.exp_neg, Circle.exp_arg, Circle.coe_inv_eq_conj]
      exact Complex.ext (by simp [hre]) (by simp)
  · show ((Real.exp _ : ℂ) * _).re = 0
    rw [Complex.re_ofReal_mul, show (x.1 : ℂ).re = 0 from hx.1, mul_zero]
  · show Real.exp (-Real.cos (θ t)) = Real.exp (-(Circle.exp (θ t) : ℂ).re)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem neg_mem_boundary {x : SolidTorus} (hb : x ∈ boundary 3 SolidTorus) :
    (x.1, -x.2) ∈ boundary 3 SolidTorus :=
  boundary_solidTorus.ge (show ‖(x.1 : ℂ)‖ = 1 from boundary_solidTorus.le hb)

/-- In the annulus near the boundary, the component of the common points at a boundary point is not
parallel into the boundary. -/
theorem not_isBoundaryParallelRel_collar {x : SolidTorus} (hx : x ∈ commonPoints)
    (hb : x ∈ boundary 3 SolidTorus) :
    ¬ Manifold3.IsBoundaryParallelRel (M := {x | collarHeight x = 0})
      {x | (x : SolidTorus) ∈ boundary 3 SolidTorus}
      {y | (y : SolidTorus) ∈ connectedComponentIn commonPoints x} := by
  intro h
  have him : (x.2 : ℂ).im ^ 2 = 1 := by
    have h1 := Complex.sq_norm (x.2 : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply, re_eq_zero_of_mem_boundary hx.2 hb] at h1
    linarith
  obtain ⟨γ, hγ⟩ := exists_path hx hb
  have hγA : ∀ t, γ t ∈ connectedComponentIn commonPoints x := fun t =>
    (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
      (range_subset_iff.2 hγ) (mem_range_self t)
  have hjoin : JoinedIn {y : {x | collarHeight x = 0} |
      (y : SolidTorus) ∈ connectedComponentIn commonPoints x} ⟨x, hx.2⟩
      ⟨(x.1, -x.2), γ.target ▸ (hγ 1).2⟩ :=
    ⟨{ toFun := fun t => ⟨γ t, (hγ t).2⟩
       continuous_toFun := by fun_prop
       source' := Subtype.ext γ.source
       target' := Subtype.ext γ.target }, hγA⟩
  obtain ⟨δ, hδ⟩ := h.joinedIn hjoin hb (neg_mem_boundary hb)
  -- along the boundary of the annulus the imaginary part cannot change its sign
  let f (t : unitInterval) : ℝ := ((δ t : SolidTorus).2 : ℂ).im * (x.2 : ℂ).im
  have hf : Continuous f := by fun_prop
  have h0 : f 0 = 1 := by
    show ((δ 0 : SolidTorus).2 : ℂ).im * (x.2 : ℂ).im = 1
    rw [δ.source, ← sq, him]
  have h1 : f 1 = -1 := by
    show ((δ 1 : SolidTorus).2 : ℂ).im * (x.2 : ℂ).im = -1
    rw [δ.target]
    show (-(x.2 : ℂ)).im * (x.2 : ℂ).im = -1
    rw [Complex.neg_im, neg_mul, ← sq, him]
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨1, by rw [h1]; norm_num⟩
    (⟨0, by rw [h0]; norm_num⟩ : ∃ t, (0 : ℝ) ≤ f t)
  have h3 := re_eq_zero_of_mem_boundary (δ t).2 (hδ t)
  have h4 : ((δ t : SolidTorus).2 : ℂ).im = 0 :=
    (mul_eq_zero.1 ht).resolve_right fun h5 => by rw [h5] at him; norm_num at him
  exact Circle.coe_ne_zero _ (Complex.ext h3 h4)

end Published5.SolidTorusLevels
