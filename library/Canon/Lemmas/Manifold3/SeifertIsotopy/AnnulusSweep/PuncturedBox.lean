/-
A punctured slab times a circle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.TubeChange

/-!
# A punctured slab times a circle

The slab of the complex numbers with imaginary part in `(-2, 1]`, times a circle and without the
core, has the group of the torus of radius one. The part off the upper half of the imaginary axis
is star shaped times the circle, and the meridian runs through the upper side of a rectangle.

## Main results

* `Manifold3.SeifertIsotopy.bijective_map_boxInclusion`
* `Manifold3.SeifertIsotopy.closure_boxClasses`
* `Manifold3.SeifertIsotopy.bijective_map_overlapCircle`
* `Manifold3.SeifertIsotopy.boxMeridian_homotopic`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology Metric FundamentalGroup NormalSurfaces.SeifertClass
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

/-- The slab times the circle. -/
def boxTorus : Set (ℂ × Circle) := {a | a.1.im ∈ Ioc (-2 : ℝ) 1}

/-- The slab times the circle without its core. -/
def puncturedBox : Set (ℂ × Circle) := {a | a.1.im ∈ Ioc (-2 : ℝ) 1 ∧ a.1 ≠ 0}

/-- The part off the upper half of the imaginary axis. -/
def overlapBox : Set (ℂ × Circle) :=
  {a | a.1.im ∈ Ioc (-2 : ℝ) 1 ∧ (a.1.re ≠ 0 ∨ a.1.im < 0)}

theorem puncturedBox_subset_boxTorus : puncturedBox ⊆ boxTorus := fun _ h => h.1

theorem overlapBox_subset_puncturedBox : overlapBox ⊆ puncturedBox :=
  fun a h => ⟨h.1, fun h0 => by simpa [h0] using h.2⟩

theorem puncturedBox_subset_puncturedTorus : puncturedBox ⊆ puncturedTorus := fun _ h => h.2

/-- The segment between two points of the slab stays in it. -/
theorem im_lineMap_mem {z w : ℂ} (hz : z.im ∈ Ioc (-2 : ℝ) 1) (hw : w.im ∈ Ioc (-2 : ℝ) 1)
    (t : I) : ((1 - (t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * w).im ∈ Ioc (-2 : ℝ) 1 := by
  have h := (convex_Ioc (-2 : ℝ) 1) hz hw (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
  simpa using h

/-- The torus of radius one in the box. -/
def boxTorusMap : C(Circle × Circle, puncturedBox) :=
  ⟨fun x => ⟨((x.1 : ℂ), x.2), by
    have h := (Complex.abs_im_le_norm (x.1 : ℂ)).trans_eq (Circle.norm_coe x.1)
    rw [abs_le] at h
    exact ⟨⟨by linarith [h.1], h.2⟩, Circle.coe_ne_zero x.1⟩⟩, by fun_prop⟩

/-- The inclusion of the box in the punctured solid torus. -/
def boxInclusion : C(puncturedBox, puncturedTorus) :=
  ContinuousMap.inclusion puncturedBox_subset_puncturedTorus

/-- **The box has the group of the punctured solid torus.** -/
theorem bijective_map_boxInclusion (a : puncturedBox) :
    Bijective (FundamentalGroup.map boxInclusion a) := by
  let r : C(puncturedTorus, puncturedBox) := boxTorusMap.comp toTorus
  have hr : (boxInclusion.comp r).Homotopic (ContinuousMap.id puncturedTorus) :=
    torusMap_comp_toTorus_homotopic
  have hr' : (r.comp boxInclusion).Homotopic (ContinuousMap.id puncturedBox) := by
    have hpos : ∀ (t : I) (a : puncturedBox), 0 < (1 - (t : ℝ)) * ‖a.1.1‖⁻¹ + t := fun t a => by
      have hh : 0 < ‖a.1.1‖⁻¹ := inv_pos.2 (norm_pos_iff.2 a.2.2)
      rcases t.2.1.eq_or_lt with h | h
      · simpa [← h] using hh
      · nlinarith [t.2.2]
    have hcoe : ∀ a : puncturedBox,
        ((r (boxInclusion a)).1.1 : ℂ) = ((‖a.1.1‖⁻¹ : ℝ) : ℂ) * a.1.1 := fun a => by
      show (Circle.unitVector a.1.1 a.2.2 : ℂ) = _
      exact (Circle.coe_unitVector _ _).trans (by rw [Complex.ofReal_inv, div_eq_inv_mul])
    have hmem : ∀ x : I × puncturedBox,
        ((((1 - (x.1 : ℝ)) * ‖x.2.1.1‖⁻¹ + x.1 : ℝ) : ℂ) * x.2.1.1, x.2.1.2) ∈ puncturedBox :=
      fun x => by
      refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos x.1 x.2).ne') x.2.2.2⟩
      have h := im_lineMap_mem (r (boxInclusion x.2)).2.1 x.2.2.1 x.1
      rw [hcoe] at h
      show ((((1 - (x.1 : ℝ)) * ‖x.2.1.1‖⁻¹ + x.1 : ℝ) : ℂ) * x.2.1.1).im ∈ Ioc (-2 : ℝ) 1
      convert h using 2
      push_cast
      ring
    refine ⟨{ toFun := fun x => ⟨_, hmem x⟩
              continuous_toFun := ?_
              map_zero_left := fun a => Subtype.ext ?_
              map_one_left := fun a => Subtype.ext ?_ }⟩
    · have hn : Continuous fun x : I × puncturedBox => ‖x.2.1.1‖⁻¹ :=
        (continuous_norm.comp (by fun_prop)).inv₀ fun x => norm_ne_zero_iff.2 x.2.2.2
      fun_prop
    · refine Prod.ext ?_ rfl
      exact Eq.trans (by simp) (hcoe a).symm
    · simp
  refine ⟨map_injective_of_homotopic_id hr' a, fun y => ?_⟩
  have h := bijective_map_of_homotopic_id hr (boxInclusion a)
  rw [show (FundamentalGroup.map (boxInclusion.comp r) (boxInclusion a) : _ → _) =
    FundamentalGroup.map boxInclusion (r (boxInclusion a)) ∘
      FundamentalGroup.map r (boxInclusion a) from funext fun p => map_comp_apply _ _ _ p] at h
  have h' := bijective_map_of_homotopic_id hr' a
  rw [show (FundamentalGroup.map (r.comp boxInclusion) a : _ → _) =
    FundamentalGroup.map r (boxInclusion a) ∘ FundamentalGroup.map boxInclusion a from
      funext fun p => map_comp_apply _ _ _ p] at h'
  obtain ⟨x, hx⟩ := h'.2 (FundamentalGroup.map r _ y)
  exact ⟨x, h.1.of_comp hx⟩

/-- The base point of the box. -/
def boxBase : puncturedBox := boxTorusMap (1, 1)

/-- The torus carries the group of the box. -/
theorem bijective_map_boxTorusMap :
    Bijective (FundamentalGroup.map boxTorusMap (1, 1)) := by
  have h := bijective_map_of_homotopic_id torusMap_comp_toTorus_homotopic (torusMap (1, 1))
  rw [show (FundamentalGroup.map (torusMap.comp toTorus) (torusMap (1, 1)) : _ → _) =
    FundamentalGroup.map torusMap (toTorus (torusMap (1, 1))) ∘
      FundamentalGroup.map toTorus (torusMap (1, 1)) from
        funext fun p => map_comp_apply _ _ _ p] at h
  have hs : Bijective (FundamentalGroup.map torusMap (toTorus (torusMap (1, 1)))) :=
    (Bijective.of_comp_iff _ (bijective_map_toTorus _)).1 h
  rw [show toTorus (torusMap (1, 1)) = ((1 : Circle), (1 : Circle)) from
    congrArg (fun f : C(Circle × Circle, Circle × Circle) => f (1, 1)) toTorus_comp_torusMap] at hs
  rw [show (FundamentalGroup.map torusMap ((1 : Circle), (1 : Circle)) : _ → _) =
    FundamentalGroup.map boxInclusion boxBase ∘ FundamentalGroup.map boxTorusMap (1, 1) from
      funext fun p => map_comp_apply boxInclusion boxTorusMap _ p] at hs
  exact (Bijective.of_comp_iff' (bijective_map_boxInclusion _) _).1 hs

/-- The class of the meridian of the box. -/
def boxMeridian : FundamentalGroup puncturedBox boxBase :=
  FundamentalGroup.map boxTorusMap (1, 1) (torusClass (1, 1) 1 0)

/-- The class of the longitude of the box. -/
def boxLongitude : FundamentalGroup puncturedBox boxBase :=
  FundamentalGroup.map boxTorusMap (1, 1) (torusClass (1, 1) 0 1)

/-- **Meridian and longitude generate.** -/
theorem closure_boxClasses : Subgroup.closure {boxMeridian, boxLongitude} = ⊤ := by
  have h := range_eq_closure_torusClass (FundamentalGroup.map boxTorusMap (1, 1))
    (a := 1) (β := 0) (p := 0) (α := 1) (by norm_num)
  rw [MonoidHom.range_eq_top.2 bijective_map_boxTorusMap.2] at h
  exact h.symm

/-- The circle at the base point of the part off the half axis. -/
def overlapCircle : C(Circle, overlapBox) :=
  ⟨fun v => ⟨(1, v), ⟨⟨by norm_num, by norm_num⟩, Or.inl (by norm_num)⟩⟩, by fun_prop⟩

/-- Points of the part off the half axis join `-i` inside it. -/
theorem lineMap_mem_overlapBox {z : ℂ} {v : Circle} (h : (z, v) ∈ overlapBox) (t : I) :
    ((1 - (t : ℝ) : ℂ) * (-Complex.I) + ((t : ℝ) : ℂ) * z, v) ∈ overlapBox := by
  refine ⟨im_lineMap_mem (by norm_num) h.1 t, ?_⟩
  rcases t.2.1.eq_or_lt with ht | ht
  · right
    simp [← ht]
  rcases h.2 with hre | him
  · left
    simpa using And.intro (fun h : t = 0 => ht.ne' (by simp [h])) hre
  · right
    have h1 : (t : ℝ) * z.im < 0 := mul_neg_of_pos_of_neg ht him
    have h2 := t.2.2
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re, Complex.I_im,
      Complex.I_re, Complex.sub_im, Complex.sub_re, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linarith

/-- Off the half axis the box is a thickened circle. -/
theorem isPathConnected_overlapBox : IsPathConnected overlapBox := by
  have h0 : ∀ v : Circle, ((-Complex.I, v) : ℂ × Circle) ∈ overlapBox := fun v =>
    ⟨⟨by norm_num, by norm_num⟩, Or.inr (by norm_num)⟩
  refine ⟨(-Complex.I, 1), h0 1, fun {a} ha => ?_⟩
  refine JoinedIn.trans (y := (-Complex.I, a.2)) ?_ ?_
  · have : PathConnectedSpace Circle := inferInstance
    refine ⟨(PathConnectedSpace.somePath (1 : Circle) a.2).map
      (f := fun v => ((-Complex.I, v) : ℂ × Circle)) (by fun_prop), fun t => h0 _⟩
  · refine ⟨⟨⟨fun t => ((1 - (t : ℝ) : ℂ) * (-Complex.I) + ((t : ℝ) : ℂ) * a.1, a.2),
      by fun_prop⟩, by simp, by simp⟩, fun t => lineMap_mem_overlapBox ha t⟩

/-- The box without its core is path connected. -/
theorem isPathConnected_puncturedBox : IsPathConnected puncturedBox := by
  obtain ⟨b, hb, hb'⟩ := isPathConnected_overlapBox
  refine ⟨b, overlapBox_subset_puncturedBox hb, fun {a} ha => ?_⟩
  by_cases hre : a.1.re = 0
  · refine ((hb' (y := (a.1 + 1, a.2)) ⟨by simpa using ha.1, Or.inl (by simp [hre])⟩).mono
      overlapBox_subset_puncturedBox).trans (JoinedIn.symm ?_)
    refine ⟨⟨⟨fun t => (a.1 + ((t : ℝ) : ℂ), a.2), by fun_prop⟩, by simp, by simp⟩, fun t =>
      ⟨by simpa using ha.1, fun e => ha.2 ?_⟩⟩
    have ht : (t : ℝ) = 0 := by simpa [hre] using congrArg Complex.re e
    simpa [ht] using e
  · exact (hb' ⟨ha.1, Or.inl hre⟩).mono overlapBox_subset_puncturedBox

/-- **The circle carries the group off the half axis.** -/
theorem bijective_map_overlapCircle (v : Circle) :
    Bijective (FundamentalGroup.map overlapCircle v) := by
  let p : C(overlapBox, Circle) := ⟨fun a => a.1.2, by fun_prop⟩
  have hp : p.comp overlapCircle = ContinuousMap.id Circle := rfl
  let j : C(overlapBox, overlapBox) :=
    ⟨fun a => ⟨(-Complex.I, a.1.2), ⟨by norm_num, by norm_num⟩, Or.inr (by norm_num)⟩, by fun_prop⟩
  have h1 : j.Homotopic (ContinuousMap.id overlapBox) :=
    ⟨{ toFun := fun x => ⟨_, lineMap_mem_overlapBox x.2.2 x.1⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun a => Subtype.ext (by simp [j])
       map_one_left := fun a => Subtype.ext (by simp) }⟩
  have h2 : j.Homotopic (overlapCircle.comp p) :=
    ⟨{ toFun := fun x => ⟨_, lineMap_mem_overlapBox (z := 1) (v := x.2.1.2)
          (overlapCircle x.2.1.2).2 x.1⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun a => Subtype.ext (by simp [j])
       map_one_left := fun a => Subtype.ext (by simp [overlapCircle, p]) }⟩
  refine ⟨map_injective_of_homotopic_id (by rw [hp]) v, fun y => ?_⟩
  have h := bijective_map_of_homotopic_id (h2.symm.trans h1) (overlapCircle v)
  rw [show (FundamentalGroup.map (overlapCircle.comp p) (overlapCircle v) : _ → _) =
    FundamentalGroup.map overlapCircle (p (overlapCircle v)) ∘
      FundamentalGroup.map p (overlapCircle v) from funext fun q => map_comp_apply _ _ _ q] at h
  obtain ⟨x, hx⟩ := h.2 y
  exact ⟨_, hx⟩

/-- A segment in the box. -/
def boxSegment {z w : ℂ} (hz : (z, (1 : Circle)) ∈ puncturedBox)
    (hw : (w, (1 : Circle)) ∈ puncturedBox)
    (h0 : ∀ t : I, (1 - (t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * w ≠ 0) :
    Path (⟨_, hz⟩ : puncturedBox) ⟨_, hw⟩ where
  toFun t := ⟨((1 - (t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * w, 1), im_lineMap_mem hz.1 hw.1 t, h0 t⟩
  continuous_toFun := by fun_prop
  source' := by ext <;> simp
  target' := by ext <;> simp

theorem boxSegment_apply {z w : ℂ} {hz : (z, (1 : Circle)) ∈ puncturedBox}
    {hw : (w, (1 : Circle)) ∈ puncturedBox}
    {h0 : ∀ t : I, (1 - (t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * w ≠ 0} (t : I) :
    (boxSegment hz hw h0 t : ℂ × Circle) = ((1 - (t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * w, 1) :=
  rfl

/-- The left end of the upper half of the meridian. -/
def boxLeft : puncturedBox :=
  ⟨(-1, 1), ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩⟩

/-- **The meridian runs over the top of a rectangle and back below.** -/
theorem boxMeridian_homotopic :
    ∃ (a b : puncturedBox) (v₁ : Path boxBase a) (top : Path a b) (v₂ : Path b boxLeft)
      (low : Path boxLeft boxBase),
      (∀ t, 0 < (v₁ t : ℂ × Circle).1.re) ∧
      (∀ t, (top t : ℂ × Circle).1.im = 1 ∧ (top t : ℂ × Circle).2 = 1) ∧
      (∀ t, (v₂ t : ℂ × Circle).1.re < 0) ∧
      (∀ t, (low t : ℂ × Circle) ∈ overlapBox) ∧
      (a : ℂ × Circle) = (1 + Complex.I, 1) ∧ (b : ℂ × Circle) = (-1 + Complex.I, 1) ∧
      boxMeridian =
        fromPath (Path.Homotopic.Quotient.mk ((v₁.trans (top.trans v₂)).trans low)) := by
  let c : C(ℝ, ℂ) := ⟨fun s => Complex.exp ((s : ℂ) * Complex.I), by fun_prop⟩
  have hc : ∀ s, ((c s, (1 : Circle)) : ℂ × Circle) ∈ puncturedBox := fun s => by
    refine ⟨?_, Complex.exp_ne_zero _⟩
    show (Complex.exp ((s : ℂ) * Complex.I)).im ∈ Ioc (-2 : ℝ) 1
    rw [Complex.exp_ofReal_mul_I_im]
    exact ⟨by linarith [Real.neg_one_le_sin s], Real.sin_le_one s⟩
  have hm : ∀ z : ℂ, z.im ∈ Ioc (-2 : ℝ) 1 → z ≠ 0 →
      ((z, (1 : Circle)) : ℂ × Circle) ∈ puncturedBox :=
    fun z h h' => ⟨h, h'⟩
  have ha : (((1 + Complex.I), (1 : Circle)) : ℂ × Circle) ∈ puncturedBox :=
    hm _ (by norm_num) fun h => by simpa using congrArg Complex.im h
  have hb : (((-1 + Complex.I), (1 : Circle)) : ℂ × Circle) ∈ puncturedBox :=
    hm _ (by norm_num) fun h => by simpa using congrArg Complex.im h
  let v₁' := boxSegment (z := 1) (w := 1 + Complex.I) (hm _ (by norm_num) one_ne_zero) ha
    fun t h => by simpa using congrArg Complex.re h
  let top := boxSegment ha hb fun t h => by simpa using congrArg Complex.im h
  let v₂' := boxSegment (w := -1) hb (hm _ (by norm_num) (by norm_num))
    fun t h => by
      have h1 := congrArg Complex.re h
      simp at h1
      linarith [t.2.1]
  have hbase : boxBase = (⟨(1, 1), hm _ (by norm_num) one_ne_zero⟩ : puncturedBox) :=
    Subtype.ext (by simp [boxBase, boxTorusMap])
  let v₁ := v₁'.cast hbase rfl
  let v₂ : Path (⟨_, hb⟩ : puncturedBox) boxLeft := v₂'.cast rfl (Subtype.ext rfl)
  let low : Path boxLeft boxBase :=
    { toFun := fun t => ⟨(c (Real.pi * (1 + t)), 1), hc _⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [c, boxLeft, Complex.exp_pi_mul_I])
      target' := Subtype.ext (by
        show ((c (Real.pi * (1 + (1 : I))), (1 : Circle)) : ℂ × Circle) = _
        rw [show Real.pi * (1 + ((1 : I) : ℝ)) = 2 * Real.pi by norm_num; ring]
        simp [c, boxBase, boxTorusMap, Complex.exp_two_pi_mul_I]) }
  refine ⟨⟨_, ha⟩, ⟨_, hb⟩, v₁, top, v₂, low, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
    rfl, rfl, ?_⟩
  · show 0 < (v₁' t : ℂ × Circle).1.re
    simp [v₁', boxSegment_apply]
  · simp [top, boxSegment_apply]
  · show (((1 - (t : ℝ) : ℂ) * (-1 + Complex.I) + ((t : ℝ) : ℂ) * (-1))).re < 0
    simp
  · refine ⟨(hc _).1, ?_⟩
    show (Complex.exp (((Real.pi * (1 + (t : ℝ)) : ℝ) : ℂ) * Complex.I)).re ≠ 0 ∨
      (Complex.exp (((Real.pi * (1 + (t : ℝ)) : ℝ) : ℂ) * Complex.I)).im < 0
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rcases eq_or_ne (t : ℝ) 0 with h | h
    · left; simp [h]
    rcases eq_or_ne (t : ℝ) 1 with h' | h'
    · left
      rw [show Real.pi * (1 + (t : ℝ)) = 2 * Real.pi by rw [h']; ring]
      simp
    right
    rw [show Real.pi * (1 + (t : ℝ)) = Real.pi * t + Real.pi by ring, Real.sin_add_pi, neg_lt_zero]
    have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 h.symm
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 h'
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
      (by nlinarith [Real.pi_pos])
  -- the homotopy
  rw [boxMeridian, ← mk_slopePath]
  set R := (v₁.trans (top.trans v₂)).trans low
  refine congrArg fromPath (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.of_forall_eq
    (p' := ((slopePath ((1 : Circle), (1 : Circle)) 1 0).map boxTorusMap.continuous)) (fun t => rfl)
    (q' := R) (fun t => rfl) ?_))
  have hl : ∀ t : I, (((slopePath ((1 : Circle), (1 : Circle)) 1 0).map boxTorusMap.continuous t :
      puncturedBox) : ℂ × Circle) = (c (2 * Real.pi * t), 1) := fun t => by
    refine Prod.ext ?_ ?_
    · show ((((1 : Circle) * Circle.exp (2 * Real.pi * (t : ℝ)) ^ (1 : ℤ) : Circle)) : ℂ) = _
      simp [c, Circle.coe_exp]
    · show (1 : Circle) * Circle.exp (2 * Real.pi * (t : ℝ)) ^ (0 : ℤ) = 1
      simp
  have hR : ∀ t : I, (R t : ℂ × Circle).2 = 1 ∧
      ((t : ℝ) ≤ 1 / 2 → 0 ≤ (R t : ℂ × Circle).1.im) ∧
      (1 / 2 < (t : ℝ) → (R t : ℂ × Circle).1 = c (2 * Real.pi * t)) := by
    intro t
    have him : ∀ y ∈ range (v₁.trans (top.trans v₂)), 0 ≤ (y : ℂ × Circle).1.im ∧
        (y : ℂ × Circle).2 = 1 := by
      rw [Path.trans_range, Path.trans_range]
      rintro y (⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩)
      · refine ⟨?_, rfl⟩
        show 0 ≤ ((1 - (u : ℝ) : ℂ) * 1 + ((u : ℝ) : ℂ) * (1 + Complex.I)).im
        simpa using u.2.1
      · exact ⟨by simp [top, boxSegment_apply], rfl⟩
      · refine ⟨?_, rfl⟩
        show 0 ≤ ((1 - (u : ℝ) : ℂ) * (-1 + Complex.I) + ((u : ℝ) : ℂ) * (-1)).im
        simpa using u.2.2
    rcases le_or_gt (t : ℝ) (1 / 2) with h1 | h1
    · have hm : R t ∈ range (v₁.trans (top.trans v₂)) :=
        ⟨_, (by rw [Path.trans_apply, dif_pos h1] : R t = _).symm⟩
      exact ⟨(him _ hm).2, fun _ => (him _ hm).1, fun h => absurd h1 (not_le.2 h)⟩
    · have e : (R t : ℂ × Circle) = (c (Real.pi * (1 + (2 * (t : ℝ) - 1))), 1) := by
        rw [Path.trans_apply, dif_neg (not_le.2 h1)]
        rfl
      refine ⟨congrArg Prod.snd e, fun h => absurd h (not_le.2 h1), fun _ => ?_⟩
      rw [e]
      show c (Real.pi * (1 + (2 * (t : ℝ) - 1))) = _
      congr 1
      ring
  have hne : ∀ (s t : I), (1 - (s : ℝ) : ℂ) * c (2 * Real.pi * t) +
      ((s : ℝ) : ℂ) * (R t : ℂ × Circle).1 ≠ 0 := by
    intro s t
    rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · intro h
      rcases s.2.2.eq_or_lt with hs | hs
      · exact (R t).2.2 (by simpa [hs] using h)
      have him := congrArg Complex.im h
      have h2 := (hR t).2.1 ht
      simp only [c, ContinuousMap.coe_mk, Complex.add_im, Complex.mul_im, Complex.sub_im,
        Complex.sub_re, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, Complex.zero_im, sub_zero, zero_mul, add_zero] at him
      have hsin : 0 ≤ Real.sin (2 * Real.pi * t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by have := t.2.1; positivity)
          (by nlinarith [Real.pi_pos])
      have hm1 : 0 ≤ (s : ℝ) * (R t : ℂ × Circle).1.im := mul_nonneg s.2.1 h2
      have hz : Real.sin (2 * Real.pi * t) = 0 := by
        by_contra hz
        have := mul_pos (sub_pos.2 hs) (lt_of_le_of_ne hsin (Ne.symm hz))
        linarith
      -- at both ends the two paths agree
      have hends : (t : ℝ) = 0 ∨ (t : ℝ) = 1 / 2 := by
        by_contra hh
        push Not at hh
        have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm hh.1)
        have h1 : (t : ℝ) < 1 / 2 := lt_of_le_of_ne ht hh.2
        exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne' hz
      have hagree : (R t : ℂ × Circle).1 = c (2 * Real.pi * t) := by
        rcases hends with e | e
        · have e0 : t = 0 := Subtype.ext e
          subst e0
          rw [R.source]
          simp [c, boxBase, boxTorusMap]
        · have e1 : R t = boxLeft := by
            rw [Path.trans_apply, dif_pos e.le]
            refine (congrArg _ (Subtype.ext ?_)).trans (v₁.trans (top.trans v₂)).target
            show 2 * (t : ℝ) = ((1 : I) : ℝ)
            rw [e]
            norm_num
          rw [e1, e]
          rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring]
          simp [c, boxLeft, Complex.exp_pi_mul_I]
      rw [hagree, ← add_mul, sub_add_cancel, one_mul] at h
      exact Complex.exp_ne_zero _ h
    · rw [(hR t).2.2 ht, ← add_mul, sub_add_cancel, one_mul]
      exact Complex.exp_ne_zero _
  refine ⟨{ toFun := fun x => ⟨((1 - (x.1 : ℝ) : ℂ) * c (2 * Real.pi * x.2) +
        ((x.1 : ℝ) : ℂ) * (R x.2 : ℂ × Circle).1, 1),
          im_lineMap_mem (hc _).1 (R x.2).2.1 x.1, hne x.1 x.2⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun t => Subtype.ext (Eq.trans (by simp) (hl t).symm)
            map_one_left := fun t => Subtype.ext (Prod.ext (by simp) (hR t).1.symm)
            prop' := fun s t ht => Subtype.ext ?_ }⟩
  show ((1 - (s : ℝ) : ℂ) * c (2 * Real.pi * t) + ((s : ℝ) : ℂ) * (R t : ℂ × Circle).1,
    (1 : Circle)) = _
  rw [show ((slopePath ((1 : Circle), (1 : Circle)) 1 0).map
    boxTorusMap.continuous).toContinuousMap t
    = (slopePath ((1 : Circle), (1 : Circle)) 1 0).map boxTorusMap.continuous t from rfl, hl]
  refine Prod.ext ?_ rfl
  have hagree : (R t : ℂ × Circle).1 = c (2 * Real.pi * t) := by
    rcases ht with rfl | rfl
    · rw [R.source]; simp [c, boxBase, boxTorusMap]
    · exact (hR 1).2.2 (by norm_num)
  show (1 - (s : ℝ) : ℂ) * c (2 * Real.pi * t) + ((s : ℝ) : ℂ) * (R t : ℂ × Circle).1 = _
  rw [hagree, ← add_mul, sub_add_cancel, one_mul]

end Manifold3.SeifertIsotopy

end
