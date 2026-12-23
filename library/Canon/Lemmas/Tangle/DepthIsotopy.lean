/-
Straight-line isotopies between tangles: two tangles in one box whose convex combinations are all
embedded are fixed-end isotopic; tangles with the same plane projection and the same order of
depths over the double points.
-/
import Canon.Lemmas.Tangle.Isotopy
import Canon.Tangle.Diagram
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convex.Basic

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A convex combination of two points of the open box lies in the open box. -/
theorem combo_mem_openBox {w h s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ openBox w h) (hq : q ∈ openBox w h) : (1 - s) • p + s • q ∈ openBox w h := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
  have hs' : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
  have e : (1 - s) + s = 1 := by ring
  have hx := (convex_Ioo (0 : ℝ) w) (mem_Ioo.2 ⟨p1, p2⟩) (mem_Ioo.2 ⟨q1, q2⟩) hs' hs.1 e
  have hy := (convex_Ioo (-1 : ℝ) 1) (mem_Ioo.2 ⟨p3, p4⟩) (mem_Ioo.2 ⟨q3, q4⟩) hs' hs.1 e
  have hz := (convex_Ioo (0 : ℝ) h) (mem_Ioo.2 ⟨p5, p6⟩) (mem_Ioo.2 ⟨q5, q6⟩) hs' hs.1 e
  simp only [smul_eq_mul, mem_Ioo] at hx hy hz
  exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

/-- The velocity of a convex combination of two differentiable curves. -/
theorem deriv_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : ℝ → E} (s t : ℝ)
    (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t) :
    deriv (fun t => (1 - s) • A t + s • B t) t = (1 - s) • deriv A t + s • deriv B t :=
  ((hA.hasDerivAt.const_smul (1 - s)).add (hB.hasDerivAt.const_smul s)).deriv

/-- The tangle between two tangles `T` and `T'` of one box with the same end points: every
component is the convex combination, with weights `1 - s` and `s`, of the corresponding
components of `T` and `T'`, provided that these combinations have nonvanishing velocities and no
double points. -/
def interpolate (T T' : TangleB a c) (hw : T.width = T'.width) (hh : T.height = T'.height)
    (h0 : ∀ i, T'.arc i 0 = T.arc i 0) (h1 : ∀ i, T'.arc i 1 = T.arc i 1) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hda : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - s) • deriv (T.arc i) t + s • deriv (T'.arc i) t ≠ 0)
    (hdc : ∀ j t, (1 - s) • deriv (T.circle j) t + s • deriv (T'.circle j) t ≠ 0)
    (hia : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (1 - s) • T.arc i t + s • T'.arc i t = (1 - s) • T.arc i' t' + s • T'.arc i' t' →
        i = i' ∧ t = t')
    (hic : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      (1 - s) • T.circle j t + s • T'.circle j t =
        (1 - s) • T.circle j' t' + s • T'.circle j' t' → j = j' ∧ t = t')
    (hac : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t',
      (1 - s) • T.arc i t + s • T'.arc i t ≠ (1 - s) • T.circle j t' + s • T'.circle j t') :
    TangleB a c where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc := fun i t => (1 - s) • T.arc i t + s • T'.arc i t
  circle := fun j t => (1 - s) • T.circle j t + s • T'.circle j t
  arc_contDiff := fun i => ((T.arc_contDiff i).const_smul (1 - s)).add
    ((T'.arc_contDiff i).const_smul s)
  circle_contDiff := fun j => ((T.circle_contDiff j).const_smul (1 - s)).add
    ((T'.circle_contDiff j).const_smul s)
  circle_periodic := fun j t => by
    show (1 - s) • T.circle j (t + 1) + s • T'.circle j (t + 1) = _
    rw [T.circle_periodic j t, T'.circle_periodic j t]
  arc_deriv_ne_zero := fun i t ht => by
    rw [deriv_combo s t ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
      ((T'.arc_contDiff i).differentiable (by simp)).differentiableAt]
    exact hda i t ht
  circle_deriv_ne_zero := fun j t => by
    rw [deriv_combo s t ((T.circle_contDiff j).differentiable (by simp)).differentiableAt
      ((T'.circle_contDiff j).differentiable (by simp)).differentiableAt]
    exact hdc j t
  arc_injective := hia
  circle_injective := hic
  arc_ne_circle := hac
  arc_mem_openBox := fun i t ht =>
    combo_mem_openBox hs (T.arc_mem_openBox i t ht) (by
      rw [hw, hh]
      exact T'.arc_mem_openBox i t ht)
  circle_mem_openBox := fun j t =>
    combo_mem_openBox hs (T.circle_mem_openBox j t) (by
      rw [hw, hh]
      exact T'.circle_mem_openBox j t)
  arc_zero_mem := fun i => by
    show (1 - s) • T.arc i 0 + s • T'.arc i 0 ∈ _
    rw [h0 i, ← add_smul, sub_add_cancel, one_smul]
    exact T.arc_zero_mem i
  arc_one_mem := fun i => by
    show (1 - s) • T.arc i 1 + s • T'.arc i 1 ∈ _
    rw [h1 i, ← add_smul, sub_add_cancel, one_smul]
    exact T.arc_one_mem i

/-- **Straight-line family.** For two tangles in one box with the same end points such that every
convex combination of the two, component by component, is again embedded (the combined curves
have nonvanishing velocities and no double points), these combinations form a smooth family of
tangles with fixed end points that runs from the first tangle to the second. -/
theorem exists_family_of_segment {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (h0 : ∀ i, T'.arc i 0 = T.arc i 0)
    (h1 : ∀ i, T'.arc i 1 = T.arc i 1)
    (hda : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - s) • deriv (T.arc i) t + s • deriv (T'.arc i) t ≠ 0)
    (hdc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j t,
      (1 - s) • deriv (T.circle j) t + s • deriv (T'.circle j) t ≠ 0)
    (hia : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (1 - s) • T.arc i t + s • T'.arc i t = (1 - s) • T.arc i' t' + s • T'.arc i' t' →
        i = i' ∧ t = t')
    (hic : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      (1 - s) • T.circle j t + s • T'.circle j t =
        (1 - s) • T.circle j' t' + s • T'.circle j' t' → j = j' ∧ t = t')
    (hac : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t',
      (1 - s) • T.arc i t + s • T'.arc i t ≠ (1 - s) • T.circle j t' + s • T'.circle j t') :
    ∃ F : ℝ → TangleB a c, IsSmoothFamily F ∧ HasFixedEnds F ∧
      (∀ u, (F u).width = T.width ∧ (F u).height = T.height ∧ ∃ s ∈ Icc (0 : ℝ) 1,
        (∀ i t, (F u).arc i t = (1 - s) • T.arc i t + s • T'.arc i t) ∧
          ∀ j t, (F u).circle j t = (1 - s) • T.circle j t + s • T'.circle j t) ∧
      (∀ i t, (F 0).arc i t = T.arc i t) ∧ (∀ j t, (F 0).circle j t = T.circle j t) ∧
      (∀ i t, (F 1).arc i t = T'.arc i t) ∧ ∀ j t, (F 1).circle j t = T'.circle j t := by
  have hρ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨fun u => interpolate T T' hw hh h0 h1 (Real.smoothTransition u) (hρ u) (hda _ (hρ u))
    (hdc _ (hρ u)) (hia _ (hρ u)) (hic _ (hρ u)) (hac _ (hρ u)),
    ⟨fun u => rfl, fun u => rfl, fun i => ?_, fun j => ?_⟩, fun u i => ⟨?_, ?_⟩,
    fun u => ⟨rfl, rfl, Real.smoothTransition u, hρ u, fun i t => rfl, fun j t => rfl⟩,
    fun i t => ?_, fun j t => ?_, fun i t => ?_, fun j t => ?_⟩
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - Real.smoothTransition p.1) • T.arc i p.2 +
      Real.smoothTransition p.1 • T'.arc i p.2
    exact ((contDiff_const.sub (hσ.comp contDiff_fst)).smul
      ((T.arc_contDiff i).comp contDiff_snd)).add
      ((hσ.comp contDiff_fst).smul ((T'.arc_contDiff i).comp contDiff_snd))
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - Real.smoothTransition p.1) • T.circle j p.2 +
      Real.smoothTransition p.1 • T'.circle j p.2
    exact ((contDiff_const.sub (hσ.comp contDiff_fst)).smul
      ((T.circle_contDiff j).comp contDiff_snd)).add
      ((hσ.comp contDiff_fst).smul ((T'.circle_contDiff j).comp contDiff_snd))
  · show (1 - Real.smoothTransition u) • T.arc i 0 + Real.smoothTransition u • T'.arc i 0 =
      (1 - Real.smoothTransition 0) • T.arc i 0 + Real.smoothTransition 0 • T'.arc i 0
    rw [h0 i, ← add_smul, ← add_smul, sub_add_cancel, sub_add_cancel]
  · show (1 - Real.smoothTransition u) • T.arc i 1 + Real.smoothTransition u • T'.arc i 1 =
      (1 - Real.smoothTransition 0) • T.arc i 1 + Real.smoothTransition 0 • T'.arc i 1
    rw [h1 i, ← add_smul, ← add_smul, sub_add_cancel, sub_add_cancel]
  · show (1 - Real.smoothTransition 0) • T.arc i t + Real.smoothTransition 0 • T'.arc i t = _
    rw [Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
  · show (1 - Real.smoothTransition 0) • T.circle j t +
      Real.smoothTransition 0 • T'.circle j t = _
    rw [Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
  · show (1 - Real.smoothTransition 1) • T.arc i t + Real.smoothTransition 1 • T'.arc i t = _
    rw [Real.smoothTransition.one, sub_self, one_smul, zero_smul, zero_add]
  · show (1 - Real.smoothTransition 1) • T.circle j t +
      Real.smoothTransition 1 • T'.circle j t = _
    rw [Real.smoothTransition.one, sub_self, one_smul, zero_smul, zero_add]

/-- **Straight-line isotopy.** Two tangles in one box with the same end points are fixed-end
isotopic as soon as every convex combination of the two, component by component, is again
embedded: the combined curves have nonvanishing velocities and no double points. -/
theorem fixedEndIsotopic_of_segment {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (h0 : ∀ i, T'.arc i 0 = T.arc i 0)
    (h1 : ∀ i, T'.arc i 1 = T.arc i 1)
    (hda : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - s) • deriv (T.arc i) t + s • deriv (T'.arc i) t ≠ 0)
    (hdc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j t,
      (1 - s) • deriv (T.circle j) t + s • deriv (T'.circle j) t ≠ 0)
    (hia : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (1 - s) • T.arc i t + s • T'.arc i t = (1 - s) • T.arc i' t' + s • T'.arc i' t' →
        i = i' ∧ t = t')
    (hic : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      (1 - s) • T.circle j t + s • T'.circle j t =
        (1 - s) • T.circle j' t' + s • T'.circle j' t' → j = j' ∧ t = t')
    (hac : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t',
      (1 - s) • T.arc i t + s • T'.arc i t ≠ (1 - s) • T.circle j t' + s • T'.circle j t') :
    T.FixedEndIsotopic T' := by
  obtain ⟨F, hF, hfix, hu, a0, c0, a1, c1⟩ :=
    exists_family_of_segment hw hh h0 h1 hda hdc hia hic hac
  exact ⟨F, hF, hfix,
    isReparam_of_eqOn (hu 0).1.symm (hu 0).2.1.symm (fun i t _ => a0 i t) c0,
    isReparam_of_eqOn ((hu 1).1.trans hw) ((hu 1).2.1.trans hh) (fun i t _ => (a1 i t).symm)
      fun j t => (c1 j t).symm⟩

/-! ### Tangles with the same plane projection -/

/-- The projection to the `(x, z)`-plane of a combination of two points. -/
theorem proj_combo (u v : ℝ) (p q : ℝ × ℝ × ℝ) :
    proj (u • p + v • q) = u • proj p + v • proj q := rfl

/-- A convex combination of two points with the same plane projection has that projection. -/
theorem proj_combo_of_eq {s : ℝ} {p p' : ℝ × ℝ × ℝ} (h : proj p' = proj p) :
    proj ((1 - s) • p + s • p') = proj p := by
  rw [proj_combo, h, ← add_smul, sub_add_cancel, one_smul]

/-- The plane projection of the velocity of a curve is the velocity of its projection, coordinate
by coordinate. -/
theorem proj_deriv {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    proj (deriv γ t) = (deriv (fun t => (γ t).1) t, deriv (fun t => (γ t).2.2) t) := by
  have h := hγ.hasDerivAt
  have h1 : HasDerivAt (fun t => (γ t).1) (deriv γ t).1 t := h.fst
  have h2 : HasDerivAt (fun t => (γ t).2.2) (deriv γ t).2.2 t := h.snd.snd
  rw [h1.deriv, h2.deriv]
  rfl

/-- Two points over the same point of the plane have the same first coordinate. -/
theorem fst_eq_of_proj_eq {p q : ℝ × ℝ × ℝ} (h : proj p = proj q) : p.1 = q.1 := by
  show (proj p).1 = (proj q).1
  rw [h]

/-- Two points over the same point of the plane have the same height. -/
theorem snd_snd_eq_of_proj_eq {p q : ℝ × ℝ × ℝ} (h : proj p = proj q) : p.2.2 = q.2.2 := by
  show (proj p).2 = (proj q).2
  rw [h]

/-- Two points over the same point of the plane with the same depth are equal. -/
theorem eq_of_proj_eq_of_depth_eq {p q : ℝ × ℝ × ℝ} (h : proj p = proj q)
    (hy : p.2.1 = q.2.1) : p = q :=
  Prod.ext (fst_eq_of_proj_eq h) (Prod.ext hy (snd_snd_eq_of_proj_eq h))

/-- Let `p ≠ q` and `p' ≠ q'` be points with `p'` over the same point of the plane as `p` and
`q'` over the same point as `q`. If `p` and `q` are in the same order of depth as `p'` and `q'`
whenever they lie over one point, then the convex combinations of `p` with `p'` and of `q` with
`q'`, with the same weights, are distinct. -/
theorem combo_ne_of_depth {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p q p' q' : ℝ × ℝ × ℝ}
    (hpp : proj p' = proj p) (hqq : proj q' = proj q) (hne : p ≠ q) (hne' : p' ≠ q')
    (hord : proj p = proj q → (p.2.1 < q.2.1 ↔ p'.2.1 < q'.2.1)) :
    (1 - s) • p + s • p' ≠ (1 - s) • q + s • q' := by
  intro e
  have hproj : proj p = proj q := by
    have h := congrArg proj e
    rwa [proj_combo_of_eq hpp, proj_combo_of_eq hqq] at h
  have hy : (1 - s) * p.2.1 + s * p'.2.1 = (1 - s) * q.2.1 + s * q'.2.1 :=
    congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) e
  have hyne : p.2.1 ≠ q.2.1 := fun h => hne (eq_of_proj_eq_of_depth_eq hproj h)
  have hyne' : p'.2.1 ≠ q'.2.1 := fun h =>
    hne' (eq_of_proj_eq_of_depth_eq (hpp.trans (hproj.trans hqq.symm)) h)
  have key : ∀ x y x' y' : ℝ, x < y → x' < y' → (1 - s) * x + s * x' < (1 - s) * y + s * y' := by
    intro x y x' y' hxy hxy'
    rcases le_or_gt s (1 / 2) with h | h
    · have h1 := mul_pos (by linarith : (0 : ℝ) < 1 - s) (sub_pos.2 hxy)
      have h2 := mul_nonneg hs.1 (sub_pos.2 hxy').le
      nlinarith
    · have h1 := mul_pos (by linarith : (0 : ℝ) < s) (sub_pos.2 hxy')
      have h2 := mul_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s) (sub_pos.2 hxy).le
      nlinarith
  rcases lt_or_gt_of_ne hyne with h | h
  · exact (key _ _ _ _ h ((hord hproj).1 h)).ne hy
  · have h' : q'.2.1 < p'.2.1 := by
      rcases lt_or_gt_of_ne hyne' with h'' | h''
      · exact absurd ((hord hproj).2 h'') (not_lt.2 h.le)
      · exact h''
    exact (key _ _ _ _ h h').ne hy.symm

/-- Two arcs of tangles with the same projection to the `(x, z)`-plane at the parameters of
`[0, 1]` have the same projected velocities there. -/
theorem proj_deriv_arc_eq_of_proj_eq {T T' : TangleB a c} {i : Fin a}
    (hpa : ∀ t ∈ Icc (0 : ℝ) 1, proj (T'.arc i t) = proj (T.arc i t)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : proj (deriv (T'.arc i) t) = proj (deriv (T.arc i) t) := by
  have dT := ((T.arc_contDiff i).differentiable (by simp)).differentiableAt (x := t)
  have dT' := ((T'.arc_contDiff i).differentiable (by simp)).differentiableAt (x := t)
  rw [proj_deriv dT, proj_deriv dT']
  refine Prod.ext ?_ ?_
  · exact deriv_eq_of_eqOn_Icc ht dT'.fst dT.fst
      (fun u hu => fst_eq_of_proj_eq (hpa u hu))
  · exact deriv_eq_of_eqOn_Icc ht dT'.snd.snd dT.snd.snd
      (fun u hu => snd_snd_eq_of_proj_eq (hpa u hu))

/-- Two closed components of tangles with the same projection to the `(x, z)`-plane have the same
projected velocities. -/
theorem proj_deriv_circle_eq_of_proj_eq {T T' : TangleB a c} {j : Fin c}
    (hpc : ∀ t, proj (T'.circle j t) = proj (T.circle j t)) (t : ℝ) :
    proj (deriv (T'.circle j) t) = proj (deriv (T.circle j) t) := by
  have dT := ((T.circle_contDiff j).differentiable (by simp)).differentiableAt (x := t)
  have dT' := ((T'.circle_contDiff j).differentiable (by simp)).differentiableAt (x := t)
  rw [proj_deriv dT, proj_deriv dT']
  have e1 : (fun t => (T'.circle j t).1) = fun t => (T.circle j t).1 :=
    funext fun u => fst_eq_of_proj_eq (hpc u)
  have e2 : (fun t => (T'.circle j t).2.2) = fun t => (T.circle j t).2.2 :=
    funext fun u => snd_snd_eq_of_proj_eq (hpc u)
  rw [e1, e2]

/-- For two tangles in one box that have the same projection to the `(x, z)`-plane, parameter by
parameter, with nowhere vanishing projected velocities, and the same order of depths over every
double point of the projection, the straight lines from the depths of the first to those of the
second form a smooth family of tangles with fixed end points, all with the same projection,
parameter by parameter, that runs from the first tangle to the second. -/
theorem exists_family_of_proj_eq {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height)
    (hpa : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, proj (T'.arc i t) = proj (T.arc i t))
    (hpc : ∀ j t, proj (T'.circle j t) = proj (T.circle j t))
    (hva : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, proj (deriv (T.arc i) t) ≠ 0)
    (hvc : ∀ j t, proj (deriv (T.circle j) t) ≠ 0)
    (haa : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      proj (T.arc i t) = proj (T.arc i' t') →
        ((T.arc i t).2.1 < (T.arc i' t').2.1 ↔ (T'.arc i t).2.1 < (T'.arc i' t').2.1))
    (hcc : ∀ j j' t t', proj (T.circle j t) = proj (T.circle j' t') →
      ((T.circle j t).2.1 < (T.circle j' t').2.1 ↔
        (T'.circle j t).2.1 < (T'.circle j' t').2.1))
    (hac : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', proj (T.arc i t) = proj (T.circle j t') →
      ((T.arc i t).2.1 < (T.circle j t').2.1 ↔ (T'.arc i t).2.1 < (T'.circle j t').2.1)) :
    ∃ F : ℝ → TangleB a c, IsSmoothFamily F ∧ HasFixedEnds F ∧
      (∀ u, (F u).width = T.width ∧ (F u).height = T.height ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, proj ((F u).arc i t) = proj (T.arc i t)) ∧
          ∀ j t, proj ((F u).circle j t) = proj (T.circle j t)) ∧
      (∀ i t, (F 0).arc i t = T.arc i t) ∧ (∀ j t, (F 0).circle j t = T.circle j t) ∧
      (∀ i t, (F 1).arc i t = T'.arc i t) ∧ ∀ j t, (F 1).circle j t = T'.circle j t := by
  have hend : ∀ (i : Fin a) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → T.arc i t ∈ endLines T.width T.height →
      T'.arc i t ∈ endLines T'.width T'.height → T'.arc i t = T.arc i t := by
    intro i t ht hm hm'
    exact eq_of_proj_eq_of_depth_eq (hpa i t ht) (hm'.2.2.1.trans hm.2.2.1.symm)
  obtain ⟨F, hF, hfix, hu, a0, c0, a1, c1⟩ := exists_family_of_segment hw hh
    (fun i => hend i 0 (left_mem_Icc.2 zero_le_one) (T.arc_zero_mem i) (T'.arc_zero_mem i))
    (fun i => hend i 1 (right_mem_Icc.2 zero_le_one) (T.arc_one_mem i) (T'.arc_one_mem i))
    (fun s hs i t ht e => hva i t ht (by
      rw [← proj_combo_of_eq (s := s) (proj_deriv_arc_eq_of_proj_eq (hpa i) ht), e]
      rfl))
    (fun s hs j t e => hvc j t (by
      rw [← proj_combo_of_eq (s := s) (proj_deriv_circle_eq_of_proj_eq (hpc j) t), e]
      rfl))
    (fun s hs i i' t ht t' ht' e => by
      by_contra hne
      have hne1 : T.arc i t ≠ T.arc i' t' := fun h => hne (T.arc_injective i i' t ht t' ht' h)
      have hne2 : T'.arc i t ≠ T'.arc i' t' := fun h =>
        hne (T'.arc_injective i i' t ht t' ht' h)
      exact combo_ne_of_depth hs (hpa i t ht) (hpa i' t' ht') hne1 hne2 (haa i i' t ht t' ht') e)
    (fun s hs j j' t ht t' ht' e => by
      by_contra hne
      have hne1 : T.circle j t ≠ T.circle j' t' := fun h =>
        hne (T.circle_injective j j' t ht t' ht' h)
      have hne2 : T'.circle j t ≠ T'.circle j' t' := fun h =>
        hne (T'.circle_injective j j' t ht t' ht' h)
      exact combo_ne_of_depth hs (hpc j t) (hpc j' t') hne1 hne2 (hcc j j' t t') e)
    (fun s hs i j t ht t' e =>
      combo_ne_of_depth hs (hpa i t ht) (hpc j t') (T.arc_ne_circle i j t ht t')
        (T'.arc_ne_circle i j t ht t') (hac i j t ht t') e)
  refine ⟨F, hF, hfix, fun u => ?_, a0, c0, a1, c1⟩
  obtain ⟨h1, h2, s, -, ha, hc⟩ := hu u
  refine ⟨h1, h2, fun i t ht => ?_, fun j t => ?_⟩
  · rw [ha i t]
    exact proj_combo_of_eq (hpa i t ht)
  · rw [hc j t]
    exact proj_combo_of_eq (hpc j t)

/-! ### Tangles that differ over a convex region of the plane -/

/-- Two maps that are differentiable at a point `t` of `[0, 1]` and agree on `[0, 1]` near `t`
have the same derivative at `t`. -/
theorem deriv_eq_of_eqOn_Icc_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {t : ℝ} {U : Set ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hU : U ∈ nhds t)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (h : EqOn f g (Icc (0 : ℝ) 1 ∩ U)) : deriv f t = deriv g t := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ∩ U) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).inter hU
  rw [← hf.derivWithin hu, ← hg.derivWithin hu]
  exact derivWithin_congr h (h ⟨ht, mem_of_mem_nhds hU⟩)

/-- The depth of a combination, with weights of sum one, of two points of the same depth. -/
theorem depth_combo_of_eq {s : ℝ} {p p' : ℝ × ℝ × ℝ} (h : p'.2.1 = p.2.1) :
    ((1 - s) • p + s • p').2.1 = p.2.1 := by
  show (1 - s) * p.2.1 + s * p'.2.1 = p.2.1
  rw [h]
  ring

/-- A convex combination of two points that project into a convex set of the plane projects into
that set. -/
theorem proj_combo_mem {V : Set (ℝ × ℝ)} (hV : Convex ℝ V) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {p p' : ℝ × ℝ × ℝ} (hp : proj p ∈ V) (hp' : proj p' ∈ V) :
    proj ((1 - s) • p + s • p') ∈ V := by
  rw [proj_combo]
  exact hV hp hp' (by linarith [hs.2]) hs.1 (by ring)

/-- A combination, with weights of sum one, of a point with itself. -/
theorem combo_self {E : Type*} [AddCommGroup E] [Module ℝ E] (s : ℝ) (p : E) :
    (1 - s) • p + s • p = p := by
  rw [← add_smul, sub_add_cancel, one_smul]

end TangleB
