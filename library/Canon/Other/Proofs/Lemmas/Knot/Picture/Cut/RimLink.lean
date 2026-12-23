import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Runs
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Rims as components

Round circles of the picture whose meetings with a link are listed are drawn above the link, each
run anticlockwise as one further component. The new link is in general position when the old one
is, and along a rim the double points are the listed ones, in their order.

## Main definitions

* `Canon.Link.RimData`, `Canon.Link.RimData.link`: the circles and the link with rims.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.Link

variable {L : Link}

/-- Finitely many round circles, apart from one another, with the numbered ends of the link over
each, and a height above these ends. -/
structure RimData (L : Link) (ι : Type) where
  /-- The centres. -/
  centre : ι → ℝ × ℝ
  /-- The radii. -/
  radius : ι → ℝ
  /-- The numbers of ends. -/
  size : ι → ℕ
  /-- The ends. -/
  ends : ∀ a, Fin (size a) → PictureEnd
  /-- The height of the rims. -/
  height : ℝ
  radius_pos : ∀ a, 0 < radius a
  isRimList : ∀ a, L.IsRimList (centre a) (radius a) (ends a)
  apart : ∀ a b (P : ℝ × ℝ), (P.1 - (centre a).1) ^ 2 + (P.2 - (centre a).2) ^ 2 = radius a ^ 2 →
    (P.1 - (centre b).1) ^ 2 + (P.2 - (centre b).2) ^ 2 = radius b ^ 2 → a = b
  height_lt : ∀ a j, (ends a j).1 2 < height

namespace RimData

variable {ι : Type} (C : L.RimData ι)

/-- The point of a rim at a parameter. -/
def rimCurve (a : ι) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(C.centre a).1 + C.radius a * cos (2 * π * t), (C.centre a).2 + C.radius a * sin (2 * π * t),
    C.height]

lemma rimCurve_on_circle (a : ι) (t : ℝ) :
    (C.rimCurve a t 0 - (C.centre a).1) ^ 2 + (C.rimCurve a t 1 - (C.centre a).2) ^ 2 =
      C.radius a ^ 2 := by
  simp only [rimCurve, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination C.radius a ^ 2 * cos_sq_add_sin_sq (2 * π * t)

lemma hasDerivAt_rimShadow (a : ι) (t : ℝ) :
    HasDerivAt (fun t => (C.rimCurve a t 0, C.rimCurve a t 1))
      (-(2 * π * C.radius a * sin (2 * π * t)), 2 * π * C.radius a * cos (2 * π * t)) t := by
  have h : HasDerivAt (fun t => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact ((((h.cos).const_mul (C.radius a)).const_add (C.centre a).1).congr_deriv (by ring)).prodMk
    ((((h.sin).const_mul (C.radius a)).const_add (C.centre a).2).congr_deriv (by ring))

lemma exists_int_of_rimShadow_eq {a : ι} {s t : ℝ}
    (h : (C.rimCurve a s 0, C.rimCurve a s 1) = (C.rimCurve a t 0, C.rimCurve a t 1)) :
    ∃ k : ℤ, t = s + k := by
  simp only [rimCurve, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq,
    add_right_inj, mul_right_inj' (C.radius_pos a).ne'] at h
  have hangle : ((2 * π * t : ℝ) : Real.Angle) = ↑(2 * π * s) :=
    Real.Angle.cos_sin_inj h.1.symm h.2.symm
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hangle
  exact ⟨k, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩

/-- The rim does not meet the link. -/
lemma rimCurve_ne_curve (a : ι) (t : ℝ) (i : Fin L.numComponents) (s : ℝ) :
    C.rimCurve a t ≠ L.curve i s := fun h => by
  have hc := C.rimCurve_on_circle a t
  rw [h] at hc
  obtain ⟨j, hj⟩ := (C.isRimList a).2.1 i s hc
  have := C.height_lt a j
  rw [hj, ← h] at this
  simp [rimCurve] at this

variable [Fintype ι]

/-- The components of the link with rims. -/
def compEquiv (_ : L.RimData ι) :
    Fin L.numComponents ⊕ ι ≃ Fin (L.numComponents + Fintype.card ι) :=
  ((Equiv.refl _).sumCongr (Fintype.equivFin ι)).trans finSumFinEquiv

/-- The link with the rims as further components. -/
def link : Link where
  numComponents := L.numComponents + Fintype.card ι
  curve c := Sum.elim L.curve C.rimCurve (C.compEquiv.symm c)
  smooth c := by
    rcases C.compEquiv.symm c with i | a
    · exact L.smooth i
    · refine contDiff_euclidean.2 fun j => ?_
      fin_cases j <;> simp [rimCurve] <;> fun_prop
  periodic c t := by
    rcases C.compEquiv.symm c with i | a
    · exact L.periodic i t
    · simp [rimCurve, mul_add, cos_add_two_pi, sin_add_two_pi]
  deriv_ne_zero c t := by
    rcases C.compEquiv.symm c with i | a
    · exact L.deriv_ne_zero i t
    · intro h
      have hd : Differentiable ℝ (C.rimCurve a) := differentiable_euclidean.2 fun j => by
        fin_cases j <;> simp [rimCurve] <;> fun_prop
      have h' := (hd t).hasDerivAt
      simp only [Sum.elim_inr] at h
      rw [h] at h'
      have hj := fun j : Fin 3 =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t h'
      have h0 := ((hj 0).prodMk (hj 1)).unique (C.hasDerivAt_rimShadow a t)
      have hr : 2 * π * C.radius a ≠ 0 := mul_ne_zero two_pi_pos.ne' (C.radius_pos a).ne'
      simp only [map_zero, Prod.mk.injEq, zero_eq_neg, mul_eq_zero, hr, false_or] at h0
      have hcs := cos_sq_add_sin_sq (2 * π * t)
      have hcos := (mul_eq_zero.1 h0.2.symm).resolve_left hr
      simp [h0.1, hcos] at hcs
  eq_imp c c' s t h := by
    obtain ⟨x, rfl⟩ := C.compEquiv.surjective c
    obtain ⟨y, rfl⟩ := C.compEquiv.surjective c'
    simp only [Equiv.symm_apply_apply] at h
    rcases x with i | a <;> rcases y with j | b <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · obtain ⟨rfl, k, hk⟩ := L.eq_imp i j s t h
      exact ⟨rfl, k, hk⟩
    · exact absurd h.symm (C.rimCurve_ne_curve b t i s)
    · exact absurd h (C.rimCurve_ne_curve a s j t)
    · obtain rfl : a = b := C.apart a b (C.rimCurve a s 0, C.rimCurve a s 1)
        (C.rimCurve_on_circle a s) (by rw [h]; exact C.rimCurve_on_circle b t)
      exact ⟨rfl, C.exists_int_of_rimShadow_eq (by rw [h])⟩

/-- An old component in the link with rims. -/
def inner (i : Fin L.numComponents) : Fin C.link.numComponents := C.compEquiv (.inl i)

/-- A rim as a component. -/
def rim (a : ι) : Fin C.link.numComponents := C.compEquiv (.inr a)

lemma cases_component (c : Fin C.link.numComponents) :
    (∃ i, C.inner i = c) ∨ ∃ a, C.rim a = c := by
  obtain ⟨i | a, rfl⟩ := C.compEquiv.surjective c
  exacts [.inl ⟨i, rfl⟩, .inr ⟨a, rfl⟩]

@[simp] lemma curve_inner (i : Fin L.numComponents) : C.link.curve (C.inner i) = L.curve i := by
  simp [link, inner]

@[simp] lemma curve_rim (a : ι) : C.link.curve (C.rim a) = C.rimCurve a := by
  simp [link, rim]

@[simp] lemma shadow_inner (i : Fin L.numComponents) :
    C.link.shadow (C.inner i) = L.shadow i := by
  funext t
  simp [Link.shadow]

lemma shadow_rim (a : ι) :
    C.link.shadow (C.rim a) = fun t => (C.rimCurve a t 0, C.rimCurve a t 1) := by
  funext t
  simp [Link.shadow]

lemma sameParam_inner_iff {i j : Fin L.numComponents} {s t : ℝ} :
    SameParam (C.inner i, s) (C.inner j, t) ↔ SameParam (i, s) (j, t) :=
  and_congr_left' (C.compEquiv.injective.eq_iff.trans Sum.inl_injective.eq_iff)

/-- A point of the link with its shadow on a rim is one of the ends there. -/
lemma exists_end_of_meet {a : ι} {u : ℝ} {i : Fin L.numComponents} {s : ℝ}
    (h : C.link.shadow (C.rim a) u = L.shadow i s) :
    ∃ j, (C.ends a j).1 = L.curve i s := by
  refine (C.isRimList a).2.1 i s ?_
  rw [← h, C.shadow_rim]
  exact C.rimCurve_on_circle a u

/-- Two points of the link over one point of a rim are one. -/
lemma eq_of_meet {a : ι} {u : ℝ} {i i' : Fin L.numComponents} {s s' : ℝ}
    (h : C.link.shadow (C.rim a) u = L.shadow i s)
    (h' : C.link.shadow (C.rim a) u = L.shadow i' s') : SameParam (i, s) (i', s') := by
  obtain ⟨j, hj⟩ := C.exists_end_of_meet h
  obtain ⟨j', hj'⟩ := C.exists_end_of_meet h'
  have hjj : j = j' := (C.isRimList a).injective_shadow (C.radius_pos a) (by
    simp only [hj, hj']
    exact h.symm.trans h')
  subst hjj
  exact L.eq_imp _ _ _ _ (hj.symm.trans hj')

lemma rim_eq_of_meet {a b : ι} {u w : ℝ}
    (h : C.link.shadow (C.rim a) u = C.link.shadow (C.rim b) w) :
    SameParam (C.rim a, u) (C.rim b, w) := by
  rw [C.shadow_rim, C.shadow_rim] at h
  dsimp only at h
  obtain rfl : a = b := C.apart a b (C.rimCurve a u 0, C.rimCurve a u 1)
    (C.rimCurve_on_circle a u) (by rw [h]; exact C.rimCurve_on_circle b w)
  exact ⟨rfl, C.exists_int_of_rimShadow_eq h⟩

/-- The cross product of the rim and a strand below it is negative exactly when the strand
leaves the disc. -/
lemma planeCross_rim {a : ι} {u : ℝ} {i : Fin L.numComponents} {s : ℝ}
    (h : C.link.shadow (C.rim a) u = L.shadow i s) :
    planeCross (deriv (C.link.shadow (C.rim a)) u) (deriv (L.shadow i) s) =
      -(2 * π) * L.radialSpeed (C.centre a) i s := by
  rw [C.shadow_rim, (C.hasDerivAt_rimShadow a u).deriv, planeCross, radialSpeed, ← h,
    C.shadow_rim]
  simp only [rimCurve, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

omit [Fintype ι] in
/-- The speed away from the centre at an end has the sign of its flag and is not zero. -/
lemma radialSpeed_of_eq {a : ι} {j : Fin (C.size a)} {i : Fin L.numComponents} {s : ℝ}
    (h : (C.ends a j).1 = L.curve i s) :
    L.radialSpeed (C.centre a) i s ≠ 0 ∧
      ((C.ends a j).2 = true ↔ 0 < L.radialSpeed (C.centre a) i s) := by
  obtain ⟨i', s', hc, hne, hflag⟩ := (C.isRimList a).1 j
  obtain ⟨rfl, k, rfl⟩ := L.eq_imp _ _ _ _ (hc.trans h)
  have : L.radialSpeed (C.centre a) i' (s' + k) = L.radialSpeed (C.centre a) i' s' := by
    simp [radialSpeed, L.shadow_add_int, L.deriv_shadow_add_int]
  rw [this]
  exact ⟨hne, hflag⟩

/-- The link with rims is in general position. -/
theorem isGeneric (hL : L.IsGeneric) : C.link.IsGeneric := by
  refine ⟨fun c t => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hne hpq => ?_⟩
  · rcases C.cases_component c with ⟨i, rfl⟩ | ⟨a, rfl⟩
    · rw [C.shadow_inner]
      exact hL.immersed i t
    · rw [C.shadow_rim, (C.hasDerivAt_rimShadow a t).deriv]
      have hr : 2 * π * C.radius a ≠ 0 := mul_ne_zero two_pi_pos.ne' (C.radius_pos a).ne'
      intro h
      simp only [Prod.mk_eq_zero, neg_eq_zero, mul_eq_zero, hr, false_or] at h
      nlinarith [cos_sq_add_sin_sq (2 * π * t)]
  · suffices SameParam p q ∨ SameParam p r ∨ SameParam q r by
      rcases this with h | h | h
      exacts [.inl (C.link.eq_of_sameParam_of_mem hp hq h),
        .inr (.inl (C.link.eq_of_sameParam_of_mem hp hr h)),
        .inr (.inr (C.link.eq_of_sameParam_of_mem hq hr h))]
    obtain ⟨cp, sp⟩ := p
    obtain ⟨cq, sq⟩ := q
    obtain ⟨cr, sr⟩ := r
    have hqr := hpq.symm.trans hpr
    rcases C.cases_component cp with ⟨i, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases C.cases_component cq with ⟨j, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases C.cases_component cr with ⟨k, rfl⟩ | ⟨e, rfl⟩ <;>
      simp only [shadow_inner] at hpq hpr hqr
    · simpa only [C.sameParam_inner_iff] using
        hL.sameParam_or (p := (i, sp)) (q := (j, sq)) (r := (k, sr)) hpq hpr
    · exact .inl (C.sameParam_inner_iff.2 (C.eq_of_meet hpr.symm hqr.symm))
    · exact .inr (.inl (C.sameParam_inner_iff.2 (C.eq_of_meet hpq.symm hqr)))
    · exact .inr (.inr (C.rim_eq_of_meet hqr))
    · exact .inr (.inr (C.sameParam_inner_iff.2 (C.eq_of_meet hpq hpr)))
    · exact .inr (.inl (C.rim_eq_of_meet hpr))
    · exact .inl (C.rim_eq_of_meet hpq)
    · exact .inl (C.rim_eq_of_meet hpq)
  · obtain ⟨cp, sp⟩ := p
    obtain ⟨cq, sq⟩ := q
    have hcross : ∀ {a i u s}, C.link.shadow (C.rim a) u = L.shadow i s →
        planeCross (deriv (C.link.shadow (C.rim a)) u) (deriv (L.shadow i) s) ≠ 0 := by
      intro a i u s h
      rw [C.planeCross_rim h]
      obtain ⟨j, hj⟩ := C.exists_end_of_meet h
      exact mul_ne_zero (neg_ne_zero.2 two_pi_pos.ne') (C.radialSpeed_of_eq hj).1
    have hswap : ∀ u v : ℝ × ℝ, planeCross u v = -planeCross v u := fun u v => by
      simp [planeCross]; ring
    rcases C.cases_component cp with ⟨i, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases C.cases_component cq with ⟨j, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [shadow_inner] at hpq ⊢
    · exact hL.transverse (i, sp) (j, sq) hp hq
        (fun h => hne (by simp only [Prod.mk.injEq] at h; rw [h.1, h.2])) hpq
    · rw [hswap]
      exact neg_ne_zero.2 (hcross hpq.symm)
    · exact hcross hpq
    · exact absurd (C.link.eq_of_sameParam_of_mem hp hq (C.rim_eq_of_meet hpq)) hne

/-- A double point on a rim lies at the angle of an end. -/
theorem exists_angle_of_isDoublePoint {a : ι} {u : ℝ} (h : C.link.IsDoublePoint (C.rim a, u))
    {θ : Fin (C.size a) → ℝ}
    (hθ : ∀ j, ((C.ends a j).1 0, (C.ends a j).1 1) =
      ((C.centre a).1 + C.radius a * cos (θ j), (C.centre a).2 + C.radius a * sin (θ j))) :
    ∃ j, ∃ n : ℤ, 2 * π * u = θ j + n * (2 * π) := by
  obtain ⟨⟨c, w⟩, -, hne, hq⟩ := h
  rcases C.cases_component c with ⟨i, rfl⟩ | ⟨b, rfl⟩
  · rw [C.shadow_inner] at hq
    obtain ⟨j, hj⟩ := C.exists_end_of_meet hq.symm
    refine ⟨j, ?_⟩
    have h' := hθ j
    rw [hj, show (L.curve i w 0, L.curve i w 1) = L.shadow i w from rfl, hq, C.shadow_rim] at h'
    simp only [rimCurve, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq,
      add_right_inj, mul_right_inj' (C.radius_pos a).ne'] at h'
    obtain ⟨n, hn⟩ :=
      Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h'.1 h'.2)
    exact ⟨n, by linarith⟩
  · exact absurd (C.rim_eq_of_meet hq) hne

end RimData

end Canon.Link
