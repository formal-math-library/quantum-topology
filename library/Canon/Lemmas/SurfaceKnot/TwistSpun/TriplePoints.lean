/-
The triple points of a model of the twist-spun trefoil.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.ColouringEquiv
import Canon.Lemmas.SurfaceKnot.TwistSpun.TriplePlane

/-!
# The triple points of a model

A model has eight triple points, one for each of the planes of `tripleAngle`.  For the sign `1` the
four at even turns are negative and the four at odd turns positive, and for `-1` the other way.

## Main results

* `SurfaceKnot.TwistSpun.IsModel.bijective_tripleAt`: there are eight;
* `SurfaceKnot.TwistSpun.IsModel.sign_tripleAt`: their signs;
* `SurfaceKnot.TwistSpun.IsModel.toNumber_colour_tripleAt`: their colours.
-/

noncomputable section

open Real Set
open scoped Manifold ContDiff RealInnerProductSpace Quandles

namespace SurfaceKnot.TwistSpun

/-- The point of the sphere at the given position in the plane of a triple point. -/
def triplePointAt (l : Bool) (m : Fin 4) (a : Fin 3) : S2 :=
  sheetPoint (tripleAngle l m, tripleRoots l (tripleOrder l m a))

theorem abs_tripleRoots_lt (l : Bool) (i : Fin 3) : |tripleRoots l i| < 2 :=
  abs_lt.2 ((isPlane_tripleRoots l).mem_Icc i)

theorem isBelow_tripleRoots (l : Bool) (m : Fin 4) {a b : Fin 3} (hab : a < b) :
    IsBelow (tripleAngle l m) (tripleRoots l (tripleOrder l m a))
      (tripleRoots l (tripleOrder l m b)) :=
  ((isPlane_tripleRoots l).isBelow_iff_planeBelow (tripleAngle_sub_chordAngle l m) _ _).2
    ((planeBelow_tripleOrder l m a b).trans (decide_eq_true hab))

namespace IsModel

variable {L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} {ε : ℝ}

theorem mem_overPoints_triplePointAt (h : IsModel L ε) (l : Bool) (m : Fin 4) {a b : Fin 3}
    (hab : a < b) : triplePointAt l m b ∈ L.overPoints (triplePointAt l m a) :=
  (h.mem_overPoints_iff (by linarith [abs_tripleRoots_lt l (tripleOrder l m a)])).2
    ⟨_, isBelow_tripleRoots l m hab, rfl⟩

theorem eq_triplePointAt_of_shadow_eq (h : IsModel L ε) (l : Bool) (m : Fin 4) {d : S2}
    (hd : L.shadow d = L.shadow (triplePointAt l m 0)) : ∃ a, d = triplePointAt l m a := by
  have h2 := abs_tripleRoots_lt l (tripleOrder l m 0)
  obtain ⟨u, -, rfl, hX, -⟩ := h.exists_of_shadow_eq (by linarith) hd
  rcases eq_or_of_trefoilX_eq hX with rfl | ⟨-, -, hc⟩
  · exact ⟨0, rfl⟩
  · obtain ⟨i, rfl⟩ := exists_mem_tripleRoots (hc.trans (cubic_tripleRoots l _))
    obtain ⟨a, rfl⟩ := exists_tripleOrder_eq l m i
    exact ⟨a, rfl⟩

/-- The triple point in a plane. -/
def tripleAt (h : IsModel L ε) (p : Bool × Fin 4) : L.TriplePoint where
  bottom := triplePointAt p.1 p.2 0
  middle := triplePointAt p.1 p.2 1
  top := triplePointAt p.1 p.2 2
  middle_mem := h.mem_overPoints_triplePointAt p.1 p.2 (by decide)
  top_mem := h.mem_overPoints_triplePointAt p.1 p.2 (by decide)
  eq_or d hd := by
    obtain ⟨a, rfl⟩ := h.eq_triplePointAt_of_shadow_eq p.1 p.2 hd
    fin_cases a
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

/-- **The triple points of a model.** -/
theorem bijective_tripleAt (h : IsModel L ε) : Function.Bijective h.tripleAt := by
  constructor
  · rintro ⟨l, m⟩ ⟨l', m'⟩ he
    have hb : triplePointAt l m 0 = triplePointAt l' m' 0 := congrArg TriplePoint.bottom he
    have h1 := abs_tripleRoots_lt l (tripleOrder l m 0)
    have h2 := abs_tripleRoots_lt l' (tripleOrder l' m' 0)
    obtain ⟨ht, k, hk⟩ := (sheetPoint_eq_iff (by simp only; linarith) (by simp only; linarith)).1 hb
    simp only at ht hk
    have hl : l = l' := by
      have := congrArg cubic ht
      rw [cubic_tripleRoots, cubic_tripleRoots] at this
      cases l <;> cases l' <;> first | rfl | norm_num at this
    subst hl
    simp only [tripleAngle] at hk
    have : ((m : ℕ) : ℤ) = (m' : ℕ) + 4 * k := by
      have e : ((m : ℕ) : ℝ) * π = (((m' : ℕ) : ℝ) + 4 * k) * π := by linarith
      exact_mod_cast mul_right_cancel₀ pi_ne_zero e
    exact Prod.ext rfl (Fin.ext (show (m : ℕ) = (m' : ℕ) by omega))
  · intro τ
    obtain ⟨φ, t, -, ht, -, hb⟩ := h.exists_of_mem_underPoints (a := τ.bottom)
      ⟨_, τ.middle_mem⟩
    obtain ⟨w, hw, hm⟩ := (h.mem_overPoints_iff (φ := φ) (t := t) (by linarith)).1
      (hb ▸ τ.middle_mem)
    have hw2 : |w| ≤ 2 :=
      (chord_of_turnedY_eq (fun e => lt_irrefl _ (e ▸ hw.2.2)) hw.1 hw.2.1).2.1
    obtain ⟨v, hv, htop⟩ := (h.mem_overPoints_iff (φ := φ) (t := w) (by linarith)).1
      (hm ▸ τ.top_mem)
    obtain ⟨l, m, k, hk, rfl, rfl, rfl⟩ := exists_triple_of_isBelow hw hv
    have key : ∀ a, triplePointAt l m a = sheetPoint (φ, tripleRoots l (tripleOrder l m a)) :=
      fun a => by
        have := abs_tripleRoots_lt l (tripleOrder l m a)
        exact (sheetPoint_eq_iff (by simp only; linarith) (by simp only; linarith)).2
          ⟨rfl, -k, by rw [hk]; push_cast; ring⟩
    exact ⟨(l, m), TriplePoint.ext ((key 0).trans hb) ((key 1).trans hm.symm)
      ((key 2).trans htop.symm)⟩

/-- The signs of the triple points. -/
theorem sign_tripleAt (h : IsModel L ε) {pos : Bool} (hε : ε = if pos then 1 else -1)
    (l : Bool) (m : Fin 4) :
    (h.tripleAt (l, m)).sign = if pos = decide (Even (m : ℕ)) then -1 else 1 := by
  set φ := tripleAngle l m with hφ
  set C : ℝ := if l then 1 else -1 with hC
  set u : Fin 3 → ℝ := fun i => tripleRoots l (tripleOrder l m (Fin.rev i)) with hu
  have hle : ∀ i, |u i| ≤ 2 := fun i => (abs_tripleRoots_lt _ _).le
  have hn : ∀ i, ∃ c > 0, L.normal (sheetPoint (φ, u i)) = (c * ε) • sheetNormal (φ, u i) :=
    fun i => h.exists_normal (q := (φ, u i)) (by simp only; linarith [hle i])
  choose c hc e using hn
  have hρ : ∀ i, spinRadius (φ, u i) = spinRadius (φ, u 2) := fun i => by
    have hY : turnedY φ (u i) = turnedY φ (u 2) := by
      fin_cases i
      · exact ((isBelow_tripleRoots l m (show (0 : Fin 3) < 2 by decide)).2.1).symm
      · exact ((isBelow_tripleRoots l m (show (0 : Fin 3) < 1 by decide)).2.1).symm
      · rfl
    simp only [spinRadius, hY]
  have hdet : (Matrix.of ![⇑(L.normal (h.tripleAt (l, m)).top),
      ⇑(L.normal (h.tripleAt (l, m)).middle), ⇑(L.normal (h.tripleAt (l, m)).bottom)]).det =
      (c 0 * c 1 * c 2 * (spinRadius (φ, u 2) ^ 2 / (2048 * 128 * 65536)) * cos φ ^ 2 * 324) *
        ((if pos then 1 else -1) * (C * ((u 1 - u 0) * (u 2 - u 0) * (u 2 - u 1)))) := by
    have hM : (Matrix.of ![⇑(L.normal (h.tripleAt (l, m)).top),
        ⇑(L.normal (h.tripleAt (l, m)).middle), ⇑(L.normal (h.tripleAt (l, m)).bottom)]) =
        Matrix.of fun i j => (c i * ε) * (Matrix.of fun i => ⇑(sheetNormal (φ, u i))) i j := by
      ext i j
      fin_cases i
      · simpa [tripleAt, triplePointAt, u, hφ] using congrArg (fun x : E3 => x j) (e 0)
      · simpa [tripleAt, triplePointAt, u, hφ] using congrArg (fun x : E3 => x j) (e 1)
      · simpa [tripleAt, triplePointAt, u, hφ] using congrArg (fun x : E3 => x j) (e 2)
    have hε3 : ε ^ 3 = if pos then 1 else -1 := by subst hε; cases pos <;> norm_num
    rw [hM, Matrix.det_mul_column, det_sheetNormal u hρ,
      det_triple u hle (fun i => cubic_tripleRoots l _) (by cases l <;> norm_num)
        (sin_tripleAngle l m), Fin.prod_univ_three, ← hε3]
    ring
  have hcos : cos φ ≠ 0 := fun e0 => by
    have := sin_sq_add_cos_sq φ
    rw [sin_tripleAngle l m, e0] at this
    norm_num at this
  have hK : 0 < c 0 * c 1 * c 2 * (spinRadius (φ, u 2) ^ 2 / (2048 * 128 * 65536)) *
      cos φ ^ 2 * 324 := by
    have := spinRadius_pos (φ, u 2)
    have := hc 0; have := hc 1; have := hc 2
    positivity
  obtain ⟨he1, he2⟩ := tripleDiff_sign l m
  have hu' : u 0 = tripleRoots l (tripleOrder l m 2) ∧ u 1 = tripleRoots l (tripleOrder l m 1) ∧
      u 2 = tripleRoots l (tripleOrder l m 0) := ⟨rfl, rfl, rfl⟩
  rw [← hu'.1, ← hu'.2.1, ← hu'.2.2] at he1 he2
  rw [TriplePoint.sign, hdet]
  by_cases hm : Even (m : ℕ)
  · have := he1 hm
    cases pos
    · rw [sign_pos (mul_pos hK (by simp only [hC, Bool.false_eq_true, if_false]; linarith)), decide_eq_true hm]
      simp
    · rw [sign_neg (mul_neg_of_pos_of_neg hK (by simp only [hC, if_true]; linarith)), decide_eq_true hm]
      simp
  · have := he2 hm
    cases pos
    · rw [sign_neg (mul_neg_of_pos_of_neg hK (by simp only [hC, Bool.false_eq_true, if_false]; linarith)), decide_eq_false hm]
      simp
    · rw [sign_pos (mul_pos hK (by simp only [hC, if_true]; linarith)), decide_eq_false hm]
      simp

/-- The colours at the triple points. -/
theorem toNumber_colour_tripleAt (h : IsModel L ε) {pos : Bool} (hε : ε = if pos then 1 else -1)
    (p : ZMod 3 × ZMod 3) (l : Bool) (m : Fin 4) (a : Fin 3) :
    toNumber ((h.colouringEquiv.symm p).colour (triplePointAt l m a)) =
      p.1 + p.2 * planeSide pos l (tripleTurns l m) (tripleOrder l m a) := by
  rw [triplePointAt, h.toNumber_colour_colouringEquiv_symm p
    (by simp only; linarith [abs_tripleRoots_lt l (tripleOrder l m a)]),
    (isPlane_tripleRoots l).sideShift_eq_planeSide (tripleAngle_sub_chordAngle l m) hε
      (flag_tripleRoots l)]

end IsModel

end SurfaceKnot.TwistSpun
