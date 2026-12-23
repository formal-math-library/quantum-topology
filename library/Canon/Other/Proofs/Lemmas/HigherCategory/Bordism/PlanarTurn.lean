import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BandClamp
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarProfile
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Turns of the plane of two times

A turn gives a new time as a function of two planar times, an angle and a weight. Its change of
times clamps the lower times to the bands, takes the new time in the first planar direction and
forgets the later times; its linear maps turn the plane by the angle, corrected by the weight to
the differential of the new time.

## Main definitions

* `Canon.Bordism.PlanarTurn`: turns.
* `Canon.Bordism.PlanarTurn.timeMap`: the change of times of a turn.
* `Canon.Bordism.PlanarTurn.turnEquiv`: the turn of vectors.
* `Canon.Bordism.PlanarTurn.IsTurnOn`: the conditions on a turn over a grid.
-/

open CategoryTheory Set Real
open scoped ContDiff

noncomputable section

namespace Canon.Bordism

variable {j r l : ℕ} {k : Fin (r + 2 + j) → ℕ}

/-- The two planar times, with the parameter. -/
def planarPair (x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex l) :
    (ℝ × ℝ) × TopologicalSimplex l :=
  ((x.1 (planarFst j r), x.1 (planarSnd j r)), x.2)

theorem continuous_planarPair : Continuous (planarPair (j := j) (r := r) (l := l)) := by
  unfold planarPair
  fun_prop

/-- A turn of the plane of two times: a new time, an angle and a weight. -/
@[ext]
structure PlanarTurn (j r l : ℕ) where
  /-- The new time. -/
  time : (ℝ × ℝ) × TopologicalSimplex l → ℝ
  /-- The angle. -/
  angle : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex l → ℝ
  /-- The weight of the differential of the new time. -/
  weight : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex l → ℝ
  smooth : IsSmoothAlongFibres time univ
  mem_Ioo : ∀ y, time y ∈ Ioo 0 1
  continuous_angle : Continuous angle
  continuous_weight : Continuous weight

namespace PlanarTurn

variable (T : PlanarTurn j r l) (x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex l)

/-- The change of times of a turn. -/
def timeMap : Fin (r + 2 + j) → ℝ := fun i ↦
  if (i : ℕ) < j then bandClamp (x.1 i)
  else if (i : ℕ) = j then T.time (planarPair x) else 1 / 2

/-- The slope of the new time along the first planar direction. -/
def slopeFst : ℝ := fibreDeriv T.time (planarPair x) (1, 0)

/-- The slope of the new time along the second planar direction. -/
def slopeSnd : ℝ := fibreDeriv T.time (planarPair x) (0, 1)

/-- The first entry of the matrix of a turn. -/
def entryFst : ℝ := (1 - T.weight x) * cos (T.angle x) + T.weight x * T.slopeFst x

/-- The second entry of the matrix of a turn. -/
def entrySnd : ℝ := (1 - T.weight x) * sin (T.angle x) + T.weight x * T.slopeSnd x

/-- The determinant of the matrix of a turn. -/
def det : ℝ := T.entryFst x * cos (T.angle x) + T.entrySnd x * sin (T.angle x)

theorem det_eq : T.det x =
    (1 - T.weight x) + T.weight x * (cos (T.angle x) * T.slopeFst x +
      sin (T.angle x) * T.slopeSnd x) := by
  linear_combination (norm := (simp only [det, entryFst, entrySnd]; ring))
    (1 - T.weight x) * sin_sq_add_cos_sq (T.angle x)

variable {T x}

theorem timeMap_of_lt {i : Fin (r + 2 + j)} (h : (i : ℕ) < j) :
    T.timeMap x i = bandClamp (x.1 i) := if_pos h

theorem timeMap_planarFst : T.timeMap x (planarFst j r) = T.time (planarPair x) := by
  simp [timeMap, planarFst]

theorem timeMap_of_gt {i : Fin (r + 2 + j)} (h : j < (i : ℕ)) : T.timeMap x i = 1 / 2 := by
  simp [timeMap, h.ne', h.not_gt]

theorem timeMap_mem_Ioo (i : Fin (r + 2 + j)) : T.timeMap x i ∈ Ioo (0 : ℝ) 1 := by
  unfold timeMap
  split_ifs
  · exact bandClamp_mem_Ioo _
  · exact T.mem_Ioo _
  · norm_num

theorem isSmoothAlongFibres_timeMap : IsSmoothAlongFibres T.timeMap univ := by
  refine IsSmoothAlongFibres.pi (f := fun i x ↦ T.timeMap x i) fun i ↦ ?_
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · simpa only [timeMap_of_lt h] using IsSmoothAlongFibres.of_contDiff
      (g := fun t : Fin (r + 2 + j) → ℝ ↦ bandClamp (t i))
      (contDiff_bandClamp.comp (contDiff_apply ℝ ℝ i))
  · obtain rfl : i = planarFst j r := Fin.ext h
    simp only [timeMap_planarFst]
    exact (T.smooth.comp_right isOpen_univ ((ContinuousLinearMap.proj (planarFst j r)).prod
      (ContinuousLinearMap.proj (planarSnd j r)) : (Fin (r + 2 + j) → ℝ) →L[ℝ] ℝ × ℝ)).mono
        fun _ _ ↦ mem_univ _
  · simpa only [timeMap_of_gt h] using IsSmoothAlongFibres.of_contDiff
      (g := fun _ : Fin (r + 2 + j) → ℝ ↦ (1 / 2 : ℝ)) contDiff_const

/-- The derivative of the change of times. -/
theorem fibreDeriv_timeMap_apply (v : Fin (r + 2 + j) → ℝ) (i : Fin (r + 2 + j)) :
    fibreDeriv T.timeMap x v i =
      if (i : ℕ) < j then deriv bandClamp (x.1 i) * v i
      else if (i : ℕ) = j then
        T.slopeFst x * v (planarFst j r) + T.slopeSnd x * v (planarSnd j r)
      else 0 := by
  have hd := T.isSmoothAlongFibres_timeMap.hasFDerivAt (q := x) (mem_univ _)
  have hi := hasFDerivAt_pi'.1 hd i
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · rw [if_pos h]
    simp only [timeMap_of_lt h] at hi
    have h' : HasFDerivAt (fun e : Fin (r + 2 + j) → ℝ ↦ bandClamp (e i))
        (deriv bandClamp (x.1 i) • ContinuousLinearMap.proj i) x.1 :=
      HasDerivAt.comp_hasFDerivAt (f := fun e : Fin (r + 2 + j) → ℝ ↦ e i) x.1
        ((contDiff_bandClamp.differentiable (by simp)) (x.1 i)).hasDerivAt
        (hasFDerivAt_apply (𝕜 := ℝ) i x.1)
    simpa using DFunLike.congr_fun (hi.unique h') v
  · obtain rfl : i = planarFst j r := Fin.ext h
    rw [if_neg (by simp [planarFst]), if_pos h]
    simp only [timeMap_planarFst] at hi
    have h' : HasFDerivAt
        (fun e : Fin (r + 2 + j) → ℝ ↦ T.time ((e (planarFst j r), e (planarSnd j r)), x.2))
        ((fibreDeriv T.time (planarPair x)).comp ((ContinuousLinearMap.proj (planarFst j r)).prod
          (ContinuousLinearMap.proj (planarSnd j r)))) x.1 :=
      HasFDerivAt.comp (g := fun y ↦ T.time (y, x.2)) x.1
        (T.smooth.hasFDerivAt (q := planarPair x) (mem_univ _))
        ((hasFDerivAt_apply (planarFst j r) x.1).prodMk (hasFDerivAt_apply (planarSnd j r) x.1))
    have e : (v (planarFst j r), v (planarSnd j r)) =
        v (planarFst j r) • ((1 : ℝ), (0 : ℝ)) + v (planarSnd j r) • ((0 : ℝ), (1 : ℝ)) := by
      simp
    have := DFunLike.congr_fun (hi.unique h') v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply] at this
    rw [this, e, map_add, map_smul, map_smul]
    simp [slopeFst, slopeSnd, mul_comm]
  · rw [if_neg h.not_gt, if_neg h.ne']
    simp only [timeMap_of_gt h] at hi
    simpa using DFunLike.congr_fun (hi.unique (hasFDerivAt_const _ _)) v

variable (T)

theorem continuous_slopeFst : Continuous T.slopeFst :=
  ((continuousOn_univ.1 (T.smooth.fibreDeriv isOpen_univ).continuousOn).comp
    continuous_planarPair).clm_apply continuous_const

theorem continuous_slopeSnd : Continuous T.slopeSnd :=
  ((continuousOn_univ.1 (T.smooth.fibreDeriv isOpen_univ).continuousOn).comp
    continuous_planarPair).clm_apply continuous_const

theorem continuous_entryFst : Continuous T.entryFst :=
  ((continuous_const.sub T.continuous_weight).mul (Real.continuous_cos.comp T.continuous_angle)).add
    (T.continuous_weight.mul T.continuous_slopeFst)

theorem continuous_entrySnd : Continuous T.entrySnd :=
  ((continuous_const.sub T.continuous_weight).mul (Real.continuous_sin.comp T.continuous_angle)).add
    (T.continuous_weight.mul T.continuous_slopeSnd)

theorem continuous_det : Continuous T.det :=
  (T.continuous_entryFst.mul (Real.continuous_cos.comp T.continuous_angle)).add
    (T.continuous_entrySnd.mul (Real.continuous_sin.comp T.continuous_angle))

variable (x)

/-- The turn of vectors, inverted. -/
def unturn (v : Ambient (r + 2 + j)) : Ambient (r + 2 + j) :=
  (v.1, fun i ↦
    if i = planarFst j r then
      (cos (T.angle x) * v.2 (planarFst j r) - T.entrySnd x * v.2 (planarSnd j r)) / T.det x
    else if i = planarSnd j r then
      (sin (T.angle x) * v.2 (planarFst j r) + T.entryFst x * v.2 (planarSnd j r)) / T.det x
    else v.2 i)

/-- The turn of vectors, where the determinant does not vanish. -/
def turnEquiv (hx : T.det x ≠ 0) : Ambient (r + 2 + j) ≃ₗ[ℝ] Ambient (r + 2 + j) where
  toFun v := (v.1, fun i ↦
    if i = planarFst j r then
      T.entryFst x * v.2 (planarFst j r) + T.entrySnd x * v.2 (planarSnd j r)
    else if i = planarSnd j r then
      -sin (T.angle x) * v.2 (planarFst j r) + cos (T.angle x) * v.2 (planarSnd j r)
    else v.2 i)
  map_add' v w := Prod.ext rfl (funext fun i ↦ by
    simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> ring)
  map_smul' c v := Prod.ext rfl (funext fun i ↦ by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring)
  invFun := T.unturn x
  left_inv v := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    have hne : planarFst j r ≠ planarSnd j r := by simp [planarFst, planarSnd, Fin.ext_iff]
    simp only [unturn, if_true, if_neg hne.symm]
    split_ifs with h₁ h₂
    · rw [div_eq_iff hx, h₁]
      simp only [det]
      ring
    · rw [div_eq_iff hx, h₂]
      simp only [det]
      ring
    · rfl
  right_inv v := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    have hne : planarFst j r ≠ planarSnd j r := by simp [planarFst, planarSnd, Fin.ext_iff]
    simp only [unturn, if_true, if_neg hne.symm]
    split_ifs with h₁ h₂
    · rw [h₁, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hx]
      simp only [det]
      ring
    · rw [h₂, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hx]
      simp only [det]
      ring
    · rfl

/-- All lower times and the new time lie in the middle. -/
def IsMiddle : Prop :=
  (∀ i : Fin (r + 2 + j), (i : ℕ) < j → x.1 i ∈ Ioo (1 / 3 : ℝ) (2 / 3)) ∧
    T.time (planarPair x) ∈ Ioo (1 / 3 : ℝ) (2 / 3)

variable {x}

/-- The conditions on a turn over a grid: over intervals of a lower direction some earlier time is
outside the middle, over those of the first planar one the turn is not in the middle and over
those of the second the new time moves along the first where it is; in the middle the turn is the
differential of the new time, and it is invertible. -/
structure IsTurnOn (J : IntervalGrid k l) : Prop where
  lower : ∀ x ∈ J.box, ∀ i : Fin (r + 2 + j), (i : ℕ) < j → ∀ p,
    x.1 i ∈ Icc ((J i).lo p x.2) ((J i).hi p x.2) →
      ∃ m ≤ i, x.1 m ≤ 1 / 3 ∨ 2 / 3 ≤ x.1 m
  fst : ∀ x ∈ J.box, ∀ p, x.1 (planarFst j r) ∈
      Icc ((J (planarFst j r)).lo p x.2) ((J (planarFst j r)).hi p x.2) → ¬T.IsMiddle x
  snd : ∀ x ∈ J.box, ∀ p, x.1 (planarSnd j r) ∈
      Icc ((J (planarSnd j r)).lo p x.2) ((J (planarSnd j r)).hi p x.2) →
        T.IsMiddle x → T.slopeFst x ≠ 0
  weight_eq_one : ∀ x ∈ J.box, T.IsMiddle x → T.weight x = 1
  det_pos : ∀ x ∈ J.box, 0 < T.det x

/-- A turn pulled back along a map of parameters. -/
def comap {c d : SimplexCategory} (T : PlanarTurn j r d.len) (u : c ⟶ d) :
    PlanarTurn j r c.len where
  time y := T.time (y.1, TopologicalSimplex.map u y.2)
  angle x := T.angle (x.1, TopologicalSimplex.map u x.2)
  weight x := T.weight (x.1, TopologicalSimplex.map u x.2)
  smooth := (T.smooth.pullback (TopologicalSimplex.map u).continuous).mono fun _ _ ↦ mem_univ _
  mem_Ioo _ := T.mem_Ioo _
  continuous_angle := T.continuous_angle.comp
    (continuous_fst.prodMk ((TopologicalSimplex.map u).continuous.comp continuous_snd))
  continuous_weight := T.continuous_weight.comp
    (continuous_fst.prodMk ((TopologicalSimplex.map u).continuous.comp continuous_snd))

theorem IsTurnOn.comap {c d : SimplexCategory} {T : PlanarTurn j r d.len}
    {J : IntervalGrid k d.len} (h : T.IsTurnOn J) {k' : Fin (r + 2 + j) → ℕ}
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (u : c ⟶ d) :
    (T.comap u).IsTurnOn (J.reindex g u) where
  lower _ hx i hi p hp := h.lower _ (J.mapsTo_box_reindex g u hx) i hi (g i p) hp
  fst _ hx p hp := h.fst _ (J.mapsTo_box_reindex g u hx) (g _ p) hp
  snd _ hx p hp hM := h.snd _ (J.mapsTo_box_reindex g u hx) (g _ p) hp hM
  weight_eq_one _ hx hM := h.weight_eq_one _ (J.mapsTo_box_reindex g u hx) hM
  det_pos _ hx := h.det_pos _ (J.mapsTo_box_reindex g u hx)

end PlanarTurn

end Canon.Bordism
