/-
Contractible spaces of points with a path to their image.
-/
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UnitInterval

/-!
# Maps with a homotopy to a given map

Let `f : X → L` have a section that is its inverse up to homotopy.  Then the points `x` of `X` with
a path from a given point of `L` to `f x` form a contractible space.  The same holds for a family
`f y`, `y ∈ Y`, of maps, if `Y` contracts to a point and `f` has such a section at this point.

## Main results

* `Supplements.OverLink.contractibleSpace_pathTo`: points with a path.
* `Supplements.OverLink.contractibleSpace_homotopyTo`: points with a homotopy.
-/

open Topology Set
open scoped unitInterval

noncomputable section

namespace Supplements.OverLink

variable {X L Y Z : Type*} [TopologicalSpace X] [TopologicalSpace L] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- A space whose identity factors up to homotopy over a contractible space is contractible. -/
theorem contractibleSpace_of_homotopic [ContractibleSpace Z] (j : C(Z, X)) (r : C(X, Z))
    (h : (ContinuousMap.id X).Homotopic (j.comp r)) : ContractibleSpace X := by
  obtain ⟨z, hz⟩ := id_nullhomotopic Z
  exact (contractible_iff_id_nullhomotopic _).2 ⟨j z, h.trans
    ((ContinuousMap.Homotopic.refl j).comp (hz.comp (ContinuousMap.Homotopic.refl r)))⟩

/-- The point of the unit interval next to a real number. -/
abbrev pr (t : ℝ) : I := projIcc 0 1 zero_le_one t

theorem continuous_pr : Continuous pr := continuous_projIcc

theorem pr_of_nonpos {t : ℝ} (h : t ≤ 0) : pr t = 0 := projIcc_of_le_left _ h

theorem pr_of_one_le {t : ℝ} (h : 1 ≤ t) : pr t = 1 := projIcc_of_right_le _ h

/-- The points `x` with a path from `l` to `f x`. -/
abbrev PathTo (f : C(X, L)) (l : L) : Type _ :=
  {q : X × C(I, L) // q.2 0 = l ∧ q.2 1 = f q.1}

section PathTo

variable {f : C(X, L)} {s : C(L, X)} (hs : ∀ u, f (s u) = u)
  (A : (ContinuousMap.id X).Homotopy (s.comp f)) (l : L)

/-- The path of a point, prolonged by the image of the first part of the homotopy. -/
def prolong (q : (I × PathTo f l) × I) : L :=
  if (q.2 : ℝ) * (1 + q.1.1) ≤ 1 then q.1.2.1.2 (pr (q.2 * (1 + q.1.1)))
  else f (A (pr (q.2 * (1 + q.1.1) - 1), q.1.2.1.1))

theorem continuous_prolong : Continuous (prolong A l) := by
  have hv : Continuous fun q : (I × PathTo f l) × I => q.1.2.1 :=
    continuous_subtype_val.comp continuous_fst.snd
  have ht : Continuous fun q : (I × PathTo f l) × I => (q.2 : ℝ) * (1 + q.1.1) := by fun_prop
  refine Continuous.if_le (continuous_eval.comp (hv.snd.prodMk (continuous_pr.comp ht)))
    (f.continuous.comp (A.continuous.comp ((continuous_pr.comp (ht.sub continuous_const)).prodMk
      hv.fst))) ht continuous_const fun q hq => ?_
  rw [hq, sub_self, pr_of_one_le le_rfl, pr_of_nonpos le_rfl, q.1.2.2.2]
  exact congrArg f (A.apply_zero _).symm

include hs A in
/-- **The points with a path from `l` to their images form a contractible space,** if the map has a
section that is its inverse up to homotopy. -/
theorem contractibleSpace_pathTo : ContractibleSpace (PathTo f l) := by
  let P (q : I × PathTo f l) : C(I, L) :=
    ⟨fun t => prolong A l (q, t), (continuous_prolong A l).comp (.prodMk_right q)⟩
  have hP : Continuous P :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_prolong A l)
  have hP0 (q) : P q 0 = l := by
    change (if _ then _ else _) = _
    simp [q.2.2.1]
  have hP1 (q) : P q 1 = f (A (q.1, q.2.1.1)) := by
    change (if ((1 : I) : ℝ) * (1 + q.1) ≤ 1 then _ else _) = _
    split_ifs with h
    · have h0 : q.1 = 0 := Subtype.ext (le_antisymm (by simpa using h) q.1.2.1)
      rw [h0, A.apply_zero]
      simpa [pr_of_one_le] using q.2.2.2
    · simp
  let Θ : C(PathTo f l, PathTo f l) := ⟨fun q => ⟨(s (f q.1.1), P (1, q)), hP0 _, by
    rw [hP1, A.apply_one]; rfl⟩, by
      have := continuous_subtype_val (p := fun q : X × C(I, L) => q.2 0 = l ∧ q.2 1 = f q.1)
      exact ((s.continuous.comp (f.continuous.comp this.fst)).prodMk
        (hP.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have h₁ : (ContinuousMap.id (PathTo f l)).Homotopic Θ :=
    ⟨⟨⟨fun q => ⟨(A (q.1, q.2.1.1), P q), hP0 q, hP1 q⟩,
      ((A.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
          hP).subtype_mk _⟩, fun q => Subtype.ext (Prod.ext (A.apply_zero _)
            (ContinuousMap.ext fun t => by
              change (if (t : ℝ) * (1 + ((0 : I) : ℝ)) ≤ 1 then _ else _) = _
              rw [if_pos (by simpa using t.2.2)]
              simp)), fun q => Subtype.ext (Prod.ext (A.apply_one _) rfl)⟩⟩
  have h₂ : Θ.Homotopic (.const _ ⟨(s l, .const _ l), rfl, (hs l).symm⟩) := by
    refine ⟨⟨⟨fun q => ⟨(s (P (1, q.2) (σ q.1)), (P (1, q.2)).comp ⟨fun t => min t (σ q.1), by
      fun_prop⟩), ?_, ?_⟩, ?_⟩, fun q => ?_, fun q => ?_⟩⟩
    · change P (1, q.2) (min 0 (σ q.1)) = l
      rw [min_eq_left unitInterval.nonneg', hP0]
    · change P (1, q.2) (min 1 (σ q.1)) = _
      rw [min_eq_right unitInterval.le_one', hs]
    · have hc : Continuous fun q : I × PathTo f l => P (1, q.2) :=
        hP.comp (continuous_const.prodMk continuous_snd)
      refine ((s.continuous.comp (continuous_eval.comp (hc.prodMk
        (unitInterval.continuous_symm.comp continuous_fst)))).prodMk
          (ContinuousMap.continuous_of_continuous_uncurry _ ?_)).subtype_mk _
      exact continuous_eval.comp ((hc.comp continuous_fst).prodMk
        (continuous_snd.min (unitInterval.continuous_symm.comp continuous_fst.fst)))
    · refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
      · change s (P (1, q) (σ 0)) = s (f q.1.1)
        rw [unitInterval.symm_zero, hP1, A.apply_one]
        exact congrArg s (hs _)
      · change P (1, q) (min t (σ 0)) = P (1, q) t
        rw [unitInterval.symm_zero, min_eq_left unitInterval.le_one']
    · refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
      · change s (P (1, q) (σ 1)) = s l
        rw [unitInterval.symm_one, hP0]
      · change P (1, q) (min t (σ 1)) = l
        rw [unitInterval.symm_one, min_eq_right unitInterval.nonneg', hP0]
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, h₁.trans h₂⟩

end PathTo

/-- The points `x` with a homotopy from `v` to the map `F (x, ·)`. -/
abbrev HomotopyTo (F : C(X × Y, L)) (v : C(Y, L)) : Type _ :=
  {q : X × C(I × Y, L) // (∀ y, q.2 (0, y) = v y) ∧ ∀ y, q.2 (1, y) = F (q.1, y)}

section HomotopyTo

variable [LocallyCompactSpace Y] {F : C(X × Y, L)} {v : C(Y, L)} {y₀ : Y} {K : C(I × Y, Y)}
  (h₀ : ∀ y, K (0, y) = y₀) (h₁ : ∀ y, K (1, y) = y)

/-- The homotopy that contracts `Y` to `y₀`, follows a path and goes back. -/
def spread (K : C(I × Y, Y))
    (q : PathTo (F.comp ⟨fun x => (x, y₀), by fun_prop⟩) (v y₀) × (I × Y)) : L :=
  if (q.2.1 : ℝ) ≤ 1 / 3 then v (K (pr (1 - 3 * q.2.1), q.2.2))
  else if (q.2.1 : ℝ) ≤ 2 / 3 then q.1.1.2 (pr (3 * q.2.1 - 1))
  else F (q.1.1.1, K (pr (3 * q.2.1 - 2), q.2.2))

include h₀ in
omit [LocallyCompactSpace Y] in
theorem continuous_spread : Continuous (spread (F := F) (v := v) (y₀ := y₀) K) := by
  have hv : Continuous fun q : PathTo (F.comp ⟨fun x => (x, y₀), by fun_prop⟩) (v y₀) × (I × Y) =>
    q.1.1 := continuous_subtype_val.comp continuous_fst
  have ht : Continuous fun q : PathTo (F.comp ⟨fun x => (x, y₀), by fun_prop⟩) (v y₀) × (I × Y) =>
    (q.2.1 : ℝ) := by fun_prop
  have hy : Continuous fun q : PathTo (F.comp ⟨fun x => (x, y₀), by fun_prop⟩) (v y₀) × (I × Y) =>
    q.2.2 := by fun_prop
  refine Continuous.if_le (v.continuous.comp (K.continuous.comp ((continuous_pr.comp
    (continuous_const.sub (continuous_const.mul ht))).prodMk hy)))
    (Continuous.if_le (continuous_eval.comp (hv.snd.prodMk (continuous_pr.comp
      ((continuous_const.mul ht).sub continuous_const)))) (F.continuous.comp (hv.fst.prodMk
        (K.continuous.comp ((continuous_pr.comp ((continuous_const.mul ht).sub
          continuous_const)).prodMk hy)))) ht continuous_const fun q hq => ?_)
    ht continuous_const fun q hq => ?_
  · rw [pr_of_one_le (by linarith), pr_of_nonpos (by linarith), h₀]
    exact q.1.2.2
  · rw [if_pos (by linarith), pr_of_nonpos (by linarith), pr_of_nonpos (by linarith), h₀]
    exact q.1.2.1.symm

include h₀ h₁ in
/-- **The points with a homotopy from `v` to their maps form a contractible space,** if `Y`
contracts to a point at which the family has a section that is its inverse up to homotopy. -/
theorem contractibleSpace_homotopyTo {s : C(L, X)} (hs : ∀ u, F (s u, y₀) = u)
    (A : (ContinuousMap.id X).Homotopic (s.comp (F.comp ⟨fun x => (x, y₀), by fun_prop⟩))) :
    ContractibleSpace (HomotopyTo F v) := by
  have := contractibleSpace_pathTo (f := F.comp ⟨fun x => (x, y₀), by fun_prop⟩) hs A.some (v y₀)
  have hc : Continuous fun q : HomotopyTo F v => q.1 := continuous_subtype_val
  let j : C(PathTo (F.comp ⟨fun x => (x, y₀), by fun_prop⟩) (v y₀), HomotopyTo F v) :=
    ⟨fun q => ⟨(q.1.1, ⟨fun t => spread K (q, t), (continuous_spread h₀).comp (.prodMk_right q)⟩),
      fun y => by
        change (if _ then _ else _) = _
        simp [h₁], fun y => by
        change (if _ then _ else if _ then _ else _) = _
        rw [if_neg (by norm_num), if_neg (by norm_num), pr_of_one_le (by norm_num), h₁]⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (ContinuousMap.continuous_of_continuous_uncurry (fun q => (⟨fun t => spread K (q, t),
          (continuous_spread h₀).comp (.prodMk_right q)⟩ : C(I × Y, L)))
            (continuous_spread h₀))).subtype_mk _⟩
  let r : C(HomotopyTo F v, PathTo (F.comp ⟨fun x => (x, y₀), by fun_prop⟩) (v y₀)) :=
    ⟨fun q => ⟨(q.1.1, q.1.2.comp ⟨fun t => (t, y₀), by fun_prop⟩), q.2.1 y₀, q.2.2 y₀⟩,
      (hc.fst.prodMk ((ContinuousMap.continuous_precomp
        (⟨fun t => (t, y₀), by fun_prop⟩ : C(I, I × Y))).comp hc.snd)).subtype_mk _⟩
  refine contractibleSpace_of_homotopic j r ⟨⟨⟨fun q => ⟨(q.2.1.1, q.2.1.2.comp
    ⟨fun p => (pr ((1 - q.1) * p.1 + q.1 * (3 * p.1 - 1)),
      K (pr (max (1 - q.1) (max (1 - 3 * p.1) (3 * p.1 - 2))), p.2)), ?_⟩), fun y => ?_,
        fun y => ?_⟩, ?_⟩, fun q => ?_, fun q => ?_⟩⟩
  · exact (continuous_pr.comp (by fun_prop)).prodMk (K.continuous.comp
      ((continuous_pr.comp (by fun_prop)).prodMk continuous_snd))
  · have ht := q.1.2.1
    change q.2.1.2 (pr _, K (pr _, y)) = _
    rw [pr_of_nonpos (by simpa using ht), pr_of_one_le (by simp), h₁]
    exact q.2.2.1 y
  · have ht := q.1.2.1
    change q.2.1.2 (pr _, K (pr _, y)) = _
    rw [pr_of_one_le (by norm_num; linarith), pr_of_one_le (by norm_num), h₁]
    exact q.2.2.2 y
  · refine ((hc.comp continuous_snd).fst.prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)).subtype_mk _
    exact continuous_eval.comp (((hc.comp continuous_snd).snd.comp continuous_fst).prodMk
      ((continuous_pr.comp (by fun_prop)).prodMk (K.continuous.comp
        ((continuous_pr.comp (by fun_prop)).prodMk continuous_snd.snd))))
  · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun ⟨t, y⟩ => ?_))
    change q.1.2 (pr ((1 - ((0 : I) : ℝ)) * t + ((0 : I) : ℝ) * (3 * t - 1)),
      K (pr (max (1 - ((0 : I) : ℝ)) (max (1 - 3 * t) (3 * t - 2))), y)) = q.1.2 (t, y)
    rw [pr_of_one_le (t := max _ _) (by simp), h₁]
    simp
  · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun ⟨t, y⟩ => ?_))
    change q.1.2 (pr ((1 - ((1 : I) : ℝ)) * t + ((1 : I) : ℝ) * (3 * t - 1)),
      K (pr (max (1 - ((1 : I) : ℝ)) (max (1 - 3 * t) (3 * t - 2))), y)) =
        if (t : ℝ) ≤ 1 / 3 then _ else if (t : ℝ) ≤ 2 / 3 then _ else _
    have e : (1 - ((1 : I) : ℝ)) * t + ((1 : I) : ℝ) * (3 * t - 1) = 3 * t - 1 := by simp
    have e' : 1 - ((1 : I) : ℝ) = 0 := by simp
    rw [e, e']
    split_ifs with h h'
    · rw [pr_of_nonpos (by linarith), max_eq_left (a := 1 - 3 * (t : ℝ)) (by linarith),
        max_eq_right (by linarith)]
      exact q.2.1 _
    · rw [max_eq_left (a := (0 : ℝ)) (max_le (by linarith) (by linarith)), pr_of_nonpos le_rfl, h₀]
      rfl
    · rw [pr_of_one_le (by linarith), max_eq_right (b := 3 * (t : ℝ) - 2) (by linarith),
        max_eq_right (by linarith)]
      exact q.2.2 _

end HomotopyTo

end Supplements.OverLink

end
