/-
Signed Gauss data read off a family of closed space curves are read off every perturbation of
the family that is small in the Lipschitz sense.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Reidemeister.ReadOff
import Canon.Lemmas.Reidemeister.Stability

/-!
# Stability of the Gauss data of a family of space curves

Let signed Gauss data be read off a family `γ` of closed curves in `ℝ³` whose vertical projection
is in general position.  This file transfers the data to every family `Γ` that is close to `γ` in
the Lipschitz sense, for instance to the polygons inscribed in `γ` on a fine grid.

* `Reidemeister.IsPerturbation.vertProj`: the vertical projection of a perturbation is a
  perturbation of the projection.
* `Reidemeister.GaussReadOff.exists_separation`: different passages of the data, and different
  copies of one passage, are at a definite distance from each other.
* `Reidemeister.GaussReadOff.exists_perturbation`: there are a labelling of the double points of
  the projection of `Γ` by the same crossings, with passages close to those of `γ`, with the same
  heights and the same sense of crossing of the chords; the same data are read off `Γ` as soon
  as the velocities of `Γ` at the passages cross in the sense of its chords.
-/

open Diagram (planeDet vertProj vertProjL)

namespace Reidemeister

variable {ι : Type*}

/-- The vertical projection does not increase the norm. -/
theorem norm_vertProj_le (x : EuclideanSpace ℝ (Fin 3)) : ‖vertProj x‖ ≤ ‖x‖ := by
  have h1 : ‖vertProj x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [norm_sq_plane]
    simp [vertProj]
  have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [h1, h2]
  nlinarith [sq_nonneg (x 2)]

/-- The height of a point of space is at most its norm. -/
theorem abs_apply_two_le_norm (x : EuclideanSpace ℝ (Fin 3)) : |x 2| ≤ ‖x‖ := by
  have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h2]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- A perturbation with Lipschitz constant `ε` is a perturbation with every larger Lipschitz
constant. -/
theorem IsPerturbation.mono {F : Type*} [NormedAddCommGroup F] {T ε ε' η : ℝ} {p P : ι → ℝ → F}
    (h : IsPerturbation T p P ε η) (hε : ε ≤ ε') : IsPerturbation T p P ε' η where
  periodic := h.periodic
  norm_sub_le := h.norm_sub_le
  lipschitz i u v := (h.lipschitz i u v).trans (mul_le_mul_of_nonneg_right hε (abs_nonneg _))

/-- The vertical projection of a perturbation of a family of space curves is a perturbation of
the projected family, of the same size and with the same Lipschitz constant. -/
theorem IsPerturbation.vertProj {T ε η : ℝ} {γ Γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsPerturbation T γ Γ ε η) :
    IsPerturbation T (fun i t => vertProj (γ i t)) (fun i t => vertProj (Γ i t)) ε η where
  periodic i t := congrArg Diagram.vertProj (h.periodic i t)
  norm_sub_le i u := by
    have e : Diagram.vertProj (Γ i u) - Diagram.vertProj (γ i u) =
        Diagram.vertProj (Γ i u - γ i u) := (map_sub vertProjL _ _).symm
    show ‖Diagram.vertProj (Γ i u) - Diagram.vertProj (γ i u)‖ ≤ η
    rw [e]
    exact (norm_vertProj_le _).trans (h.norm_sub_le i u)
  lipschitz i u v := by
    have e : (Diagram.vertProj (Γ i u) - Diagram.vertProj (γ i u)) -
        (Diagram.vertProj (Γ i v) - Diagram.vertProj (γ i v)) =
        Diagram.vertProj ((Γ i u - γ i u) - (Γ i v - γ i v)) := by
      simp only [← Diagram.vertProjL_apply, map_sub]
    show ‖(Diagram.vertProj (Γ i u) - Diagram.vertProj (γ i u)) -
        (Diagram.vertProj (Γ i v) - Diagram.vertProj (γ i v))‖ ≤ ε * |u - v|
    rw [e]
    exact (norm_vertProj_le _).trans (h.lipschitz i u v)

/-- Two parameter points lie above each other exactly when the points of the curves have the
same vertical projection. -/
theorem sameShadowAt_iff {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {x y : ι × ℝ} :
    SameShadowAt γ x y ↔ vertProj (γ x.1 x.2) = vertProj (γ y.1 y.2) := by
  constructor
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simpa [vertProj] using h0
    · simpa [vertProj] using h1
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    exact ⟨by simpa [vertProj] using h0, by simpa [vertProj] using h1⟩

/-- For circles of one and the same period `T`, being the same point of the circles in the sense
of `SamePoint` and in the sense of `SameParam` agree. -/
theorem samePoint_iff {T : ℝ} {x y : ι × ℝ} :
    SamePoint (fun _ => T) x y ↔ SameParam T x.1 y.1 x.2 y.2 := by
  constructor
  · rintro ⟨h1, k, hk⟩
    exact ⟨h1, -k, by push_cast; linarith⟩
  · rintro ⟨h1, k, hk⟩
    exact ⟨h1, -k, by push_cast; linarith⟩

/-- The determinant of the horizontal velocities is the determinant of the projected
velocities. -/
theorem turn_eq_planeDet (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (x y : ι × ℝ) :
    turn γ x y = planeDet (vertProj (deriv (γ x.1) x.2)) (vertProj (deriv (γ y.1) y.2)) := by
  simp [turn, planeDet, vertProj]

namespace GaussReadOff

variable {C : Type*} {T : ℝ} {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {pt : C → Bool → ι × ℝ}
  {sgn : C → Bool} {nxt : C × Bool → C × Bool} {loops : ℕ}

/-- The two passages of a crossing of Gauss data form a double point of the projected family. -/
theorem isCrossing (h : GaussReadOff (fun _ => T) γ pt sgn nxt loops) (c : C) (b : Bool) :
    IsCrossing T (fun i t => vertProj (γ i t)) (pt c b).1 (pt c (!b)).1 (pt c b).2
      (pt c (!b)).2 := by
  refine ⟨?_, fun hs => ?_⟩
  · cases b
    · exact (sameShadowAt_iff.1 (h.shadow c)).symm
    · exact sameShadowAt_iff.1 (h.shadow c)
  · have := (h.inj c b c (!b) (samePoint_iff.2 hs)).2
    cases b <;> simp at this

/-- Every double point of the projected family is the pair of passages of a crossing of the
Gauss data. -/
theorem exists_of_isCrossing (h : GaussReadOff (fun _ => T) γ pt sgn nxt loops) {i j : ι}
    {s t : ℝ} (hc : IsCrossing T (fun i t => vertProj (γ i t)) i j s t) :
    ∃ c b, SamePoint (fun _ => T) (pt c b) (i, s) ∧ SamePoint (fun _ => T) (pt c (!b)) (j, t) :=
  h.complete (i, s) (j, t) (sameShadowAt_iff.2 hc.1) fun hs => hc.2 (samePoint_iff.1 hs)

/-- At a double point of the projection the two branches have different heights. -/
theorem height_ne (hper : ∀ i, Function.Periodic (γ i) T)
    (h : GaussReadOff (fun _ => T) γ pt sgn nxt loops) {i j : ι} {s t : ℝ}
    (hc : IsCrossing T (fun i t => vertProj (γ i t)) i j s t) : γ i s 2 ≠ γ j t 2 := by
  obtain ⟨c, b, h1, h2⟩ := h.exists_of_isCrossing hc
  have e1 : γ (pt c b).1 (pt c b).2 = γ i s := h1.apply_eq (T := fun _ => T) hper
  have e2 : γ (pt c (!b)).1 (pt c (!b)).2 = γ j t := h2.apply_eq (T := fun _ => T) hper
  have hh := h.height c
  rw [← e1, ← e2]
  cases b
  · exact hh.ne
  · exact hh.ne'

/-- Different passages of Gauss data read off a family with generic projection, and different
copies of one passage, are at a definite distance from each other. -/
theorem exists_separation [Finite ι] (hgen : IsGeneric T fun i t => vertProj (γ i t))
    (h : GaussReadOff (fun _ => T) γ pt sgn nxt loops) :
    ∃ σ > 0, ∀ (q q' : C × Bool) (k : ℤ), (pt q'.1 q'.2).1 = (pt q.1 q.2).1 → (q ≠ q' ∨ k ≠ 0) →
      σ ≤ |(pt q.1 q.2).2 - ((pt q'.1 q'.2).2 + k * T)| := by
  obtain ⟨σ, hσ, hsep⟩ := hgen.exists_separation
  refine ⟨σ, hσ, fun q q' k hq hne => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have c1 := h.isCrossing q.1 q.2
  have c2 := (h.isCrossing q'.1 q'.2).sub_int_mul hgen.periodic (-k) 0
  have e1 : (pt q'.1 q'.2).2 - ((-k : ℤ) : ℝ) * T = (pt q'.1 q'.2).2 + k * T := by
    push_cast
    ring
  rw [e1, hq] at c2
  have heq := hsep _ _ _ _ _ _ _ c1 c2 hlt
  have hsame : SamePoint (fun _ => T) (pt q'.1 q'.2) (pt q.1 q.2) := ⟨hq, k, heq⟩
  have hqq := h.inj' q' q hsame
  subst hqq
  rcases hne with hne | hne
  · exact hne rfl
  · have : (k : ℝ) * T = 0 := by linarith
    rcases mul_eq_zero.1 this with hk | hT
    · exact hne (by exact_mod_cast hk)
    · exact hgen.period_pos.ne' hT

/-- **Transfer of Gauss data to a perturbed family.**  Let signed Gauss data be read off a family
`γ` of closed differentiable space curves whose vertical projection is in general position.
There are `ε₀ > 0`, `r > 0` and `K > 0` such that, for every periodic family `Γ` whose difference
from `γ` is bounded by `η ≤ ε₀` and has Lipschitz constant `ε₀`, the double points of the
projection of `Γ` are labelled by the same crossings through a map `pt'` with the following
properties: each passage of `Γ` lies on the circle of the corresponding passage of `γ`, within
`K * η` of it; chords of `Γ` that begin and end within `r` of the two passages of a crossing
cross in the sense given by the sign of the crossing; and the same data are read off `Γ`
through `pt'` as soon as the velocities of `Γ` at its passages cross in that sense too. -/
theorem exists_perturbation [Finite ι] (hγ : ∀ i, Differentiable ℝ (γ i))
    (hper : ∀ i, Function.Periodic (γ i) T) (hgen : IsGeneric T fun i t => vertProj (γ i t))
    (h : GaussReadOff (fun _ => T) γ pt sgn nxt loops) :
    ∃ ε₀ > 0, ∃ r > 0, ∃ K > 0, ∀ (Γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ), η ≤ ε₀ →
      IsPerturbation T γ Γ ε₀ η →
      ∃ pt' : C → Bool → ι × ℝ,
        (∀ c b, (pt' c b).1 = (pt c b).1) ∧
        (∀ c b, |(pt' c b).2 - (pt c b).2| ≤ K * η) ∧
        (∀ c, ∀ x y x' y', x < y → x' < y' → |x - (pt c true).2| ≤ r →
          |y - (pt c true).2| ≤ r → |x' - (pt c false).2| ≤ r → |y' - (pt c false).2| ≤ r →
          0 < turn γ (pt c true) (pt c false) *
            planeDet (vertProj (Γ (pt c true).1 y - Γ (pt c true).1 x))
              (vertProj (Γ (pt c false).1 y' - Γ (pt c false).1 x'))) ∧
        ((∀ c, 0 < turn γ (pt c true) (pt c false) * turn Γ (pt' c true) (pt' c false)) →
          GaussReadOff (fun _ => T) Γ pt' sgn nxt loops) := by
  have hT := hgen.period_pos
  obtain ⟨ε₁, hε₁, r, hr, K, hK, hstab⟩ := hgen.exists_sameCrossings
  obtain ⟨σ, hσ, hsep⟩ := h.exists_separation hgen
  have hzc : ∀ i, Continuous fun t => γ i t 2 := fun i => by
    have := (hγ i).continuous
    fun_prop
  obtain ⟨θz, hθz, δz, hδz, hheight⟩ := hgen.exists_height_margin (z := fun i t => γ i t 2) hzc
    (fun i t => by simp only [hper i t]) (fun i j s t hc => h.height_ne hper hc)
  obtain ⟨ε₀, hε₀, h1, h2, h3, h4, h5⟩ : ∃ ε₀ > 0, ε₀ ≤ ε₁ ∧ ε₀ ≤ θz ∧ ε₀ ≤ δz / K ∧
      ε₀ ≤ σ / (4 * K) ∧ ε₀ ≤ r / (2 * K) := by
    refine ⟨min ε₁ (min θz (min (δz / K) (min (σ / (4 * K)) (r / (2 * K))))), ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · exact lt_min hε₁ (lt_min hθz (lt_min (by positivity) (lt_min (by positivity)
        (by positivity))))
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))
  refine ⟨ε₀, hε₀, r, hr, K, hK, fun Γ η hη hΓ => ?_⟩
  have hKη1 : K * η ≤ δz := by
    calc K * η ≤ K * (δz / K) := mul_le_mul_of_nonneg_left (hη.trans h3) hK.le
      _ = δz := by field_simp
  have hKη2 : K * η ≤ σ / 4 := by
    calc K * η ≤ K * (σ / (4 * K)) := mul_le_mul_of_nonneg_left (hη.trans h4) hK.le
      _ = σ / 4 := by field_simp
  have hKη3 : K * η ≤ r / 2 := by
    calc K * η ≤ K * (r / (2 * K)) := mul_le_mul_of_nonneg_left (hη.trans h5) hK.le
      _ = r / 2 := by field_simp
  have hP : IsPerturbation T (fun i t => vertProj (γ i t)) (fun i t => vertProj (Γ i t)) ε₁ η :=
    (hΓ.mono h1).vertProj
  have hS := hstab _ η (hη.trans h1) hP
  have hex : ∀ c, ∃ u w, IsCrossing T (fun i t => vertProj (Γ i t)) (pt c true).1 (pt c false).1
      u w ∧ |u - (pt c true).2| ≤ K * η ∧ |w - (pt c false).2| ≤ K * η := fun c =>
    hS.exists_near _ _ _ _ (h.isCrossing c true)
  choose U W hUW using hex
  obtain ⟨pt', hpt'⟩ : ∃ pt' : C → Bool → ι × ℝ, ∀ c, pt' c true = ((pt c true).1, U c) ∧
      pt' c false = ((pt c false).1, W c) :=
    ⟨fun c b => ((pt c b).1, cond b (U c) (W c)), fun c => ⟨rfl, rfl⟩⟩
  have hcomp : ∀ c b, (pt' c b).1 = (pt c b).1 := by
    intro c b
    cases b
    · rw [(hpt' c).2]
    · rw [(hpt' c).1]
  have hclose : ∀ c b, |(pt' c b).2 - (pt c b).2| ≤ K * η := by
    intro c b
    cases b
    · rw [(hpt' c).2]
      exact (hUW c).2.2
    · rw [(hpt' c).1]
      exact (hUW c).2.1
  have hcross : ∀ c b, IsCrossing T (fun i t => vertProj (Γ i t)) (pt' c b).1 (pt' c (!b)).1
      (pt' c b).2 (pt' c (!b)).2 := by
    intro c b
    cases b
    · simp only [Bool.not_false, (hpt' c).1, (hpt' c).2]
      exact (hUW c).1.symm
    · simp only [Bool.not_true, (hpt' c).1, (hpt' c).2]
      exact (hUW c).1
  refine ⟨pt', hcomp, hclose, ?_, fun hturn => ?_⟩
  · intro c x y x' y' hxy hxy' hx hy hx' hy'
    have hpos := hS.planeDet_pos _ _ _ _ (h.isCrossing c true) x y x' y' hxy hxy' hx hy hx' hy'
    simp only [Bool.not_true] at hpos
    rw [Diagram.deriv_vertProj_comp (hγ _ _), Diagram.deriv_vertProj_comp (hγ _ _),
      ← turn_eq_planeDet] at hpos
    have e1 : Diagram.vertProj (Γ (pt c true).1 y) - Diagram.vertProj (Γ (pt c true).1 x) =
        Diagram.vertProj (Γ (pt c true).1 y - Γ (pt c true).1 x) := (map_sub vertProjL _ _).symm
    have e2 : Diagram.vertProj (Γ (pt c false).1 y') - Diagram.vertProj (Γ (pt c false).1 x') =
        Diagram.vertProj (Γ (pt c false).1 y' - Γ (pt c false).1 x') :=
      (map_sub vertProjL _ _).symm
    rw [e1, e2] at hpos
    exact hpos
  · refine h.transfer_of_close (δ := K * η) hcomp hclose ?_ ?_ ?_ ?_ ?_ ?_
    · intro q q' k hq hne
      have := hsep q q' k hq hne
      linarith
    · intro c
      exact sameShadowAt_iff.2 (hcross c true).1
    · intro c
      have hc := h.isCrossing c false
      simp only [Bool.not_false] at hc
      have hm := hheight _ _ _ _ hc (pt' c false).2 (pt' c true).2
        (Γ (pt' c false).1 (pt' c false).2 2) (Γ (pt' c true).1 (pt' c true).2 2)
        ((hclose c false).trans hKη1) ((hclose c true).trans hKη1)
        (by
          rw [hcomp c false]
          have e : Γ (pt c false).1 (pt' c false).2 2 - γ (pt c false).1 (pt' c false).2 2 =
              (Γ (pt c false).1 (pt' c false).2 - γ (pt c false).1 (pt' c false).2) 2 := rfl
          rw [e]
          exact (abs_apply_two_le_norm _).trans ((hΓ.norm_sub_le _ _).trans (hη.trans h2)))
        (by
          rw [hcomp c true]
          have e : Γ (pt c true).1 (pt' c true).2 2 - γ (pt c true).1 (pt' c true).2 2 =
              (Γ (pt c true).1 (pt' c true).2 - γ (pt c true).1 (pt' c true).2) 2 := rfl
          rw [e]
          exact (abs_apply_two_le_norm _).trans ((hΓ.norm_sub_le _ _).trans (hη.trans h2)))
      exact hm.2 (h.height c)
    · intro x y hxy hne
      have hc : IsCrossing T (fun i t => vertProj (Γ i t)) x.1 y.1 x.2 y.2 :=
        ⟨sameShadowAt_iff.1 hxy, fun hs => hne (samePoint_iff.2 hs)⟩
      obtain ⟨s, t, hst, hxs, hyt⟩ := hS.exists_crossing _ _ _ _ hc
      obtain ⟨c, b, ⟨hc1, k, hk⟩, ⟨hc2, l, hl⟩⟩ := h.exists_of_isCrossing hst
      simp only at hc1 hk hc2 hl
      have hcr := (hcross c b).sub_int_mul hP.periodic (-k) (-l)
      have e1 : (pt' c b).2 - ((-k : ℤ) : ℝ) * T = (pt' c b).2 + k * T := by
        push_cast
        ring
      have e2 : (pt' c (!b)).2 - ((-l : ℤ) : ℝ) * T = (pt' c (!b)).2 + l * T := by
        push_cast
        ring
      rw [e1, e2, hcomp c b, hcomp c (!b), hc1, hc2] at hcr
      have hu : |(pt' c b).2 + k * T - x.2| ≤ r := by
        have e : (pt' c b).2 + k * T - x.2 = ((pt' c b).2 - (pt c b).2) - (x.2 - s) := by
          rw [hk]
          ring
        rw [e]
        exact (abs_sub _ _).trans (by linarith [hclose c b])
      have hw : |(pt' c (!b)).2 + l * T - y.2| ≤ r := by
        have e : (pt' c (!b)).2 + l * T - y.2 = ((pt' c (!b)).2 - (pt c (!b)).2) - (y.2 - t) := by
          rw [hl]
          ring
        rw [e]
        exact (abs_sub _ _).trans (by linarith [hclose c (!b)])
      obtain ⟨hu', hw'⟩ := hS.unique _ _ _ _ x.2 y.2 hcr hc.1 hu hw
      exact ⟨c, b, ⟨(hcomp c b).trans hc1, k, hu'.symm⟩, ⟨(hcomp c (!b)).trans hc2, l, hw'.symm⟩⟩
    · intro c hzero
      have := hturn c
      rw [hzero, mul_zero] at this
      exact lt_irrefl _ this
    · intro c
      exact pos_iff_pos_of_mul_pos (hturn c)

end GaussReadOff

end Reidemeister
