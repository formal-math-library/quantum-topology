/-
Links over the two diagrams of a mutation in the unit disc.
-/
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Khovanov.Mutation.MutationAlong
import Canon.Lemmas.Khovanov.Mutation.RadialWall
import Canon.Lemmas.Knot.IntervalLift
import Canon.Lemmas.StandardForms.OddMutation.CrossingHeight
import Canon.StandardForms.OddMutation

/-!
# A mutation of diagrams in the unit disc lifts to a turned pair

The first diagram is lifted by a height that depends on the point and the line of direction and
vanishes near the circle; the second by the same height outside and by the carried one, with the
sign of the third coordinate of the half turn, inside.  The two links form a turned pair.

* `StandardForms.OddMutation.exists_turnedPair`: the links.
-/

open Set Filter Metric Diagram
open scoped Manifold ContDiff Topology

noncomputable section

namespace StandardForms.OddMutation

variable {n n' : ℕ} {D : PlaneDiagram n} {D' : PlaneDiagram n'} {a : Fin 3}

/-- The map of the plane under a half turn, as a linear equivalence. -/
def planeTurnEquiv (a : Fin 3) : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := planeTurn a
      map_add' := fun x y => by
        ext k
        fin_cases a <;> fin_cases k <;> simp [planeTurn, vertProj, Knot.halfTurn, add_comm]
      map_smul' := fun r x => by
        ext k
        fin_cases a <;> fin_cases k <;> simp [planeTurn, vertProj, Knot.halfTurn]
      invFun := planeTurn a
      left_inv := fun x => by
        ext k
        fin_cases a <;> fin_cases k <;> simp [planeTurn, vertProj, Knot.halfTurn]
      right_inv := fun x => by
        ext k
        fin_cases a <;> fin_cases k <;> simp [planeTurn, vertProj, Knot.halfTurn] }

/-- The map as a function. -/
theorem planeTurnEquiv_apply (a : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    planeTurnEquiv a x = planeTurn a x :=
  rfl

/-- The map is its own inverse. -/
theorem planeTurn_involutive (a : Fin 3) : Function.Involutive (planeTurn a) :=
  (planeTurnEquiv a).left_inv

/-- The projection of a turned point. -/
theorem vertProj_axisTurn (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    vertProj (Knot.axisTurn a x) = planeTurn a (vertProj x) := by
  ext k
  fin_cases a <;> fin_cases k <;> simp [planeTurn, vertProj, Knot.halfTurn, Knot.axisTurn_apply]

/-- The map keeps the norm. -/
theorem planeTurn_norm (a : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ‖planeTurn a x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  fin_cases a <;> simp [planeTurn, vertProj, Knot.halfTurn]

/-- The sign of the third coordinate under a half turn. -/
def heightSign (a : Fin 3) : ℝ :=
  if a = 2 then 1 else -1

/-- The height of a turned point. -/
theorem axisTurn_apply_two (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    Knot.axisTurn a x 2 = heightSign a * x 2 := by
  fin_cases a <;> simp +decide [Knot.axisTurn_apply, heightSign]

/-- The four points are the projected points of the wall. -/
theorem discPoints_eq_range : discPoints = range fun k => vertProj (Knot.wallPoint k) := by
  rw [discPoints, ← Knot.Link.range_wallPoint, ← range_comp]
  rfl

/-- A turn exchanges the four points. -/
theorem planeTurn_vertProj_wallPoint (a : Fin 3) (k : ZMod 4) :
    planeTurn a (vertProj (Knot.wallPoint k)) = vertProj (Knot.wallPoint (Knot.axisPerm a k)) := by
  rw [← vertProj_axisTurn, Knot.axisTurn_wallPoint]

/-- A curve that runs on the four rays has a radial velocity at the four points. -/
theorem planeDet_deriv_of_rays {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) {k₀ : ZMod 4} (hs : γ s = vertProj (Knot.wallPoint k₀))
    (hev : ∀ᶠ u in 𝓝 s, ∃ k, γ u = ‖γ u‖ • vertProj (Knot.wallPoint k)) :
    planeDet (γ s) (deriv γ s) = 0 := by
  have hne : ∀ᶠ u in 𝓝 s, ∀ k, k ≠ k₀ → γ u ≠ ‖γ u‖ • vertProj (Knot.wallPoint k) := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k = k₀
    · exact Eventually.of_forall fun _ h => absurd hk h
    · have h0 : γ s - ‖γ s‖ • vertProj (Knot.wallPoint k) ≠ 0 := by
        rw [hs, Knot.norm_vertProj_wallPoint, one_smul, sub_ne_zero]
        exact fun e => hk (Knot.injective_vertProj_wallPoint e).symm
      filter_upwards [(hγ.continuousAt.sub (hγ.continuousAt.norm.smul continuousAt_const)
        ).eventually_ne h0] with u hu _ e
      exact hu (sub_eq_zero.2 e)
  have hline : ∀ᶠ u in 𝓝 s, planeDet (γ s) (γ u) = 0 := by
    filter_upwards [hev, hne] with u ⟨k, hk⟩ hu
    obtain rfl : k = k₀ := by_contra fun h => hu k h hk
    rw [hs, hk]
    simp [planeDet]
    ring
  have hd : HasDerivAt (fun u => planeDet (γ s) (γ u)) (planeDet (γ s) (deriv γ s)) s := by
    have hc : ∀ j : Fin 2, HasDerivAt (fun u => γ u j) (deriv γ s j) s := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt
    exact ((hc 1).const_mul _).sub ((hc 0).const_mul _)
  exact hd.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hline)

/-- A diagram on the rays near the circle has no crossing on the circle. -/
theorem norm_ne_one_of_rays {δ : ℝ} (hδ : 0 < δ)
    (hrays : ∀ i t, |‖D i t‖ - 1| < δ →
      ∃ k, D i t = ‖D i t‖ • vertProj (Knot.wallPoint k)) :
    ∀ q ∈ D.crossings, ‖q‖ ≠ 1 := by
  rintro q ⟨i, j, s, t, hi, hj, hne⟩ hq
  have key : ∀ i s, D i s = q → ∃ c : ℝ, deriv (D i) s = c • q := by
    intro i s hs
    obtain ⟨k, hk⟩ := hrays i s (by rw [hs, hq, sub_self, abs_zero]; exact hδ)
    rw [hs, hq, one_smul] at hk
    have hev : ∀ᶠ u in 𝓝 s, |‖D i u‖ - 1| < δ :=
      (((D.contDiff i).continuous.norm.sub continuous_const).abs.continuousAt).eventually_lt
        continuousAt_const (show |‖D i s‖ - 1| < δ by rw [hs, hq, sub_self, abs_zero]; exact hδ)
    obtain ⟨c, hc⟩ := Reidemeister.exists_smul_eq_of_planeDet_eq_zero
      (norm_ne_zero_iff.1 (by rw [hs, hq]; exact one_ne_zero))
      (planeDet_deriv_of_rays ((D.contDiff i).differentiable (by simp) s) (hs.trans hk)
        (hev.mono fun u hu => hrays i u hu))
    exact ⟨c, by rw [hc, hs]⟩
  obtain ⟨c, hc⟩ := key i s hi
  obtain ⟨c', hc'⟩ := key j t hj
  refine D.planeDet_deriv_ne_zero (hi.trans hj.symm) hne ?_
  rw [hc, hc']
  simp [planeDet]
  ring

/-- The velocity of a link where it runs on a linear image of another link, read from the
velocities of the projections. -/
theorem deriv_eq_smul_of_mapsTo
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
    (hL : D.IsProjectionOf L) (hL' : D'.IsProjectionOf L')
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hAB : ∀ x, vertProj (A x) = B (vertProj x)) {i : Fin n} {t : ℝ} {j : Fin n'} {s k : ℝ}
    (hev : ∀ᶠ u in 𝓝 t, A (L i u) ∈ L'.carrier) (he : L' j s = A (L i t))
    (hd : deriv (D' j) s = k • B (deriv (D i) t)) :
    deriv (L' j) s = k • A (deriv (L i) t) := by
  obtain ⟨η, hη, hsub⟩ := Metric.eventually_nhds_iff.1 hev
  have hα : ContDiff ℝ ∞ fun u => A (L i u) := A.contDiff.comp (L.contDiff i)
  obtain ⟨j₁, ψ, -, hval, hder⟩ := L'.exists_lift_Icc hα (a := t - η / 2) (b := t + η / 2)
    (by linarith) fun u hu => hsub (by rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith [hu.1, hu.2])
  obtain ⟨c, -, hc⟩ := hder t ⟨by linarith, by linarith⟩
  have hsp : SameParam j₁ j (ψ t) s :=
    L'.injective ((hval t ⟨by linarith, by linarith⟩).symm.trans he.symm)
  have hαd : deriv (fun u => A (L i u)) t = A (deriv (L i) t) :=
    (A.hasFDerivAt.comp_hasDerivAt t ((L.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
  have hsame : deriv (L' j₁) (ψ t) = deriv (L' j) s := by
    obtain ⟨rfl, m, hm⟩ := hsp
    rw [show ψ t = s + m * (2 * Real.pi) by linarith,
      ← deriv_comp_add_const (L' j₁) (m * (2 * Real.pi)) s,
      funext fun u => (L'.periodic j₁).int_mul m u]
  rw [hαd, hsame] at hc
  have hp : c * k = 1 := by
    have h1 := congrArg vertProj hc
    rw [hAB, ← vertProjL_apply (c • _), map_smul, vertProjL_apply, hL'.vertProj_deriv,
      hL.vertProj_deriv, hd, smul_smul] at h1
    have hne : B (deriv (D i) t) ≠ 0 := fun h0 =>
      D'.deriv_ne_zero j s (by rw [hd, h0, smul_zero])
    exact (smul_left_injective ℝ hne (h1.symm.trans (one_smul ℝ _).symm))
  rw [hc, smul_smul, mul_comm, hp, one_smul]

/-- **A mutation in the unit disc lifts to a turned pair.** -/
theorem exists_turnedPair (h : IsMutationAlong D D' id a) :
    ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'),
      D.IsProjectionOf L ∧ D'.IsProjectionOf L' ∧ Nonempty (Knot.TurnedPair L L') := by
  classical
  set T := planeTurn a with hT
  have hTT : ∀ x, T (T x) = x := planeTurn_involutive a
  have hTn : ∀ x, ‖T x‖ = ‖x‖ := planeTurn_norm a
  have himg0 : ∀ q : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖q‖ →
      (q ∈ ⋃ j, range (D' j) ↔ q ∈ ⋃ i, range (D i)) := fun q hq =>
    h.image_outside q (by simpa using hq)
  have himg1 : ∀ q : EuclideanSpace ℝ (Fin 2), ‖q‖ ≤ 1 →
      (q ∈ ⋃ j, range (D' j) ↔ T q ∈ ⋃ i, range (D i)) := fun q hq => by
    have := h.image_inside (T q) (by simpa [hTn] using hq)
    rwa [id_eq, id_eq, ← hT, hTT] at this
  have hout : ∀ i t, 1 ≤ ‖D i t‖ → ∃ j s, ∃ c : ℝ, 0 < c ∧ D' j s = D i t ∧
      deriv (D' j) s = c • deriv (D i) t ∧ (D'.IsOver j s ↔ D.IsOver i t) := fun i t ht =>
    h.branch_outside i t (by simpa using ht)
  obtain ⟨ε, hε⟩ := h.branch_inside
  have hin : ∀ i t, ‖D i t‖ ≤ 1 → ∃ j s, ∃ c : ℝ, 0 < c ∧ D' j s = T (D i t) ∧
      deriv (D' j) s = (((ε : ℤ) : ℝ) * c) • T (deriv (D i) t) ∧
      (D'.IsOver j s ↔ D i t ∈ D.crossings ∧ (D.IsOver i t ↔ a = 2)) := fun i t ht => by
    obtain ⟨j, s, c, hc, h1, h2, h3⟩ :=
      hε (D i t) (mem_closedBall_zero_iff.2 ht) i t (deriv (D i) t) rfl (by simp)
    exact ⟨j, s, c, hc, h1, by simpa using h2, h3⟩
  -- the rays
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 2), |‖x‖ - 1| < δ →
      (x ∈ ⋃ i, range (D i) ↔ ∃ k, x = ‖x‖ • vertProj (Knot.wallPoint k)) := fun x hx => by
    simpa [discPoints_eq_range] using hrad x hx
  have hray : ∀ i t, |‖D i t‖ - 1| < δ → ∃ k, D i t = ‖D i t‖ • vertProj (Knot.wallPoint k) :=
    fun i t ht => (hmem _ ht).1 (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hray' : ∀ j s, |‖D' j s‖ - 1| < δ →
      ∃ k, D' j s = ‖D' j s‖ • vertProj (Knot.wallPoint k) := fun j s hs => by
    rcases le_total 1 ‖D' j s‖ with h1 | h1
    · exact (hmem _ hs).1 ((himg0 _ h1).1 (mem_iUnion.2 ⟨j, s, rfl⟩))
    · obtain ⟨k, hk⟩ := (hmem _ (by rwa [hTn])).1 ((himg1 _ h1).1 (mem_iUnion.2 ⟨j, s, rfl⟩))
      refine ⟨Knot.axisPerm a k, ?_⟩
      rw [hTn] at hk
      have := congrArg T hk
      rwa [hTT, hT, ← planeTurnEquiv_apply, map_smul, planeTurnEquiv_apply,
        planeTurn_vertProj_wallPoint] at this
  have hcirc := norm_ne_one_of_rays hδ hray
  have hcirc' := norm_ne_one_of_rays hδ hray'
  -- the heights
  obtain ⟨w, H, hw, hband, hscale, hsmooth, hover⟩ := exists_directionHeight D hcirc
  set σ := heightSign a with hσ
  set h₀ : Fin n → ℝ → ℝ := fun i t => H (D i t) (deriv (D i) t) with hh₀
  set h₁ : Fin n' → ℝ → ℝ := fun j s => if ‖D' j s‖ < 1
    then σ * H (T (D' j s)) (T (deriv (D' j) s)) else H (D' j s) (deriv (D' j) s) with hh₁
  have hper : ∀ {m : ℕ} (E : PlaneDiagram m) i t,
      deriv (E i) (t + 2 * Real.pi) = deriv (E i) t := fun E i t => E.periodic_deriv i t
  have hs₁ : ∀ j, ContDiff ℝ ∞ (h₁ j) := fun j => by
    have hc : Continuous fun u => ‖D' j u‖ := (D'.contDiff j).continuous.norm
    have hTd : ∀ u, deriv (fun u => T (D' j u)) u = T (deriv (D' j) u) := fun u =>
      ((planeTurnEquiv a).hasFDerivAt.comp_hasDerivAt u
        ((D'.contDiff j).differentiable (by simp) u).hasDerivAt).deriv
    have hsi := hsmooth (fun u => T (D' j u)) ((planeTurnEquiv a).contDiff.comp (D'.contDiff j))
      fun u h0 => D'.deriv_ne_zero j u
        ((planeTurnEquiv a).map_eq_zero_iff.1 ((hTd u).symm.trans h0))
    simp only [hTd] at hsi
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    rcases lt_trichotomy ‖D' j s‖ 1 with h1 | h1 | h1
    · refine ((contDiff_const (c := σ)).mul hsi).contDiffAt.congr_of_eventuallyEq (f₁ := h₁ j) ?_
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h1] with u hu
      exact if_pos hu
    · refine (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq (f₁ := h₁ j) ?_
      filter_upwards [((hc.sub continuous_const).abs.continuousAt).eventually_lt
        continuousAt_const (show |‖D' j s‖ - 1| < w by rw [h1, sub_self, abs_zero]; exact hw)]
        with u hu
      show (if _ then _ else _) = _
      split_ifs
      · rw [hband _ _ (by rw [hTn]; exact hu.le), mul_zero]
      · exact hband _ _ hu.le
    · refine (hsmooth _ (D'.contDiff j) (D'.deriv_ne_zero j)).contDiffAt.congr_of_eventuallyEq
        (f₁ := h₁ j) ?_
      filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h1] with u hu
      exact if_neg hu.not_gt
  have heq : ∀ (q : EuclideanSpace ℝ (Fin 2)) {u v}, u ≠ 0 → v ≠ 0 → planeDet u v = 0 →
      H q u = H q v := fun q {u v} hu hv hd => by
    obtain ⟨c, rfl⟩ := Reidemeister.exists_smul_eq_of_planeDet_eq_zero hu hd
    exact (hscale q u c fun hc => hv (by rw [hc, zero_smul])).symm
  -- each branch of the second diagram comes from a branch of the first
  have corr : ∀ j s, ‖D' j s‖ ≠ 1 → ∃ i t, ∃ c : ℝ, 0 < c ∧
      D i t = (if ‖D' j s‖ < 1 then T (D' j s) else D' j s) ∧
      h₁ j s = (if ‖D' j s‖ < 1 then σ else 1) * h₀ i t ∧
      deriv (D' j) s = (if ‖D' j s‖ < 1 then (((ε : ℤ) : ℝ) * c) • T (deriv (D i) t)
        else c • deriv (D i) t) ∧
      (D'.IsOver j s ↔ if ‖D' j s‖ < 1 then D i t ∈ D.crossings ∧ (D.IsOver i t ↔ a = 2)
        else D.IsOver i t) := by
    intro j s h1
    have hc : Continuous fun u => ‖D' j u‖ := (D'.contDiff j).continuous.norm
    rcases h1.lt_or_gt with hlt | hgt
    · have hTd : deriv (fun u => T (D' j u)) s = T (deriv (D' j) s) :=
        ((planeTurnEquiv a).hasFDerivAt.comp_hasDerivAt s
          ((D'.contDiff j).differentiable (by simp) s).hasDerivAt).deriv
      obtain ⟨i, t, hit, hpar⟩ := exists_parallel_branch D (γ := fun u => T (D' j u))
        (((planeTurnEquiv a).contDiff.comp (D'.contDiff j)).differentiable (by simp) s)
        ((hc.continuousAt.eventually_lt continuousAt_const hlt).mono fun u hu =>
          (himg1 _ hu.le).1 (mem_iUnion.2 ⟨j, u, rfl⟩))
      rw [hTd] at hpar
      obtain ⟨j₀, s₀, c, hc0, he, hd, ho⟩ := hin i t (by rw [hit, hTn]; exact hlt.le)
      have hne : T (deriv (D' j) s) ≠ 0 := fun h0 =>
        D'.deriv_ne_zero j s ((planeTurnEquiv a).map_eq_zero_iff.1 h0)
      obtain ⟨e, he'⟩ := Reidemeister.exists_smul_eq_of_planeDet_eq_zero (D.deriv_ne_zero i t) hpar
      have hsp : SameParam j₀ j s₀ s := by
        refine sameParam_of_parallel D' (by rw [he, hit, hTT]) ?_
        have hv : deriv (D' j) s = e • T (deriv (D i) t) := by
          have := congrArg (planeTurnEquiv a) he'
          rwa [map_smul, planeTurnEquiv_apply, planeTurnEquiv_apply, ← hT, hTT] at this
        rw [hd, hv]
        simp [planeDet]
        ring
      refine ⟨i, t, c, hc0, by rw [if_pos hlt, hit], ?_,
        by rw [if_pos hlt, ← D'.deriv_eq_of_sameParam hsp, hd],
        by rw [if_pos hlt, ← D'.over_iff_of_sameParam hsp, ho]⟩
      simp only [hh₁, hh₀, if_pos hlt]
      rw [hit, heq _ (D.deriv_ne_zero i t) hne hpar]
    · obtain ⟨i, t, hit, hpar⟩ := exists_parallel_branch D
        ((D'.contDiff j).differentiable (by simp) s)
        ((continuousAt_const.eventually_lt hc.continuousAt hgt).mono fun u hu =>
          (himg0 _ hu.le).1 (mem_iUnion.2 ⟨j, u, rfl⟩))
      obtain ⟨j₀, s₀, c, hc0, he, hd, ho⟩ := hout i t (by rw [hit]; exact hgt.le)
      have hsp : SameParam j₀ j s₀ s := by
        refine sameParam_of_parallel D' (he.trans hit) ?_
        rw [hd]
        calc planeDet (c • deriv (D i) t) (deriv (D' j) s)
            = c * planeDet (deriv (D i) t) (deriv (D' j) s) := by simp [planeDet]; ring
          _ = 0 := by rw [hpar, mul_zero]
      refine ⟨i, t, c, hc0, by rw [if_neg hgt.not_gt, hit], ?_,
        by rw [if_neg hgt.not_gt, ← D'.deriv_eq_of_sameParam hsp, hd],
        by rw [if_neg hgt.not_gt, ← D'.over_iff_of_sameParam hsp, ho]⟩
      simp only [hh₁, hh₀, if_neg hgt.not_gt, one_mul]
      rw [hit, heq _ (D.deriv_ne_zero i t) (D'.deriv_ne_zero j s) hpar]
  -- the second height has the order of the second diagram
  have hover₁ : ∀ i j s t, D' i s = D' j t → ¬ SameParam i j s t →
      (D'.IsOver i s ↔ h₁ j t < h₁ i s) := by
    intro j j' s s' hq hne
    have h1 : ‖D' j s‖ ≠ 1 := hcirc' _ ⟨j, j', s, s', rfl, hq.symm, hne⟩
    obtain ⟨i, t, c, hc, he, hh, hd, ho⟩ := corr j s h1
    obtain ⟨i', t', c', hc', he', hh', hd', -⟩ := corr j' s' (hq ▸ h1)
    rw [← hq] at he' hh' hd'
    have hit : D i t = D i' t' := he.trans he'.symm
    have hne₀ : ¬ SameParam i i' t t' := fun hsp => by
      refine D'.planeDet_deriv_ne_zero hq hne ?_
      rw [hd, hd', D.deriv_eq_of_sameParam hsp]
      split_ifs <;> simp [planeDet] <;> ring
    have key := hover i i' t t' hit hne₀
    have key' := hover i' i t' t hit.symm fun h => hne₀ h.symm
    rw [ho, hh, hh']
    split_ifs with hlt
    · rw [and_iff_right (show D i t ∈ D.crossings from ⟨i, i', t, t', rfl, hit.symm, hne₀⟩)]
      by_cases ha : a = 2
      · simpa [hσ, heightSign, ha, hh₀] using key
      · have hx := D.isOver_xor hit hne₀
        simp only [hσ, heightSign, ha, if_false, iff_false, neg_mul, one_mul, neg_lt_neg_iff]
        exact ⟨fun hn => key'.1 (by_contra fun h => hn (hx.2 h)), fun hl hp =>
          (hx.1 hp) (key'.2 hl)⟩
    · simpa [hh₀] using key
  obtain ⟨L, hL, hLz⟩ := D.exists_isProjectionOf_of_height h₀
    (fun i => hsmooth _ (D.contDiff i) (D.deriv_ne_zero i))
    (fun i t => by simp only [hh₀, D.periodic i t, hper]) hover
  obtain ⟨L', hL', hLz'⟩ := D'.exists_isProjectionOf_of_height h₁ hs₁
    (fun j t => by simp only [hh₁, D'.periodic j t, hper]) hover₁
  -- the heights of corresponding points
  have hpoint : ∀ x, x ∈ L.carrier ↔ ∃ i t, D i t = vertProj x ∧ h₀ i t = x 2 := fun x => by
    rw [Knot.Link.mem_carrier]
    refine exists_congr fun i => exists_congr fun t => ⟨fun e => ?_, fun e => ?_⟩
    · rw [← e, ← hL.1, ← hLz]
      exact ⟨rfl, rfl⟩
    · exact eq_of_vertProj_eq_of_apply_two_eq (by rw [← hL.1, e.1]) (by rw [hLz, e.2])
  have hpoint' : ∀ x, x ∈ L'.carrier ↔ ∃ j s, D' j s = vertProj x ∧ h₁ j s = x 2 := fun x => by
    rw [Knot.Link.mem_carrier]
    refine exists_congr fun j => exists_congr fun s => ⟨fun e => ?_, fun e => ?_⟩
    · rw [← e, ← hL'.1, ← hLz']
      exact ⟨rfl, rfl⟩
    · exact eq_of_vertProj_eq_of_apply_two_eq (by rw [← hL'.1, e.1]) (by rw [hLz', e.2])
  have hσσ : ∀ y : ℝ, σ * (σ * y) = y := fun y => by
    rw [hσ, heightSign]
    split_ifs <;> simp
  have hmem_in : ∀ x, ‖vertProj x‖ < 1 → (x ∈ L'.carrier ↔ Knot.axisTurn a x ∈ L.carrier) := by
    intro x hx
    rw [hpoint, hpoint', vertProj_axisTurn, ← hT, axisTurn_apply_two, ← hσ]
    constructor
    · rintro ⟨j, s, hjs, hz⟩
      rw [← hjs] at hx
      obtain ⟨i, t, c, -, he, hh, -, -⟩ := corr j s hx.ne
      rw [if_pos hx] at he hh
      exact ⟨i, t, by rw [he, hjs], by rw [← hz, hh, hσσ]⟩
    · rintro ⟨i, t, hit, hz⟩
      have hlt : ‖D i t‖ < 1 := by rw [hit, hTn]; exact hx
      obtain ⟨j, s, c, hc, he, hd, -⟩ := hin i t hlt.le
      have hjs : D' j s = vertProj x := by rw [he, hit, hTT]
      refine ⟨j, s, hjs, ?_⟩
      have hlt' : ‖D' j s‖ < 1 := by rw [hjs]; exact hx
      have hTd : T (deriv (D' j) s) = (((ε : ℤ) : ℝ) * c) • deriv (D i) t := by
        rw [hd, hT, ← planeTurnEquiv_apply, map_smul, planeTurnEquiv_apply, planeTurn_involutive]
      show (if _ then _ else _) = _
      rw [if_pos hlt', hTd, hscale _ _ _ (mul_ne_zero (by simp) hc.ne'), he, hTT]
      rw [show H (D i t) (deriv (D i) t) = h₀ i t from rfl, hz, hσσ]
  have hmem_out : ∀ x, 1 ≤ ‖vertProj x‖ → (x ∈ L'.carrier ↔ x ∈ L.carrier) := by
    intro x hx
    rw [hpoint, hpoint']
    constructor
    · rintro ⟨j, s, hjs, hz⟩
      rcases hx.lt_or_eq with hgt | h1
      · rw [← hjs] at hgt
        obtain ⟨i, t, c, -, he, hh, -, -⟩ := corr j s hgt.ne'
        rw [if_neg hgt.not_gt] at he hh
        exact ⟨i, t, he.trans hjs, by rw [← hz, hh, one_mul]⟩
      · obtain ⟨i, t, hit⟩ : ∃ i t, D i t = vertProj x := by
          have := (himg0 _ hx).1 (mem_iUnion.2 ⟨j, s, hjs⟩)
          simpa using this
        refine ⟨i, t, hit, ?_⟩
        rw [← hz, hh₀, hh₁]
        simp only [hjs, ← h1, lt_irrefl, if_false, hit]
        rw [hband _ _ (by rw [← h1, sub_self, abs_zero]; exact hw.le),
          hband _ _ (by rw [← h1, sub_self, abs_zero]; exact hw.le)]
    · rintro ⟨i, t, hit, hz⟩
      obtain ⟨j, s, c, hc, he, hd, -⟩ := hout i t (by rw [hit]; exact hx)
      refine ⟨j, s, he.trans hit, ?_⟩
      show (if _ then _ else _) = _
      rw [if_neg (by rw [he, hit]; exact hx.not_gt), hd, hscale _ _ _ hc.ne', he, ← hz]
  have hwall : ∀ x, |‖vertProj x‖ - 1| ≤ min (min w (δ / 2)) (1 / 2) →
      (x ∈ L.carrier ↔ ∃ k, x = ‖vertProj x‖ • Knot.wallPoint k) := by
    intro x hx
    simp only [le_min_iff] at hx
    have hxδ : |‖vertProj x‖ - 1| < δ := hx.1.2.trans_lt (half_lt_self hδ)
    rw [hpoint]
    constructor
    · rintro ⟨i, t, hit, hz⟩
      obtain ⟨k, hk⟩ := hray i t (by rwa [hit])
      rw [hit] at hk
      refine ⟨k, eq_of_vertProj_eq_of_apply_two_eq (by rw [vertProj_smul]; exact hk) ?_⟩
      rw [← hz, hh₀]
      simp only [hit, hband _ _ hx.1.1, PiLp.smul_apply, smul_eq_mul]
      simp [Knot.wallPoint]
    · rintro ⟨k, hk⟩
      have hq : vertProj x ∈ ⋃ i, range (D i) :=
        (hmem _ hxδ).2 ⟨k, by conv_lhs => rw [hk, vertProj_smul]⟩
      obtain ⟨i, t, hit⟩ : ∃ i t, D i t = vertProj x := by simpa using hq
      refine ⟨i, t, hit, ?_⟩
      rw [show h₀ i t = H (D i t) (deriv (D i) t) from rfl, hit, hband _ _ hx.1.1, hk]
      simp [Knot.wallPoint]
  refine ⟨L, L', hL, hL', ⟨{
    axis := a
    width := min (min w (δ / 2)) (1 / 2)
    width_pos := lt_min (lt_min hw (half_pos hδ)) (by norm_num)
    width_lt := (min_le_right _ _).trans_lt (by norm_num)
    mem_wall := hwall
    mem_inside := hmem_in
    mem_outside := hmem_out
    insideReversed := decide (ε = -1)
    deriv_inside := fun i t j s hlt he => ?_
    deriv_outside := fun i t j s hgt he => ?_ }⟩⟩
  · have hproj : D' j s = T (D i t) := by rw [hL'.1, he, vertProj_axisTurn, hL.1]
    rw [← hL.1] at hlt
    have hlt' : ‖D' j s‖ < 1 := by rw [hproj, hTn]; exact hlt
    obtain ⟨i', t', c, hc, he', hh, hd, -⟩ := corr j s hlt'.ne
    rw [if_pos hlt'] at he' hh hd
    have hsp : SameParam i' i t' t := L.injective (eq_of_vertProj_eq_of_apply_two_eq
      (by rw [← hL.1, ← hL.1, he', hproj, hTT]) (by
        have := congrArg (fun x => x 2) he
        simp only [hLz', axisTurn_apply_two, hh] at this
        exact (hLz i' t').trans (mul_right_injective₀ (fun h0 => by simpa [h0] using hσσ 1) this)))
    refine ⟨c, hc, ?_⟩
    rw [deriv_eq_smul_of_mapsTo hL hL' (Knot.axisTurn a) T (vertProj_axisTurn a)
      (((vertProjL.continuous.comp (L.contDiff i).continuous).norm.continuousAt.eventually_lt
        continuousAt_const (show ‖vertProj (L i t)‖ < 1 by rw [← hL.1]; exact hlt)).mono
        fun u hu => by
          rw [hmem_in _ (by rwa [Knot.norm_vertProj_axisTurn]), Knot.axisTurn_axisTurn]
          exact Knot.Link.apply_mem_carrier L i u) he
      (k := ((ε : ℤ) : ℝ) * c) (by rw [hd, D.deriv_eq_of_sameParam hsp])]
    congr 1
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  · have hproj : D' j s = D i t := by rw [hL'.1, he, hL.1]
    rw [← hL.1] at hgt
    have hgt' : 1 < ‖D' j s‖ := by rw [hproj]; exact hgt
    obtain ⟨i', t', c, hc, he', hh, hd, -⟩ := corr j s hgt'.ne'
    rw [if_neg hgt'.not_gt] at he' hh hd
    have hsp : SameParam i' i t' t := L.injective (eq_of_vertProj_eq_of_apply_two_eq
      (by rw [← hL.1, ← hL.1, he', hproj]) (by
        have := congrArg (fun x => x 2) he
        simp only [hLz', hh, one_mul] at this
        exact (hLz i' t').trans this))
    refine ⟨c, hc, ?_⟩
    rw [deriv_eq_smul_of_mapsTo hL hL' (ContinuousLinearEquiv.refl ℝ _) id (fun _ => rfl)
      ((continuousAt_const.eventually_lt
        (vertProjL.continuous.comp (L.contDiff i).continuous).norm.continuousAt
        (show 1 < ‖vertProj (L i t)‖ by rw [← hL.1]; exact hgt)).mono fun u hu => by
          show L i u ∈ L'.carrier
          exact (hmem_out _ hu.le).2 (Knot.Link.apply_mem_carrier L i u)) he
      (k := c) (by rw [hd, D.deriv_eq_of_sameParam hsp]; rfl)]
    rfl

end StandardForms.OddMutation
