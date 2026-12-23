/-
Closed locally flat surfaces of simply connected 3-manifolds.
-/
import Canon.Lemmas.Covering.CocyclePotential
import Canon.Lemmas.Manifold3.FlatSides
import Canon.Lemmas.TopManifold.FlatSideSubmanifold

/-!
# Separation by locally flat surfaces

In a simply connected 3-manifold without boundary a closed locally flat surface is the frontier of
a closed set, which is a half-space in a chart at each point of the surface: the parity of the
crossings with the surface is a local cocycle, and a local cocycle of a simply connected space has a
potential.

## Main results

* `TopManifold.exists_flatSide_of_simplyConnected`: the closed set.
-/

open Set Filter Topology

noncomputable section

namespace TopManifold

variable {M : Type*} [TopologicalSpace M] {S : Set M}
  (Φ : S → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))

open Classical in
/-- The parity of the crossings with a surface between a point and one near it, by flat charts: the
side of the chart of the first point, or, for two points of the surface, the comparison of their
charts. -/
private def crossing (x y : M) : ℤˣ :=
  if hx : x ∈ S then
    if hy : y ∈ S then
      if SameSideAt S (fun p => Φ ⟨x, hx⟩ p 2) (fun p => Φ ⟨y, hy⟩ p 2) y then 1 else -1
    else if 0 < Φ ⟨x, hx⟩ y 2 then 1 else -1
  else 1

variable {Φ}

open Classical in
private theorem isLocalCocycle_crossing (hS : IsClosed S) (hx : ∀ x : S, (x : M) ∈ (Φ x).source)
    (hΦ : ∀ x, IsFlatChart S (Φ x)) : IsLocalCocycle (crossing Φ) where
  self x := by
    by_cases h : x ∈ S
    · simp only [crossing, dif_pos h]
      exact if_pos ((hΦ ⟨x, h⟩).sameSideAt_self (hx ⟨x, h⟩))
    · exact dif_neg h
  trans x := by
    by_cases h : x ∈ S
    · filter_upwards [(Φ ⟨x, h⟩).open_source.mem_nhds (hx ⟨x, h⟩)] with y hy
      have hcont : ContinuousAt (fun z => Φ ⟨x, h⟩ z 2) y :=
        (PiLp.continuous_apply 2 _ 2).continuousAt.comp ((Φ ⟨x, h⟩).continuousAt hy)
      by_cases hyS : y ∈ S
      · have hor := (hΦ ⟨x, h⟩).sameSideAt_or (hΦ ⟨y, hyS⟩) hy (hx ⟨y, hyS⟩) hyS
        rcases hor with hs | hs
        · have hxy : crossing Φ x y = 1 := by
            simp only [crossing, dif_pos h, dif_pos hyS, if_pos hs]
          filter_upwards [hs, eventually_eventually_nhds.2 hs] with z hz hz'
          rw [hxy, one_mul]
          by_cases hzS : z ∈ S
          · simp only [crossing, dif_pos h, dif_pos hyS, dif_pos hzS]
            exact if_congr ⟨fun H => SameSideAt.trans (SameSideAt.symm hz') H,
              fun H => SameSideAt.trans hz' H⟩ rfl rfl
          · simp only [crossing, dif_pos h, dif_pos hyS, dif_neg hzS]
            have := hz.resolve_left hzS
            exact if_congr ⟨fun H => (pos_iff_pos_of_mul_pos this).1 H,
              fun H => (pos_iff_pos_of_mul_pos this).2 H⟩ rfl rfl
        · have hxy : crossing Φ x y = -1 := by
            simp only [crossing, dif_pos h, dif_pos hyS]
            exact if_neg fun H => (hΦ ⟨x, h⟩).not_sameSideAt_both hy hyS H hs
          filter_upwards [hs, eventually_eventually_nhds.2 hs,
            (Φ ⟨x, h⟩).open_source.mem_nhds hy,
            (Φ ⟨y, hyS⟩).open_source.mem_nhds (hx ⟨y, hyS⟩)] with z hz hz' hzx hzy
          rw [hxy]
          by_cases hzS : z ∈ S
          · simp only [crossing, dif_pos h, dif_pos hyS, dif_pos hzS]
            rcases (hΦ ⟨y, hyS⟩).sameSideAt_or (hΦ ⟨z, hzS⟩) hzy (hx ⟨z, hzS⟩) hzS with H | H
            · rw [if_pos H, if_neg fun H' => (hΦ ⟨x, h⟩).not_sameSideAt_both hzx hzS H'
                (SameSideAt.trans hz' H.neg), mul_one]
            · have H' : SameSideAt S (fun p => Φ ⟨x, h⟩ p 2) (fun p => Φ ⟨z, hzS⟩ p 2) z := by
                simpa using SameSideAt.trans hz' H.neg
              rw [if_pos H', if_neg fun H'' =>
                (hΦ ⟨y, hyS⟩).not_sameSideAt_both hzy hzS H'' H, neg_mul_neg, one_mul]
          · simp only [crossing, dif_pos h, dif_pos hyS, dif_neg hzS]
            have hzz := hz.resolve_left hzS
            simp only [Pi.neg_apply, mul_neg, Left.neg_pos_iff] at hzz
            by_cases H : 0 < Φ ⟨x, h⟩ z 2
            · rw [if_pos H, if_neg fun H' => hzz.not_ge (mul_pos H H').le, neg_mul_neg, one_mul]
            · have H' : 0 < Φ ⟨y, hyS⟩ z 2 := by
                by_contra H'
                exact hzz.not_ge (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 H) (not_lt.1 H'))
              rw [if_neg H, if_pos H', mul_one]
      · have h0 : Φ ⟨x, h⟩ y 2 ≠ 0 := fun h0 => hyS ((hΦ ⟨x, h⟩ y hy).2 h0)
        have hev : ∀ᶠ z in 𝓝 y, (0 < Φ ⟨x, h⟩ z 2 ↔ 0 < Φ ⟨x, h⟩ y 2) := by
          rcases h0.lt_or_gt with h0 | h0
          · filter_upwards [hcont.eventually (gt_mem_nhds h0)] with z hz
            exact iff_of_false hz.not_gt h0.not_gt
          · filter_upwards [hcont.eventually (lt_mem_nhds h0)] with z hz
            exact iff_of_true hz h0
        filter_upwards [hev, hS.isOpen_compl.mem_nhds hyS] with z hz hzS
        have hyz : crossing Φ y z = 1 := dif_neg hyS
        rw [hyz, mul_one]
        simp only [crossing, dif_pos h, dif_neg hyS, dif_neg hzS]
        exact if_congr hz rfl rfl
    · filter_upwards [hS.isOpen_compl.mem_nhds h] with y hy
      refine Eventually.of_forall fun z => ?_
      have h1 : ∀ w, crossing Φ x w = 1 := fun w => dif_neg h
      have h2 : crossing Φ y z = 1 := dif_neg hy
      rw [h1, h1, h2, one_mul]

/-- **A closed locally flat surface of a simply connected 3-manifold without boundary is the
frontier of a closed set**, which is a half-space in a chart at each point of the surface. -/
theorem exists_flatSide_of_simplyConnected [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (hM : ∀ x : M, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source)
    (hS : IsClosed S) (h : ∀ x ∈ S, HasFlatChartAt 3 2 S x) :
    ∃ P : Set M, IsClosed P ∧ frontier P = S ∧ ∀ x ∈ S, IsFlatSideAt 2 P x := by
  classical
  choose Φ hx hΦ using fun x : S => (h x x.2).exists_isFlatChart
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨g, hg⟩ := (isLocalCocycle_crossing hS hx hΦ).exists_potential x₀
    (MonoidHom.ext fun p => by
      rw [Subsingleton.elim p 1, map_one, map_one])
  have hoff : ∀ y ∉ S, ∀ᶠ z in 𝓝 y, z ∉ S ∧ g z = g y := fun y hy => by
    filter_upwards [hg y, hS.isOpen_compl.mem_nhds hy] with z hz hzS
    exact ⟨hzS, hz.trans (by rw [crossing, dif_neg hy, mul_one])⟩
  let P : Set M := {y | y ∈ S ∨ g y = 1}
  have hP : IsClosed P := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    have hy' : y ∉ S ∧ g y ≠ 1 := by simpa [P, not_or] using hy
    filter_upwards [hoff y hy'.1] with z hz
    simp [P, hz.1, hz.2, hy'.2]
  have hflat : ∀ x ∈ S, IsFlatSideAt 2 P x := fun x hxS => by
    let e : ℝ := ((g x : ℤ) : ℝ)
    have he : e = 1 ∧ g x = 1 ∨ e = -1 ∧ g x = -1 := by
      rcases Int.units_eq_one_or (g x) with h1 | h1
      · exact Or.inl ⟨by simp [e, h1], h1⟩
      · exact Or.inr ⟨by simp [e, h1], h1⟩
    have he0 : e ≠ 0 := by rcases he with he | he <;> rw [he.1] <;> norm_num
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hg x)
    let F : M → EuclideanSpace ℝ (Fin 2) × ℝ := fun y =>
      (!₂[Φ ⟨x, hxS⟩ y 0, Φ ⟨x, hxS⟩ y 1], e * Φ ⟨x, hxS⟩ y 2)
    have hFc : ContinuousOn F (U ∩ (Φ ⟨x, hxS⟩).source) := by
      have hc : ContinuousOn (Φ ⟨x, hxS⟩) (U ∩ (Φ ⟨x, hxS⟩).source) :=
        (Φ ⟨x, hxS⟩).continuousOn.mono inter_subset_right
      have hj : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
          ((!₂[v 0, v 1] : EuclideanSpace ℝ (Fin 2)), e * v 2) := by fun_prop
      exact hj.comp_continuousOn hc
    refine IsFlatSideAt.of_injOn hM (hUo.inter (Φ ⟨x, hxS⟩).open_source) hFc ?_ ?_
      ⟨hxU, hx ⟨x, hxS⟩⟩ ?_
    · intro y hy z hz hyz
      refine (Φ ⟨x, hxS⟩).injOn hy.2 hz.2 (PiLp.ext fun i => ?_)
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => w.1 0) hyz
      have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => w.1 1) hyz
      have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => w.2) hyz
      fin_cases i
      · simpa [F] using h1
      · simpa [F] using h2
      · exact mul_left_cancel₀ he0 h3
    · rintro y ⟨hyU, hy⟩
      have hgy := hU y hyU
      by_cases hyS : y ∈ S
      · have h0 : Φ ⟨x, hxS⟩ y 2 = 0 := (hΦ _ y hy).1 hyS
        simp [P, F, hyS, h0]
      · have h0 : Φ ⟨x, hxS⟩ y 2 ≠ 0 := fun h0 => hyS ((hΦ _ y hy).2 h0)
        rw [crossing, dif_pos hxS, dif_neg hyS] at hgy
        have h1 : y ∈ P ↔ g y = 1 := or_iff_right hyS
        rw [h1, hgy]
        show _ ↔ 0 ≤ e * Φ ⟨x, hxS⟩ y 2
        rcases he with he | he <;> rw [he.1, he.2] <;> rcases h0.lt_or_gt with h0 | h0
        · rw [if_neg h0.not_gt, one_mul, one_mul]
          exact iff_of_false (by decide) h0.not_ge
        · rw [if_pos h0, one_mul, one_mul]
          exact iff_of_true rfl h0.le
        · rw [if_neg h0.not_gt, neg_mul_neg, one_mul, neg_one_mul]
          exact iff_of_true rfl (by linarith)
        · rw [if_pos h0, mul_one, neg_one_mul]
          exact iff_of_false (by decide) (by linarith)
    · show e * Φ ⟨x, hxS⟩ x 2 = 0
      rw [(hΦ ⟨x, hxS⟩ x (hx ⟨x, hxS⟩)).1 hxS, mul_zero]
  refine ⟨P, hP, Subset.antisymm (fun y hy => ?_) fun x hxS => (hflat x hxS).mem_frontier, hflat⟩
  by_contra hyS
  have hyP : y ∈ P := hP.frontier_subset hy
  have h1 : g y = 1 := hyP.resolve_left hyS
  refine hy.2 (mem_interior_iff_mem_nhds.2 ?_)
  filter_upwards [hoff y hyS] with z hz
  exact Or.inr (hz.2.trans h1)

end TopManifold
