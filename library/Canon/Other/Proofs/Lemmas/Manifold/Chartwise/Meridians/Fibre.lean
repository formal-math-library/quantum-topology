import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.Layer
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.Push
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Other.Proofs.Lemmas.Manifold.Surface.FibreBands

/-!
# The circles in which a surface crosses the slices of a thickened graph

A map of a closed oriented surface to the shell of a thickened graph is, for some edges, cut by
disjoint bands inside their tubes: the map is pushed off the middle slices over the complement of
the cores, each side of a band to its side of the slice, and the crossing of an edge turns along
loops as the dual maps of its bands together.

## Main definitions

* `Canon.GraphThickening.SliceCircles`: such bands with their push.

## Main results

* `Canon.GraphThickening.nonempty_sliceCircles`: they exist.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff Real unitInterval

namespace Canon

namespace GraphThickening

variable {X : Type*} [TopologicalSpace X] {T : GraphThickening X} {S : ClosedOrientedManifold 2}

/-- The crossing of an edge along a map to the shell. -/
def crossingAlong (p : C(S.carrier, T.shell)) (i : Fin T.edgeCount) : C(S.carrier, Circle) :=
  ⟨fun y => T.crossingFun i (p y), continuous_crossingFun_comp p i⟩

/-- Disjoint bands in the tubes of some edges that cut a map to the shell at the middle slices. -/
structure SliceCircles (p : C(S.carrier, T.shell)) (E : Finset (Fin T.edgeCount)) where
  /-- The number of circles. -/
  count : ℕ
  /-- The bands about the circles. -/
  band : Fin count → ℝ × ℝ → S.carrier
  /-- The edge of each circle. -/
  label : Fin count → E
  isAnnularBand : ∀ c, IsAnnularBand (𝓡 2) (band c)
  disjoint : Pairwise (Disjoint on fun c => range (band c))
  mem_target : ∀ c q, (p (band c q) : X) ∈ (T.tube (label c).1).target
  /-- The map off the middle slices. -/
  push : C(coreCompl band, T.cutShell (E : Set (Fin T.edgeCount)))
  /-- The motion of the map to the pushed one. -/
  motion : C(I × coreCompl band, T.shell)
  motion_zero : ∀ y, motion (0, y) = p y
  motion_one : ∀ y, (motion (1, y) : X) = push y
  motion_mem : ∀ c q (h : band c q ∈ coreCompl band) u,
    (motion (u, ⟨band c q, h⟩) : X) ∈ T.layer (label c).1 (Ioo 0 1)
  push_mem : ∀ c q (h : band c q ∈ coreCompl band),
    (0 < q.2 → (push ⟨band c q, h⟩ : X) ∈ T.layer (label c).1 (Ico (7 / 8) 1)) ∧
      (q.2 < 0 → (push ⟨band c q, h⟩ : X) ∈ T.layer (label c).1 (Ioc 0 (1 / 8)))
  degree : ∀ (i : E) (x : S.carrier) (a : FundamentalGroup S.carrier x),
    circleDegreeHom (crossingAlong p i.1) x a = ∏ c ∈ Finset.univ.filter (fun c => label c = i),
      circleDegreeHom ⟨IsAnnularBand.dualMap (band c),
        continuous_induced_rng.2 ((isAnnularBand c).contMDiff_dualMap.continuous)⟩ x a

/-- A map close to a crossing does not take a value near minus one outside the tube. -/
theorem IsNearCrossing.mem_target {p : C(S.carrier, T.shell)} {i : Fin T.edgeCount}
    {θ : C(S.carrier, Circle)} (hθ : IsNearCrossing p i θ) {β : ℝ} (hβ : |β - 1 / 2| ≤ 1 / 16)
    {y : S.carrier} (hy : θ y = Circle.exp (2 * π * β)) :
    (p y : X) ∈ (T.tube i).target := by
  by_contra hp
  have h := hθ y
  rw [crossingFun, if_neg hp, hy, one_div, ← Circle.exp_neg] at h
  have hb := abs_le.1 hβ
  have hpos := Real.pi_pos
  rcases le_or_gt β (1 / 2) with hh | hh
  · rcases hh.eq_or_lt with rfl | hlt
    · rw [show -(2 * π * (1 / 2 : ℝ)) = -π by ring, show Circle.exp (-π) = Circle.exp π from
        Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩, Circle.arg_exp (by linarith) le_rfl,
        abs_of_pos hpos] at h
      linarith
    · rw [Circle.arg_exp (by nlinarith) (by nlinarith), abs_neg, abs_of_pos (by nlinarith)] at h
      nlinarith
  · rw [show Circle.exp (-(2 * π * β)) = Circle.exp (2 * π - 2 * π * β) by
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_two_pi, one_mul],
      Circle.arg_exp (by nlinarith) (by nlinarith), abs_of_pos (by nlinarith)] at h
    nlinarith

/-- Maps to the shell of a thickened graph have slice circles. -/
theorem nonempty_sliceCircles (p : C(S.carrier, T.shell)) (E : Finset (Fin T.edgeCount)) :
    Nonempty (SliceCircles p E) := by
  classical
  choose θ β hθs hβ hθ hreg using fun i => exists_regularValue_near_neg_one S (crossingAlong p i)
    (by positivity : (0 : ℝ) < π / 8)
  have hnear : ∀ i, IsNearCrossing p i (θ i) := hθ
  have hO : ∀ i, IsOpen {y : S.carrier | (p y : X) ∈ (T.tube i).target} := fun i =>
    (T.tube i).open_target.preimage (continuous_subtype_val.comp p.continuous)
  choose n b hb hbd hbO hbfib hbside using fun i : E =>
    exists_fibreBands (hθs i.1) (hreg i.1) (hO i.1) fun y hy => (hnear i.1).mem_target (hβ i.1) hy
  let idx := (Fintype.equivFin (Σ i : E, Fin (n i))).symm
  let band : Fin (Fintype.card (Σ i : E, Fin (n i))) → ℝ × ℝ → S.carrier :=
    fun c => b (idx c).1 (idx c).2
  have hband : ∀ c, IsAnnularBand (𝓡 2) (band c) := fun c => hb _ _
  have hmem : ∀ c q, (p (band c q) : X) ∈ (T.tube (idx c).1.1).target := fun c q =>
    hbO _ _ (mem_range_self q)
  have hdis : Pairwise (Disjoint on fun c => range (band c)) := by
    intro c d hcd
    rcases hc : idx c with ⟨i, j⟩
    rcases hd : idx d with ⟨i', j'⟩
    change Disjoint (range (band c)) (range (band d))
    rcases eq_or_ne i i' with rfl | hii
    · have hjj : j ≠ j' := fun h => hcd (idx.injective (by rw [hc, hd, h]))
      rw [show band c = b i j from congrArg (fun x : Σ i : E, Fin (n i) => b x.1 x.2) hc,
        show band d = b i j' from congrArg (fun x : Σ i : E, Fin (n i) => b x.1 x.2) hd]
      exact hbd i hjj
    · refine disjoint_left.2 fun x ⟨q, hq⟩ ⟨q', hq'⟩ => ?_
      have h1 := hmem c q
      have h2 := hmem d q'
      rw [hq, hc] at h1
      rw [hq', hd] at h2
      exact (T.disjoint_tube fun h => hii (Subtype.ext h)).notMem_of_mem_left h1 h2
  have hbidx : ∀ x : Σ i : E, Fin (n i), band (idx.symm x) = b x.1 x.2 := fun x =>
    congrArg (fun x : Σ i : E, Fin (n i) => b x.1 x.2) (idx.apply_symm_apply x)
  have hoff : coreCompl band = offFibres E θ β := Set.ext fun y => by
    constructor
    · intro hy i hi h
      obtain ⟨j, t, ht⟩ := (hbfib ⟨i, hi⟩ y).1 h
      refine hy (idx.symm ⟨⟨i, hi⟩, j⟩) t ?_
      rw [hbidx]
      exact ht
    · intro hy c t ht
      exact hy (idx c).1.1 (idx c).1.2 ((hbfib (idx c).1 y).2 ⟨(idx c).2, t, ht⟩)
  obtain ⟨q₀, H₀, hH0, hH1, hHtube, -⟩ :=
    exists_push p E (fun i _ => hnear i) (fun i _ => hβ i)
  let ι : C(coreCompl band, offFibres E θ β) :=
    ⟨Set.inclusion hoff.le, continuous_inclusion hoff.le⟩
  refine ⟨{
    count := _, band := band, label := fun c => (idx c).1, isAnnularBand := hband,
    disjoint := hdis, mem_target := hmem, push := q₀.comp ι,
    motion := H₀.comp ((ContinuousMap.id I).prodMap ι),
    motion_zero := fun y => hH0 (ι y), motion_one := fun y => hH1 (ι y),
    motion_mem := fun c q h u =>
      (hHtube (idx c).1.1 (idx c).1.2 (ι ⟨band c q, h⟩) (hmem c q)).1 u,
    push_mem := fun c q h => ?_, degree := fun i x a => ?_ }⟩
  · obtain ⟨s, hs, hθs', hpos, hneg⟩ := hbside (idx c).1 (idx c).2 q
    have h2 := (hHtube (idx c).1.1 (idx c).1.2 (ι ⟨band c q, h⟩) (hmem c q)).2 s hθs'
    rw [abs_lt] at hs
    exact ⟨fun hq => h2.2 ⟨hpos hq, by linarith [hs.2]⟩,
      fun hq => h2.1 ⟨by linarith [hs.1], hneg hq⟩⟩
  -- the crossing turns as the dual maps
  set F := Finset.univ.filter fun c => (idx c).1 = i
  let D : Fin (Fintype.card (Σ i : E, Fin (n i))) → C(S.carrier, Circle) := fun c =>
    ⟨IsAnnularBand.dualMap (band c),
      continuous_induced_rng.2 ((hband c).contMDiff_dualMap.continuous)⟩
  change _ = ∏ c ∈ F, circleDegreeHom (D c) x a
  rw [← circleDegreeHom_prod]
  refine DFunLike.congr_fun (?_ : circleDegreeHom (crossingAlong p i.1) x =
    circleDegreeHom (∏ c ∈ F, D c) x) a
  set z : S.carrier → Circle :=
    fun y => θ i.1 y / ((∏ c ∈ F, D c) y * Circle.exp (2 * π * β i.1 + π)) with hz
  have hprod : ∀ y, (∏ c ∈ F, D c) y = ∏ c ∈ F, D c y := fun y => by
    rw [ContinuousMap.coe_prod, Finset.prod_apply]
  have hone : ∀ y c, c ∈ F → y ∉ range (band c) → D c y = 1 := fun y c _ hy =>
    (hband c).dualMap_eq_one fun ⟨q, _, hq⟩ => hy ⟨q, hq⟩
  -- the quotient avoids minus one
  have hslit : ∀ y, z y ≠ Circle.exp π := by
    intro y hy
    have heq : θ i.1 y = (∏ c ∈ F, D c) y * Circle.exp (2 * π * β i.1) := by
      rw [hz, div_eq_iff_eq_mul] at hy
      rw [hy, mul_comm, mul_assoc, ← Circle.exp_add, show 2 * π * β i.1 + π + π =
        2 * π * β i.1 + 2 * π by ring, Circle.exp_add (2 * π * β i.1) (2 * π),
        Circle.exp_two_pi, mul_one]
    by_cases hc : ∃ c ∈ F, y ∈ range (band c)
    · obtain ⟨c, hcF, q, rfl⟩ := hc
      rw [hprod, Finset.prod_eq_single_of_mem c hcF fun d hdF hdc => hone _ d hdF fun h =>
          disjoint_left.1 (hdis hdc) h (mem_range_self q),
        show D c (band c q) = Band.phase q.2 from (hband c).dualMap_apply q] at heq
      obtain ⟨rfl⟩ : i = (idx c).1 := (Finset.mem_filter.1 hcF).2.symm
      obtain ⟨r, hr, hθr, hpos, hneg⟩ := hbside (idx c).1 (idx c).2 q
      rw [show b (idx c).1 (idx c).2 q = band c q from rfl] at hθr
      rcases eq_or_ne q.2 0 with hq | hq
      · have hfix : θ (idx c).1.1 (band c q) = Circle.exp (2 * π * β (idx c).1.1) :=
          (hbfib _ _).2 ⟨(idx c).2, q.1, by
            change b (idx c).1 (idx c).2 (q.1, 0) = b (idx c).1 (idx c).2 q
            rw [← hq]⟩
        rw [hfix, hq, Band.phase, Band.step_eq_half_iff.2 rfl,
          show 2 * π * (1 / 2) = π by ring] at heq
        exact Circle.exp_pi_ne_one (mul_eq_right.1 heq.symm)
      · rw [hθr, Band.phase, ← Circle.exp_add] at heq
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 heq
        have hm' : r - β (idx c).1.1 - Band.step q.2 = m :=
          mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
        rw [abs_lt] at hr
        have hl : 0 ≤ Band.step q.2 := Real.smoothTransition.nonneg _
        have hu : Band.step q.2 ≤ 1 := Real.smoothTransition.le_one _
        rcases hq.lt_or_gt with hq | hq
        · have h1 := hneg hq
          have h3 : Band.step q.2 ≤ 1 / 2 :=
            (Real.smoothTransition.monotone (by linarith)).trans (Band.step_eq_half_iff.2 rfl).le
          have h2 : (-1 : ℤ) < m ∧ m < 0 := by
            constructor
            · exact_mod_cast (show (-1 : ℝ) < m by linarith [hr.1])
            · exact_mod_cast (show (m : ℝ) < 0 by linarith)
          omega
        · have h1 := hpos hq
          have h3 : 1 / 2 ≤ Band.step q.2 :=
            (Band.step_eq_half_iff.2 rfl).ge.trans (Real.smoothTransition.monotone (by linarith))
          have h2 : (-1 : ℤ) < m ∧ m < 0 := by
            constructor
            · exact_mod_cast (show (-1 : ℝ) < m by linarith)
            · exact_mod_cast (show (m : ℝ) < 0 by linarith [hr.2])
          omega
    · push Not at hc
      rw [hprod, Finset.prod_eq_one fun c hcF => hone y c hcF (hc c hcF), one_mul] at heq
      obtain ⟨j, t, hjt⟩ := (hbfib i y).1 heq
      exact hc (idx.symm ⟨i, j⟩) (by simp [F]) ⟨(t, 0), by rw [hbidx]; exact hjt⟩
  let L : C(S.carrier, ℝ) :=
    ⟨fun y => Complex.arg (crossingAlong p i.1 y / θ i.1 y : Circle) +
      (2 * π * β i.1 + π + Complex.arg (z y : ℂ)), by
      refine Continuous.add ?_ (continuous_const.add ?_)
      · refine continuous_iff_continuousAt.2 fun y => ContinuousAt.comp
          (f := fun y => ((crossingAlong p i.1 y / θ i.1 y : Circle) : ℂ))
          (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2
            ⟨fun h => ?_, Circle.coe_ne_zero _⟩))
          (continuous_subtype_val.comp ((crossingAlong p i.1).continuous.div'
            (θ i.1).continuous)).continuousAt
        have := hθ i.1 y
        rw [h, abs_of_pos Real.pi_pos] at this
        linarith [Real.pi_pos]
      · refine continuous_iff_continuousAt.2 fun y => ContinuousAt.comp
          (f := fun y => (z y : ℂ))
          (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2
            ⟨fun h => hslit y ?_, Circle.coe_ne_zero _⟩))
          (continuous_subtype_val.comp ((θ i.1).continuous.div'
            ((∏ c ∈ F, D c).continuous.mul continuous_const))).continuousAt
        rw [← Circle.exp_arg (z y), h]⟩
  refine circleDegreeHom_congr _ _ L (fun y => ?_) x
  change Circle.exp (_ + (_ + _)) * _ = _
  rw [Circle.exp_add (Complex.arg _) _, Circle.exp_arg, Circle.exp_add (2 * π * β i.1 + π),
    Circle.exp_arg, hz]
  dsimp only
  rw [div_mul_eq_div_div (θ i.1 y), mul_div_cancel, mul_assoc, div_mul_cancel, div_mul_cancel]

end GraphThickening

end Canon
