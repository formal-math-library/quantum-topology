/-
The μ-index of the net of one-sided points.
-/
import Canon.ConformalNet.MuIndex
import Canon.Lemmas.ConformalNet.MuIndexStandardForm
import Canon.Models.FurtherNotions.ConformalNets.SiteNet
import Mathlib.Analysis.Real.Cardinality

/-!
# The μ-index of the net of one-sided points

The net of one-sided points is irreducible and has μ-index one: every site of a circle that is cut
into four intervals lies in one of them. It is not finite, as the spaces of a conformal net are
separable.

## Main results

* `FurtherNotions.PairNet.muIndex_net`: the μ-index.
* `FurtherNotions.PairNet.not_isFinite_net`: the net is not finite.
-/

open GroupVonNeumann VonNeumannAlgebra VonNeumannAlgebra.EllTwo ConformalNet ConformalNet.PairNet
open FurtherNotions.SiteNet
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.PairNet

open scoped Classical

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The one-sided points of intervals. -/
def sites : Sites where
  carrier := Site
  map := site
  map_injective := site_injective
  map_id _ := site_id
  map_comp := site_comp

/-- The sites of a subinterval. -/
theorem mem_range_incl {J K : Interval} (hl : K.lo ≤ J.lo) (hr : J.hi ≤ K.hi) (q : Site K) :
    q ∈ Set.range (sites.map (Interval.Emb.incl hl hr)) ↔ (q.1.1 : ℝ) ∈ Set.Icc J.lo J.hi ∧
      (q.1.2 = true → (q.1.1 : ℝ) < J.hi) ∧ (q.1.2 = false → J.lo < (q.1.1 : ℝ)) :=
  mem_range_site _ (show (Interval.Emb.incl hl hr).range = Set.Icc J.lo J.hi from
    Subtype.range_coe) q

/-- **The net of one-sided points has μ-index one.** -/
theorem muIndex_net : net.muIndex = 1 := by
  refine (Net.muIndex_eq (A := net) (sites.vacuum upperHalf)).trans
    ((sites.minimalIndex_actions (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
      (fun q hq => ?_) ∅ fun q => ?_).trans (by simp))
  · have h := (mem_range_incl _ _ q).1 hq
    refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> replace h' := (mem_range_incl _ _ q).1 h' <;>
      simp only [upperLeft, upperMiddle, upperRight, Set.mem_Icc] at h h' <;>
      rcases Bool.eq_false_or_eq_true q.1.2 with hb | hb <;> simp [hb] at h h' <;> linarith
  · refine iff_of_false (Finset.notMem_empty q) fun h => ?_
    obtain ⟨h1, h2, h3⟩ := h
    replace h1 := mt (mem_range_incl _ _ q).2 h1
    replace h2 := mt (mem_range_incl _ _ q).2 h2
    replace h3 := mt (mem_range_incl _ _ q).2 h3
    obtain ⟨⟨⟨x, hx⟩, b⟩, hb, hb'⟩ := q
    simp only [upperLeft, upperMiddle, upperRight, Set.mem_Icc] at h1 h2 h3
    change -1 ≤ x ∧ x ≤ 1 at hx
    cases b
    · have h : -1 < x := hb' rfl
      rcases le_or_gt x (-1 / 2) with h4 | h4
      · exact h1 ⟨⟨hx.1, h4⟩, by simp, fun _ => h⟩
      · rcases le_or_gt x (1 / 2) with h5 | h5
        · exact h2 ⟨⟨h4.le, h5⟩, by simp, fun _ => h4⟩
        · exact h3 ⟨⟨h5.le, hx.2⟩, by simp, fun _ => h5⟩
    · have h : x < 1 := hb rfl
      rcases lt_or_ge x (-1 / 2) with h4 | h4
      · exact h1 ⟨⟨hx.1, h4.le⟩, fun _ => h4, by simp⟩
      · rcases lt_or_ge x (1 / 2) with h5 | h5
        · exact h2 ⟨⟨h4, h5.le⟩, fun _ => h5, by simp⟩
        · exact h3 ⟨⟨h5, hx.2⟩, fun _ => h, by simp⟩

/-- **The net of one-sided points is not finite**: a conformal net acts on separable spaces. -/
theorem not_isFinite_net : ¬ net.IsFinite := by
  rintro ⟨n, A, hA, π, -, hb⟩
  let p : Finset (Site upperHalf) → (net.alg upperHalf).Elements := fun s =>
    ⟨InnerProductSpace.rankOne ℂ (delta s) (delta s), mem_allOperators _⟩
  have horth : ∀ k s t, s ≠ t → ∀ u v,
      ⟪(π k upperHalf (p s)).1 u, (π k upperHalf (p t)).1 v⟫_ℂ = 0 := fun k s t hst u v => by
    have h : star (p s) * p t = 0 := Subtype.ext (by
      show ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ (delta s) (delta s)) ∘L
        InnerProductSpace.rankOne ℂ (delta t) (delta t) = 0
      rw [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_comp_rankOne,
        orthonormal_delta.2 hst, zero_smul])
    rw [← ContinuousLinearMap.adjoint_inner_right]
    show ⟪u, (star (π k upperHalf (p s)) * π k upperHalf (p t)).1 v⟫_ℂ = 0
    rw [← map_star, ← map_mul, h, map_zero]
    exact inner_zero_right _
  have hne : ∀ s, ∃ k u, (π k upperHalf (p s)).1 u ≠ 0 := fun s => by
    by_contra! h
    have h0 : p s = 0 := (hb upperHalf).1 (funext fun k =>
      (Subtype.ext (ContinuousLinearMap.ext (h k))).trans (map_zero _).symm)
    have h1 : (InnerProductSpace.rankOne ℂ (delta s) (delta s) :
        Space upperHalf →L[ℂ] Space upperHalf) = 0 := congrArg Subtype.val h0
    have h2 := congrArg norm h1
    simp [norm_delta] at h2
  choose k u hu using hne
  have hcount : ∀ j, {s | k s = j}.Countable := fun j => by
    have := (hA j).1.separable upperHalf
    have hv : ∀ s : {s | k s = j}, ∃ v, ‖v‖ = 1 ∧ ∃ u, (π j upperHalf (p s)).1 u = v := by
      rintro ⟨s, rfl⟩
      exact ⟨_, norm_smul_inv_norm (𝕜 := ℂ) (hu s), _, map_smul _ _ _⟩
    choose v hv w hw using hv
    refine Set.countable_coe_iff.1 (Pairwise.countable_of_isOpen_disjoint
      (s := fun s => Metric.ball (v s) (1 / 2)) (fun s t hst => Metric.ball_disjoint_ball ?_)
      (fun _ => Metric.isOpen_ball) fun _ => Metric.nonempty_ball.2 (by norm_num))
    have h : ‖v s - v t‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, hv, hv, ← hw s, ← hw t, horth j _ _ fun h => hst (Subtype.ext h)]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v s - v t)]
  have hall : (Set.univ : Set (Finset (Site upperHalf))).Countable :=
    (Set.countable_iUnion hcount).mono fun s _ => Set.mem_iUnion.2 ⟨k s, rfl⟩
  have hinj : Function.Injective fun x : Set.Ioo (-1 : ℝ) 1 =>
      ({⟨(⟨x, x.2.1.le, x.2.2.le⟩, true), fun _ => x.2.2, by simp⟩} :
        Finset (Site upperHalf)) := fun x y h =>
    Subtype.ext (congrArg (fun q : Site upperHalf => (q.1.1 : ℝ)) (Finset.singleton_injective h))
  have := Set.countable_univ_iff.1 hall
  have h := Cardinal.le_aleph0_iff_set_countable.2 (Set.countable_coe_iff.1 hinj.countable)
  rw [Cardinal.mk_Ioo_real (by norm_num)] at h
  exact h.not_gt Cardinal.aleph0_lt_continuum

end FurtherNotions.PairNet
