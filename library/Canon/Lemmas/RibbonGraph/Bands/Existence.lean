/-
The ribbons of a diagram can be drawn as bands.
-/
import Canon.Lemmas.RibbonGraph.Bands.Narrow
import Canon.Lemmas.RibbonGraph.LegDirection
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Existence of bands

A band is drawn along the core with the vector product of the framing and the velocity, and at its
ends as a part of the coupons, continued beyond their bases.

## Main results

* `RibbonGraphB.exists_endPiece`: the beginning of a band at a coupon.
* `RibbonGraphB.exists_band_of_ends`: a band along a framed curve, with given ends.
* `RibbonGraphB.Diagram.exists_isBands`: **the ribbons of a closed diagram can be drawn as bands**,
  in every neighbourhood of the diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- Where a framed curve is attached to a square, the square and its continuation beyond the base
contain the beginning of a band along the curve: the curve displaced by `E`. -/
theorem exists_endPiece {γ ν : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {e top : Bool} {x₀ : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hκ : ContDiff ℝ ∞ κ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (h : IsLegAt γ ν κ e top x₀) :
    ∃ E : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ E ∧ (∀ t, E (t, 0) = 0) ∧
      0 < det3 (deriv γ (level e)) (fderiv ℝ E (level e, 0) (0, 1)) (ν (level e)) ∧
      ∀ b : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ b →
        (∀ s, ∀ᶠ t in 𝓝 (level e), b (t, s) = γ t + E (t, s)) → IsWideEnd κ b e top := by
  obtain ⟨h1, ⟨a, β, hβ, h2⟩, h3⟩ := h
  let x (s : ℝ) : ℝ := x₀ + outward e * outward top * s
  let w : ℝ × ℝ := (a, β * outward top)
  have hx : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hw : ContDiff ℝ ∞ fun _ : ℝ => w := contDiff_const
  have hx' (s) : deriv x s = outward e * outward top := by
    simp [x]
  have hdw : -outward e • deriv γ (level e) = fderiv ℝ κ (x₀, level top) w := by
    rw [fderiv_apply_eq_partials, h2]
  let A (q : ℝ × ℝ) := κ (baseStrip x (fun _ => w) e top q)
  have hA : ContDiff ℝ ∞ A := hκ.comp (contDiff_baseStrip hx hw e top)
  have hE : ContDiff ℝ ∞ fun q : ℝ × ℝ => A q - A (q.1, 0) :=
    hA.sub (hA.comp (contDiff_fst.prodMk contDiff_const))
  have hx0 : x 0 = x₀ := by simp [x]
  have hA₁ (s) : fderiv ℝ A (level e, s) (1, 0) = -outward e • fderiv ℝ κ (x s, level top) w := by
    rw [← map_smul]
    exact (fderiv_comp_baseStrip hκ hx hw _).trans (congrArg _ (by ext <;> simp))
  have hA₂ : fderiv ℝ A (level e, 0) (0, 1) =
      (outward e * outward top) • fderiv ℝ κ (x₀, level top) (1, 0) := by
    refine (fderiv_comp_baseStrip hκ hx hw _).trans ?_
    rw [← map_smul, hx', hx0]
    simp
  refine ⟨fun q => A q - A (q.1, 0), hE, fun t => sub_self _, ?_, fun b hb hbE => ?_⟩
  · have h4 : fderiv ℝ (fun q : ℝ × ℝ => A q - A (q.1, 0)) (level e, 0) (0, 1) =
        fderiv ℝ A (level e, 0) (0, 1) :=
      (hasDerivAt_slice_snd hE _ _).unique
        ((hasDerivAt_slice_snd hA (level e) 0).sub_const (A (level e, 0)))
    have h5 : deriv γ (level e) = -outward e • fderiv ℝ κ (x₀, level top) w := by
      rw [← hdw, smul_smul, neg_mul_neg, outward_mul_self, one_smul]
    have h6 (P Q n : ℝ × ℝ × ℝ) (o o' : ℝ) : det3 (-o • (a • P + (β * o') • Q)) ((o * o') • P) n =
        o * o * (o' * o') * β * det3 P Q n := by
      simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    rw [h4, hA₂, h5, fderiv_apply_eq_partials, h6, outward_mul_self, outward_mul_self]
    simpa using mul_pos hβ h3
  · refine ⟨x, fun _ => w, hx, hw, hx0 ▸ hx₀, ?_, fun s => ⟨?_, ?_⟩⟩
    · show 0 < outward top * (β * outward top)
      rw [mul_left_comm, outward_mul_self, mul_one]
      exact hβ
    · rw [(hbE s).self_of_nhds, h1]
      simp only [A, baseStrip_level, hx0]
      exact add_sub_cancel _ _
    · have h4 := ((hγ.differentiable (by simp) _).hasDerivAt.add
        ((hasDerivAt_slice_fst hA (level e) s).sub
          (hasDerivAt_slice_fst hA (level e) 0))).congr_of_eventuallyEq (hbE s)
      rw [(hasDerivAt_slice_fst hb _ _).unique h4, hA₁, hA₁, hx0, smul_add, hdw, smul_sub,
        smul_smul, smul_smul, neg_mul_neg, outward_mul_self, one_smul, one_smul, add_sub_cancel]

/-- A band along the framed curve `γ`, in the direction of the field `m` away from the ends.  Near
its end `e` it is the curve displaced by `E e`. -/
theorem exists_band_of_ends {γ ν m : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν)
    (hm : ContDiff ℝ ∞ m) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < det3 (deriv γ t) (m t) (ν t))
    {E : Bool → ℝ × ℝ → ℝ × ℝ × ℝ} (hE : ∀ e, ContDiff ℝ ∞ (E e)) (hE0 : ∀ e t, E e (t, 0) = 0)
    (hEpos : ∀ e, 0 < det3 (deriv γ (level e)) (fderiv ℝ (E e) (level e, 0) (0, 1)) (ν (level e))) :
    ∃ b : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ b ∧ (∀ t, b (t, 0) = γ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < det3 (deriv γ t) (fderiv ℝ b (t, 0) (0, 1)) (ν t)) ∧
      ∀ e s, ∀ᶠ t in 𝓝 (level e), b (t, s) = γ t + E e (t, s) := by
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ e, ∀ t ∈ Metric.ball (level e) η,
      0 < det3 (deriv γ t) (fderiv ℝ (E e) (t, 0) (0, 1)) (ν t) := by
    refine eventually_all.2 fun e => ?_
    have h2 : Continuous fun t => det3 (deriv γ t) (fderiv ℝ (E e) (t, 0) (0, 1)) (ν t) := by
      have h3 := hγ.continuous_deriv (by simp)
      have h4 := hν.continuous
      have h5 : Continuous fun t : ℝ => fderiv ℝ (E e) (t, 0) (0, 1) :=
        (((hE e).continuous_fderiv (by simp)).comp (by fun_prop :
          Continuous fun t : ℝ => (t, (0 : ℝ)))).clm_apply continuous_const
      unfold det3
      fun_prop
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 (h2.continuousAt.eventually (lt_mem_nhds (hEpos e)))
    filter_upwards [Ioo_mem_nhdsGT hε] with η hη t ht
    exact h3 (Metric.ball_subset_ball hη.2.le ht)
  obtain ⟨η, h1, hη⟩ := (h1.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  let χ (e : Bool) : ContDiffBump (level e) := ⟨η / 2, η, half_pos hη.1, half_lt_self hη.1⟩
  have hχ (e e') (h : e' ≠ e) {t : ℝ} (ht : t ∈ Metric.ball (level e) η) : χ e' t = 0 := by
    refine (χ e').zero_of_le_dist ?_
    have h2 : dist t (level e) < η := ht
    show η ≤ dist t (level e')
    rw [Real.dist_eq] at h2 ⊢
    have h3 := hη.2
    cases e <;> cases e' <;> simp [level] at h h2 ⊢ <;> rw [abs_lt] at h2 <;> rw [le_abs]
    · exact .inr (by linarith [h2.1, h2.2])
    · exact .inl (by linarith [h2.1, h2.2])
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      γ q.1 + q.2 • m q.1 + ∑ e, χ e q.1 • (E e q - q.2 • m q.1) := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 • m q.1 := contDiff_snd.smul (hm.comp contDiff_fst)
    exact ((hγ.comp contDiff_fst).add h2).add (ContDiff.sum fun e _ =>
      ((χ e).contDiff.comp contDiff_fst).smul ((hE e).sub h2))
  refine ⟨_, hb, fun t => ?_, fun t ht => ?_, fun e s => ?_⟩
  · simp [hE0]
  · have h2 : HasDerivAt (fun s : ℝ => s • m t) (m t) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (m t)
    have h3 := (h2.const_add (γ t)).add (HasDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) =>
      ((hasDerivAt_slice_snd (hE e) t 0).sub h2).const_smul (χ e t))
    rw [(hasDerivAt_slice_snd hb t 0).unique h3]
    have h4 := hpos t ht
    rw [← det3Mid_apply] at h4 ⊢
    by_cases h5 : ∃ e, t ∈ Metric.ball (level e) η
    · obtain ⟨e, he⟩ := h5
      have h6 := h1 e t he
      rw [← det3Mid_apply] at h6
      rw [Fintype.sum_eq_single e fun e' h5 => by rw [hχ e e' h5 he, zero_smul], map_add, map_smul,
        map_sub, smul_eq_mul]
      have h7 := (χ e).nonneg (x := t)
      have h8 := (χ e).le_one (x := t)
      rcases h7.eq_or_lt with h9 | h9
      · rwa [← h9, zero_mul, add_zero]
      · nlinarith [mul_pos h9 h6, mul_nonneg (sub_nonneg.2 h8) h4.le]
    · push Not at h5
      have h6 (e) : χ e t = 0 := (χ e).zero_of_le_dist (not_lt.1 (h5 e))
      simpa [h6] using h4
  · have h2 : ∀ᶠ t in 𝓝 (level e), t ∈ Metric.ball (level e) η := Metric.ball_mem_nhds _ hη.1
    filter_upwards [(χ e).eventuallyEq_one, h2] with t h3 h4
    rw [Fintype.sum_eq_single e fun e' h5 => by rw [hχ e e' h5 h4, zero_smul], h3, Pi.one_apply,
      one_smul, add_assoc, add_sub_cancel]

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Every ribbon of a closed diagram has a wide band. -/
theorem exists_isWideBand (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (r : Fin D.graph.ribbons) : ∃ b, D.IsWideBand r b := by
  have hγ := D.strand_contDiff r
  have hν := D.framing_contDiff r
  have hγ' : ContDiff ℝ ∞ (deriv (D.strand r)) := (contDiff_infty_iff_deriv.1 hγ).2
  have hm : ContDiff ℝ ∞ fun t => cross3 (D.framing r t) (deriv (D.strand r) t) :=
    ContDiff.cross3 hν hγ'
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < det3 (deriv (D.strand r) t)
      (cross3 (D.framing r t) (deriv (D.strand r) t)) (D.framing r t) := by
    have h1 := det3_cross3_pos (LinearIndependent.pair_symm_iff.1 (D.framing_independent r t ht))
    have h2 (a b c : ℝ × ℝ × ℝ) : det3 a b c = det3 c a b := by
      simp only [det3]
      ring
    rwa [h2]
  cases hr : D.graph.annular r
  · choose c top hl using D.exists_mem_legs hr
    choose x hx hleg using fun e => D.exists_isLegAt (hl e)
    choose E hE hE0 hEpos hEb using fun e =>
      exists_endPiece hγ (D.plaque_contDiff (c e)) (hx e) (hleg e)
    obtain ⟨b, hb, hb0, hbpos, hbE⟩ := exists_band_of_ends hγ hν hm hpos hE hE0 hEpos
    refine ⟨b, hb, hb0, fun t ht => ?_, fun hr' => by simp [hr] at hr', fun e c' top' h => ?_⟩
    · have h1 : HasDerivAt (fun t => b (t, 0)) (deriv (D.strand r) t) t := by
        simpa only [hb0] using (hγ.differentiable (by simp) t).hasDerivAt
      rw [(hasDerivAt_slice_fst hb t 0).unique h1]
      exact hbpos t ht
    · obtain ⟨rfl, rfl⟩ : c e = c' ∧ top e = top' := by
        by_contra h0
        exact D.graph.legs_disjoint _ _ c' top' (fun h1 => h0 (Prod.mk.inj h1)) (hl e) h
      exact hEb e b hb (hbE e)
  · obtain ⟨hγp, hνp⟩ := D.annular_periodic r hr
    have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => D.strand r q.1 +
        q.2 • cross3 (D.framing r q.1) (deriv (D.strand r) q.1) :=
      (hγ.comp contDiff_fst).add (contDiff_snd.smul (hm.comp contDiff_fst))
    refine ⟨_, hb, fun t => by simp, fun t ht => ?_, fun _ s t => ?_, fun e c top h =>
      (D.graph.annular_not_leg r e c top hr h).elim⟩
    · have h1 : HasDerivAt (fun t => D.strand r t + (0 : ℝ) •
          cross3 (D.framing r t) (deriv (D.strand r) t)) (deriv (D.strand r) t) t := by
        simpa only [zero_smul, add_zero] using (hγ.differentiable (by simp) t).hasDerivAt
      have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const
        (cross3 (D.framing r t) (deriv (D.strand r) t))).const_add (D.strand r t)
      rw [(hasDerivAt_slice_fst hb t 0).unique h1, (hasDerivAt_slice_snd hb t 0).unique h2,
        one_smul]
      exact hpos t ht
    · have h1 : deriv (D.strand r) (t + 1) = deriv (D.strand r) t := by
        rw [← deriv_comp_add_const, funext hγp]
      simp only [hγp t, hνp t, h1]

/-- **The ribbons of a closed diagram can be drawn as bands**, in every neighbourhood of the
diagram. -/
theorem exists_isBands (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hD : D.support ⊆ N) :
    ∃ β, D.IsBands β ∧ D.ribbonSurface β ⊆ N := by
  choose b hb using D.exists_isWideBand
  exact exists_isBands_of_isWideBand hb hN hD

end Diagram

end RibbonGraphB
