import Canon.Other.Proofs.Lemmas.Knot.Closure.ArcIntersection
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.PlaneRealisation
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Topology.SweptWinding
import Mathlib.Algebra.Ring.Int.Parity

/-!
# The parity of the winding of a shadow

The shadows of the components of a link wind about each point off them. The parity of the total
is constant on connected sets off the shadow, is even far out and changes across each strand.

## Main definitions

* `Canon.Link.IsOffShadow`: the point is off the shadow;
* `Canon.Link.windingOdd`: the total winding about a point is odd.

## Main results

* `Canon.Link.windingOdd_eq_of_isPreconnected`, `Canon.Link.windingOdd_eq_false_of_lt`;
* `Canon.Link.eventually_windingOdd_jump`: the change across a strand.
-/

noncomputable section

open Complex Set Filter
open scoped Topology ComplexConjugate

namespace Canon.Link

variable (L : Link)

/-- The point lies off the shadow. -/
def IsOffShadow (p : ℝ × ℝ) : Prop := ∀ i t, L.shadow i t ≠ p

open scoped Classical in
/-- The winding of the shadow of a component about a point, zero on the shadow. -/
def shadowWinding (i : Fin L.numComponents) (p : ℝ × ℝ) : ℤ :=
  if h : ∃ k, HasLogShift (fun t => toComplex (L.shadow i t) - toComplex p) k then h.choose else 0

/-- The total winding of the shadow about the point is odd. -/
def windingOdd (p : ℝ × ℝ) : Bool := decide (Odd (∑ i, L.shadowWinding i p))

variable {L} {p q : ℝ × ℝ}

private lemma periodic_sub (i : Fin L.numComponents) (p : ℝ × ℝ) :
    Function.Periodic (fun t => toComplex (L.shadow i t) - toComplex p) 1 := fun t => by
  simp only [L.shadow_periodic i t]

private lemma continuous_sub (i : Fin L.numComponents) (p : ℝ × ℝ) :
    Continuous fun t => toComplex (L.shadow i t) - toComplex p := by
  have := (L.contDiff_shadow_infty i).continuous
  fun_prop

/-- About a point off the shadow of a component a logarithm grows by the winding. -/
lemma hasLogShift_shadowWinding (i : Fin L.numComponents) (h : ∀ t, L.shadow i t ≠ p) :
    HasLogShift (fun t => toComplex (L.shadow i t) - toComplex p) (L.shadowWinding i p) := by
  have he := exists_hasLogShift (continuous_sub i p) (periodic_sub i p)
    fun t e => h t (toComplex_injective (sub_eq_zero.1 e))
  rw [shadowWinding, dif_pos he]
  exact he.choose_spec

/-- The winding is that of any logarithm. -/
lemma shadowWinding_eq {i : Fin L.numComponents} {k : ℤ}
    (h : HasLogShift (fun t => toComplex (L.shadow i t) - toComplex p) k) :
    L.shadowWinding i p = k := by
  have he : ∃ k, HasLogShift (fun t => toComplex (L.shadow i t) - toComplex p) k := ⟨k, h⟩
  rw [shadowWinding, dif_pos he]
  exact he.choose_spec.unique h

/-- The winding is the same at the ends of a segment off the shadow. -/
lemma shadowWinding_eq_of_segment (i : Fin L.numComponents)
    (h : ∀ t, L.shadow i t ∉ segment ℝ p q) : L.shadowWinding i q = L.shadowWinding i p := by
  have hp : ∀ t, toComplex (L.shadow i t) - toComplex p ≠ 0 := fun t e =>
    h t (toComplex_injective (sub_eq_zero.1 e) ▸ left_mem_segment ℝ p q)
  have hs : ∀ t, toComplex (L.shadow i t) ∉ segment ℝ (toComplex p) (toComplex q) := fun t ht => by
    rw [show segment ℝ (toComplex p) (toComplex q) = toComplex '' segment ℝ p q from
      (image_segment ℝ (toComplex : ℝ × ℝ →L[ℝ] ℂ).toLinearMap.toAffineMap p q).symm] at ht
    obtain ⟨v, hv, e⟩ := ht
    exact h t (toComplex_injective e ▸ hv)
  refine shadowWinding_eq ?_
  have := (hasLogShift_shadowWinding i fun t e => h t (e ▸ left_mem_segment ℝ p q)).mul_slitPlane
    ((continuous_sub i q).div (continuous_sub i p) hp)
    ((periodic_sub i q).div (periodic_sub i p))
    fun t => UnorientedDiagram.PlaneRealisation.div_mem_slitPlane (hs t)
  simpa only [Pi.div_apply, div_mul_cancel₀ _ (hp _)] using this

/-- Near a point off the shadow of a component its winding is constant. -/
lemma eventually_shadowWinding_eq (i : Fin L.numComponents) (h : ∀ t, L.shadow i t ≠ p) :
    ∀ᶠ q in 𝓝 p, L.shadowWinding i q = L.shadowWinding i p ∧ ∀ t, L.shadow i t ≠ q := by
  have hc := isCompact_Icc.image (L.contDiff_shadow_infty i).continuous (s := Icc (0 : ℝ) 1)
  have hr : range (L.shadow i) = L.shadow i '' Icc 0 1 :=
    ((L.shadow_periodic i).image_Icc one_pos 0).symm.trans (by rw [zero_add])
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hc.isClosed.isOpen_compl p
    (by rintro ⟨t, -, e⟩; exact h t e)
  filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
  have hseg : ∀ t, L.shadow i t ∉ segment ℝ p q := fun t ht =>
    hball ((convex_ball p δ).segment_subset (Metric.mem_ball_self hδ) hq ht)
      (hr ▸ mem_range_self t)
  exact ⟨shadowWinding_eq_of_segment i hseg, fun t e => hseg t (e ▸ right_mem_segment ℝ p q)⟩

/-- The points off the shadow form an open set. -/
lemma IsOffShadow.eventually (h : L.IsOffShadow p) :
    ∀ᶠ q in 𝓝 p, L.IsOffShadow q ∧ L.windingOdd q = L.windingOdd p := by
  filter_upwards [eventually_all.2 fun i => eventually_shadowWinding_eq i (h i)] with q hq
  exact ⟨fun i => (hq i).2, by simp only [windingOdd, (hq _).1]⟩

/-- **The parity is constant on connected sets off the shadow.** -/
theorem windingOdd_eq_of_isPreconnected {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
    (hoff : ∀ x ∈ S, L.IsOffShadow x) (hp : p ∈ S) (hq : q ∈ S) :
    L.windingOdd q = L.windingOdd p :=
  hS.constant (f := L.windingOdd) (fun x hx => (continuousAt_const.congr
    ((hoff x hx).eventually.mono fun _ h => h.2.symm)).continuousWithinAt) hq hp

/-- **Far out the parity is even.** -/
theorem windingOdd_eq_false_of_lt (h : ∀ i t, (L.shadow i t).1 < p.1) : L.windingOdd p = false := by
  have h0 : ∀ i, L.shadowWinding i p = 0 := fun i => by
    refine shadowWinding_eq ?_
    have := (hasLogShift_of_mem_slitPlane (f := fun t => toComplex p - toComplex (L.shadow i t))
      (by have := (L.contDiff_shadow_infty i).continuous; fun_prop)
      (fun t => by simp only [L.shadow_periodic i t])
        fun t => Or.inl (by simpa using h i t)).const_mul
        (neg_ne_zero.2 (one_ne_zero (α := ℂ)))
    simpa only [neg_one_mul, neg_sub] using this
  simp [windingOdd, h0]

/-- **The parity changes across a strand** at a point to which one parameter is drawn. -/
theorem eventually_windingOdd_jump {i : Fin L.numComponents} {t : ℝ} {v : ℝ × ℝ}
    (honly : ∀ j u, L.shadow j u = L.shadow i t → j = i ∧ ∃ k : ℤ, u = t + k)
    (hv : 0 < planeCross (deriv (L.shadow i) t) v) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), L.IsOffShadow (L.shadow i t + h • v) ∧
      L.IsOffShadow (L.shadow i t - h • v) ∧
      L.windingOdd (L.shadow i t - h • v) = !L.windingOdd (L.shadow i t + h • v) := by
  set p := L.shadow i t
  let g : ℝ → ℂ := fun s => toComplex (L.shadow i s)
  let d : ℝ → ℂ := fun h => toComplex (p + h • v)
  have hg : ContDiff ℝ 1 g :=
    toComplex.contDiff.comp ((L.contDiff_shadow_infty i).of_le (by simp))
  have hd : HasDerivAt d (toComplex v) 0 :=
    toComplex.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  have hd0 : d 0 = g t := by simp [d, g, p]
  have hgt : deriv g t = toComplex (deriv (L.shadow i) t) :=
    (toComplex.hasFDerivAt.comp_hasDerivAt t
      (((L.contDiff_shadow_infty i).differentiable (by simp) t).hasDerivAt)).deriv
  obtain ⟨hoff, hlim⟩ := sweptAngle_jump (g := g) (d := d) (s₀ := t) hg
    (fun s => by simp only [g, L.shadow_periodic i s]) hd hd0.symm
    (fun s hs => (honly i s (toComplex_injective (hs.trans hd0))).2)
    (by simpa [hgt, planeCross, Complex.mul_im, sub_eq_add_neg, add_comm, mul_comm] using hv)
  simp only [zero_add, zero_sub] at hoff hlim
  have hplus : Tendsto (fun h : ℝ => p + h • v) (𝓝[>] 0) (𝓝 p) := by
    simpa using ((continuous_id.smul continuous_const).const_add p).tendsto
      (f := fun h : ℝ => p + h • v) 0 |>.mono_left nhdsWithin_le_nhds
  have hminus : Tendsto (fun h : ℝ => p - h • v) (𝓝[>] 0) (𝓝 p) := by
    simpa using (continuous_const.sub (continuous_id.smul continuous_const)).tendsto
      (f := fun h : ℝ => p - h • v) 0 |>.mono_left nhdsWithin_le_nhds
  have hother : ∀ᶠ q in 𝓝 p, ∀ j, j ≠ i →
      L.shadowWinding j q = L.shadowWinding j p ∧ ∀ u, L.shadow j u ≠ q :=
    eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact .of_forall fun _ h => absurd hj h
      · filter_upwards [eventually_shadowWinding_eq j fun u e => hj (honly j u e).1] with q hq _
        exact hq
  filter_upwards [hoff, hplus.eventually hother, hminus.eventually hother,
    hlim.eventually (Ioo_mem_nhds (show 2 * Real.pi - 1 < 2 * Real.pi by linarith)
      (show 2 * Real.pi < 2 * Real.pi + 1 by linarith))] with h hh hp hm hlt
  have hne : p - h • v = p + (-h) • v := by rw [neg_smul, sub_eq_add_neg]
  have hip : ∀ s, L.shadow i s ≠ p + h • v := fun s e => (hh s).1 (congrArg toComplex e)
  have him : ∀ s, L.shadow i s ≠ p - h • v := fun s e =>
    (hh s).2 (congrArg toComplex (e.trans hne))
  have ep := (hasLogShift_shadowWinding i hip).sweptAngle_eq hg
  have em := (hasLogShift_shadowWinding i him).sweptAngle_eq hg
  rw [show toComplex (p + h • v) = d h from rfl] at ep
  rw [show toComplex (p - h • v) = d (-h) from congrArg toComplex hne] at em
  rw [ep, em] at hlt
  have hone : L.shadowWinding i (p + h • v) - L.shadowWinding i (p - h • v) = 1 := by
    have hπ := Real.two_le_pi
    by_contra hne1
    set a := L.shadowWinding i (p + h • v)
    set b := L.shadowWinding i (p - h • v)
    rcases Int.lt_or_lt_of_ne hne1 with h1 | h1
    · have h1' : (a : ℝ) - b ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 h1
      nlinarith [hlt.1]
    · have h1' : (2 : ℝ) ≤ a - b := by exact_mod_cast h1
      nlinarith [hlt.2]
  refine ⟨fun j u => ?_, fun j u => ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    exacts [hip u, (hp j hj).2 u]
  · rcases eq_or_ne j i with rfl | hj
    exacts [him u, (hm j hj).2 u]
  · have hsum : ∑ j, L.shadowWinding j (p + h • v) =
        1 + ∑ j, L.shadowWinding j (p - h • v) := by
      rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
          rw [(hp j hj).1, (hm j hj).1, sub_self]]
      exact hone
    simp only [windingOdd, hsum, ← decide_not, decide_eq_decide]
    generalize (∑ j, L.shadowWinding j (p - h • v)) = m
    simp [Int.odd_add, parity_simps]

end Canon.Link

end
