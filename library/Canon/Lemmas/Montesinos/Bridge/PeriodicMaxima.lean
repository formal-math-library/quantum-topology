/-
Local maxima of periodic functions of one real variable.
-/
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Algebra.Field.Periodic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.Compact

/-!
# Local maxima of periodic functions

A Morse function of period one leaves every point that is not a maximum upwards to one side, and
on the way meets a maximum before it comes back to the height it started from.  Adding a small
multiple of a periodic function to finitely many such functions keeps them Morse and creates no
new maxima.

## Main results

* `Knot.PeriodicMaxima.isLocalMax_or_eventually_lt`
* `Knot.PeriodicMaxima.exists_isLocalMax_Ioo_right`
* `Knot.PeriodicMaxima.eventually_encard_localMax_le`
-/

open Set Filter Topology Function
open scoped ContDiff

namespace Knot.PeriodicMaxima

variable {f : ℝ → ℝ}

/-- A Morse function has a maximum at a point, or increases strictly away from it to one side. -/
theorem isLocalMax_or_eventually_lt (hf : ContDiff ℝ 2 f)
    (hM : ∀ t, deriv f t = 0 → deriv (deriv f) t ≠ 0) (t : ℝ) :
    IsLocalMax f t ∨ (∀ᶠ u in 𝓝[>] t, f t < f u) ∨ (∀ᶠ u in 𝓝[<] t, f t < f u) := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  rcases lt_trichotomy (deriv f t) 0 with h | h | h
  · right; right
    obtain ⟨l, hl, hlt⟩ := exists_Ioc_subset_of_mem_nhds
      (hd.continuous.continuousAt.eventually_lt_const h) (exists_lt t)
    filter_upwards [Ioo_mem_nhdsLT hl] with u hu
    refine strictAntiOn_of_deriv_neg (convex_Icc u t) hf.continuous.continuousOn (fun x hx => ?_)
      (left_mem_Icc.2 hu.2.le) (right_mem_Icc.2 hu.2.le) hu.2
    rw [interior_Icc] at hx
    exact hlt ⟨hu.1.trans hx.1, hx.2.le⟩
  · rcases (hM t h).lt_or_gt with h2 | h2
    · exact Or.inl (isLocalMax_of_deriv_deriv_neg h2 h hf.continuous.continuousAt)
    · right; left
      obtain ⟨r, hr, hrt⟩ := exists_Ico_subset_of_mem_nhds
        ((hd.continuous_deriv le_rfl).continuousAt.eventually_const_lt h2) (exists_gt t)
      filter_upwards [Ioo_mem_nhdsGT hr] with u hu
      refine strictMonoOn_of_deriv_pos (convex_Icc t u) hf.continuous.continuousOn
        (fun x hx => ?_) (left_mem_Icc.2 hu.1.le) (right_mem_Icc.2 hu.1.le) hu.1
      rw [interior_Icc] at hx
      refine h.symm.le.trans_lt (strictMonoOn_of_deriv_pos (convex_Icc t x)
        hd.continuous.continuousOn (fun y hy => ?_) (left_mem_Icc.2 hx.1.le)
        (right_mem_Icc.2 hx.1.le) hx.1)
      rw [interior_Icc] at hy
      exact hrt ⟨hy.1.le, hy.2.trans (hx.2.trans hu.2)⟩
  · right; left
    obtain ⟨r, hr, hrt⟩ := exists_Ico_subset_of_mem_nhds
      (hd.continuous.continuousAt.eventually_const_lt h) (exists_gt t)
    filter_upwards [Ioo_mem_nhdsGT hr] with u hu
    refine strictMonoOn_of_deriv_pos (convex_Icc t u) hf.continuous.continuousOn (fun x hx => ?_)
      (left_mem_Icc.2 hu.1.le) (right_mem_Icc.2 hu.1.le) hu.1
    rw [interior_Icc] at hx
    exact hrt ⟨hx.1.le, hx.2.trans hu.2⟩

/-- A periodic function that increases strictly to the right of a point has a maximum before it
returns to the height of that point. -/
theorem exists_isLocalMax_Ioo_right (hf : Continuous f) (hp : Periodic f 1) {t : ℝ}
    (h : ∀ᶠ u in 𝓝[>] t, f t < f u) :
    ∃ b, t < b ∧ (∀ u ∈ Ioo t b, f t < f u) ∧ ∃ s ∈ Ioo t b, IsLocalMax f s := by
  obtain ⟨r, hr, hrt⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h
  obtain ⟨m, hm⟩ := exists_between (mem_Ioi.1 hr)
  have hm1 : m ≤ t + 1 := by
    by_contra hm1
    exact (hp t).not_gt (hrt ⟨by linarith, (lt_of_not_ge hm1).trans hm.2⟩)
  let A := {u ∈ Icc m (t + 1) | f u ≤ f t}
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  obtain ⟨b, hb, hbl⟩ := hA.exists_isLeast ⟨t + 1, ⟨hm1, le_rfl⟩, (hp t).le⟩
  have hlt : ∀ u ∈ Ioo t b, f t < f u := by
    intro u hu
    rcases lt_or_ge u r with hur | hur
    · exact hrt ⟨hu.1, hur⟩
    · by_contra hle
      exact hu.2.not_ge (hbl ⟨⟨hm.2.le.trans hur, hu.2.le.trans hb.1.2⟩, not_lt.1 hle⟩)
  have htb : t < b := hm.1.trans_le hb.1.1
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 htb.le) hf.continuousOn
  obtain ⟨w, hw⟩ := exists_between htb
  have hsw : f t < f s := (hlt w hw).trans_le (hsmax ⟨hw.1.le, hw.2.le⟩)
  have hs' : s ∈ Ioo t b := ⟨hs.1.lt_of_ne fun he => hsw.ne (he ▸ rfl),
    hs.2.lt_of_ne fun he => hsw.not_ge (he ▸ hb.2)⟩
  exact ⟨b, htb, hlt, s, hs', hsmax.isLocalMax (Icc_mem_nhds hs'.1 hs'.2)⟩

/-- A periodic function that increases strictly to the left of a point has a maximum before it
returns to the height of that point. -/
theorem exists_isLocalMax_Ioo_left (hf : Continuous f) (hp : Periodic f 1) {t : ℝ}
    (h : ∀ᶠ u in 𝓝[<] t, f t < f u) :
    ∃ a, a < t ∧ (∀ u ∈ Ioo a t, f t < f u) ∧ ∃ s ∈ Ioo a t, IsLocalMax f s := by
  have hq : Periodic (fun u => f (-u)) 1 := fun u => by
    have := hp (-(u + 1))
    simpa using this.symm
  obtain ⟨b, hb, hlt, s, hs, hmax⟩ := exists_isLocalMax_Ioo_right (f := fun u => f (-u))
    (hf.comp continuous_neg) hq (t := -t) (by
      rw [neg_neg]
      exact tendsto_neg_nhdsGT_neg.eventually h)
  refine ⟨-b, by linarith, fun u hu => ?_, -s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  · simpa using hlt (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · have h' : IsLocalMax ((fun u => f (-u)) ∘ fun u : ℝ => -u) (-s) :=
      IsLocalMax.comp_continuous (by rwa [neg_neg]) continuous_neg.continuousAt
    convert h' using 1
    funext u
    simp

section Perturbation

variable {ι : Type*} [Finite ι] {F G : ι → ℝ → ℝ}

/-- A small multiple of periodic functions added to finitely many periodic Morse functions keeps
them Morse and does not increase the number of their maxima in a period. -/
theorem eventually_encard_localMax_le (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hFp : ∀ i, Periodic (F i) 1) (hGp : ∀ i, Periodic (G i) 1)
    (hM : ∀ i t, deriv (F i) t = 0 → deriv (deriv (F i)) t ≠ 0)
    (hfin : {p : ι × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ IsLocalMax (F p.1) p.2}.Finite) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∀ i t, deriv (fun s => F i s + ε * G i s) t = 0 →
        deriv (deriv fun s => F i s + ε * G i s) t ≠ 0) ∧
      {p : ι × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ IsLocalMax (fun s => F p.1 s + ε * G p.1 s) p.2}.encard ≤
        {p : ι × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ IsLocalMax (F p.1) p.2}.encard := by
  set P := {p : ι × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ IsLocalMax (F p.1) p.2}
  have hd1 : ∀ i, ContDiff ℝ ∞ (deriv (F i)) := fun i => (contDiff_infty_iff_deriv.1 (hF i)).2
  have hg1 : ∀ i, ContDiff ℝ ∞ (deriv (G i)) := fun i => (contDiff_infty_iff_deriv.1 (hG i)).2
  have hd2 : ∀ i, Continuous (deriv (deriv (F i))) := fun i => (hd1 i).continuous_deriv (by simp)
  have hg2 : ∀ i, Continuous (deriv (deriv (G i))) := fun i => (hg1 i).continuous_deriv (by simp)
  have e1 : ∀ i ε, deriv (fun s => F i s + ε * G i s) =
      fun s => deriv (F i) s + ε * deriv (G i) s := fun i ε => funext fun s => by
    rw [deriv_fun_add (((hF i).differentiable (by simp)) s)
      ((((hG i).differentiable (by simp)) s).const_mul ε),
      deriv_const_mul ε (((hG i).differentiable (by simp)) s)]
  have e2 : ∀ i ε t, deriv (deriv fun s => F i s + ε * G i s) t =
      deriv (deriv (F i)) t + ε * deriv (deriv (G i)) t := fun i ε t => by
    rw [e1, deriv_fun_add (((hd1 i).differentiable (by simp)) t)
      ((((hg1 i).differentiable (by simp)) t).const_mul ε),
      deriv_const_mul ε (((hg1 i).differentiable (by simp)) t)]
  let D1 := fun i (z : ℝ × ℝ) => deriv (F i) z.2 + z.1 * deriv (G i) z.2
  let D2 := fun i (z : ℝ × ℝ) => deriv (deriv (F i)) z.2 + z.1 * deriv (deriv (G i)) z.2
  have hD1 : ∀ i, Continuous (D1 i) := fun i =>
    ((hd1 i).continuous.comp continuous_snd).add
      (continuous_fst.mul ((hg1 i).continuous.comp continuous_snd))
  have hD2 : ∀ i, Continuous (D2 i) := fun i =>
    ((hd2 i).comp continuous_snd).add (continuous_fst.mul ((hg2 i).comp continuous_snd))
  have hzero : ∀ i t, IsLocalMax (F i) t → deriv (deriv (F i)) t < 0 := by
    intro i t ht
    refine (hM i t ht.deriv_eq_zero).lt_or_gt.resolve_right fun hpos => hpos.ne' ?_
    have hmin := isLocalMin_of_deriv_deriv_pos hpos ht.deriv_eq_zero (hF i).continuous.continuousAt
    have he : F i =ᶠ[𝓝 t] fun _ => F i t := by
      filter_upwards [ht, hmin] with u hu hu' using le_antisymm hu hu'
    rw [he.deriv.deriv_eq]
    simp
  have hball : ∀ p ∈ P, ∃ δ > 0, ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ u ∈ Icc (p.2 - δ) (p.2 + δ), D2 p.1 (ε, u) < 0 := by
    intro p hp
    have h0 : D2 p.1 (0, p.2) < 0 := by simpa [D2] using hzero _ _ hp.2
    obtain ⟨U, hU, V, hV, hUV⟩ :=
      mem_nhds_prod_iff.1 ((hD2 p.1).continuousAt.eventually_lt_const h0)
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hV
    exact ⟨δ, hδ, Filter.mem_of_superset hU fun ε hε u hu =>
      hUV ⟨hε, hball (by rwa [Real.closedBall_eq_Icc])⟩⟩
  choose! δ hδ hδneg using hball
  let Q := fun i ε u => D1 i (ε, u) = 0 →
    D2 i (ε, u) ≠ 0 ∧ (D2 i (ε, u) < 0 → ∃ p ∈ P, p.1 = i ∧ ∃ k : ℤ, |u - k - p.2| < δ p)
  have hQ : ∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, Q i ε u := by
    intro i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    by_cases h1 : deriv (F i) u = 0
    · rcases (hM i u h1).lt_or_gt with h2 | h2
      · have hp : ((i, Int.fract u) : ι × ℝ) ∈ P := by
          refine ⟨⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_⟩
          have hmax : IsLocalMax (F i) (Int.fract u + ⌊u⌋) := by
            rw [Int.fract_add_floor]
            exact isLocalMax_of_deriv_deriv_neg h2 h1 (hF i).continuous.continuousAt
          have h' := IsLocalMax.comp_continuous (g := fun v : ℝ => v + ⌊u⌋) hmax
            (continuous_add_const _).continuousAt
          convert h' using 1
          funext v
          simpa using (((hFp i).int_mul ⌊u⌋) v).symm
        have hn : ∀ᶠ z in 𝓝 ((0 : ℝ), u), D2 i z < 0 ∧ |z.2 - u| < δ (i, Int.fract u) :=
          ((hD2 i).continuousAt.eventually_lt_const (by simpa [D2] using h2)).and
            ((by fun_prop : Continuous fun z : ℝ × ℝ => |z.2 - u|).continuousAt.eventually_lt_const
              (by simpa using hδ _ hp))
        filter_upwards [hn] with z hz _
        refine ⟨hz.1.ne, fun _ => ⟨(i, Int.fract u), hp, rfl, ⌊u⌋, ?_⟩⟩
        show |z.2 - ⌊u⌋ - Int.fract u| < _
        rw [sub_sub, Int.floor_add_fract]
        exact hz.2
      · filter_upwards [(hD2 i).continuousAt.eventually_const_lt (by simpa [D2] using h2)]
          with z hz _ using ⟨hz.ne', fun hlt => absurd hlt hz.not_gt⟩
    · filter_upwards [(hD1 i).continuousAt.eventually_ne (by simpa [D1] using h1)]
        with z hz hzero' using absurd hzero' hz
  filter_upwards [eventually_all.2 hQ,
    (eventually_all_finite hfin).2 fun p hp => hδneg p hp] with ε hε hneg
  have hper : ∀ i, Periodic (fun s => F i s + ε * G i s) 1 := fun i s => by
    simp [hFp i s, hGp i s]
  have h' : ∀ {g : ℝ → ℝ}, Periodic g 1 → Periodic (deriv g) 1 := fun {g} hg x => by
    rw [← deriv_comp_add_const, funext hg]
  refine ⟨fun i t ht => ?_, ?_⟩
  · have hQu := hε i (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have e : t = Int.fract t + ⌊t⌋ * 1 := by rw [mul_one, Int.fract_add_floor]
    rw [e, (h' (h' (hper i))).int_mul ⌊t⌋ (Int.fract t), e2]
    refine (hQu ?_).1
    have ht' := ht
    rw [e, (h' (hper i)).int_mul ⌊t⌋ (Int.fract t), e1] at ht'
    exact ht'
  · have key : ∀ q : ι × ℝ, q.2 ∈ Ico (0 : ℝ) 1 →
        IsLocalMax (fun s => F q.1 s + ε * G q.1 s) q.2 →
        ∃ p ∈ P, p.1 = q.1 ∧ D1 q.1 (ε, q.2) = 0 ∧ ∃ k : ℤ, |q.2 - k - p.2| < δ p := by
      intro q hq hmax
      have h1 : D1 q.1 (ε, q.2) = 0 := by
        have := hmax.deriv_eq_zero
        rwa [e1] at this
      obtain ⟨hne, hneg'⟩ := hε q.1 q.2 ⟨hq.1, hq.2.le⟩ h1
      have hlt : D2 q.1 (ε, q.2) < 0 := by
        refine hne.lt_or_gt.resolve_right fun hpos => hne ?_
        have hmin := isLocalMin_of_deriv_deriv_pos
          (f := fun s => F q.1 s + ε * G q.1 s) (x₀ := q.2) (by rw [e2]; exact hpos)
          hmax.deriv_eq_zero
          ((hF q.1).continuous.add ((hG q.1).continuous.const_mul ε)).continuousAt
        have he : (fun s => F q.1 s + ε * G q.1 s) =ᶠ[𝓝 q.2]
            fun _ => F q.1 q.2 + ε * G q.1 q.2 := by
          filter_upwards [hmax, hmin] with u hu hu' using le_antisymm hu hu'
        have := he.deriv.deriv_eq
        rw [e2] at this
        simpa [D2] using this
      obtain ⟨p, hp, hpi, k, hk⟩ := hneg' hlt
      exact ⟨p, hp, hpi, h1, k, hk⟩
    choose f hfP hfi hf1 k hk using key
    classical
    refine Set.encard_le_encard_of_injOn
      (f := fun q => if h : q.2 ∈ Ico (0 : ℝ) 1 ∧ IsLocalMax (fun s => F q.1 s + ε * G q.1 s) q.2
        then f q h.1 h.2 else q) (fun q hq => ?_) ?_
    · show _ ∈ P
      simp only [dif_pos (show q.2 ∈ Ico (0 : ℝ) 1 ∧ _ from hq)]
      exact hfP _ _ _
    intro q hq q' hq' he
    simp only [Set.mem_ofPred_eq] at hq hq'
    simp only [dif_pos hq, dif_pos hq'] at he
    have hi : q.1 = q'.1 := (hfi q hq.1 hq.2).symm.trans (he ▸ hfi q' hq'.1 hq'.2)
    set p := f q hq.1 hq.2 with hp
    have hpP : p ∈ P := hfP q hq.1 hq.2
    have hanti : StrictAntiOn (fun u => D1 p.1 (ε, u)) (Icc (p.2 - δ p) (p.2 + δ p)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        ((hD1 p.1).comp (by fun_prop)).continuousOn fun u hu => ?_
      have : (fun u => D1 p.1 (ε, u)) = deriv fun s => F p.1 s + ε * G p.1 s := (e1 p.1 ε).symm
      rw [this, e2]
      exact hneg p hpP u (interior_subset hu)
    have hz : ∀ (r : ι × ℝ) (hr : r.2 ∈ Ico (0 : ℝ) 1 ∧
        IsLocalMax (fun s => F r.1 s + ε * G r.1 s) r.2), f r hr.1 hr.2 = p →
        r.2 - k r hr.1 hr.2 ∈ Icc (p.2 - δ p) (p.2 + δ p) ∧
          D1 p.1 (ε, r.2 - k r hr.1 hr.2) = 0 := by
      intro r hr hrp
      have hk' := hk r hr.1 hr.2
      rw [hrp, abs_lt] at hk'
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have hD : Periodic (fun u => D1 p.1 (ε, u)) 1 := by
        simpa only [D1, e1] using h' (hper p.1)
      have := hD.sub_int_mul_eq (x := r.2) (k r hr.1 hr.2)
      simp only [mul_one] at this
      rw [this]
      have hi' : p.1 = r.1 := hrp ▸ hfi r hr.1 hr.2
      rw [hi']
      exact hf1 r hr.1 hr.2
    obtain ⟨hm, hv⟩ := hz q hq rfl
    obtain ⟨hm', hv'⟩ := hz q' hq' he.symm
    have hk0 := hanti.injOn hm hm' (hv.trans hv'.symm)
    have hkk : k q hq.1 hq.2 = k q' hq'.1 hq'.2 := by
      have h1 : ((k q hq.1 hq.2 - k q' hq'.1 hq'.2 : ℤ) : ℝ) < 1 := by
        push_cast; linarith [hq.1.2, hq'.1.1]
      have h2 : (-1 : ℝ) < ((k q hq.1 hq.2 - k q' hq'.1 hq'.2 : ℤ) : ℝ) := by
        push_cast; linarith [hq'.1.2, hq.1.1]
      norm_cast at h1 h2
      omega
    rw [hkk] at hk0
    exact Prod.ext hi (by linarith)

end Perturbation

end Knot.PeriodicMaxima
