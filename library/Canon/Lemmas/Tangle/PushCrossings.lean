/-
The linking integral of an arc with its push-off as the signed number of its crossings.
-/
import Canon.Lemmas.Analysis.GaussLinking.VerticalTranslate
import Canon.Lemmas.Tangle.PushJump
import Mathlib.LinearAlgebra.Lagrange

/-!
# An arc links its push-off as often as it crosses itself

Let `c` be an arc in the slab `|y| < 1` whose projection to the plane `y = 0` is an immersion with
finitely many transversal double points.  The linking integral of `c` with its push-off by `h`
towards the viewer vanishes for `h ≥ 2`, and it jumps by the sign of a crossing when `h` passes the
depth of the crossing.  So for small `h` it is `4π` times the signed number of crossings.  Crossings
of the same depth are first moved to different depths.

## Main results

* `GaussLinking.pushLinking_eq_sum_of_injOn`: crossings of different depths.
* `GaussLinking.exists_pos_forall_pushLinking_eq_sum`: the general case.
-/

open Set

namespace GaussLinking

variable {c : ℝ → ℝ × ℝ × ℝ}

/-- An arc in the slab `|y| < 1` does not link its push-off by `2` or more. -/
theorem pushLinking_eq_zero_of_two_le (hc : ContDiff ℝ 1 c)
    (hbox : ∀ t ∈ Icc (0 : ℝ) 1, |(c t).2.1| < 1) {h : ℝ} (hh : 2 ≤ h) :
    pushLinking c (fun _ => (0, -1, 0)) h = 0 := by
  rw [pushLinking, ← arcLinking_add_const _ _ _ _ _ (0, 1, 0)]
  refine arcLinking_eq_zero_of_snd_neg one_pos
    ((contDiff_closeUp (-3) (hc.add contDiff_const)).add contDiff_const) (hc.add contDiff_const)
    (fun s => by simp only [closeUp_periodic _ _ s]) (fun s => ?_) fun v hv => ?_
  · have h1 := (abs_lt.1 (hbox _ (closeParam_mem_Icc s))).2
    have h2 := (closeOffset_mem_Icc s).1
    simp only [Prod.snd_add, Prod.fst_add, closeUp_snd_fst, Prod.smul_snd, Prod.smul_fst,
      smul_eq_mul]
    linarith
  · have := (abs_lt.1 (hbox v hv)).1
    simp only [Prod.snd_add, Prod.fst_add]
    linarith

/-- The push-off by a depth at which there is no pair of points is clear of the arc. -/
theorem pushClear_of_forall_ne (hbox : ∀ t ∈ Icc (0 : ℝ) 1, |(c t).2.1| < 1)
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, ∀ e : ℝ, e = 0 ∨ e = 1 → (c t).1 = (c e).1 →
      (c t).2.2 = (c e).2.2 → t = e) {h : ℝ} (hh : 0 < h)
    (hno : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      c s ≠ c t + h • ((0, -1, 0) : ℝ × ℝ × ℝ)) : PushClear c (fun _ => (0, -1, 0)) h := by
  refine fun s => ⟨fun t ht he => ?_, fun e he l hl => closeUp_pushOff_ne_ray hend hh s he hl⟩
  have hp := closeParam_mem_Icc s
  have ho := closeOffset_mem_Icc s
  have e1 : (c (closeParam s)).1 = (c t).1 := by
    simpa [closeUp_fst] using congrArg Prod.fst he
  have e2 : (c (closeParam s)).2.1 - h - 3 * closeOffset s = (c t).2.1 := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
    simp only [closeUp_snd_fst, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      smul_eq_mul] at this
    linarith
  have e3 : (c (closeParam s)).2.2 = (c t).2.2 := by
    simpa [closeUp_snd_snd] using congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
  have hne : ∀ e : ℝ, e = 0 ∨ e = 1 → closeParam s ≠ e := fun e he' hpe => by
    rw [hend t ht e he' (by rw [← e1, hpe]) (by rw [← e3, hpe]), hpe] at e2
    linarith [ho.1]
  rcases closeOffset_or_closeParam s with h0 | h0 | h0 | h0
  · refine hno t ht _ hp (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simpa using e1.symm
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      rw [h0] at e2
      linarith
    · simpa using e3.symm
  · rw [h0] at e2
    linarith [(abs_lt.1 (hbox _ hp)).2, (abs_lt.1 (hbox t ht)).1]
  · exact hne 0 (Or.inl rfl) h0
  · exact hne 1 (Or.inr rfl) h0

/-- A finite set `P` of pairs of parameters lists the crossings of an arc: the pairs of points over
one point of the plane `y = 0`, the one in front first, the branches being transversal there. -/
structure ListsCrossings (c : ℝ → ℝ × ℝ × ℝ) (P : Finset (ℝ × ℝ)) : Prop where
  mem_Icc : ∀ p ∈ P, p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1
  proj_eq : ∀ p ∈ P, (c p.1).1 = (c p.2).1 ∧ (c p.1).2.2 = (c p.2).2.2
  front : ∀ p ∈ P, (c p.1).2.1 < (c p.2).2.1
  all : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (c s).1 = (c t).1 → (c s).2.2 = (c t).2.2 →
    (c s).2.1 < (c t).2.1 → (s, t) ∈ P
  det_ne : ∀ p ∈ P, det3 (deriv c p.1) (deriv c p.2) (0, -1, 0) ≠ 0

/-- **An arc links its push-off as often as it crosses itself**, when its crossings have different
depths. -/
theorem pushLinking_eq_sum_of_injOn (hc : ContDiff ℝ 2 c)
    (hbox : ∀ t ∈ Icc (0 : ℝ) 1, |(c t).2.1| < 1)
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, ∀ e : ℝ, e = 0 ∨ e = 1 → (c t).1 = (c e).1 →
      (c t).2.2 = (c e).2.2 → t = e)
    {P : Finset (ℝ × ℝ)} (hP : ListsCrossings c P)
    (hinj : InjOn (fun p : ℝ × ℝ => (c p.2).2.1 - (c p.1).2.1) P) {h : ℝ} (hh : 0 < h)
    (hsmall : ∀ p ∈ P, h < (c p.2).2.1 - (c p.1).2.1) :
    pushLinking c (fun _ => (0, -1, 0)) h =
      4 * Real.pi * ∑ p ∈ P, Real.sign (det3 (deriv c p.1) (deriv c p.2) (0, -1, 0)) := by
  classical
  have hc1 : ContDiff ℝ 1 c := hc.of_le (by norm_num)
  set d : ℝ × ℝ → ℝ := fun p => (c p.2).2.1 - (c p.1).2.1 with hd
  -- a pair at the depth `u` is in the list
  have hpair : ∀ u > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      c s = c t + u • ((0, -1, 0) : ℝ × ℝ × ℝ) → (s, t) ∈ P ∧ d (s, t) = u := by
    intro u hu s hs t ht e
    have e1 : (c s).1 = (c t).1 := by simpa using congrArg Prod.fst e
    have e2 : (c s).2.1 = (c t).2.1 - u := by
      simpa [sub_eq_add_neg] using congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) e
    have e3 : (c s).2.2 = (c t).2.2 := by simpa using congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
    exact ⟨hP.all s hs t ht e1 e3 (by linarith), by simp only [hd]; linarith⟩
  have hlt : ∀ p ∈ P, d p < 2 := fun p hp => by
    have h1 := (abs_lt.1 (hbox _ (hP.mem_Icc p hp).1)).1
    have h2 := (abs_lt.1 (hbox _ (hP.mem_Icc p hp).2)).2
    simp only [hd]
    linarith
  have key := sub_eq_sum_of_forall_local (G := fun u => pushLinking c (fun _ => (0, -1, 0)) u) P d
    (fun p => -(4 * Real.pi * Real.sign (det3 (deriv c p.1) (deriv c p.2) (0, -1, 0)))) (lo := h)
    (fun u₀ α β hα hαu huβ hu => ?_) (α := h) (β := 2 + h) le_rfl (by linarith)
    (fun p hp => (hsmall p hp).ne') (fun p hp => by linarith [hlt p hp])
  · rw [pushLinking_eq_zero_of_two_le hc1 hbox (by linarith), zero_sub, Finset.filter_true_of_mem
      fun p hp => ⟨hsmall p hp, by linarith [hlt p hp]⟩, Finset.sum_neg_distrib, neg_inj] at key
    rw [key, Finset.mul_sum]
  · by_cases hex : ∃ p ∈ P, d p = u₀
    · obtain ⟨p, hp, hpu⟩ := hex
      have honly : P.filter (fun q => d q = u₀) = {p} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hq => hinj hq.1 hp (hq.2.trans hpu.symm), by rintro rfl; exact ⟨hp, hpu⟩⟩
      have hj := pushLinking_jump hc hbox hend (hh.trans_le hα) hαu huβ (hP.mem_Icc p hp).1
        (hP.mem_Icc p hp).2 (Prod.ext (by simpa using (hP.proj_eq p hp).1) (Prod.ext (by
          simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, ← hpu,
            hd]
          ring) (by simpa using (hP.proj_eq p hp).2)))
        (fun u hu' s hs t ht e => by
          obtain ⟨h1, h2⟩ := hpair u ((hh.trans_le hα).trans_le hu'.1) s hs t ht e
          have h3 := hinj h1 hp ((hu _ h1 (h2 ▸ hu')).trans hpu.symm)
          exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩) (hP.det_ne p hp)
      rw [honly, Finset.sum_singleton, ← hj]
      ring
    · rw [Finset.filter_false_of_mem fun p hp e => hex ⟨p, hp, e⟩, Finset.sum_empty, sub_eq_zero]
      have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
      have hpath := pushLinking_eq_of_path (c := fun _ => c) (v := fun _ _ => (0, -1, 0))
        (p := fun _ => 0) (e := fun τ => α + Real.smoothTransition τ * (β - α))
        (hc1.comp contDiff_snd) contDiff_const contDiff_const
        (contDiff_const.add (hσ.mul contDiff_const)) (fun τ => ?_) 1 0
      · simpa using hpath
      · have h0 := Real.smoothTransition.nonneg τ
        have h1 := Real.smoothTransition.le_one τ
        have hm : α + Real.smoothTransition τ * (β - α) ∈ Icc α β :=
          ⟨by nlinarith, by nlinarith⟩
        refine pushClear_of_forall_ne hbox hend ((hh.trans_le hα).trans_le hm.1)
          fun s hs t ht e => ?_
        obtain ⟨h1, h2⟩ := hpair _ ((hh.trans_le hα).trans_le hm.1) s hs t ht e
        exact hex ⟨_, h1, hu _ h1 (h2 ▸ hm)⟩

/-- The plane component of the velocities decides on the sign of a crossing. -/
theorem det3_add_depth (a b : ℝ × ℝ × ℝ) (x y : ℝ) :
    det3 (a + (0, x, 0)) (b + (0, y, 0)) (0, -1, 0) = det3 a b (0, -1, 0) := by
  simp only [det3, Prod.fst_add, Prod.snd_add]
  ring

/-- A polynomial with given values at finitely many points. -/
theorem exists_contDiff_forall_eq (A : Finset ℝ) (r : ℝ → ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ ∀ a ∈ A, φ a = r a :=
  ⟨fun t => Polynomial.aeval t (Lagrange.interpolate A id r), Polynomial.contDiff_aeval _ 2,
    fun a ha => (congrFun (Polynomial.coe_aeval_eq_eval a) _).trans
      (Lagrange.eval_interpolate_at_node r (injOn_id _) ha)⟩

/-- **An arc links its push-off towards the viewer as often as it crosses itself**, with signs. -/
theorem exists_pos_forall_pushLinking_eq_sum (hc : ContDiff ℝ 2 c)
    (h : IsFramedArc c fun _ => (0, -1, 0)) {P : Finset (ℝ × ℝ)} (hP : ListsCrossings c P)
    (hdis : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q) (hdis' : ∀ p ∈ P, ∀ q ∈ P, p.1 ≠ q.2) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, pushLinking c (fun _ => (0, -1, 0)) ε =
      4 * Real.pi * ∑ p ∈ P, Real.sign (det3 (deriv c p.1) (deriv c p.2) (0, -1, 0)) := by
  classical
  have hd : Differentiable ℝ c := hc.differentiable (by norm_num)
  -- the end points are not on crossings
  have hends : ∀ p ∈ P, ∀ e : ℝ, e = 0 ∨ e = 1 → p.2 ≠ e := fun p hp e he hpe => by
    have := h.eq_of_line p.1 (hP.mem_Icc p hp).1 e he (by rw [(hP.proj_eq p hp).1, hpe])
      (by rw [(hP.proj_eq p hp).2, hpe])
    exact hdis' p hp p hp (this.trans hpe.symm)
  -- a function that moves the points behind
  obtain ⟨φ, hφ, hφA⟩ := exists_contDiff_forall_eq (P.image Prod.fst ∪ P.image Prod.snd ∪ {0, 1})
    fun a => if a ∈ P.image Prod.snd then a else 0
  have hφ1 : ∀ p ∈ P, φ p.1 = 0 := fun p hp => by
    rw [hφA _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))),
      if_neg]
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun q hq e => hdis' p hp q hq e.symm
  have hφ2 : ∀ p ∈ P, φ p.2 = p.2 := fun p hp => by
    rw [hφA _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))),
      if_pos (Finset.mem_image_of_mem _ hp)]
  have hφe : ∀ e : ℝ, e = 0 ∨ e = 1 → φ e = 0 := fun e he => by
    rw [hφA _ (by rcases he with rfl | rfl <;> simp), if_neg]
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun q hq e' => hends q hq e he e'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hφ.continuous.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  obtain ⟨t₀, ht₀, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
    (f := fun t => |(c t).2.1|) hc.continuous.snd.fst.abs.continuousOn
  have hm1 := h.abs_snd_lt t₀ ht₀
  set m := |(c t₀).2.1|
  set d : ℝ × ℝ → ℝ := fun p => (c p.2).2.1 - (c p.1).2.1 with hd'
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hδ⟩ := (Ioo_infinite (show 0 < (1 - m) / (B + 1) by
    exact div_pos (by linarith) (by linarith))).exists_notMem_finset
      ((P ×ˢ P).image fun x => (d x.2 - d x.1) / (x.1.2 - x.2.2))
  rw [lt_div_iff₀ (by linarith)] at hδ1
  set γ : ℝ → ℝ → ℝ × ℝ × ℝ := fun u t => c t + (0, u * δ * φ t, 0) with hγ
  have hγ1 : ∀ u t, (γ u t).1 = (c t).1 := fun u t => by simp [hγ]
  have hγ2 : ∀ u t, (γ u t).2.1 = (c t).2.1 + u * δ * φ t := fun u t => by simp [hγ]
  have hγ3 : ∀ u t, (γ u t).2.2 = (c t).2.2 := fun u t => by simp [hγ]
  have hdγ : ∀ u t, deriv (γ u) t = deriv c t + (0, u * δ * deriv φ t, 0) := fun u t =>
    ((hd t).hasDerivAt.add ((hasDerivAt_const t (0 : ℝ)).prodMk
      ((((hφ.differentiable (by norm_num)) t).hasDerivAt.const_mul (u * δ)).prodMk
        (hasDerivAt_const t (0 : ℝ))))).deriv
  -- the order of the points at a crossing
  have hfront : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, (γ u p.1).2.1 < (γ u p.2).2.1 := fun u hu p hp => by
    rw [hγ2, hγ2, hφ1 p hp, hφ2 p hp]
    have := mul_nonneg (mul_nonneg hu.1 hδ0.le) (hP.mem_Icc p hp).2.1
    linarith [hP.front p hp]
  have hall : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (c s).1 = (c t).1 →
      (c s).2.2 = (c t).2.2 → (γ u s).2.1 ≤ (γ u t).2.1 → s = t ∨ (s, t) ∈ P := by
    intro u hu s hs t ht e1 e3 hle
    rcases lt_trichotomy (c s).2.1 (c t).2.1 with hlt | he | hgt
    · exact Or.inr (hP.all s hs t ht e1 e3 hlt)
    · exact Or.inl (h.injOn hs ht (Prod.ext e1 (Prod.ext he e3)))
    · exact absurd hle (hfront u hu _ (hP.all t ht s hs e1.symm e3.symm hgt)).not_ge
  have hframed : ∀ u ∈ Icc (0 : ℝ) 1, IsFramedArc (γ u) fun _ => (0, -1, 0) := fun u hu => by
    refine ⟨fun s hs t ht e => ?_, fun t ht => ?_, rfl, rfl, ?_, ?_, fun t ht => ?_,
      fun t ht e he e1 e3 => ?_⟩
    · have e1 : (c s).1 = (c t).1 := by rw [← hγ1 u, ← hγ1 u, e]
      have e3 : (c s).2.2 = (c t).2.2 := by rw [← hγ3 u, ← hγ3 u, e]
      refine (hall u hu s hs t ht e1 e3 (by rw [e])).resolve_right fun hst => ?_
      exact (hfront u hu _ hst).ne (by rw [e])
    · have hind := LinearIndependent.pair_iff.1 (h.indep t ht)
      rw [hdγ, LinearIndependent.pair_iff]
      intro x y hxy
      have e1 := congrArg Prod.fst hxy
      have e2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hxy
      have e3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hxy
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at e1 e2 e3
      obtain ⟨hx, hy⟩ := hind x (x * (deriv c t).2.1) (Prod.ext (by simpa using e1)
        (Prod.ext (by simp) (by simpa using e3)))
      subst hx
      exact ⟨rfl, by linarith⟩
    · rw [hγ2, hφe 0 (Or.inl rfl), h.snd_zero, mul_zero, add_zero]
    · rw [hγ2, hφe 1 (Or.inr rfl), h.snd_one, mul_zero, add_zero]
    · rw [hγ2]
      have h1 : |(c t).2.1| ≤ m := hm ht
      have h2 : |u * δ * φ t| ≤ δ * B := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hu.1 hδ0.le)]
        exact mul_le_mul (by nlinarith [hu.2]) (hB t ht) (abs_nonneg _) hδ0.le
      have h3 := abs_add_le (c t).2.1 (u * δ * φ t)
      nlinarith
    · rw [hγ1, hγ1] at e1
      rw [hγ3, hγ3] at e3
      exact h.eq_of_line t ht e he e1 e3
  have hlist : ListsCrossings (γ 1) P := by
    refine ⟨hP.mem_Icc, fun p hp => ?_, hfront 1 (by simp), fun s hs t ht e1 e3 hlt => ?_,
      fun p hp => ?_⟩
    · simpa only [hγ1, hγ3] using hP.proj_eq p hp
    · rw [hγ1, hγ1] at e1
      rw [hγ3, hγ3] at e3
      exact (hall 1 (by simp) s hs t ht e1 e3 hlt.le).resolve_left fun e => hlt.ne (by rw [e])
    · rw [hdγ, hdγ, det3_add_depth]
      exact hP.det_ne p hp
  have hdepth : ∀ p ∈ P, (γ 1 p.2).2.1 - (γ 1 p.1).2.1 = d p + δ * p.2 := fun p hp => by
    rw [hγ2, hγ2, hφ1 p hp, hφ2 p hp]
    simp only [hd']
    ring
  have hγc : ContDiff ℝ 2 fun p : ℝ × ℝ => γ p.1 p.2 :=
    (hc.comp contDiff_snd).add (contDiff_const.prodMk
      (((contDiff_fst.mul contDiff_const).mul (hφ.comp contDiff_snd)).prodMk contDiff_const))
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_pos_forall_pushLinking_eq (c := γ)
    (v := fun _ _ => (0, -1, 0)) (hγc.of_le (by norm_num)) contDiff_const hframed
  obtain ⟨ε₁, hε₁, hε₁'⟩ : ∃ ε₁ ∈ Ioc 0 ε₀, ∀ p ∈ P, ε₁ < (γ 1 p.2).2.1 - (γ 1 p.1).2.1 := by
    have h1 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), ∀ p ∈ P,
        x < (γ 1 p.2).2.1 - (γ 1 p.1).2.1 :=
      (P.eventually_all).2 fun p hp =>
        (eventually_lt_nhds (sub_pos.2 (hlist.front p hp))).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx, hx'⟩ := (Filter.Eventually.and (Ioc_mem_nhdsGT hε₀) h1).exists
    exact ⟨x, hx, hx'⟩
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have key := pushLinking_eq_sum_of_injOn (c := γ 1) (hγc.comp (contDiff_const.prodMk contDiff_id))
    (hframed 1 (by simp)).abs_snd_lt (hframed 1 (by simp)).eq_of_line hlist
    (fun p hp q hq e => ?_) hε₁.1 hε₁'
  · have h0 : γ 0 = c := by
      funext t
      simp [hγ, Prod.mk_zero_zero]
    rw [← h0, hmain 0 (by simp) 1 (by simp) ε hε ε₁ hε₁, key, h0]
    simp only [hdγ, det3_add_depth]
  · by_contra hpq
    have hne : p.2 - q.2 ≠ 0 := sub_ne_zero.2 fun e' => hpq (hdis p hp q hq e')
    have e' : d p + δ * p.2 = d q + δ * q.2 := (hdepth p hp).symm.trans (e.trans (hdepth q hq))
    refine hδ (Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, ?_⟩)
    rw [div_eq_iff hne]
    linarith

end GaussLinking
