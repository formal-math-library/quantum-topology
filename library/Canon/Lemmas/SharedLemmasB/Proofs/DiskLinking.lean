/-
The linking number counted on a spanning disc is the linking number of Gauss.
-/
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Models.LinkingNumber.Disk
import Canon.Topology.Knot.LinkingNumber

/-!
# Spanning discs and the linking integral

`ParametrizedKnot.IsLinkingNumber A B n` counts the passages of a knot `B` through an immersed disc
spanned by a knot `A`, while `Knot.curveLinkingNumber` is the integral of Gauss.  Here the first
number is shown to be the second.  The disc is swept out by closed curves which shrink to a point,
and the integral jumps by `4π` whenever the moving curve passes through `B`.

* `SharedLemmasB.linkingIntegral_sub_eq_sum_passages`: the change of the integral along a family of
  closed curves that passes finitely often through a fixed curve.
* `SharedLemmasB.curveLinkingNumber_eq_of_isLinkingNumber`: the two linking numbers agree.
-/

open Set Knot
open scoped ContDiff Topology

noncomputable section

namespace SharedLemmasB

/-- **The linking integral counts passages.**  Let the closed curves `H u` move from `u = a` to
`u = b` and meet the fixed closed curve `B` only at the finitely many triples `(u, s, t) ∈ S`, where
`H u s = B t`, each time with linearly independent velocities.  Then the linking integral changes
by `4π` times the number of these triples, counted with the signs of the frames. -/
theorem linkingIntegral_sub_eq_sum_passages {H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : ℝ → EuclideanSpace ℝ (Fin 3)} {a x₀ y₀ : ℝ}
    (hH : ContDiff ℝ 2 fun p : ℝ × ℝ => H p.1 p.2) (hB : ContDiff ℝ 2 B)
    (hpH : ∀ u s, H u (s + 2 * Real.pi) = H u s) (hpB : ∀ t, B (t + 2 * Real.pi) = B t)
    (S : Finset (ℝ × ℝ × ℝ)) {b : ℝ} (hab : a ≤ b)
    (hS : ∀ p ∈ S, p.1 ∈ Ioo a b ∧ (p.2.1 ∈ Ioo x₀ (x₀ + 2 * Real.pi) ∧
      p.2.2 ∈ Ioo y₀ (y₀ + 2 * Real.pi)) ∧ H p.1 p.2.1 = B p.2.2)
    (honly : ∀ u ∈ Icc a b, ∀ s t, H u s = B t → ∃ p ∈ S, u = p.1 ∧
      (∃ m : ℤ, s = p.2.1 + m * (2 * Real.pi)) ∧ ∃ k : ℤ, t = p.2.2 + k * (2 * Real.pi))
    (hD : ∀ p ∈ S, tripleProduct (deriv (H p.1) p.2.1) (deriv B p.2.2)
      (deriv (fun v => H v p.2.1) p.1) ≠ 0) :
    linkingIntegral (H b) B - linkingIntegral (H a) B = 4 * Real.pi * ∑ p ∈ S, Real.sign
      (tripleProduct (deriv (H p.1) p.2.1) (deriv B p.2.2) (deriv (fun v => H v p.2.1) p.1)) := by
  have hB' : ContDiff ℝ 2 fun p : ℝ × ℝ => B p.2 := hB.comp contDiff_snd
  induction S using Finset.strongInduction generalizing b with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := H) (g₂ := fun _ => B) hH hB' hpH
      (fun _ => hpB) (u := b) (u' := a) fun v hv s t h => ?_]
    · simp
    · rw [uIcc_of_ge hab] at hv
      obtain ⟨p, hp, -⟩ := honly v hv s t h
      exact absurd hp (Finset.notMem_empty p)
  · obtain ⟨q, hq, hmax⟩ := S.exists_max_image Prod.fst hne
    set m := q.1 with hm
    have ham : a < m := (hS q hq).1.1
    have hmb : m < b := (hS q hq).1.2
    -- the passages before the last one
    set T := S.filter fun p => p.1 < m with hT
    set U := S.filter fun p => ¬ p.1 < m with hU
    have hUm : ∀ p ∈ U, p ∈ S ∧ p.1 = m := fun p hp =>
      ⟨(Finset.mem_filter.1 hp).1, (hmax p (Finset.mem_filter.1 hp).1).antisymm
        (not_lt.1 (Finset.mem_filter.1 hp).2)⟩
    obtain ⟨c, hc, hac, hcm⟩ : ∃ c, (∀ p ∈ T, p.1 < c) ∧ a < c ∧ c < m := by
      have h1 : ∀ᶠ c in 𝓝[<] m, ∀ p ∈ T, p.1 < c := (Filter.eventually_all_finset T).2 fun p hp =>
        (eventually_gt_nhds (Finset.mem_filter.1 hp).2).filter_mono nhdsWithin_le_nhds
      exact (h1.and (Ioo_mem_nhdsLT ham)).exists
    have hTS : T ⊂ S := Finset.filter_ssubset.2 ⟨q, hq, lt_irrefl _⟩
    have h1 := ih T hTS hac.le (fun p hp => ⟨⟨(hS p (hTS.1 hp)).1.1, hc p hp⟩, (hS p (hTS.1 hp)).2⟩)
      (fun u hu s t h => by
        obtain ⟨p, hp, hup, hp'⟩ := honly u ⟨hu.1, hu.2.trans (hcm.trans hmb).le⟩ s t h
        exact ⟨p, Finset.mem_filter.2 ⟨hp, by rw [← hup]; exact hu.2.trans_lt hcm⟩, hup, hp'⟩)
      (fun p hp => hD p (hTS.1 hp))
    -- the last passages
    have hinj : Set.InjOn (fun p : ℝ × ℝ × ℝ => p.2) U := fun p hp p' hp' h =>
      Prod.ext ((hUm p hp).2.trans (hUm p' hp').2.symm) h
    have hder : ∀ s, deriv (fun v => H (v + m) s) 0 = deriv (fun v => H v s) m := fun s => by
      rw [deriv_comp_add_const (f := fun v => H v s), zero_add]
    have htp : ∀ p ∈ U, tripleProduct (deriv (H (0 + m)) p.2.1) (deriv B p.2.2)
        (deriv (fun v => H (v + m) p.2.1) 0 - deriv (fun _ : ℝ => B p.2.2) 0) =
        tripleProduct (deriv (H p.1) p.2.1) (deriv B p.2.2) (deriv (fun v => H v p.2.1) p.1) :=
      fun p hp => by
        rw [hder, deriv_const, sub_zero, zero_add, (hUm p hp).2]
    have h2 := linkingIntegral_sub_eq_of_crossings (a := c - m) (b := b - m) (x₀ := x₀) (y₀ := y₀)
      (g₁ := fun u => H (u + m)) (g₂ := fun _ => B) (by linarith) (by linarith)
      (hH.comp (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ => (p.1 + m, p.2))) hB'
      (fun _ => hpH _) (fun _ => hpB) (U.image fun p => p.2)
      (fun p hp => by
        obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
        exact (hS p' (hUm p' hp').1).2.1)
      (fun p hp => by
        obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
        show H (0 + m) _ = _
        rw [zero_add, ← (hUm p' hp').2]
        exact (hS p' (hUm p' hp').1).2.2)
      (fun u hu s t h => by
        obtain ⟨p, hp, hup, hp'⟩ := honly (u + m) ⟨by linarith [hu.1], by linarith [hu.2]⟩ s t h
        have hpm : ¬ p.1 < m := fun hlt => by
          linarith [hc p (Finset.mem_filter.2 ⟨hp, hlt⟩), hu.1]
        have hpU : p ∈ U := Finset.mem_filter.2 ⟨hp, hpm⟩
        exact ⟨by linarith [(hUm p hpU).2], p.2, Finset.mem_image_of_mem _ hpU, hp'⟩)
      (fun p hp => by
        obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
        rw [htp p' hp']
        exact hD p' (hUm p' hp').1)
    rw [Finset.sum_image hinj, Finset.sum_congr rfl fun p hp => congrArg Real.sign (htp p hp)] at h2
    simp only [sub_add_cancel] at h2
    rw [← Finset.sum_filter_add_sum_filter_not S fun p => p.1 < m, mul_add, ← h1, ← h2]
    ring

open Linking.Disk in
/-- **The linking number of a spanning disc is that of Gauss.**  If a knot `B` passes `n` times,
with signs, through an immersed disc spanned by a knot `A`, then `n` is the linking number of `A`
and `B` by the integral of Gauss. -/
theorem curveLinkingNumber_eq_of_isLinkingNumber {A B : ParametrizedKnot} {n : ℤ}
    (h : A.IsLinkingNumber B n) :
    curveLinkingNumber (fun t => A (Circle.exp t)) (fun t => B (Circle.exp t)) = n := by
  obtain ⟨hAB, D, hT, rfl⟩ := h
  have hπ := Real.two_pi_pos
  obtain ⟨c, hc, hseg⟩ := exists_center D.toFun D.boundary' hT.1 hAB
  have hA : ∀ z : Circle, D.toFun z ∉ range B := fun z h =>
    hAB.ne_of_mem ⟨z, rfl⟩ h (D.boundary' z).symm
  -- the closed curves around the centre that sweep out the disc
  set G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := D.toFun ∘ chart c with hG
  have hGs : ContDiff ℝ ∞ G := D.contDiff'.comp (chart_contDiff c)
  set H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u s => G (u, s / (2 * Real.pi)) with hH
  have hexp : ∀ s, Circle.exp (2 * Real.pi * (s / (2 * Real.pi))) = Circle.exp s := fun s => by
    rw [mul_div_cancel₀ _ hπ.ne']
  have hHe : ∀ u s, H u s = D.toFun ((1 - u) * c + u * (Circle.exp s : ℂ)) := fun u s => by
    show D.toFun (chart c _) = _
    rw [chart, hexp]
  -- the parameters of the passages
  have hfin : {q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | chart c q ∈ D.intersections B}.Finite :=
    Set.Finite.of_finite_image (hT.1.subset (by rintro _ ⟨q, hq, rfl⟩; exact hq.2))
      ((chart_injOn hc).mono fun q hq => hq.1)
  set Q := hfin.toFinset with hQ
  have hmem : ∀ q, q ∈ Q ↔ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ chart c q ∈ D.intersections B :=
    fun q => Set.Finite.mem_toFinset _
  have ht : ∀ q ∈ Q, ∃ t, B (Circle.exp t) = G q := fun q hq => by
    obtain ⟨z, hz⟩ := ((hmem q).1 hq).2.2
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t, hz⟩
  choose! t ht using ht
  obtain ⟨y₀, hy, hy₀⟩ := (Ioo_infinite hπ).exists_notMem_finset
    (Q.image fun q => toIcoMod hπ 0 (t q))
  set τ : ℝ × ℝ → ℝ := fun q => toIcoMod hπ y₀ (t q) with hτ
  have hτe : ∀ q, ∃ k : ℤ, t q = τ q + k * (2 * Real.pi) := fun q =>
    ⟨toIcoDiv hπ y₀ (t q), by
      have := toIcoMod_add_toIcoDiv_zsmul hπ y₀ (t q)
      rw [zsmul_eq_mul] at this
      exact this.symm⟩
  have hτB : ∀ q ∈ Q, B (Circle.exp (τ q)) = G q := fun q hq => by
    obtain ⟨k, hk⟩ := hτe q
    rw [← ht q hq, hk, Circle.periodic_exp.int_mul k (τ q)]
  have hτy : ∀ q ∈ Q, τ q ∈ Ioo y₀ (y₀ + 2 * Real.pi) := fun q hq => by
    have h1 := toIcoMod_mem_Ico hπ y₀ (t q)
    refine ⟨lt_of_le_of_ne h1.1 fun h2 => hy₀ (Finset.mem_image.2 ⟨q, hq, ?_⟩), h1.2⟩
    obtain ⟨k, hk⟩ := hτe q
    rw [hk, ← zsmul_eq_mul, toIcoMod_add_zsmul, show τ q = y₀ from h2.symm]
    exact (toIcoMod_eq_self hπ).2 ⟨hy.1.le, by linarith [hy.2]⟩
  -- the derivatives
  have hBs : ContDiff ℝ ∞ fun t => B (Circle.exp t) := B.contDiff'
  have hHs : ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 p.2 := hGs.comp (by fun_prop)
  have htriple : ∀ q ∈ Q, Real.sign (tripleProduct (deriv (H q.1) (2 * Real.pi * q.2))
      (deriv (fun t => B (Circle.exp t)) (τ q)) (deriv (fun v => H v (2 * Real.pi * q.2)) q.1)) =
      D.localSign B (chart c q) ∧ D.localSign B (chart c q) ≠ 0 := fun q hq => by
    obtain ⟨hq1, hq2⟩ := (hmem q).1 hq
    have hw : D.toFun (chart c q) = B (Circle.exp (τ q)) := (hτB q hq).symm
    have hne : diskDet D.toFun B (chart c q) (τ q) ≠ 0 := hT.2 _ hq2 _ hw
    obtain ⟨J, hJ, hdet⟩ := planeDet_chart D.toFun D.contDiff' B hc q hq1.1.1 (τ q)
    have hd : HasFDerivAt G (fderiv ℝ G q) (q.1, 2 * Real.pi * q.2 / (2 * Real.pi)) := by
      rw [mul_div_cancel_left₀ _ hπ.ne']
      exact (hGs.differentiable (by simp) q).hasFDerivAt
    have d1 : HasDerivAt (H q.1) (fderiv ℝ G q ((2 * Real.pi)⁻¹ • (0, 1)))
        (2 * Real.pi * q.2) := by
      refine hd.comp_hasDerivAt (f := fun s : ℝ => (q.1, s / (2 * Real.pi))) _ ?_
      have := (hasDerivAt_const (2 * Real.pi * q.2) q.1).prodMk
        ((hasDerivAt_id (2 * Real.pi * q.2)).div_const (2 * Real.pi))
      simpa using this
    have d2 : HasDerivAt (fun v => H v (2 * Real.pi * q.2)) (fderiv ℝ G q (1, 0)) q.1 :=
      hd.comp_hasDerivAt (f := fun v : ℝ => (v, 2 * Real.pi * q.2 / (2 * Real.pi))) _
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const _ _))
    have e : tripleProduct (deriv (H q.1) (2 * Real.pi * q.2))
        (deriv (fun t => B (Circle.exp t)) (τ q)) (deriv (fun v => H v (2 * Real.pi * q.2)) q.1) =
        (2 * Real.pi)⁻¹ * J * diskDet D.toFun B (chart c q) (τ q) := by
      rw [mul_assoc _ J, ← hdet, d1.deriv, d2.deriv, map_smul]
      simp only [tripleProduct, planeDet, vel, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hs : D.localSign B (chart c q) =
        SignType.sign (diskDet D.toFun B (chart c q) (τ q)) :=
      localSign_eq D.toFun B _ (τ q) hw hne
    rw [e, hs]
    have hc0 : 0 < (2 * Real.pi)⁻¹ * J := mul_pos (inv_pos.2 hπ) hJ
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc0 h), sign_neg h]
      simp
    · rw [Real.sign_of_pos (mul_pos hc0 h), sign_pos h]
      simp
  have key := linkingIntegral_sub_eq_sum_passages (a := 0) (b := 1) (x₀ := 0) (y₀ := y₀)
    (H := H) (B := fun t => B (Circle.exp t)) (hHs.of_le ENat.LEInfty.out)
    (hBs.of_le ENat.LEInfty.out) (fun u s => by rw [hHe, hHe, Circle.periodic_exp])
    (fun t => by rw [Circle.periodic_exp])
    (Q.image fun q => (q.1, 2 * Real.pi * q.2, τ q)) zero_le_one
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨⟨h1, h2⟩, -⟩ := (hmem q).1 hq
      refine ⟨h1, ⟨⟨mul_pos hπ h2.1, ?_⟩, hτy q hq⟩, ?_⟩
      · rw [zero_add]
        exact mul_lt_of_lt_one_right hπ h2.2
      · show G (q.1, 2 * Real.pi * q.2 / (2 * Real.pi)) = B (Circle.exp (τ q))
        rw [hτB q hq, mul_div_cancel_left₀ _ hπ.ne'])
    (fun u hu s t' h' => by
      have hfr : Circle.exp (2 * Real.pi * Int.fract (s / (2 * Real.pi))) = Circle.exp s := by
        rw [Int.fract, mul_sub, mul_comm _ ((⌊s / (2 * Real.pi)⌋ : ℤ) : ℝ),
          Circle.periodic_exp.sub_int_mul_eq, mul_div_cancel₀ _ hπ.ne']
      have hch : H u s = G (u, Int.fract (s / (2 * Real.pi))) := by
        rw [hHe]
        show _ = D.toFun (chart c _)
        rw [chart, hfr]
      have hB : G (u, Int.fract (s / (2 * Real.pi))) ∈ range B := ⟨_, (hch.symm.trans h').symm⟩
      have hq : (u, Int.fract (s / (2 * Real.pi))) ∈ Q := by
        refine (hmem _).2 ⟨⟨⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩,
          lt_of_le_of_ne (Int.fract_nonneg _) ?_, Int.fract_lt_one _⟩, ?_, hB⟩
        · rintro rfl
          exact hseg 0 ⟨le_rfl, zero_le_one⟩ (by simpa [hG, chart] using hB)
        · rintro rfl
          exact hA (Circle.exp (2 * Real.pi * Int.fract (s / (2 * Real.pi))))
            (by simpa [hG, chart] using hB)
        · intro h0
          rw [show Int.fract (s / (2 * Real.pi)) = 0 from h0.symm] at hB
          exact hseg u hu (by simpa [hG, chart] using hB)
        · simpa using norm_chart_le hc ⟨hu, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      refine ⟨_, Finset.mem_image_of_mem _ hq, rfl, ⟨⌊s / (2 * Real.pi)⌋, ?_⟩, ?_⟩
      · show s = 2 * Real.pi * Int.fract (s / (2 * Real.pi)) + _
        rw [Int.fract]
        field_simp
        ring
      · have h1 : B (Circle.exp t') = B (Circle.exp (τ (u, Int.fract (s / (2 * Real.pi))))) := by
          rw [hτB _ hq, ← hch]
          exact h'.symm
        exact Circle.exp_eq_exp.1 (B.injective' h1))
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      intro h0
      obtain ⟨h1, h2⟩ := htriple q hq
      rw [h0, Real.sign_zero] at h1
      exact h2 (by exact_mod_cast h1.symm))
  have h1 : H 1 = fun t => A (Circle.exp t) := funext fun s => by
    rw [hHe]
    simpa using D.boundary' (Circle.exp s)
  have h0 : linkingIntegral (H 0) (fun t => B (Circle.exp t)) = 0 := by
    rw [show H 0 = fun _ => D.toFun c from funext fun s => by rw [hHe]; simp]
    exact GaussLinking.gaussLinking_const_left (2 * Real.pi)
      (fun t => coords3 (B (Circle.exp t))) (coords3 (D.toFun c))
  rw [h0, sub_zero, h1] at key
  refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq (key.trans ?_)
  -- every passage lies on one of the curves
  have himg : chart c '' (Q : Set (ℝ × ℝ)) = D.intersections B := by
    refine Subset.antisymm (by rintro _ ⟨q, hq, rfl⟩; exact ((hmem q).1 hq).2) fun w hw => ?_
    have hlt : ‖w‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw.1) fun h1 => ?_
      exact hA ⟨w, mem_sphere_zero_iff_norm.2 h1⟩ hw.2
    obtain ⟨q, hq, rfl⟩ := chart_surj hc w hlt fun r hr h => hseg r hr (h ▸ hw.2)
    exact ⟨q, (hmem q).2 ⟨hq, hw⟩, rfl⟩
  have hsum : D.intersectionNumber B = ∑ q ∈ Q, D.localSign B (chart c q) := by
    rw [ParametrizedKnot.SpanningDisk.intersectionNumber, ← himg, finsum_mem_image
      ((chart_injOn hc).mono fun q hq => ((hmem q).1 hq).1), finsum_mem_coe_finset]
  rw [hsum, Finset.sum_image fun q _ q' _ h => ?_, Int.cast_sum,
    Finset.sum_congr rfl fun q hq => (htriple q hq).1]
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (mul_left_cancel₀ hπ.ne' h.2.1)

end SharedLemmasB
