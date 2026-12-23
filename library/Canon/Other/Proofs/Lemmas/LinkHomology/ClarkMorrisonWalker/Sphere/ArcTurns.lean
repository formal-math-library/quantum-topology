import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentArc
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The three branches of a far arc with two turns

Between its turns the coordinate along the axis is monotone. The legs lie off the ball on opposite
sides, so the top alone passes over the ball, and at most two points of the arc have one place on
the axis.

## Main results

* `Link.FarArc.IsTurnPair.radius_lt_abs_left`, `Link.FarArc.IsTurnPair.radius_lt_abs_right`;
* `Link.FarArc.IsTurnPair.eq_or_eq_or_eq`;
* `Link.FarArc.hasDerivAt_apply_one_of_abs_le`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon

namespace Link.FarArc

variable {L : Link} (F : L.FarArc)

theorem contDiff_axisCoord : ContDiff ℝ ∞ fun t => L.curve F.component t 0 :=
  contDiff_euclidean.1 (L.smooth F.component) 0

theorem apply_zero_eq_of_add_int {t : ℝ} (k : ℤ) :
    L.curve F.component (t + k) 0 = L.curve F.component t 0 :=
  congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) (L.curve_add_int _ _ _)

theorem not_onArc_ends {t : ℝ} (ht : t ∈ ({F.first, F.last} : Set ℝ)) :
    ¬F.OnArc F.component t := by
  rintro ⟨-, k, hk₁, hk₂⟩
  have hk : (0 : ℝ) < k ∧ (k : ℝ) < 1 ∨ (-1 : ℝ) < k ∧ (k : ℝ) < 0 := by
    rcases ht with rfl | rfl
    · exact .inl ⟨by linarith, by linarith [F.last_lt]⟩
    · exact .inr ⟨by linarith [F.last_lt], by linarith⟩
  rcases hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> norm_cast at h₁ h₂ <;> omega

/-- At its ends the arc is on the axis at the distance of the radius. -/
theorem abs_apply_zero_ends {t : ℝ} (ht : t ∈ ({F.first, F.last} : Set ℝ)) :
    |L.curve F.component t 0| = F.radius := by
  obtain ⟨hy, hz⟩ := (F.eventually_on_axis t ht).self_of_nhds
  have hle := F.norm_le_of_not_onArc (F.not_onArc_ends ht)
  have hge : F.radius ≤ ‖L.curve F.component t‖ := by
    have hmem : t ∈ closure (Ioo F.first F.last) := by
      rw [closure_Ioo F.first_lt_last.ne]
      rcases ht with rfl | rfl
      exacts [left_mem_Icc.2 F.first_lt_last.le, right_mem_Icc.2 F.first_lt_last.le]
    exact le_on_closure (f := fun _ => F.radius) (fun s hs => (F.lt_norm s hs).le)
      continuousOn_const (L.smooth F.component).continuous.norm.continuousOn hmem
  rw [← le_antisymm hle hge, EuclideanSpace.norm_eq, Fin.sum_univ_three, hy, hz]
  simp [Real.sqrt_sq_eq_abs]

/-- Off the ball near its ends the arc is farther out along the axis. -/
theorem eventually_radius_lt_abs {t : ℝ} (ht : t ∈ ({F.first, F.last} : Set ℝ)) :
    ∀ᶠ s in 𝓝 t, s ∈ Ioo F.first F.last → F.radius < |L.curve F.component s 0| := by
  filter_upwards [F.eventually_on_axis t ht] with s hs harc
  have := F.lt_norm s harc
  rwa [EuclideanSpace.norm_eq, Fin.sum_univ_three, hs.1, hs.2,
    show ‖L.curve F.component s 0‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 =
      L.curve F.component s 0 ^ 2 by simp, Real.sqrt_sq_eq_abs] at this

/-- The two ends are on opposite sides. -/
theorem apply_zero_last : L.curve F.component F.last 0 = -L.curve F.component F.first 0 := by
  have h₁ := F.abs_apply_zero_ends (t := F.first) (Or.inl rfl)
  have h₂ := F.abs_apply_zero_ends (t := F.last) (Or.inr rfl)
  refine (abs_eq_abs.1 (h₂.trans h₁.symm)).resolve_left fun he => ?_
  have hf := (F.eventually_on_axis F.first (Or.inl rfl)).self_of_nhds
  have hl := (F.eventually_on_axis F.last (Or.inr rfl)).self_of_nhds
  obtain ⟨-, k, hk⟩ := L.eq_imp F.component F.component F.first F.last (by
    ext j
    fin_cases j
    exacts [he.symm, hf.1.trans hl.1.symm, hf.2.trans hl.2.symm])
  have hk₁ : (0 : ℝ) < k := by linarith [F.first_lt_last]
  have hk₂ : (k : ℝ) < 1 := by linarith [F.last_lt]
  norm_cast at hk₁ hk₂
  omega

namespace IsTurnPair

variable {F} {a b : ℝ} (h : F.IsTurnPair a b)

include h

/-- On each branch the coordinate along the axis is injective. -/
theorem strictMonoOn_or_strictAntiOn {p q : ℝ} (hp : F.first ≤ p) (hq : q ≤ F.last)
    (ha : a ∉ Ioo p q) (hb : b ∉ Ioo p q) :
    StrictMonoOn (fun t => L.curve F.component t 0) (Icc p q) ∨
      StrictAntiOn (fun t => L.curve F.component t 0) (Icc p q) := by
  have hne : ∀ t ∈ Ioo p q, deriv (fun t' => L.curve F.component t' 0) t ≠ 0 := fun t ht h0 => by
    rcases (h.deriv_eq_zero_iff t ⟨hp.trans_lt ht.1, ht.2.trans_le hq⟩).1 h0 with rfl | rfl
    exacts [ha ht, hb ht]
  have hc := F.contDiff_axisCoord.continuous.continuousOn (s := Icc p q)
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo p q)
    (fun t _ => (F.contDiff_axisCoord.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
    hne with hs | hs
  · exact .inr (strictAntiOn_of_deriv_neg (convex_Icc p q) hc fun t ht => hs t (by
      rwa [interior_Icc] at ht))
  · exact .inl (strictMonoOn_of_deriv_pos (convex_Icc p q) hc fun t ht => hs t (by
      rwa [interior_Icc] at ht))

theorem mono_left :
    StrictMonoOn (fun t => L.curve F.component t 0) (Icc F.first a) ∨
      StrictAntiOn (fun t => L.curve F.component t 0) (Icc F.first a) :=
  h.strictMonoOn_or_strictAntiOn le_rfl (h.lt.trans h.lt_last).le (by simp)
    fun hb => (hb.2.trans h.lt).false

theorem mono_right :
    StrictMonoOn (fun t => L.curve F.component t 0) (Icc b F.last) ∨
      StrictAntiOn (fun t => L.curve F.component t 0) (Icc b F.last) :=
  h.strictMonoOn_or_strictAntiOn (h.first_lt.trans h.lt).le le_rfl
    (fun ha => (ha.1.trans h.lt).false) (by simp)

omit h in
/-- A monotone branch that leaves the ball goes on away from it. -/
theorem radius_lt_abs_of_mono {S : Set ℝ} {x : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hmono : StrictMonoOn x S ∨ StrictAntiOn x S) {e s t : ℝ} (he : e ∈ S) (hs : s ∈ S)
    (ht : t ∈ S) (hord : e < s ∧ s ≤ t ∨ t ≤ s ∧ s < e) (hxe : |x e| = R) (hxs : R < |x s|)
    (hsign : 0 < x s * x e) : R < |x t| ∧ 0 < x t * x e := by
  rcases (abs_eq hR.le).1 hxe with h₀ | h₀ <;> rw [h₀] at hsign ⊢
  · have hpos : 0 < x s := by nlinarith
    rw [abs_of_pos hpos] at hxs
    have hst : x s ≤ x t := by
      rcases hmono with hm | hm <;> rcases hord with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hm.monotoneOn hs ht h₂
      · linarith [hm hs he h₂]
      · linarith [hm he hs h₁]
      · exact hm.antitoneOn ht hs h₁
    exact ⟨(hxs.trans_le hst).trans_le (le_abs_self _), by nlinarith⟩
  · have hneg : x s < 0 := by nlinarith
    rw [abs_of_neg hneg] at hxs
    have hst : x t ≤ x s := by
      rcases hmono with hm | hm <;> rcases hord with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · linarith [hm he hs h₁]
      · exact hm.monotoneOn ht hs h₁
      · exact hm.antitoneOn hs ht h₂
      · linarith [hm hs he h₂]
    exact ⟨by linarith [neg_le_abs (x t)], by nlinarith⟩

/-- The first leg is outside of the ball, on the side of its end. -/
theorem radius_lt_abs_left {t : ℝ} (ht : t ∈ Ioc F.first a) :
    F.radius < |L.curve F.component t 0| ∧
      0 < L.curve F.component t 0 * L.curve F.component F.first 0 := by
  set x := fun t => L.curve F.component t 0
  have hxe : |x F.first| = F.radius := F.abs_apply_zero_ends (Or.inl rfl)
  have hsign : ∀ᶠ s in 𝓝 F.first, 0 < x s * x F.first :=
    (F.contDiff_axisCoord.continuous.mul continuous_const).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (mul_self_pos.2 (abs_pos.1 (hxe.symm ▸ F.radius_pos))))
  have hout := F.eventually_radius_lt_abs (t := F.first) (Or.inl rfl)
  obtain ⟨s, ⟨hs, hs'⟩, hst⟩ := (((hsign.and hout).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT ht.1)).exists
  have hle := ht.2
  exact radius_lt_abs_of_mono F.radius_pos h.mono_left
    ⟨le_rfl, h.first_lt.le⟩ ⟨hst.1.le, by linarith [hst.2]⟩ ⟨ht.1.le, hle⟩
    (.inl ⟨hst.1, hst.2.le⟩) hxe
    (hs' ⟨hst.1, by linarith [hst.2, h.lt, h.lt_last]⟩) hs

/-- The second leg is outside of the ball, on the side of its end. -/
theorem radius_lt_abs_right {t : ℝ} (ht : t ∈ Ico b F.last) :
    F.radius < |L.curve F.component t 0| ∧
      0 < L.curve F.component t 0 * L.curve F.component F.last 0 := by
  set x := fun t => L.curve F.component t 0
  have hxe : |x F.last| = F.radius := F.abs_apply_zero_ends (Or.inr rfl)
  have hsign : ∀ᶠ s in 𝓝 F.last, 0 < x s * x F.last :=
    (F.contDiff_axisCoord.continuous.mul continuous_const).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (mul_self_pos.2 (abs_pos.1 (hxe.symm ▸ F.radius_pos))))
  have hout := F.eventually_radius_lt_abs (t := F.last) (Or.inr rfl)
  obtain ⟨s, ⟨hs, hs'⟩, hst⟩ := (((hsign.and hout).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT ht.2)).exists
  exact radius_lt_abs_of_mono F.radius_pos h.mono_right
    ⟨h.lt_last.le, le_rfl⟩ ⟨by linarith [ht.1, hst.1], hst.2.le⟩ ⟨ht.1, ht.2.le⟩
    (.inr ⟨hst.1.le, hst.2⟩) hxe
    (hs' ⟨by linarith [h.first_lt, h.lt, ht.1, hst.1], hst.2⟩) hs

/-- At most two points of the arc have one place on the axis. -/
theorem eq_or_eq_or_eq {p q r : ℝ} (hp : p ∈ Ioo F.first F.last) (hq : q ∈ Ioo F.first F.last)
    (hr : r ∈ Ioo F.first F.last)
    (hpq : L.curve F.component p 0 = L.curve F.component q 0)
    (hpr : L.curve F.component p 0 = L.curve F.component r 0) : p = q ∨ p = r ∨ q = r := by
  have hinj : ∀ {u v : ℝ}, u ∈ Ioo F.first F.last → v ∈ Ioo F.first F.last →
      L.curve F.component u 0 = L.curve F.component v 0 →
        (u ≤ a ↔ v ≤ a) → (b ≤ u ↔ b ≤ v) → u = v := by
    intro u v hu hv he h₁ h₂
    rcases le_or_gt u a with hua | hua
    · rcases h.mono_left with hm | hm <;>
        exact hm.injOn ⟨hu.1.le, hua⟩ ⟨hv.1.le, h₁.1 hua⟩ he
    rcases le_or_gt b u with hub | hub
    · rcases h.mono_right with hm | hm <;>
        exact hm.injOn ⟨hub, hu.2.le⟩ ⟨h₂.1 hub, hv.2.le⟩ he
    · have hva : a < v := not_le.1 fun hva => hua.not_ge (h₁.2 hva)
      have hvb : v < b := not_le.1 fun hvb => hub.not_ge (h₂.2 hvb)
      rcases h.strictMonoOn_or_strictAntiOn (p := a) (q := b) h.first_lt.le h.lt_last.le
        (fun ha => lt_irrefl _ ha.1) (fun hb => lt_irrefl _ hb.2) with hm | hm <;>
        exact hm.injOn ⟨hua.le, hub.le⟩ ⟨hva.le, hvb.le⟩ he
  -- both legs cannot be over one place
  have hopp : ∀ {u v : ℝ}, u ∈ Ioo F.first F.last → v ∈ Ioo F.first F.last → u ≤ a → b ≤ v →
      L.curve F.component u 0 ≠ L.curve F.component v 0 := by
    intro u v hu hv hua hvb he
    have h₁ := (h.radius_lt_abs_left ⟨hu.1, hua⟩).2
    have h₂ := (h.radius_lt_abs_right ⟨hvb, hv.2⟩).2
    rw [F.apply_zero_last, ← he] at h₂
    nlinarith
  -- so two of the three are on one branch
  have hcls : ∀ {u v : ℝ}, u ∈ Ioo F.first F.last → v ∈ Ioo F.first F.last →
      L.curve F.component u 0 = L.curve F.component v 0 →
        u = v ∨ (u ≤ a ∧ a < v ∧ v < b) ∨ (v ≤ a ∧ a < u ∧ u < b) ∨
          (b ≤ u ∧ a < v ∧ v < b) ∨ (b ≤ v ∧ a < u ∧ u < b) := by
    intro u v hu hv he
    have hab := h.lt
    by_cases h₁ : u ≤ a ↔ v ≤ a
    · by_cases h₂ : b ≤ u ↔ b ≤ v
      · exact .inl (hinj hu hv he h₁ h₂)
      · have := hopp hu hv
        have := hopp hv hu
        grind
    · have := hopp hu hv
      have := hopp hv hu
      grind
  have hab := h.lt
  have e₁ := hcls hp hq hpq
  have e₂ := hcls hp hr hpr
  have e₃ := hcls hq hr (hpq.symm.trans hpr)
  have := hopp hp hq
  have := hopp hq hp
  have := hopp hp hr
  have := hopp hr hp
  have := hopp hq hr
  have := hopp hr hq
  grind

/-- Only the top is over the ball. -/
theorem mem_Ioo_of_abs_le {t : ℝ} (ht : t ∈ Ioo F.first F.last)
    (hx : |L.curve F.component t 0| ≤ F.radius) : t ∈ Ioo a b :=
  ⟨not_le.1 fun hta => (h.radius_lt_abs_left ⟨ht.1, hta⟩).1.not_ge hx,
    not_le.1 fun hbt => (h.radius_lt_abs_right ⟨hbt, ht.2⟩).1.not_ge hx⟩

end IsTurnPair

/-- Over the ball the arc is level. -/
theorem hasDerivAt_apply_one_of_abs_le {t : ℝ} (ht : t ∈ Ioo F.first F.last)
    (hx : |L.curve F.component t 0| ≤ F.radius) :
    HasDerivAt (fun s => L.curve F.component s 1) 0 t := by
  set x := fun s => L.curve F.component s 0 with hxdef
  set y := fun s => L.curve F.component s 1
  have hd : HasDerivAt y (deriv y t) t :=
    (((contDiff_euclidean.1 (L.smooth F.component) 1).differentiable (by simp)) t).hasDerivAt
  -- on one side of the parameter the arc stays over the ball
  have hside : ∃ S : Set ℝ, UniqueDiffWithinAt ℝ S t ∧
      ∀ᶠ s in 𝓝[S] t, |x s| ≤ F.radius := by
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact ⟨univ, uniqueDiffWithinAt_univ, nhdsWithin_univ t ▸
        ((F.contDiff_axisCoord.continuous.abs).continuousAt.eventually
          (eventually_le_nhds hlt))⟩
    have hd' := (F.contDiff_axisCoord.differentiable (by simp) t).hasDerivAt
    have hne := (F.straight t ht hx).2
    have hx0 : x t ≠ 0 := abs_pos.1 (heq.symm ▸ F.radius_pos)
    have hev : ∀ᶠ s in 𝓝 t, 0 < x s * x t :=
      (F.contDiff_axisCoord.continuous.mul continuous_const).continuousAt.eventually
        (isOpen_Ioi.mem_nhds (mul_self_pos.2 hx0))
    -- the derivative of `x²` is not zero
    have hsq : HasDerivAt (fun s => x s * x s) (deriv x t * x t + x t * deriv x t) t := hd'.mul hd'
    have hne' : deriv x t * x t + x t * deriv x t ≠ 0 := by
      intro h0
      exact (mul_ne_zero hne hx0) (by linarith [mul_comm (x t) (deriv x t)])
    rcases lt_or_gt_of_ne hne' with hneg | hpos
    · refine ⟨Ici t, uniqueDiffWithinAt_Ici t, ?_⟩
      filter_upwards [(hsq.isLittleO.def (half_pos (neg_pos.2 hneg))).filter_mono
          nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs (hts : t ≤ s)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hts), smul_eq_mul] at hs
      rw [← heq]
      refine sq_le_sq.1 ?_
      have := (abs_le.1 hs).2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hts) hneg.le]
    · refine ⟨Iic t, uniqueDiffWithinAt_Iic t, ?_⟩
      filter_upwards [(hsq.isLittleO.def (half_pos hpos)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs (hts : s ≤ t)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hts), smul_eq_mul] at hs
      rw [← heq]
      refine sq_le_sq.1 ?_
      have := (abs_le.1 hs).2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.2 hts)]
  obtain ⟨S, hS, hev⟩ := hside
  have hconst : y =ᶠ[𝓝[S] t] fun _ => F.height := by
    filter_upwards [hev, (Ioo_mem_nhds ht.1 ht.2 : _ ∈ 𝓝 t) |> mem_nhdsWithin_of_mem_nhds]
      with s hs hs'
    exact (F.straight s hs' hs).1
  have h0 : HasDerivWithinAt y 0 S t :=
    (hasDerivWithinAt_const t S F.height).congr_of_eventuallyEq hconst (F.straight t ht hx).1
  exact hS.eq_deriv S hd.hasDerivWithinAt h0 ▸ hd

end Link.FarArc

end Canon

end
