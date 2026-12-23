/-
Every string of a string link has a parallel.
-/
import Canon.Lemmas.Tangle.Tube.ParallelLemma

/-!
# Parallels exist

Every string of every string link has a parallel, also a string that is tangent to a face at an
end: push the prolonged string along a field without zeros perpendicular to its axis that points
to the front far out on both rays, and take the nearest points of the box.  The rays, which the
nearest point map collapses to the end points, are run through in a time proportional to the push,
so that the pushed curves tend to the string.

## Main statements

* `TangleB.IsStringLink.exists_isParallel`: every string of a string link has a parallel.
-/

open Set Filter Topology unitInterval

noncomputable section

namespace TangleB

namespace Tube

/-- The nearest point map of the box does not increase distances. -/
theorem norm_clampBox_sub_le (h : ℝ) (x y : ℝ × ℝ × ℝ) :
    ‖clampBox h x - clampBox h y‖ ≤ ‖x - y‖ := by
  have key : ∀ a b u v : ℝ, |max a (min b u) - max a (min b v)| ≤ |u - v| := fun a b u v =>
    (abs_max_sub_max_le_max a (min b u) a (min b v)).trans <| max_le (by simp) <|
      (abs_min_sub_min_le_max b u b v).trans (max_le (by simp) le_rfl)
  simp only [clampBox, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  exact max_le_max (key _ _ _ _) (max_le_max (key _ _ _ _) (key _ _ _ _))

end Tube

namespace IsStringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- **Parallels exist.**  Every string of a string link has a parallel. -/
theorem exists_isParallel (hL : L.IsStringLink p) (j : Fin n) :
    ∃ (d : ℝ) (c : C(I, ℝ × ℝ × ℝ)), L.IsParallel p j d c := by
  have hS := Tube.IsStrands.of_isStringLink hL
  obtain ⟨cA, η, -, hη, hmono⟩ := Tube.exists_extAxis hS j
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(2 * η) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 + 2 * η := ⟨_, rfl⟩
  have hdown : ∀ t, t ≤ a ∨ b ≤ t → Tube.extAxis L.arc j cA η t = (0, 0, -1) := fun t ht =>
    Tube.extAxis_eq_down hη j cA (by rwa [← ha, ← hb])
  -- a field that points to the front at both ends
  obtain ⟨N, hNc, hNa, hN⟩ := Tube.exists_perp_field (Tube.continuous_extAxis hS j cA η)
    (Tube.extAxis_ne_zero hη hmono) (N₀ := (0, -1, 0)) (by simp) (a := a)
    (by rw [hdown a (Or.inl le_rfl)]; simp [Tube.dot]) b
  have hNb := hN b ⟨by linarith, le_rfl⟩
  have hN3 : (N b).2.2 = 0 := by
    simpa [hdown b (Or.inr le_rfl), Tube.dot] using hNb.1
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, e ≠ 0 ∧ 0 ≤ (N b).1 * e := by
    rcases le_total 0 (N b).1 with h | h
    · exact ⟨1, one_ne_zero, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  let q : ℝ → ℝ × ℝ × ℝ := fun l =>
    ((1 - l) * ((N b).1 + l * e), (1 - l) * (N b).2.1 - l, 0)
  have hq : ∀ l ∈ Icc (0 : ℝ) 1, q l ≠ 0 := by
    rintro l ⟨hl0, hl1⟩ h0
    simp only [q, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, and_true] at h0
    obtain ⟨h1, h2⟩ := h0
    rcases hl1.eq_or_lt with rfl | hl
    · simp at h2
    have h3 : (N b).1 + l * e = 0 := (mul_eq_zero.1 h1).resolve_left (by linarith)
    have h4 : l * (e * e) ≤ 0 := by
      rw [show l * (e * e) = -((N b).1 * e) by linear_combination e * h3]
      linarith
    have hl' : l = 0 := le_antisymm (nonpos_of_mul_nonpos_left h4 (mul_self_pos.2 he0)) hl0
    subst hl'
    exact hNb.2 (Prod.ext (by simpa using h3) (Prod.ext (by simpa using h2) hN3))
  let V : ℝ → ℝ × ℝ × ℝ := fun t => if t ≤ b then N t else q (t - b)
  have hVc : Continuous V := hNc.if_le (by fun_prop) continuous_id continuous_const fun t ht => by
    subst ht
    simp [q, Prod.ext_iff, hN3]
  have hV : ∀ t ∈ Icc a (b + 1),
      Tube.dot (V t) (Tube.extAxis L.arc j cA η t) = 0 ∧ V t ≠ 0 := by
    intro t ht
    by_cases htb : t ≤ b
    · simp only [V, if_pos htb]
      exact hN t ⟨ht.1, htb⟩
    · simp only [V, if_neg htb]
      refine ⟨?_, hq _ ⟨by linarith, by linarith [ht.2]⟩⟩
      rw [hdown t (Or.inr (not_le.1 htb).le)]
      simp [Tube.dot, q]
  have hVa : V a = (0, -1, 0) := by simp [V, hNa, show a ≤ b by linarith]
  have hVb : V (b + 1) = (0, -1, 0) := by simp [V, q]
  -- a small distance
  obtain ⟨ε, hε, hsep⟩ := Tube.exists_extString_separation hS j hη (a := a) (b := b + 1)
    fun i τ hτ t _ h => L.arc_injective i j τ hτ _ (Tube.unitClamp_mem t) h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hVc.continuousOn (s := Icc a (b + 1)))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a ⟨le_rfl, by linarith⟩)
  obtain ⟨d, hd, hd1, hdC⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d * C < ε :=
    ⟨min 1 (ε / (C + 1)), lt_min one_pos (by positivity), min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hC0).trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith)⟩
  -- the times: the rays are run through during the first and the last quarter of `s`
  let w : I × I → ℝ := fun x => Tube.unitClamp (((x.2 : ℝ) - x.1 / 4) / (1 - x.1 / 2))
  let ψ : I × I → ℝ := fun x =>
    w x + a * max 0 (1 - 4 * (x.2 : ℝ) / (x.1 : ℝ)) +
      b * max 0 (1 - 4 * (1 - (x.2 : ℝ)) / (x.1 : ℝ))
  have hwc : Continuous w := Tube.continuous_unitClamp.comp <| Continuous.div (by fun_prop)
    (by fun_prop) fun x => by linarith [x.1.2.2]
  have hψ : ∀ x : I × I, 0 < (x.1 : ℝ) →
      ψ x ∈ Icc a (b + 1) ∧ Tube.unitClamp (ψ x) = w x := by
    rintro ⟨s, u⟩ hs
    have hs1 := s.2.2
    have hden : (0 : ℝ) < 1 - s / 2 := by linarith
    have hz1 : ∀ r : ℝ, (s : ℝ) / 4 ≤ r → max 0 (1 - 4 * r / s) = 0 := fun r hr =>
      max_eq_left (by rw [sub_nonpos, one_le_div hs]; linarith)
    have hz2 : ∀ r : ℝ, 0 ≤ r → max 0 (1 - 4 * r / s) ∈ Icc (0 : ℝ) 1 := fun r hr =>
      ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩
    rcases le_or_gt (u : ℝ) (s / 4) with hu | hu
    · have hw : w (s, u) = 0 :=
        Tube.unitClamp_of_le (div_nonpos_of_nonpos_of_nonneg (by simp only; linarith) hden.le)
      obtain ⟨hl0, hl1⟩ := hz2 u u.2.1
      have hψ' : ψ (s, u) = a * max 0 (1 - 4 * (u : ℝ) / (s : ℝ)) := by
        simp only [ψ, hw, hz1 (1 - (u : ℝ)) (by linarith)]
        ring
      rw [hψ', hw]
      exact ⟨⟨by nlinarith, by nlinarith⟩, Tube.unitClamp_of_le (by nlinarith)⟩
    rcases le_or_gt ((s : ℝ) / 4) (1 - u) with hu' | hu'
    · have hmem : ((u : ℝ) - s / 4) / (1 - s / 2) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
      have hψ' : ψ (s, u) = ((u : ℝ) - s / 4) / (1 - s / 2) := by
        simp only [ψ, w, hz1 u hu.le, hz1 (1 - (u : ℝ)) hu', Tube.unitClamp_of_mem hmem]
        ring
      rw [hψ']
      exact ⟨⟨by linarith [hmem.1], by linarith [hmem.2]⟩, rfl⟩
    · have hw : w (s, u) = 1 :=
        Tube.unitClamp_of_ge ((one_le_div hden).2 (by simp only; linarith))
      obtain ⟨hl0, hl1⟩ := hz2 (1 - (u : ℝ)) (by linarith [u.2.2])
      have hψ' : ψ (s, u) = 1 + b * max 0 (1 - 4 * (1 - (u : ℝ)) / (s : ℝ)) := by
        simp only [ψ, hw, hz1 u hu.le]
        ring
      rw [hψ', hw]
      exact ⟨⟨by nlinarith, by nlinarith⟩, Tube.unitClamp_of_ge (by nlinarith)⟩
  -- the homotopy from the string
  let F : I × I → ℝ × ℝ × ℝ := fun x =>
    Tube.clampBox L.height (Tube.extString L.arc j (ψ x) + ((x.1 : ℝ) * d) • V (ψ x))
  let K : I × I → ℝ × ℝ × ℝ := fun x => if (x.1 : ℝ) = 0 then L.arc j x.2 else F x
  have hK0 : ∀ x, (x.1 : ℝ) = 0 → K x = L.arc j (w x) := by
    intro x hx
    simp only [K, if_pos hx, w, hx]
    rw [zero_div, sub_zero, zero_div, sub_zero, div_one, Tube.unitClamp_of_mem x.2.2]
  have hclose : ∀ x, ‖K x - L.arc j (w x)‖ ≤ x.1 * d * C := by
    intro x
    rcases x.1.2.1.eq_or_lt with h0 | h0
    · rw [hK0 x h0.symm, sub_self, norm_zero, ← h0, zero_mul, zero_mul]
    obtain ⟨hmem, hw⟩ := hψ x h0
    simp only [K, if_neg h0.ne', F]
    rw [← hw, ← Tube.clampBox_extString hS]
    refine (Tube.norm_clampBox_sub_le _ _ _).trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC _ hmem) (by positivity)
  have hKc : Continuous K := by
    have harc : Continuous fun x => L.arc j (w x) := (L.arc_contDiff j).continuous.comp hwc
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases x.1.2.1.eq_or_lt with h0 | h0
    · rw [ContinuousAt, hK0 x h0.symm]
      refine (tendsto_iff_norm_sub_tendsto_zero).2 (squeeze_zero (fun y => norm_nonneg _)
        (fun y => (norm_sub_le_norm_sub_add_norm_sub _ (L.arc j (w y)) _).trans
          (add_le_add_left (hclose y) _)) ?_)
      have hc : Continuous fun y : I × I =>
          (y.1 : ℝ) * d * C + ‖L.arc j (w y) - L.arc j (w x)‖ := by fun_prop
      simpa [← h0] using hc.tendsto x
    · have hne : ∀ᶠ y : I × I in 𝓝 x, 0 < (y.1 : ℝ) :=
        (by fun_prop : Continuous fun y : I × I => (y.1 : ℝ)).continuousAt.eventually_const_lt h0
      have hψc : ContinuousAt ψ x := by
        have h1 : ContinuousAt (fun y : I × I => 4 * (y.2 : ℝ) / y.1) x :=
          ContinuousAt.div (by fun_prop) (by fun_prop) h0.ne'
        have h2 : ContinuousAt (fun y : I × I => 4 * (1 - (y.2 : ℝ)) / y.1) x :=
          ContinuousAt.div (by fun_prop) (by fun_prop) h0.ne'
        exact ((hwc.continuousAt.add (continuousAt_const.mul
          (continuousAt_const.max (continuousAt_const.sub h1)))).add (continuousAt_const.mul
          (continuousAt_const.max (continuousAt_const.sub h2))))
      refine ContinuousAt.congr ?_ (hne.mono fun y hy => (if_neg hy.ne').symm)
      exact (Tube.continuous_clampBox _).continuousAt.comp
        (((Tube.continuous_extString hS j).continuousAt.comp hψc).add
          ((by fun_prop : ContinuousAt (fun y : I × I => (y.1 : ℝ) * d) x).smul
            (hVc.continuousAt.comp hψc)))
  refine ⟨d, ⟨fun u => K (1, u), hKc.comp (by fun_prop)⟩, hd, hd1, ⟨K, hKc⟩, fun t => ?_,
    fun t => rfl, fun s => ?_, fun s t hs => ?_⟩
  · simp [K]
  · rcases s.2.1.eq_or_lt with h0 | h0
    · obtain rfl : s = 0 := Subtype.ext h0.symm
      simp [K, (hL.2 j).1, (hL.2 j).2]
    have hs1 := s.2.2
    have hsd : (s : ℝ) * d ≤ 1 := mul_le_one₀ hs1 hd.le hd1
    have hsd0 : 0 ≤ (s : ℝ) * d := by positivity
    have hp := hL.point_mem j
    have hh := L.height_pos.le
    have h4 : 1 - 4 / (s : ℝ) ≤ 0 := by rw [sub_nonpos, one_le_div h0]; linarith
    have hw0 : w (s, 0) = 0 := Tube.unitClamp_of_le
      (div_nonpos_of_nonpos_of_nonneg (by simp; linarith) (by simp; linarith))
    have hw1 : w (s, 1) = 1 := Tube.unitClamp_of_ge
      ((one_le_div (by simp; linarith)).2 (by simp; linarith))
    have hψ0 : ψ (s, 0) = a := by simp [ψ, hw0, max_eq_left h4]
    have hψ1 : ψ (s, 1) = b + 1 := by simp [ψ, hw1, max_eq_left h4]; ring
    constructor
    · show (if (s : ℝ) = 0 then L.arc j ((0 : I) : ℝ) else F (s, 0)) = _
      simp only [if_neg h0.ne', F, hψ0, hVa, Tube.extString,
        Tube.unitClamp_of_le (show a ≤ 0 by linarith), (hL.2 j).1]
      simp [Tube.clampBox, hp.1.le, hp.2.le, hsd, hh,
        show -((s : ℝ) * d) ≤ 1 by linarith, show a ≤ 0 by linarith]
    · show (if (s : ℝ) = 0 then L.arc j ((1 : I) : ℝ) else F (s, 1)) = _
      simp only [if_neg h0.ne', F, hψ1, hVb, Tube.extString,
        Tube.unitClamp_of_ge (show 1 ≤ b + 1 by linarith), (hL.2 j).2]
      simp [Tube.clampBox, hp.1.le, hp.2.le, hsd,
        show -((s : ℝ) * d) ≤ 1 by linarith, show 0 ≤ b by linarith]
  · have h0 : 0 < (s : ℝ) := by simpa using hs
    obtain ⟨hmem, -⟩ := hψ (s, t) h0
    show K (s, t) ∈ L.complement
    simp only [K, if_neg h0.ne', F]
    refine hL.clampBox_mem_complement fun i τ => Tube.extString_add_smul_ne hη hmono
      (fun i τ => hsep i _ hmem τ) (hV _ hmem).2 (hV _ hmem).1 (by positivity) ?_ i τ
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_of_le_one_left hd.le s.2.2) (hC _ hmem) (norm_nonneg _) hd.le).trans_lt
      hdC

end IsStringLink

end TangleB

end
