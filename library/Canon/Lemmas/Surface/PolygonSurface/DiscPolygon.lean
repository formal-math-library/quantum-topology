/-
A disc whose boundary is cut into labelled arcs is a polygon.
-/
import Canon.Lemmas.Surface.PolygonSurface.HalfDisc
import Canon.Lemmas.Topology.BallCuts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discs as polygons

An injective loop in the circle covers it.  So a disc whose boundary contains a cycle of arcs,
told apart by labels, is a polygon whose sides are these arcs.

* `Surface.surjOn_sphere_of_loop`: the loops in the circle.
* `Surface.exists_polygon_of_arcs`: the polygon.
-/

open Set Metric
open scoped Real

namespace Surface

/-- An injective loop in the circle runs through all of it. -/
theorem surjOn_sphere_of_loop {T : ℝ} (hT : 0 < T) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Icc 0 T)) (hmem : ∀ t ∈ Icc 0 T, ‖γ t‖ = 1) (h0 : γ 0 = γ T)
    (hinj : InjOn γ (Ico 0 T)) : γ '' Icc 0 T = sphere (0 : ℂ) 1 := by
  refine Subset.antisymm (fun z ⟨t, ht, hz⟩ => hz ▸ mem_sphere_zero_iff_norm.2 (hmem t ht))
    fun p hp => ?_
  rw [mem_sphere_zero_iff_norm] at hp
  by_contra hne
  -- off `p` the circle is an interval, by the angle from `-p`
  let θ : ℝ → ℝ := fun t => Complex.arg (γ t / -p)
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
  have hn : ∀ t ∈ Icc 0 T, ‖γ t / -p‖ = 1 := fun t ht => by
    rw [norm_div, norm_neg, hmem t ht, hp, div_one]
  have hsl : ∀ t ∈ Icc 0 T, γ t / -p ∈ Complex.slitPlane := fun t ht => by
    rw [Complex.mem_slitPlane_iff]
    by_contra hc
    push Not at hc
    have hsq := Complex.sq_norm (γ t / -p)
    rw [hn t ht, Complex.normSq_apply, hc.2] at hsq
    have e : γ t / -p = -1 := Complex.ext (by simp; nlinarith [hc.1]) (by simpa using hc.2)
    rw [div_eq_iff (neg_ne_zero.2 hp0), neg_one_mul, neg_neg] at e
    exact hne ⟨t, ht, e⟩
  have hθ : ContinuousOn θ (Icc 0 T) := fun t ht =>
    (Complex.continuousAt_arg (hsl t ht)).comp_continuousWithinAt (f := fun t => γ t / -p)
      ((hγ t ht).div_const _)
  have hθi : ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, θ s = θ t → s = t := fun s hs t ht h => by
    have := Complex.ext_norm_arg ((hn s (Ico_subset_Icc_self hs)).trans
      (hn t (Ico_subset_Icc_self ht)).symm) h
    exact hinj hs ht ((div_left_inj' (neg_ne_zero.2 hp0)).1 this)
  have hT2 : T / 2 ∈ Ico 0 T := ⟨by linarith, by linarith⟩
  have h0' : θ 0 = θ T := by simp [θ, h0]
  have hne2 : θ 0 ≠ θ (T / 2) := fun h => by
    linarith [hθi 0 ⟨le_rfl, hT⟩ _ hT2 h]
  set y := (θ 0 + θ (T / 2)) / 2 with hy
  have hy1 : y ∈ uIcc (θ 0) (θ (T / 2)) := by
    rcases le_total (θ 0) (θ (T / 2)) with h | h
    · rw [uIcc_of_le h]; constructor <;> rw [hy] <;> linarith
    · rw [uIcc_of_ge h]; constructor <;> rw [hy] <;> linarith
  obtain ⟨s, hs, hse⟩ := intermediate_value_uIcc
    (hθ.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith))) hy1
  obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc (a := T) (b := T / 2)
    (hθ.mono (by rw [uIcc_of_ge (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl))
    (by rw [← h0']; exact hy1)
  rw [uIcc_of_le (show (0 : ℝ) ≤ T / 2 by linarith)] at hs
  rw [uIcc_of_ge (show T / 2 ≤ T by linarith)] at ht
  have htT : t ≠ T := fun e => hne2 (by
    rw [e, ← h0', hy] at hte
    linarith)
  have hst := hθi s ⟨hs.1, by linarith [hs.2]⟩ t ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 htT⟩
    (hse.trans hte.symm)
  have e : s = T / 2 := by linarith [hs.2, ht.1]
  rw [e, hy] at hse
  exact hne2 (by linarith)

variable {X L : Type*} [TopologicalSpace X]

/-- A disc with a cycle of labelled arcs in its boundary is the polygon with these sides. -/
theorem exists_polygon_of_arcs {D B : Set X} (hD : BallCut.IsBallPair ℂ D B) {n : ℕ} [NeZero n]
    (c : Fin n → ℝ → X) (hc : ∀ l, ContinuousOn (c l) (Icc 0 1))
    (hi : ∀ l, InjOn (c l) (Ioo 0 1)) (hmem : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, c l t ∈ D ∩ B)
    (hjoin : ∀ l, c l 1 = c (l + 1) 0) (label : X → L) (v e : Fin n → L)
    (hv : ∀ l, label (c l 0) = v l) (he : ∀ l, ∀ t ∈ Ioo (0 : ℝ) 1, label (c l t) = e l)
    (hinj : Function.Injective (Sum.elim v e)) :
    ∃ h : ℂ → X, ContinuousOn h (closedBall 0 1) ∧ InjOn h (closedBall 0 1) ∧
      h '' closedBall 0 1 = D ∧ (∀ z ∈ ball (0 : ℂ) 1, h z ∉ B) ∧
      ∀ (l : Fin n), ∀ t ∈ Icc (0 : ℝ) 1, h (rim n ((l : ℕ) + t)) = c l t := by
  classical
  have hn : n ≠ 0 := NeZero.ne n
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨a, ha⟩ := hD
  set Γ : ℝ → X := fun T => if h : ⌊T⌋₊ < n then c ⟨⌊T⌋₊, h⟩ (T - ⌊T⌋₊) else c 0 0 with hΓ
  have hnext : ∀ l : Fin n, ((l + 1 : Fin n) : ℕ) = ((l : ℕ) + 1) % n := fun l => by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hpiece : ∀ l : Fin n, EqOn Γ (fun T => c l (T - (l : ℕ)))
      (Icc ((l : ℕ) : ℝ) ((l : ℕ) + 1)) := fun l T hT => by
    rcases eq_or_lt_of_le hT.2 with rfl | h1
    · simp only [add_sub_cancel_left, hjoin]
      rw [show ((l : ℕ) : ℝ) + 1 = (((l : ℕ) + 1 : ℕ) : ℝ) by push_cast; rfl]
      simp only [hΓ, Nat.floor_natCast, sub_self]
      split_ifs with hl
      · exact congrArg (c · 0) (Fin.ext (by rw [hnext, Nat.mod_eq_of_lt hl]))
      · refine congrArg (c · 0) (Fin.ext ?_)
        rw [hnext, show (l : ℕ) + 1 = n by omega, Nat.mod_self, Fin.val_zero]
    · have hfl : ⌊T⌋₊ = l :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hT.1)).2 ⟨hT.1, h1⟩
      simp only [hΓ, hfl, dif_pos l.2]
  have hcont : ∀ m, m ≤ n → ContinuousOn Γ (Icc (0 : ℝ) m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      push_cast
      rw [← Icc_union_Icc_eq_Icc (Nat.cast_nonneg m) (le_add_of_nonneg_right zero_le_one)]
      refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      refine ContinuousOn.congr ?_ (hpiece ⟨m, hm⟩)
      exact (hc _).comp (by fun_prop) fun T hT => ⟨by linarith [hT.1], by linarith [hT.2]⟩
  have hfl : ∀ T ∈ Ico (0 : ℝ) n, ∃ (l : Fin n) (u : ℝ), u ∈ Ico (0 : ℝ) 1 ∧
      T = (l : ℕ) + u ∧ Γ T = c l u := fun T hT => by
    have h := (Nat.floor_lt hT.1).2 hT.2
    refine ⟨⟨_, h⟩, T - ⌊T⌋₊, ⟨by linarith [Nat.floor_le hT.1],
      by linarith [Nat.lt_floor_add_one T]⟩, by simp, ?_⟩
    simp only [hΓ, dif_pos h]
  have hΓn : Γ n = c 0 0 := by simp [hΓ]
  have hΓ0 : Γ 0 = c 0 0 := by
    simp only [hΓ, Nat.floor_zero, dif_pos (Nat.pos_of_ne_zero hn), Nat.cast_zero, sub_zero]
    rfl
  have hΓmem : ∀ T ∈ Icc (0 : ℝ) n, Γ T ∈ D ∩ B := fun T hT => by
    rcases eq_or_lt_of_le hT.2 with rfl | hlt
    · exact hΓn ▸ hmem _ _ (left_mem_Icc.2 zero_le_one)
    · obtain ⟨l, u, hu, -, e⟩ := hfl T ⟨hT.1, hlt⟩
      exact e ▸ hmem l u (Ico_subset_Icc_self hu)
  have hΓi : InjOn Γ (Ico (0 : ℝ) n) := fun T hT S hS h => by
    obtain ⟨l, u, hu, hTe, e₁⟩ := hfl T hT
    obtain ⟨m, w, hw, hSe, e₂⟩ := hfl S hS
    rw [e₁, e₂] at h
    have key : ∀ (l : Fin n) (u : ℝ), u ∈ Ico (0 : ℝ) 1 →
        label (c l u) = if u = 0 then Sum.elim v e (Sum.inl l) else Sum.elim v e (Sum.inr l) :=
      fun l u hu => by
        split_ifs with h0
        · rw [h0]; exact hv l
        · exact he l u ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), hu.2⟩
    have hl := congrArg label h
    rw [key l u hu, key m w hw] at hl
    split_ifs at hl with h₁ h₂ h₂
    · rw [hTe, hSe, h₁, h₂, Sum.inl_injective (hinj hl)]
    · exact absurd (hinj hl) Sum.inl_ne_inr
    · exact absurd (hinj hl) Sum.inr_ne_inl
    · obtain rfl := Sum.inr_injective (hinj hl)
      rw [hTe, hSe, hi l ⟨lt_of_le_of_ne hu.1 (Ne.symm h₁), hu.2⟩
        ⟨lt_of_le_of_ne hw.1 (Ne.symm h₂), hw.2⟩ h]
  set γ : ℝ → ℂ := fun T => if h : Γ T ∈ D then (a ⟨Γ T, h⟩ : ℂ) else 0 with hγ
  have hγc : ContinuousOn γ (Icc (0 : ℝ) n) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (a.continuous.comp
      ((hcont n le_rfl).domRestrict.subtype_mk fun T => (hΓmem T.1 T.2).1))).congr fun T => ?_
    simp only [Function.comp, domRestrict_apply, hγ, dif_pos (hΓmem T.1 T.2).1]
  have hγe : ∀ T, ∀ hT : T ∈ Icc (0 : ℝ) n, γ T = a ⟨Γ T, (hΓmem T hT).1⟩ := fun T hT => by
    simp only [hγ, dif_pos (hΓmem T hT).1]
  have hγ0 : γ 0 = γ n := by simp only [hγ, hΓ0, hΓn]
  have hγi : InjOn γ (Ico (0 : ℝ) n) := fun T hT S hS h => by
    rw [hγe T (Ico_subset_Icc_self hT), hγe S (Ico_subset_Icc_self hS)] at h
    exact hΓi hT hS (congrArg Subtype.val (a.injective (Subtype.ext h)))
  have himg : γ '' Icc (0 : ℝ) n = frontier (closedBall (0 : ℂ) 1) := by
    rw [frontier_closedBall (0 : ℂ) one_ne_zero]
    exact surjOn_sphere_of_loop hn' hγc
      (fun T hT => hγe T hT ▸ (ha _).1 (hΓmem T hT).2) hγ0 hγi
  obtain ⟨f, g, hf, hfm, -, hgm, hgf, hfg, hfr, hft⟩ := exists_disc_loop
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    ⟨0, by simp [interior_closedBall (0 : ℂ) one_ne_zero]⟩ hn hγc hγ0 hγi himg
  let h : ℂ → X := fun z => if hz : f z ∈ closedBall (0 : ℂ) 1 then a.symm ⟨f z, hz⟩ else c 0 0
  have hh : ∀ z, ∀ hz : z ∈ closedBall (0 : ℂ) 1, h z = a.symm ⟨f z, hfm hz⟩ := fun z hz =>
    dif_pos (hfm hz)
  refine ⟨h, ?_, fun z hz w hw hzw => ?_, ?_, fun z hz hzT => ?_, fun l t ht => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (a.symm.continuous.comp
      (hf.domRestrict.subtype_mk fun z => hfm z.2))).congr fun z => ?_
    rw [domRestrict_apply, hh z.1 z.2]
    rfl
  · rw [hh z hz, hh w hw] at hzw
    have e := congrArg Subtype.val (a.symm.injective (Subtype.ext hzw))
    exact (hgf z hz).symm.trans ((congrArg g e).trans (hgf w hw))
  · refine Subset.antisymm (fun x ⟨z, hz, hx⟩ => hx ▸ hh z hz ▸ (a.symm _).2) fun x hx => ?_
    refine ⟨g (a ⟨x, hx⟩ : ℂ), hgm (a ⟨x, hx⟩).2, ?_⟩
    rw [hh _ (hgm (a ⟨x, hx⟩).2)]
    simp only [hfg _ (a ⟨x, hx⟩).2, Subtype.coe_eta, Homeomorph.symm_apply_apply]
  · have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [hh z hz', ha, a.apply_symm_apply, ← mem_sphere_zero_iff_norm,
      ← frontier_closedBall (0 : ℂ) one_ne_zero, hfr z hz'] at hzT
    exact (mem_ball_zero_iff.1 hz).ne hzT
  · have hl : ((l : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast l.2
    have hmemT : ((l : ℕ) : ℝ) + t ∈ Icc (0 : ℝ) n :=
      ⟨add_nonneg (Nat.cast_nonneg _) ht.1, by linarith [ht.2]⟩
    rw [hh _ (rim_mem_closedBall _ _)]
    simp only [hft _ hmemT, hγe _ hmemT, Subtype.coe_eta, Homeomorph.symm_apply_apply]
    rw [hpiece l ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp

end Surface
