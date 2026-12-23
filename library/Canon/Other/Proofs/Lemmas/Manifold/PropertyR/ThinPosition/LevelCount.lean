import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Width

/-!
# The points of a knot on the levels of the height

The number of points of a knot at a height is the number of critical points there plus twice the
excess of the minima below over the maxima not above. So it is even and constant between critical
values, goes up by two at a minimum and down by two at a maximum, and is the mean of the two on
the level of the critical point. The width depends on the order and the kinds of the critical
points alone.

## Main results

* `Canon.ThinPosition.levelCount_eq`;
* `Canon.ThinPosition.levelCount_eq_of_forall`;
* `Canon.ThinPosition.HasGenericHeight.levelCount_le`;
* `Canon.ThinPosition.HasGenericHeight.levelCount_minimum`,
  `Canon.ThinPosition.HasGenericHeight.levelCount_maximum`;
* `Canon.ThinPosition.HasGenericHeight.width_eq_sum_levelExcess`.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.ThinPosition

variable {K : Knot}

/-- A level has as many points of a knot as critical points on it, plus twice the excess of the
minima below it over the maxima not above it. -/
theorem levelCount_eq (hK : HasSimpleCriticalPoints (height K)) (c : ℝ) :
    (levelCount K c : ℤ) =
      {s ∈ critical K | height K s = c}.ncard + 2 * levelExcess (height K) c := by
  rw [levelCount, hK.ncard_level (contDiff_height K) (periodic_height K)]
  simp [critical, and_assoc]

/-- A level without critical points has as many points as twice the excess there. -/
theorem levelCount_of_regular (hK : HasSimpleCriticalPoints (height K)) {c : ℝ}
    (hc : ∀ s ∈ critical K, height K s ≠ c) :
    (levelCount K c : ℤ) = 2 * levelExcess (height K) c := by
  rw [levelCount_eq hK, show {s ∈ critical K | height K s = c} = ∅ from
    eq_empty_of_forall_notMem fun s hs => hc s hs.1 hs.2]
  simp

/-- The level count is constant between critical values. -/
theorem levelCount_eq_of_forall (hK : HasSimpleCriticalPoints (height K)) {c d : ℝ}
    (hcd : c ≤ d) (h : ∀ s ∈ critical K, height K s ∉ Icc c d) :
    levelCount K c = levelCount K d := by
  refine Int.ofNat_inj.1 ?_
  rw [levelCount_of_regular hK fun s hs e => h s hs ⟨e.ge, e ▸ hcd⟩,
    levelCount_of_regular hK fun s hs e => h s hs ⟨e ▸ hcd, e.le⟩,
    levelExcess_congr fun s hs h₀ => ?_]
  rcases not_and_or.1 (h s ⟨hs, h₀⟩) with h' | h' <;> rw [not_le] at h'
  · exact ⟨iff_of_true h' (h'.trans_le hcd), iff_of_true h'.le (h'.le.trans hcd)⟩
  · exact ⟨iff_of_false (by linarith) h'.le.not_gt, iff_of_false (by linarith) h'.not_ge⟩

/-- Beyond the heights of the sphere there is no point of the knot. -/
theorem levelCount_eq_zero {c : ℝ} (hc : 1 < |c|) : levelCount K c = 0 := by
  rw [levelCount, show {t ∈ Ico (0 : ℝ) 1 | height K t = c} = ∅ from ?_, ncard_empty]
  refine eq_empty_of_forall_notMem fun t ht => hc.not_ge ?_
  rw [← ht.2, height_eq, abs_le]
  have h₁ : 2 / (‖K.curve t‖ ^ 2 + 1) ≤ 2 := div_le_self zero_le_two (by nlinarith)
  have h₂ : 0 ≤ 2 / (‖K.curve t‖ ^ 2 + 1) := by positivity
  exact ⟨by linarith, by linarith⟩

namespace HasGenericHeight

variable (hK : HasGenericHeight K) {s c d : ℝ}

include hK

/-- A critical value has regular levels beside it with no other critical value between. -/
theorem exists_levels_beside (hs : s ∈ critical K) : ∃ c d, c < height K s ∧ height K s < d ∧
    ∀ t ∈ critical K, t ≠ s → height K t ∉ Icc c d := by
  have hmem : (height K '' (critical K \ {s}))ᶜ ∈ 𝓝 (height K s) :=
    (hK.finite_critical.sdiff.image _).isClosed.isOpen_compl.mem_nhds
      fun ⟨t, ht, he⟩ => ht.2 (hK.injOn ht.1 hs he)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨height K s - ε / 2, height K s + ε / 2, by linarith, by linarith,
    fun t ht hts hI => hball ?_ ⟨t, ⟨ht, hts⟩, rfl⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hI.1], by linarith [hI.2]⟩

theorem levelCount_critical (hs : s ∈ critical K) :
    (levelCount K (height K s) : ℤ) = 1 + 2 * levelExcess (height K) (height K s) := by
  rw [levelCount_eq hK.simple, show {t ∈ critical K | height K t = height K s} = {s} from ?_,
    ncard_singleton, Nat.cast_one]
  exact Subset.antisymm (fun t ht => hK.injOn ht.1 hs ht.2)
    (singleton_subset_iff.2 ⟨hs, rfl⟩)

variable (hs : s ∈ critical K) (hc : c < height K s) (hd : height K s < d)
  (hne : ∀ t ∈ critical K, t ≠ s → height K t ∉ Icc c d)

include hs hc hd hne

omit hK hs hc hd in
/-- Between two levels beside a critical value that one critical point alone changes side. -/
private theorem side_iff {a b : ℝ} (ha : a ∈ Icc c d) (hb : b ∈ Icc c d) {t : ℝ}
    (ht : t ∈ critical K) (hts : t ≠ s) :
    (height K t < a ↔ height K t < b) ∧ (height K t ≤ a ↔ height K t ≤ b) := by
  rcases not_and_or.1 (hne t ht hts) with h | h <;> rw [not_le] at h
  · exact ⟨iff_of_true (h.trans_le ha.1) (h.trans_le hb.1),
      iff_of_true (h.le.trans ha.1) (h.le.trans hb.1)⟩
  · exact ⟨iff_of_false (by linarith [ha.2]) (by linarith [hb.2]),
      iff_of_false (by linarith [ha.2]) (by linarith [hb.2])⟩

/-- The counts on the levels beside a critical value, from that on its own level. -/
private theorem levelCount_beside :
    (levelCount K c : ℤ) = 2 * levelExcess (height K) c ∧
      (levelCount K d : ℤ) = 2 * levelExcess (height K) d := by
  refine ⟨levelCount_of_regular hK.simple fun t ht he => ?_,
    levelCount_of_regular hK.simple fun t ht he => ?_⟩ <;> rcases eq_or_ne t s with rfl | hts
  · linarith
  · exact hne t ht hts ⟨he.ge, by linarith⟩
  · linarith
  · exact hne t ht hts ⟨by linarith, he.le⟩

/-- A minimum adds two points: one on its level, two above it. -/
theorem levelCount_minimum (h₂ : 0 < deriv (deriv (height K)) s) :
    levelCount K (height K s) = levelCount K c + 1 ∧ levelCount K d = levelCount K c + 2 := by
  have hfin : {t ∈ Ico (0 : ℝ) 1 | deriv (height K) t = 0}.Finite := hK.finite_critical
  have e₁ := levelExcess_sub (f := height K) hfin (c := c) (d := height K s) hs fun t ht h₀ =>
    side_iff hne (left_mem_Icc.2 (hc.trans hd).le) ⟨hc.le, hd.le⟩ ⟨ht, h₀⟩
  have e₂ := levelExcess_sub (f := height K) hfin (c := height K s) (d := d) hs fun t ht h₀ =>
    side_iff hne ⟨hc.le, hd.le⟩ (right_mem_Icc.2 (hc.trans hd).le) ⟨ht, h₀⟩
  have h₁ := hK.levelCount_critical hs
  obtain ⟨h₃, h₄⟩ := hK.levelCount_beside hs hc hd hne
  simp [h₂, h₂.not_gt, hd, hc.le.not_gt] at e₁ e₂
  omega

/-- A maximum removes two points: one on its level, two above it. -/
theorem levelCount_maximum (h₂ : deriv (deriv (height K)) s < 0) :
    levelCount K (height K s) + 1 = levelCount K c ∧ levelCount K d + 2 = levelCount K c := by
  have hfin : {t ∈ Ico (0 : ℝ) 1 | deriv (height K) t = 0}.Finite := hK.finite_critical
  have e₁ := levelExcess_sub (f := height K) hfin (c := c) (d := height K s) hs fun t ht h₀ =>
    side_iff hne (left_mem_Icc.2 (hc.trans hd).le) ⟨hc.le, hd.le⟩ ⟨ht, h₀⟩
  have e₂ := levelExcess_sub (f := height K) hfin (c := height K s) (d := d) hs fun t ht h₀ =>
    side_iff hne ⟨hc.le, hd.le⟩ (right_mem_Icc.2 (hc.trans hd).le) ⟨ht, h₀⟩
  have h₁ := hK.levelCount_critical hs
  obtain ⟨h₃, h₄⟩ := hK.levelCount_beside hs hc hd hne
  simp [h₂, h₂.not_gt, hd.le, hc.not_ge] at e₁ e₂
  omega

omit hs hc hd hne

/-- The critical point of least height is a minimum. -/
theorem deriv_deriv_pos_of_forall_le (hs : s ∈ critical K)
    (h : ∀ t ∈ critical K, height K s ≤ height K t) : 0 < deriv (deriv (height K)) s := by
  refine (hK.simple s hs.2).lt_or_gt.resolve_left fun h₂ => ?_
  obtain ⟨c, d, hc, hd, hne⟩ := hK.exists_levels_beside hs
  have hz : levelCount K c = 0 := (levelCount_eq_of_forall hK.simple (min_le_left c (-2))
    fun t ht hI => by linarith [hI.2, h t ht]).symm.trans
      (levelCount_eq_zero ((by linarith [min_le_right c (-2)] : 1 < -min c (-2)).trans_le
        (neg_le_abs _)))
  have := hK.levelCount_maximum hs hc hd hne h₂
  omega

omit hK in
/-- The excess changes by no more than the critical points passed. -/
private theorem levelExcess_sub_le (hfin : (critical K).Finite) (r v : ℝ)
    (hr : ∀ t ∈ critical K, height K t ≠ r) :
    levelExcess (height K) r - levelExcess (height K) v ≤
      {t ∈ critical K | height K t ∈ uIoo r v}.ncard +
        {t ∈ critical K | height K t = v}.ncard := by
  classical
  have hcount : ∀ P : ℝ → Prop, ({t ∈ critical K | P t}.ncard : ℤ) =
      ∑ t ∈ hfin.toFinset, if P t then 1 else 0 := fun P => by
    rw [Finset.sum_boole, ← ncard_coe_finset]
    congr 1
    exact congrArg ncard (by ext t; simp)
  rw [hcount, hcount, levelExcess_eq_sum (f := height K) hfin,
    levelExcess_eq_sum (f := height K) hfin, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  have hne := hr t (hfin.mem_toFinset.1 ht)
  simp only [uIoo, mem_Ioo, inf_lt_iff, lt_sup_iff]
  split_ifs <;> grind

/-- A regular level has at most as many points as any other, two more for each critical level
between and one more. -/
theorem levelCount_le {r : ℝ} (hr : ∀ t ∈ critical K, height K t ≠ r) (v : ℝ) :
    levelCount K r ≤ 2 * {t ∈ critical K | height K t ∈ uIoo r v}.ncard + levelCount K v + 1 := by
  have h₁ := levelExcess_sub_le hK.finite_critical r v hr
  have h₂ := levelCount_of_regular hK.simple hr
  have h₃ := levelCount_eq hK.simple v
  have h₄ : {t ∈ critical K | height K t = v}.ncard ≤ 1 :=
    (ncard_le_one (hK.finite_critical.subset fun _ h => h.1)).2
      fun _ hx _ hy => hK.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  omega

/-- The width is fixed by the order and the kinds of the critical points. -/
theorem width_eq_sum_levelExcess : (width K : ℤ) = ∑ s ∈ hK.finite_critical.toFinset,
    (1 + 2 * levelExcess (height K) (height K s)) := by
  rw [width, finsum_mem_eq_finite_toFinset_sum _ hK.finite_critical]
  push_cast
  exact Finset.sum_congr rfl fun t ht =>
    hK.levelCount_critical (hK.finite_critical.mem_toFinset.1 ht)

end HasGenericHeight

end Canon.ThinPosition

end
