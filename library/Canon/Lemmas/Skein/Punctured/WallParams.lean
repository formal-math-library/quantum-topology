/-
Wall parameters of lifted curves of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Wall parameters of lifted curves

A lifted simple closed curve which crosses the walls `x ∈ ℤ` and `y ∈ ℤ` transversally has
isolated wall parameters, finitely many in every bounded interval, and they are invariant under
the translations of the parameter by integers.  Between two consecutive wall parameters the curve
stays in one open unit square.
-/

open Set Filter Topology

noncomputable section

namespace Skein.Punctured

variable {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}

/-- An integer multiple of an integer vector lies in the lattice. -/
theorem intCast_smul_mem_lattice (k : ℤ) (w : ℤ × ℤ) :
    (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) ∈ lattice :=
  ⟨(k * w.1, k * w.2), by simp⟩

/-- A lifted curve advances by `k • w` in `k` turns. -/
theorem IsPLoop.apply_add_intCast (hc : IsPLoop c w) (s : ℝ) (k : ℤ) :
    c (s + k) = c s + (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
  have hnat : ∀ (n : ℕ) (s : ℝ), c (s + n) = c s + (n : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro s
      simp
    | succ n ih =>
      intro s
      rw [Nat.cast_succ, ← add_assoc, hc.2.1, ih, add_smul, one_smul, add_assoc]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [Int.cast_natCast]
    exact hnat n s
  · have h := hnat n (s + ((-(n : ℤ) : ℤ) : ℝ))
    rw [Int.cast_neg, Int.cast_natCast, neg_add_cancel_right] at h
    rw [Int.cast_neg, Int.cast_natCast, h, neg_smul, add_neg_cancel_right]

/-- A real number plus an integer is an integer exactly when the number is. -/
theorem exists_add_intCast_eq_iff (x : ℝ) (n : ℤ) :
    (∃ m : ℤ, x + n = m) ↔ ∃ m : ℤ, x = m := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m - n, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m + n, by push_cast; linarith⟩

/-- The wall parameters of a lifted curve are invariant under the translations by integers. -/
theorem IsPLoop.isWall_add_intCast (hc : IsPLoop c w) (s : ℝ) (k : ℤ) :
    IsWall c (s + k) ↔ IsWall c s := by
  have h1 : (c (s + k)).1 = (c s).1 + ((k * w.1 : ℤ) : ℝ) := by
    rw [hc.apply_add_intCast]
    simp
  have h2 : (c (s + k)).2 = (c s).2 + ((k * w.2 : ℤ) : ℝ) := by
    rw [hc.apply_add_intCast]
    simp
  unfold IsWall
  rw [h1, h2, exists_add_intCast_eq_iff, exists_add_intCast_eq_iff]

/-- A differentiable function whose derivative does not vanish where the function takes an
integer value takes no integer value near a point, except at the point. -/
theorem eventually_forall_ne_intCast {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s)
    (h : (∃ m : ℤ, f s = m) → f' ≠ 0) : ∀ᶠ s' in 𝓝[≠] s, ¬ ∃ m : ℤ, f s' = m := by
  by_cases hm : ∃ m : ℤ, f s = m
  · obtain ⟨m, hm⟩ := hm
    have h1 : ∀ᶠ s' in 𝓝[≠] s, f s' ≠ m := hf.eventually_ne (h ⟨m, hm⟩)
    have h2 : ∀ᶠ s' in 𝓝[≠] s, |f s' - m| < 1 := by
      have hcont : ContinuousAt (fun s' => |f s' - m|) s :=
        (hf.continuousAt.sub continuousAt_const).abs
      have h0 : |f s - m| < 1 := by
        rw [hm, sub_self, abs_zero]
        exact one_pos
      exact (hcont.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, h2] with s' h1 h2
    rintro ⟨m', hm'⟩
    rw [hm'] at h1 h2
    have h3 : |m' - m| < 1 := by exact_mod_cast h2
    have h4 : m' = m := by
      have := Int.abs_lt_one_iff.1 h3
      omega
    exact h1 (by rw [h4])
  · have hcl : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
    have h1 : ∀ᶠ s' in 𝓝 s, f s' ∈ (range ((↑) : ℤ → ℝ))ᶜ :=
      hf.continuousAt.eventually
        (hcl.isOpen_compl.mem_nhds fun ⟨m, hm'⟩ => hm ⟨m, hm'.symm⟩)
    refine (h1.filter_mono nhdsWithin_le_nhds).mono fun s' hs' => ?_
    rintro ⟨m, hm'⟩
    exact hs' ⟨m, hm'.symm⟩

/-- The first coordinate of a lifted curve is differentiable, with the first coordinate of the
velocity as derivative. -/
theorem IsPLoop.hasDerivAt_fst (hc : IsPLoop c w) (s : ℝ) :
    HasDerivAt (fun s => (c s).1) (deriv c s).1 s :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
    (hc.1.differentiable (by simp) s).hasDerivAt

/-- The second coordinate of a lifted curve is differentiable, with the second coordinate of
the velocity as derivative. -/
theorem IsPLoop.hasDerivAt_snd (hc : IsPLoop c w) (s : ℝ) :
    HasDerivAt (fun s => (c s).2) (deriv c s).2 s :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
    (hc.1.differentiable (by simp) s).hasDerivAt

/-- The wall parameters of a lifted curve transverse to the walls are isolated. -/
theorem IsPLoop.eventually_not_isWall (hc : IsPLoop c w) (ht : IsTransverse c) (s : ℝ) :
    ∀ᶠ s' in 𝓝[≠] s, ¬ IsWall c s' := by
  filter_upwards [eventually_forall_ne_intCast (hc.hasDerivAt_fst s) (ht s).1,
    eventually_forall_ne_intCast (hc.hasDerivAt_snd s) (ht s).2] with s' h1 h2
  rintro (h | h)
  · exact h1 h
  · exact h2 h

/-- A lifted curve transverse to the walls has finitely many wall parameters in a compact
interval. -/
theorem IsPLoop.finite_isWall_Icc (hc : IsPLoop c w) (ht : IsTransverse c) (a b : ℝ) :
    {s | s ∈ Icc a b ∧ IsWall c s}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    fun s hs => hs.1
  rw [accPt_iff_frequently_nhdsNE] at hx
  exact hx ((hc.eventually_not_isWall ht x).mono fun s hs hs' => hs hs'.2)

/-- A lifted curve transverse to the walls has finitely many wall parameters in one period. -/
theorem IsPLoop.finite_isWall_Ico (hc : IsPLoop c w) (ht : IsTransverse c) :
    {s | s ∈ Ico (0 : ℝ) 1 ∧ IsWall c s}.Finite :=
  (hc.finite_isWall_Icc ht 0 1).subset fun _ hs => ⟨Ico_subset_Icc_self hs.1, hs.2⟩

/-- A continuous function that takes no integer value on an interval has an integer part which
does not decrease there between any two points. -/
theorem floor_le_floor_of_forall_ne_intCast {f : ℝ → ℝ} (hf : Continuous f) {I : Set ℝ}
    (hI : I.OrdConnected) (h : ∀ t ∈ I, ¬ ∃ m : ℤ, f t = m) {s s' : ℝ} (hs : s ∈ I)
    (hs' : s' ∈ I) : ⌊f s⌋ ≤ ⌊f s'⌋ := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : f s' < ⌊f s⌋ := by
    have h2 := Int.lt_floor_add_one (f s')
    have h3 : ((⌊f s'⌋ + 1 : ℤ) : ℝ) ≤ ⌊f s⌋ := by exact_mod_cast hlt
    push_cast at h3
    linarith
  have h2 : (⌊f s⌋ : ℝ) ∈ uIcc (f s) (f s') := mem_uIcc_of_ge h1.le (Int.floor_le _)
  obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc hf.continuousOn h2
  exact h t (hI.uIcc_subset hs hs' ht) ⟨_, hft⟩

/-- On an interval without wall parameters a continuous curve stays in one open unit square:
the integer parts of its coordinates are constant. -/
theorem floor_eq_of_forall_not_isWall (hc : Continuous c) {I : Set ℝ} (hI : I.OrdConnected)
    (h : ∀ s ∈ I, ¬ IsWall c s) {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I) :
    ⌊(c s).1⌋ = ⌊(c s').1⌋ ∧ ⌊(c s).2⌋ = ⌊(c s').2⌋ := by
  have h1 : ∀ t ∈ I, ¬ ∃ m : ℤ, (c t).1 = m := fun t ht hm => h t ht (Or.inl hm)
  have h2 : ∀ t ∈ I, ¬ ∃ m : ℤ, (c t).2 = m := fun t ht hm => h t ht (Or.inr hm)
  exact ⟨le_antisymm
      (floor_le_floor_of_forall_ne_intCast (continuous_fst.comp hc) hI h1 hs hs')
      (floor_le_floor_of_forall_ne_intCast (continuous_fst.comp hc) hI h1 hs' hs),
    le_antisymm
      (floor_le_floor_of_forall_ne_intCast (continuous_snd.comp hc) hI h2 hs hs')
      (floor_le_floor_of_forall_ne_intCast (continuous_snd.comp hc) hI h2 hs' hs)⟩

/-- **The next wall parameter.**  A lifted curve transverse to the walls which meets the walls
has a first wall parameter after every parameter. -/
theorem IsPLoop.exists_isWall_gt (hc : IsPLoop c w) (ht : IsTransverse c) {s₁ : ℝ}
    (hw : IsWall c s₁) (s : ℝ) :
    ∃ b, s < b ∧ IsWall c b ∧ ∀ s' ∈ Ioo s b, ¬ IsWall c s' := by
  have hfin : {t | (t ∈ Icc s (s + 2) ∧ IsWall c t) ∧ s < t}.Finite :=
    (hc.finite_isWall_Icc ht s (s + 2)).subset fun _ ht => ht.1
  have hne : {t | (t ∈ Icc s (s + 2) ∧ IsWall c t) ∧ s < t}.Nonempty := by
    have h1 := Int.floor_le (s - s₁)
    have h2 := Int.lt_floor_add_one (s - s₁)
    refine ⟨s₁ + ((⌊s - s₁⌋ + 1 : ℤ) : ℝ), ⟨⟨?_, ?_⟩, (hc.isWall_add_intCast s₁ _).2 hw⟩, ?_⟩ <;>
      push_cast <;> linarith
  obtain ⟨b, ⟨⟨hb1, hb2⟩, hb3⟩, hmin⟩ := Set.exists_min_image _ id hfin hne
  refine ⟨b, hb3, hb2, fun s' hs' hw' => ?_⟩
  have h1 : b ≤ s' := hmin s' ⟨⟨⟨hs'.1.le, hs'.2.le.trans hb1.2⟩, hw'⟩, hs'.1⟩
  exact absurd hs'.2 (not_lt.2 h1)

/-- **The previous wall parameter.**  A lifted curve transverse to the walls which meets the
walls has a last wall parameter before every parameter. -/
theorem IsPLoop.exists_isWall_lt (hc : IsPLoop c w) (ht : IsTransverse c) {s₁ : ℝ}
    (hw : IsWall c s₁) (s : ℝ) :
    ∃ a, a < s ∧ IsWall c a ∧ ∀ s' ∈ Ioo a s, ¬ IsWall c s' := by
  have hfin : {t | (t ∈ Icc (s - 2) s ∧ IsWall c t) ∧ t < s}.Finite :=
    (hc.finite_isWall_Icc ht (s - 2) s).subset fun _ ht => ht.1
  have hne : {t | (t ∈ Icc (s - 2) s ∧ IsWall c t) ∧ t < s}.Nonempty := by
    have h1 := Int.le_ceil (s - s₁)
    have h2 := Int.ceil_lt_add_one (s - s₁)
    refine ⟨s₁ + ((⌈s - s₁⌉ - 1 : ℤ) : ℝ), ⟨⟨?_, ?_⟩, (hc.isWall_add_intCast s₁ _).2 hw⟩, ?_⟩ <;>
      push_cast <;> linarith
  obtain ⟨a, ⟨⟨ha1, ha2⟩, ha3⟩, hmax⟩ := Set.exists_max_image _ id hfin hne
  refine ⟨a, ha3, ha2, fun s' hs' hw' => ?_⟩
  have h1 : s' ≤ a := hmax s' ⟨⟨⟨ha1.1.trans hs'.1.le, hs'.2.le⟩, hw'⟩, hs'.2⟩
  exact absurd hs'.1 (not_lt.2 h1)

/-- A function with a positive derivative at a point where it takes the integer value `m` takes
values in the open interval from `m` to `m + 1` just after the point. -/
theorem eventually_nhdsGT_mem_Ioo {f : ℝ → ℝ} {f' s : ℝ} {m : ℤ} (hf : HasDerivAt f f' s)
    (hd : 0 < f') (hm : f s = m) : ∀ᶠ s' in 𝓝[>] s, (m : ℝ) < f s' ∧ f s' < m + 1 := by
  have h1 : ∀ᶠ s' in 𝓝[≠] s, 0 < slope f s s' :=
    (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hd)
  have h1' : ∀ᶠ s' in 𝓝[>] s, 0 < slope f s s' :=
    h1.filter_mono (nhdsWithin_mono _ fun _ h => ne_of_gt h)
  have h0 : f s < m + 1 := by
    rw [hm]
    linarith
  have h2 : ∀ᶠ s' in 𝓝[>] s, f s' < m + 1 :=
    (hf.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1', h2, self_mem_nhdsWithin] with s' h1 h2 h3
  refine ⟨?_, h2⟩
  rw [slope_def_field, hm] at h1
  have h4 : 0 < s' - s := sub_pos.2 h3
  have h5 := (div_pos_iff_of_pos_right h4).1 h1
  linarith

/-- A function with a negative derivative at a point where it takes the integer value `m` takes
values in the open interval from `m` to `m + 1` just before the point. -/
theorem eventually_nhdsLT_mem_Ioo {f : ℝ → ℝ} {f' s : ℝ} {m : ℤ} (hf : HasDerivAt f f' s)
    (hd : f' < 0) (hm : f s = m) : ∀ᶠ s' in 𝓝[<] s, (m : ℝ) < f s' ∧ f s' < m + 1 := by
  have h1 : ∀ᶠ s' in 𝓝[≠] s, slope f s s' < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hf).eventually (gt_mem_nhds hd)
  have h1' : ∀ᶠ s' in 𝓝[<] s, slope f s s' < 0 :=
    h1.filter_mono (nhdsWithin_mono _ fun _ h => ne_of_lt h)
  have h0 : f s < m + 1 := by
    rw [hm]
    linarith
  have h2 : ∀ᶠ s' in 𝓝[<] s, f s' < m + 1 :=
    (hf.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1', h2, self_mem_nhdsWithin] with s' h1 h2 h3
  refine ⟨?_, h2⟩
  rw [slope_def_field, hm] at h1
  have h4 : s' - s < 0 := sub_neg.2 h3
  rcases div_neg_iff.1 h1 with h5 | h5
  · linarith [h5.1]
  · linarith [h5.2]

/-- The integer part of a function is constant near a point of continuity where the function
does not take an integer value. -/
theorem eventually_floor_eq {f : ℝ → ℝ} {s : ℝ} (hf : ContinuousAt f s)
    (h : ¬ ∃ m : ℤ, f s = m) : ∀ᶠ s' in 𝓝 s, ⌊f s'⌋ = ⌊f s⌋ := by
  have h1 : (⌊f s⌋ : ℝ) < f s := lt_of_le_of_ne (Int.floor_le _) fun h' => h ⟨_, h'.symm⟩
  have h2 : f s < ⌊f s⌋ + 1 := Int.lt_floor_add_one _
  filter_upwards [hf.eventually (lt_mem_nhds h1), hf.eventually (gt_mem_nhds h2)] with s' h3 h4
  exact Int.floor_eq_iff.2 ⟨h3.le, h4⟩

/-- On an interval without wall parameters, a continuous curve which at one parameter lies in
the open strip `m < x < m + 1` and in the row of integer part `n` does so at every parameter. -/
theorem mem_strip_of_forall_not_isWall (hc : Continuous c) {I : Set ℝ} (hI : I.OrdConnected)
    (h : ∀ s ∈ I, ¬ IsWall c s) {s₂ : ℝ} (hs₂ : s₂ ∈ I) {m n : ℤ} (h1 : (m : ℝ) < (c s₂).1)
    (h2 : (c s₂).1 < m + 1) (h3 : ⌊(c s₂).2⌋ = n) {s' : ℝ} (hs' : s' ∈ I) :
    (m : ℝ) < (c s').1 ∧ (c s').1 < m + 1 ∧ ⌊(c s').2⌋ = n := by
  obtain ⟨hx, hy⟩ := floor_eq_of_forall_not_isWall hc hI h hs₂ hs'
  have h4 : ⌊(c s₂).1⌋ = m := Int.floor_eq_iff.2 ⟨h1.le, h2⟩
  have h5 := Int.floor_eq_iff.1 (hx.symm.trans h4)
  refine ⟨lt_of_le_of_ne h5.1 fun h6 => h s' hs' (Or.inl ⟨m, h6.symm⟩), h5.2, hy.symm.trans h3⟩

/-- **The arc to the right of a wall point.**  Let the lifted curve `c`, transverse to the
walls, meet the vertical wall `x = m` at the parameter `s`.  Then `s` is an end of an interval
between two consecutive wall parameters `u < u'` on which the curve lies to the right of the
wall, in the open unit square next to its wall point: the curve crosses the wall at `s`. -/
theorem IsPLoop.exists_arc_right (hc : IsPLoop c w) (ht : IsTransverse c) {s : ℝ} {m : ℤ}
    (hs : (c s).1 = m) :
    ∃ u u' : ℝ, u < u' ∧ (s = u ∨ s = u') ∧ IsWall c u ∧ IsWall c u' ∧
      ∀ s' ∈ Ioo u u', ¬ IsWall c s' ∧ (m : ℝ) < (c s').1 ∧ (c s').1 < m + 1 ∧
        ⌊(c s').2⌋ = ⌊(c s).2⌋ := by
  have hw : IsWall c s := Or.inl ⟨m, hs⟩
  have hcont : Continuous c := hc.1.continuous
  have hy : ¬ ∃ n : ℤ, (c s).2 = n := by
    rintro ⟨n, hn⟩
    exact hc.2.2.2.1 s ⟨(m, n), Prod.ext hs.symm hn.symm⟩
  have hfl : ∀ᶠ s' in 𝓝 s, ⌊(c s').2⌋ = ⌊(c s).2⌋ :=
    eventually_floor_eq (continuous_snd.comp hcont).continuousAt hy
  have hd : (deriv c s).1 ≠ 0 := (ht s).1 ⟨m, hs⟩
  rcases lt_or_gt_of_ne hd with hd | hd
  · obtain ⟨u, hu, hwu, hno⟩ := hc.exists_isWall_lt ht hw s
    obtain ⟨s₂, ⟨h1, h2⟩, h3, h4⟩ :=
      ((eventually_nhdsLT_mem_Ioo (hc.hasDerivAt_fst s) hd hs).and
        ((hfl.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hu))).exists
    exact ⟨u, s, hu, Or.inr rfl, hwu, hw, fun s' hs' => ⟨hno s' hs',
      mem_strip_of_forall_not_isWall hcont ordConnected_Ioo hno h4 h1 h2 h3 hs'⟩⟩
  · obtain ⟨u', hu', hwu', hno⟩ := hc.exists_isWall_gt ht hw s
    obtain ⟨s₂, ⟨h1, h2⟩, h3, h4⟩ :=
      ((eventually_nhdsGT_mem_Ioo (hc.hasDerivAt_fst s) hd hs).and
        ((hfl.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hu'))).exists
    exact ⟨s, u', hu', Or.inl rfl, hw, hwu', fun s' hs' => ⟨hno s' hs',
      mem_strip_of_forall_not_isWall hcont ordConnected_Ioo hno h4 h1 h2 h3 hs'⟩⟩

/-- **Fewer wall points.**  Let `c` be a lifted curve transverse to the walls.  A curve all of
whose wall parameters are wall parameters of `c`, and for which a wall parameter of `c` and its
translates by the integers are not wall parameters, has fewer wall points than `c`. -/
theorem IsPLoop.wallCount_lt (hc : IsPLoop c w) (ht : IsTransverse c) {c' : ℝ → ℝ × ℝ}
    (hsub : ∀ s, IsWall c' s → IsWall c s) {s₀ : ℝ} (hs₀ : IsWall c s₀)
    (hs₀' : ∀ k : ℤ, ¬ IsWall c' (s₀ + k)) : wallCount c' < wallCount c := by
  have h1 : wallCount c' = {s | s ∈ Ico (0 : ℝ) 1 ∧ IsWall c' s}.ncard := rfl
  have h2 : wallCount c = {s | s ∈ Ico (0 : ℝ) 1 ∧ IsWall c s}.ncard := rfl
  rw [h1, h2]
  refine Set.ncard_lt_ncard ⟨fun s hs => ⟨hs.1, hsub s hs.2⟩, fun h => ?_⟩
    (hc.finite_isWall_Ico ht)
  have h3 : s₀ + ((-⌊s₀⌋ : ℤ) : ℝ) ∈ {s | s ∈ Ico (0 : ℝ) 1 ∧ IsWall c s} := by
    have h4 := Int.floor_le s₀
    have h5 := Int.lt_floor_add_one s₀
    refine ⟨⟨?_, ?_⟩, (hc.isWall_add_intCast s₀ _).2 hs₀⟩ <;> push_cast <;> linarith
  exact hs₀' _ (h h3).2

end Skein.Punctured
