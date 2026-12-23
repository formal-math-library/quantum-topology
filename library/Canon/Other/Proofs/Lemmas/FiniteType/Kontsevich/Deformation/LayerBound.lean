import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.LevelEstimate

/-!
# The jump of the rates in the member across a critical level

Just below and just above a level the rates in the member of the arcs reaching there tend to those
of the points at the level, as the square root of the distance. The difference of the limits is
killed between transports that avoid the critical points of the level, so the jump of the rates
across it reads off as small.

## Main results

* `Canon.Kontsevich.IsConstantFamily.exists_layer_bound`: the bound on the jump.

## Main definitions

* `Canon.Kontsevich.Mesh.levelRate`: the rate in the member of two points at a fixed level.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType

variable {n : ℕ} {M : Mesh n}

/-- The first parameters of different arcs differ by no integer. -/
lemma Mesh.eq_of_start_eq_add {q q' : M.Arc} (hi : q.1 = q'.1) {k : ℤ}
    (hk : M.start q' = M.start q + k) : q' = q := by
  obtain ⟨i, a⟩ := q
  obtain ⟨i', b⟩ := q'
  obtain rfl : i = i' := hi
  have h1 : ((k : ℤ) : ℝ) < 1 := by
    linarith [M.zero_le_start ⟨i, a⟩, M.start_lt_stop ⟨i, b⟩, M.stop_le_one ⟨i, b⟩]
  have h2 : (-1 : ℝ) < k := by
    linarith [M.zero_le_start ⟨i, b⟩, M.start_lt_stop ⟨i, a⟩, M.stop_le_one ⟨i, a⟩]
  norm_cast at h1 h2
  obtain rfl : k = 0 := by omega
  simp only [Mesh.start, Int.cast_zero, add_zero] at hk
  rw [Fin.castSucc_injective _ ((M.strictMono_point i).injective hk)]

/-- Two quotients are near if the numerators and the denominators are. -/
lemma norm_div_sub_div_le {x y x' y' : ℂ} {η g e B : ℝ} (hg : 0 < g) (hy : g ≤ ‖y'‖)
    (he : e ≤ g / 2) (hx : ‖x - x'‖ ≤ η) (hye : ‖y - y'‖ ≤ e) (hB : ‖x'‖ ≤ B) :
    ‖x / y - x' / y'‖ ≤ 2 / g * η + 2 * B / g ^ 2 * e := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hx
  have he0 : 0 ≤ e := (norm_nonneg _).trans hye
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hy0 : g / 2 ≤ ‖y‖ := by
    have := norm_sub_norm_le y' y
    rw [norm_sub_rev] at this
    linarith
  have hne : y ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (half_pos hg) hy0)
  have hne' : y' ≠ 0 := norm_pos_iff.1 (hg.trans_le hy)
  rw [show x / y - x' / y' = (x - x') / y + x' * (y' - y) / (y * y') by field_simp; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div]
    refine (div_le_div₀ hη hx (half_pos hg) hy0).trans (le_of_eq ?_)
    field_simp
  · rw [norm_div, norm_mul, norm_mul, norm_sub_rev]
    refine (div_le_div₀ (mul_nonneg hB0 he0) (mul_le_mul hB hye (norm_nonneg _) hB0)
      (mul_pos (half_pos hg) hg) (mul_le_mul hy0 hy hg.le (norm_nonneg _))).trans (le_of_eq ?_)
    field_simp

/-- The rate in the member of the points of two arcs at a fixed level, zero if they agree. -/
def Mesh.levelRate (M : Mesh n) (G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (v : ℝ)
    (a b : M.Arc) (u : ℝ) : ℂ :=
  (deriv (fun u => M.arcPosition G a (u, v)) u - deriv (fun u => M.arcPosition G b (u, v)) u) /
    (M.arcPosition G a (u, v) - M.arcPosition G b (u, v))

namespace IsConstantFamily

variable {G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsConstantFamily M G)

include h

/-- The lower end of an arc is the lower of the values at its ends. -/
lemma bottom_eq_min (a : M.Arc) :
    M.bottom (G 0) a = min (M.value (G 0) a) (M.value (G 0) (M.next a)) := by
  rw [Mesh.bottom, M.height_stop (h.mesh 0).periodic]; rfl

/-- The upper end of an arc is the higher of the values at its ends. -/
lemma top_eq_max (a : M.Arc) :
    M.top (G 0) a = max (M.value (G 0) a) (M.value (G 0) (M.next a)) := by
  rw [Mesh.top, M.height_stop (h.mesh 0).periodic]; rfl

/-- The parameter at a level which is the value at an end of the arc is that end. -/
lemma exists_arcParam_eq_start (u : ℝ) {a q : M.Arc} (hqa : M.Meets q a) {v : ℝ}
    (hq : M.value (G 0) q = v) :
    ∃ k : ℤ, q.1 = a.1 ∧ M.arcParam (G u) a v = M.start q + k := by
  have hl := M.start_lt_stop a
  rcases hqa with rfl | rfl
  · refine ⟨0, rfl, ?_⟩
    rw [← hq, ← h.value_eq u, Mesh.value, (h.mesh u).arcParam_height (left_mem_Icc.2 hl.le)]
    simp
  · obtain ⟨k, hk⟩ := M.exists_start_next_add a
    refine ⟨k, rfl, ?_⟩
    rw [← hq, ← h.value_eq u, ← M.height_stop (h.mesh u).periodic,
      (h.mesh u).arcParam_height (right_mem_Icc.2 hl.le), hk]

/-- The position of a critical point seen from either of its arcs. -/
lemma arcPosition_of_meets (u : ℝ) {a q : M.Arc} (hqa : M.Meets q a) {v : ℝ}
    (hq : M.value (G 0) q = v) :
    M.arcPosition G a (u, v) = horizontal (G u q.1 (M.start q)) := by
  obtain ⟨k, hi, hk⟩ := h.exists_arcParam_eq_start u hqa hq
  show horizontal (G u a.1 (M.arcParam (G u) a v)) = _
  rw [hk, ← hi, show M.start q + (k : ℝ) = M.start q + k * (1 : ℝ) by ring,
    ((h.mesh u).periodic q.1).int_mul k (M.start q)]

/-- An arc with an end at a level, or strictly across it. -/
lemma meets_or_mem_Ioo (a : M.Arc) {v : ℝ}
    (hv : v ∈ Icc (M.bottom (G 0) a) (M.top (G 0) a)) :
    (∃ q, M.Meets q a ∧ M.value (G 0) q = v) ∨
      v ∈ Ioo (M.bottom (G 0) a) (M.top (G 0) a) := by
  by_cases h1 : M.value (G 0) a = v
  · exact .inl ⟨a, .inl rfl, h1⟩
  by_cases h2 : M.value (G 0) (M.next a) = v
  · exact .inl ⟨M.next a, .inr rfl, h2⟩
  refine .inr ⟨lt_of_le_of_ne hv.1 ?_, lt_of_le_of_ne hv.2 ?_⟩
  · rw [h.bottom_eq_min]
    rcases min_choice (M.value (G 0) a) (M.value (G 0) (M.next a)) with e | e <;> rw [e] <;>
      assumption
  · rw [h.top_eq_max]
    rcases max_choice (M.value (G 0) a) (M.value (G 0) (M.next a)) with e | e <;> rw [e] <;>
      exact Ne.symm ‹_›

/-- The position at a fixed level is smooth in the member. -/
lemma contDiff_arcPosition_level (a : M.Arc) {v : ℝ}
    (hv : v ∈ Icc (M.bottom (G 0) a) (M.top (G 0) a)) :
    ContDiff ℝ ∞ fun u => M.arcPosition G a (u, v) := by
  rcases h.meets_or_mem_Ioo a hv with ⟨q, hqa, hq⟩ | hI
  · rw [funext fun u => h.arcPosition_of_meets u hqa hq]
    exact (h.contDiff_horizontal q.1).comp (contDiff_id.prodMk contDiff_const)
  · exact contDiff_iff_contDiffAt.2 fun u =>
      ContDiffAt.comp (g := M.arcPosition G a) (f := fun u => (u, v)) u
        (h.contDiffAt_arcPosition (x := (u, v)) hI) (contDiffAt_id.prodMk contDiffAt_const)

/-- Two arcs have one position at a level only at a critical point of both. -/
lemma exists_junction_of_position_eq {a b : M.Arc} (hab : a ≠ b) {u v : ℝ}
    (hva : v ∈ Icc (M.bottom (G 0) a) (M.top (G 0) a))
    (hvb : v ∈ Icc (M.bottom (G 0) b) (M.top (G 0) b))
    (he : M.arcPosition G a (u, v) = M.arcPosition G b (u, v)) :
    ∃ c, M.value (G 0) (M.next c) = v ∧ (a = c ∧ b = M.next c ∨ b = c ∧ a = M.next c) := by
  have hua : v ∈ Icc (M.bottom (G u) a) (M.top (G u) a) := by rwa [h.bottom_eq, h.top_eq]
  have hub : v ∈ Icc (M.bottom (G u) b) (M.top (G u) b) := by rwa [h.bottom_eq, h.top_eq]
  have hγ : G u a.1 (M.arcParam (G u) a v) = G u b.1 (M.arcParam (G u) b v) := by
    ext j
    fin_cases j
    · exact congrArg Complex.re he
    · exact congrArg Complex.im he
    · exact ((h.mesh u).arcParam_mem hua).2.trans ((h.mesh u).arcParam_mem hub).2.symm
  obtain ⟨hi, k, hk⟩ := (h.mesh u).eq_imp _ _ _ _ hγ
  have hcrit : ∀ q : M.Arc, deriv (height ∘ G u q.1) (M.start q) = 0 := fun q =>
    ((h.mesh u).critical q.1 _
      ⟨M.zero_le_start q, (M.start_lt_stop q).le.trans (M.stop_le_one q)⟩).2 ⟨_, rfl⟩
  have hshift : ∀ (i : Fin n) (x : ℝ) (l : ℤ),
      deriv (height ∘ G u i) (x + l) = deriv (height ∘ G u i) x := fun i x l => by
    simpa using (periodic_deriv (((h.mesh u).periodic i).comp height)).int_mul l x
  rcases h.meets_or_mem_Ioo a hva with ⟨q, hqa, hq⟩ | ha <;>
    rcases h.meets_or_mem_Ioo b hvb with ⟨q', hqb, hq'⟩ | hb
  · obtain ⟨l, hla, hlq⟩ := h.exists_arcParam_eq_start u hqa hq
    obtain ⟨l', hlb, hlq'⟩ := h.exists_arcParam_eq_start u hqb hq'
    obtain rfl : q' = q := Mesh.eq_of_start_eq_add (k := l + k - l')
      (hla.trans (hi.trans hlb.symm)) (by push_cast; linarith)
    rcases hqa with rfl | rfl <;> rcases hqb with hb | hb
    · exact absurd hb hab
    · exact ⟨b, hb ▸ hq, .inr ⟨rfl, hb⟩⟩
    · exact ⟨a, hq, .inl ⟨rfl, hb.symm⟩⟩
    · exact absurd (M.next_injective hb) hab
  · obtain ⟨l, hla, hlq⟩ := h.exists_arcParam_eq_start u hqa hq
    refine absurd ?_ ((h.mesh u).deriv_ne
      ((h.mesh u).arcParam_mem_Ioo (t := v) (by rw [h.bottom_eq, h.top_eq]; exact hb)))
    rw [hk, hshift, hlq, hshift, ← hi, ← hla]
    exact hcrit q
  · obtain ⟨l, hlb, hlq⟩ := h.exists_arcParam_eq_start u hqb hq'
    refine absurd ?_ ((h.mesh u).deriv_ne
      ((h.mesh u).arcParam_mem_Ioo (t := v) (by rw [h.bottom_eq, h.top_eq]; exact ha)))
    rw [show M.arcParam (G u) a v = M.start q' + ((l - k : ℤ) : ℝ) by push_cast; linarith, hshift,
      hi, ← hlb]
    exact hcrit q'
  · exact absurd he (h.arcPosition_ne hab ha hb)

/-- The two arcs at a critical point of a level reach across the same neighbouring slabs. -/
lemma spans_next_iff {c : M.Arc} {lo hi v : ℝ} (hc : M.value (G 0) (M.next c) = v)
    (hlo : lo < v) (hhi : v < hi) (hlv : ∀ q, M.value (G 0) q ∉ Ioo lo v)
    (hvh : ∀ q, M.value (G 0) q ∉ Ioo v hi) :
    (M.Spans (G 0) lo v (M.next c) ↔ M.Spans (G 0) lo v c) ∧
      (M.Spans (G 0) v hi (M.next c) ↔ M.Spans (G 0) v hi c) := by
  have hM := h.mesh 0
  have hne := hM.value_ne_value_next c
  have hne' := hM.value_ne_value_next (M.next c)
  have hup := hM.goesUp_next_iff c
  rw [hM.goesUp_iff, hM.goesUp_iff] at hup
  simp only [Mesh.Spans, h.bottom_eq_min, h.top_eq_max, hc] at hne hne' hup ⊢
  have hA := hlv c
  have hB := hlv (M.next (M.next c))
  have hC := hvh c
  have hD := hvh (M.next (M.next c))
  simp only [mem_Ioo, not_and, not_lt] at hA hB hC hD
  rcases hne.lt_or_gt with hlt | hgt
  · have h2 : M.value (G 0) (M.next (M.next c)) < v :=
      lt_of_le_of_ne (not_lt.1 fun h' => (hup.1 h') hlt) hne'.symm
    have hA' := not_lt.1 fun h' => (hA h').not_gt hlt
    have hB' := not_lt.1 fun h' => (hB h').not_gt h2
    simp [hlt.le, h2.le, hA', hB', hhi.not_ge]
  · have h2 : v < M.value (G 0) (M.next (M.next c)) := hup.2 (not_lt.2 hgt.le)
    have hC' := hC hgt
    have hD' := hD h2
    simp [hgt.le, h2.le, hC', hD', hlo.not_ge]

open scoped Classical in
/-- Near a level the rate in the member of two arcs reaching to it is near that of their points at
the level, unless the two arcs share a critical point there. -/
lemma exists_rate_bound {a b : M.Arc} (hab : a ≠ b) {v : ℝ} :
    ∃ C δ₀, 0 < δ₀ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t - v| < δ₀ →
      v ∈ Icc (M.bottom (G 0) a) (M.top (G 0) a) → v ∈ Icc (M.bottom (G 0) b) (M.top (G 0) b) →
      t ∈ Ioo (M.bottom (G 0) a) (M.top (G 0) a) → t ∈ Ioo (M.bottom (G 0) b) (M.top (G 0) b) →
      (∃ c, M.value (G 0) (M.next c) = v ∧ (a = c ∧ b = M.next c ∨ b = c ∧ a = M.next c)) ∨
      ‖M.arcRate G (1, 0) a b (u, t) - M.levelRate G v a b u‖ ≤ C * √|t - v| := by
  by_cases hv : v ∈ Icc (M.bottom (G 0) a) (M.top (G 0) a) ∧
      v ∈ Icc (M.bottom (G 0) b) (M.top (G 0) b)
  swap
  · exact ⟨0, 1, one_pos, fun u _ t _ h1 h2 => absurd ⟨h1, h2⟩ hv⟩
  obtain ⟨hva, hvb⟩ := hv
  by_cases hJ : ∃ c, M.value (G 0) (M.next c) = v ∧
      (a = c ∧ b = M.next c ∨ b = c ∧ a = M.next c)
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ => .inl hJ⟩
  have hA := h.contDiff_arcPosition_level a hva
  have hB := h.contDiff_arcPosition_level b hvb
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc (0 : ℝ) 1)
    (nonempty_Icc.2 zero_le_one)
    (show Continuous fun u => ‖M.arcPosition G a (u, v) - M.arcPosition G b (u, v)‖ from
      (hA.continuous.sub hB.continuous).norm).continuousOn
  set g := ‖M.arcPosition G a (x₀, v) - M.arcPosition G b (x₀, v)‖
  have hg : 0 < g := norm_pos_iff.2 (sub_ne_zero.2 fun e =>
    hJ (h.exists_junction_of_position_eq hab hva hvb e))
  obtain ⟨B, hBd⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (show Continuous fun u => deriv (fun u => M.arcPosition G a (u, v)) u -
        deriv (fun u => M.arcPosition G b (u, v)) u from
      (contDiff_infty_iff_deriv.1 hA).2.continuous.sub
        (contDiff_infty_iff_deriv.1 hB).2.continuous).continuousOn
  obtain ⟨Ca, hCa⟩ := h.exists_arcPosition_estimate a hva
  obtain ⟨Cb, hCb⟩ := h.exists_arcPosition_estimate b hvb
  have hsmall : ∀ᶠ t in 𝓝 v, (Ca + Cb) * √|t - v| < g / 2 := by
    have hc : Continuous fun t => (Ca + Cb) * √|t - v| := by fun_prop
    exact hc.continuousAt.eventually_lt_const (by simp [half_pos hg])
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 ((hCa.and hCb).and hsmall)
  refine ⟨2 / g * (Ca + Cb) + 2 * B / g ^ 2 * (Ca + Cb), δ₀, hδ₀,
    fun u hu t ht _ _ hta htb => .inr ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hball (by rwa [Real.dist_eq])
  obtain ⟨hza, hda⟩ := h1 u hu hta
  obtain ⟨hzb, hdb⟩ := h2 u hu htb
  refine (norm_div_sub_div_le (η := (Ca + Cb) * √|t - v|) hg (hmin hu) h3.le ?_ ?_
    (hBd u hu)).trans (le_of_eq (by ring))
  · rw [sub_sub_sub_comm, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hda hdb)
  · rw [sub_sub_sub_comm, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hza hzb)

open scoped Classical in
/-- Near a level the rate in the member across a slab at it is near that of the points at the level,
but for two arcs at one critical point. -/
lemma exists_span_bound (v : ℝ) :
    ∃ (C : M.Arc → M.Arc → ℝ) (δ₀ : ℝ), 0 < δ₀ ∧ (∀ a b, 0 ≤ C a b) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ l r t, |t - v| < δ₀ → t ∈ Ioo l r → v ∈ Icc l r →
      (∀ q, M.value (G 0) q ∉ Ioo l r) → ∀ a b, a ≠ b →
      (∀ c, M.value (G 0) (M.next c) = v →
        ¬(a = c ∧ b = M.next c ∨ b = c ∧ a = M.next c)) →
      ‖M.spanRate G l r a b (u, t) -
          if M.Spans (G 0) l r a ∧ M.Spans (G 0) l r b then M.levelRate G v a b u else 0‖ ≤
        C a b * √|t - v| := by
  have hbd : ∀ a b : M.Arc, ∃ C δ₀, 0 < δ₀ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t - v| < δ₀ →
      a ≠ b → v ∈ Icc (M.bottom (G 0) a) (M.top (G 0) a) →
      v ∈ Icc (M.bottom (G 0) b) (M.top (G 0) b) →
      t ∈ Ioo (M.bottom (G 0) a) (M.top (G 0) a) → t ∈ Ioo (M.bottom (G 0) b) (M.top (G 0) b) →
      (∃ c, M.value (G 0) (M.next c) = v ∧ (a = c ∧ b = M.next c ∨ b = c ∧ a = M.next c)) ∨
      ‖M.arcRate G (1, 0) a b (u, t) - M.levelRate G v a b u‖ ≤ C * √|t - v| := fun a b => by
    by_cases hab : a = b
    · exact ⟨0, 1, one_pos, fun _ _ _ _ h' => absurd hab h'⟩
    · obtain ⟨C, δ₀, hδ₀, hC⟩ := h.exists_rate_bound hab (v := v)
      exact ⟨C, δ₀, hδ₀, fun u hu t ht _ => hC u hu t ht⟩
  choose C δ₀ hδ₀ hC using hbd
  obtain ⟨d, hd, hd0⟩ : ∃ d, (∀ a b, d < δ₀ a b) ∧ 0 < d :=
    (((eventually_all.2 fun a => eventually_all.2 fun b => eventually_lt_nhds (hδ₀ a b)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  refine ⟨fun a b => |C a b|, d, hd0, fun a b => abs_nonneg _,
    fun u hu l r t ht htI hvI hnv a b hab hJ => ?_⟩
  unfold Mesh.spanRate
  split_ifs with hs
  · obtain ⟨ha, hb⟩ := hs
    rcases hC a b u hu t (ht.trans (hd a b)) hab ⟨ha.1.trans hvI.1, hvI.2.trans ha.2⟩
      ⟨hb.1.trans hvI.1, hvI.2.trans hb.2⟩ ((h.mem_Ioo_bottom_top_iff htI hnv a).2 ha)
      ((h.mem_Ioo_bottom_top_iff htI hnv b).2 hb) with ⟨c, hc, hcc⟩ | hle
    · exact absurd hcc (hJ c hc)
    · exact hle.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  · simpa using mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

omit h in
set_option maxSynthPendingDepth 3 in
/-- The value of a linear functional on the rates in the member between two factors. -/
lemma map_readOff_spanForm {m : ℕ} (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ)
    (X Y : (M.pairMap (M.GoesUp (G 0)) m).Operator) (lo hi : ℝ) (x : ℝ × ℝ) :
    φ ((M.pairMap (M.GoesUp (G 0)) m).readOff (X * M.spanForm G m lo hi x * Y)) =
      (1 / 2 : ℂ) * ∑ a, ∑ b, M.spanRate G lo hi a b x *
        φ ((M.pairMap (M.GoesUp (G 0)) m).readOff (X * M.pairOp (M.GoesUp (G 0)) m a b * Y)) := by
  simp only [Mesh.spanForm, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul, map_smul, map_sum, smul_eq_mul]

open scoped Classical in
/-- The jump of the rates in the member across a level reads off as small between factors that
avoid the critical points of the level. -/
theorem exists_layer_bound {m : ℕ} (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ)
    {lo v hi : ℝ} (hlo : lo < v) (hhi : v < hi) (hlv : ∀ q, M.value (G 0) q ∉ Ioo lo v)
    (hvh : ∀ q, M.value (G 0) q ∉ Ioo v hi) :
    ∃ C δ₀, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ X Y : (M.pairMap (M.GoesUp (G 0)) m).Operator,
      (∀ c, M.value (G 0) (M.next c) = v → M.GoesUp (G 0) c →
        X ∈ Mesh.avoiding (M.GoesUp (G 0)) m c) →
      (∀ c, M.value (G 0) (M.next c) = v → ¬M.GoesUp (G 0) c →
        Y ∈ Mesh.avoiding (M.GoesUp (G 0)) m c) →
      ‖φ ((M.pairMap (M.GoesUp (G 0)) m).readOff
          (X * (M.spanForm G m lo v (u, v - δ) - M.spanForm G m v hi (u, v + δ)) * Y))‖ ≤
        C * √δ * ‖X‖ * ‖Y‖ := by
  set up := M.GoesUp (G 0)
  set Ψ : (M.pairMap up m).Operator →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (φ ∘ₗ (M.pairMap up m).readOff)
  obtain ⟨C, δ₁, hδ₁, hC0, hC⟩ := h.exists_span_bound v
  refine ⟨∑ a, ∑ b, C a b * ‖Ψ‖ * ‖M.pairOp up m a b‖, min δ₁ (min (v - lo) (hi - v)),
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by have := hC0 a b; positivity,
    lt_min hδ₁ (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi)), fun δ hδ u hu X Y hX hY => ?_⟩
  set g : M.Arc → M.Arc → ℂ := fun a b =>
    φ ((M.pairMap up m).readOff (X * M.pairOp up m a b * Y))
  have hgΨ : ∀ a b, ‖g a b‖ ≤ ‖Ψ‖ * (‖X‖ * ‖M.pairOp up m a b‖ * ‖Y‖) := fun a b =>
    (Ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
      (norm_nonneg Ψ))
  have hgJ : ∀ c, M.value (G 0) (M.next c) = v → g c (M.next c) = 0 := fun c hc => by
    simp only [g]
    rw [(Mesh.readOff_junction (c := c) ((h.mesh 0).goesUp_next_iff c) (hX c hc) (hY c hc)).2,
      map_zero]
  set lim : M.Arc → M.Arc → ℂ := fun a b => M.levelRate G v a b u
  set f : M.Arc → M.Arc → ℂ := fun a b =>
    (if M.Spans (G 0) lo v a ∧ M.Spans (G 0) lo v b then lim a b else 0) -
      if M.Spans (G 0) v hi a ∧ M.Spans (G 0) v hi b then lim a b else 0
  have hlim : ∀ a b, lim a b = lim b a := fun a b => by
    simp only [lim, Mesh.levelRate]
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  -- the limit is killed
  have hzero : ∑ a, ∑ b, f a b * g a b = 0 := by
    have hcross : ∀ a, M.value (G 0) a ≠ v → M.value (G 0) (M.next a) ≠ v →
        (M.Spans (G 0) lo v a ↔ M.Spans (G 0) v hi a) := by
      intro a h1 h2
      have hA := hlv a
      have hB := hlv (M.next a)
      have hC := hvh a
      have hD := hvh (M.next a)
      simp only [mem_Ioo, not_and, not_lt] at hA hB hC hD
      simp only [Mesh.Spans, h.bottom_eq_min, h.top_eq_max, min_le_iff, le_max_iff]
      constructor <;> rintro ⟨p1 | p1, p2 | p2⟩ <;> constructor
      all_goals
        first
        | (left; linarith) | (right; linarith)
        | (left; exact hC (lt_of_le_of_ne (by linarith) (Ne.symm h1)))
        | (right; exact hD (lt_of_le_of_ne (by linarith) (Ne.symm h2)))
        | (left; exact not_lt.1 fun h' => (hA h').not_gt (lt_of_le_of_ne (by linarith) h1))
        | (right; exact not_lt.1 fun h' => (hB h').not_gt (lt_of_le_of_ne (by linarith) h2))
    have key := (h.mesh 0).sum_readOff_eq_zero v hX hY (f := f)
      (fun a b => by simp only [f, hlim a b, and_comm])
      (fun a b ha ha' hb hb' => by simp only [f, hcross a ha ha', hcross b hb hb', sub_self])
      fun c hc b _ _ => by
        have hpos : (fun u => M.arcPosition G (M.next c) (u, v)) =
            fun u => M.arcPosition G c (u, v) := funext fun u => by
          rw [h.arcPosition_of_meets u (.inl rfl) hc, h.arcPosition_of_meets u (.inr rfl) hc]
        obtain ⟨e1, e2⟩ := h.spans_next_iff hc hlo hhi hlv hvh
        have e3 : lim (M.next c) b = lim c b := by
          simp only [lim, Mesh.levelRate, hpos]
          rw [show M.arcPosition G (M.next c) (u, v) = M.arcPosition G c (u, v) from
            congrFun hpos u]
        simp only [f, e1, e2, e3]
    simpa [map_sum, g] using congrArg φ key
  -- the jump is the limit and a small rest
  have hexp : φ ((M.pairMap up m).readOff
      (X * (M.spanForm G m lo v (u, v - δ) - M.spanForm G m v hi (u, v + δ)) * Y)) =
      (1 / 2 : ℂ) * ∑ a, ∑ b, (M.spanRate G lo v a b (u, v - δ) -
        M.spanRate G v hi a b (u, v + δ)) * g a b := by
    rw [mul_sub, sub_mul, map_sub, map_sub, map_readOff_spanForm, map_readOff_spanForm, ← mul_sub]
    simp only [← Finset.sum_sub_distrib, ← sub_mul, g, up]
  have hside : ∀ (l r t : ℝ), |t - v| = δ → t ∈ Ioo l r → v ∈ Icc l r →
      (∀ q, M.value (G 0) q ∉ Ioo l r) → ∀ a b,
      ‖(M.spanRate G l r a b (u, t) -
          if M.Spans (G 0) l r a ∧ M.Spans (G 0) l r b then lim a b else 0) * g a b‖ ≤
        C a b * √δ * (‖Ψ‖ * (‖X‖ * ‖M.pairOp up m a b‖ * ‖Y‖)) := by
    intro l r t htv htI hvI hnv a b
    have hnn : 0 ≤ C a b * √δ := mul_nonneg (hC0 a b) (Real.sqrt_nonneg _)
    by_cases hg : g a b = 0
    · rw [hg, mul_zero, norm_zero]
      exact mul_nonneg hnn ((norm_nonneg _).trans (hgΨ a b))
    rw [norm_mul]
    refine mul_le_mul ?_ (hgΨ a b) (norm_nonneg _) hnn
    rw [← htv]
    refine hC u hu l r t (htv ▸ hδ.2.trans_le (min_le_left _ _)) htI hvI hnv a b ?_ ?_
    · rintro rfl
      exact hg (by simp only [g, Mesh.pairOp_self, mul_zero, zero_mul, map_zero])
    · rintro c hc (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hg (hgJ a hc)
      · refine hg ?_
        simp only [g, Mesh.pairOp_comm (M.next b) b]
        exact hgJ b hc
  have hδ1 : δ < v - lo ∧ δ < hi - v := lt_min_iff.1 (hδ.2.trans_le (min_le_right _ _))
  rw [hexp, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
  have hsplit : ∑ a, ∑ b, (M.spanRate G lo v a b (u, v - δ) -
      M.spanRate G v hi a b (u, v + δ)) * g a b =
      ∑ a, ∑ b, (M.spanRate G lo v a b (u, v - δ) -
          if M.Spans (G 0) lo v a ∧ M.Spans (G 0) lo v b then lim a b else 0) * g a b -
        ∑ a, ∑ b, (M.spanRate G v hi a b (u, v + δ) -
          if M.Spans (G 0) v hi a ∧ M.Spans (G 0) v hi b then lim a b else 0) * g a b := by
    rw [← sub_eq_zero]
    refine Eq.trans ?_ hzero
    simp only [f, ← Finset.sum_sub_distrib, sub_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ => hside lo v (v - δ) (by simp [abs_of_pos hδ.1])
        ⟨by linarith, by linarith [hδ.1]⟩ ⟨hlo.le, le_rfl⟩ hlv a b)))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ => hside v hi (v + δ) (by simp [abs_of_pos hδ.1])
        ⟨by linarith [hδ.1], by linarith⟩ ⟨le_rfl, hhi.le⟩ hvh a b)))))
    (by norm_num)).trans (le_of_eq ?_)
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end IsConstantFamily

end Canon.Kontsevich
