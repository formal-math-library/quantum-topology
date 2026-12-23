import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Lists
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.PieceFamily

/-!
# Tangles without crossings are descending

If a slice in general position crosses a circle transversally and no two of its points lie over
one point of the closed disc, then over the disc it is a steadily descending tangle: one arc from
each entry to the next exit, and one circle for each component that stays inside.

## Main results

* `Link.IsRimArcs`, `Link.exists_isRimArcs`: the arcs over a disc of a link transverse to its rim;
* `LinkCobordism.IsSliceAt.isSteadilyDescendingOver_of_injective`.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

namespace Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ}

/-- The squared distance from the centre less that of the circle. -/
private def excess (L : Link) (c : ℝ × ℝ) (r : ℝ) (i : Fin L.numComponents) (s : ℝ) : ℝ :=
  ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 - r ^ 2

private theorem hasDerivAt_excess (i : Fin L.numComponents) (s : ℝ) :
    HasDerivAt (L.excess c r i) (2 * L.radialSpeed c i s) s := by
  have h := ((L.contDiff_shadow_infty i).differentiable (by simp) s).hasDerivAt
  have h₁ : HasDerivAt (fun t => (L.shadow i t).1) (deriv (L.shadow i) s).1 s := by
    simpa [comp_def] using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  have h₂ : HasDerivAt (fun t => (L.shadow i t).2) (deriv (L.shadow i) s).2 s := by
    simpa [comp_def] using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  refine ((((h₁.sub_const c.1).pow 2).add ((h₂.sub_const c.2).pow 2)).sub_const
    (r ^ 2)).congr_deriv ?_
  simp [radialSpeed]
  ring

private theorem continuous_excess (i : Fin L.numComponents) : Continuous (L.excess c r i) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_excess i s).continuousAt

private theorem excess_add_int (i : Fin L.numComponents) (s : ℝ) (k : ℤ) :
    L.excess c r i (s + k) = L.excess c r i s := by
  simp only [excess, L.shadow_add_int]

private theorem radialSpeed_add_int (i : Fin L.numComponents) (s : ℝ) (k : ℤ) :
    L.radialSpeed c i (s + k) = L.radialSpeed c i s := by
  have h := (hasDerivAt_excess (L := L) (c := c) (r := 0) i (s + k)).comp_add_const s (k : ℝ)
  simp only [excess_add_int] at h
  linarith [h.unique (hasDerivAt_excess i s)]

/-- Next to a negative derivative at a zero there are negative values after and positive ones
before, and the other way round for a positive one. -/
private theorem exists_sides {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) (h0 : f s = 0)
    (hne : f' ≠ 0) : ∃ δ > 0, ∀ v, 0 < |v - s| → |v - s| ≤ δ → 0 < f' * (v - s) * f v := by
  have hsl := hasDerivAt_iff_tendsto_slope.1 hf
  have hev : ∀ᶠ v in 𝓝[≠] s, 0 < f' * slope f s v :=
    (hsl.const_mul f').eventually (eventually_gt_nhds (mul_self_pos.2 hne))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  refine ⟨δ / 2, by linarith, fun v hv hle => ?_⟩
  have hvs : v - s ≠ 0 := abs_pos.1 hv
  have := h (show dist v s < δ by rw [Real.dist_eq]; linarith) (fun e => hvs (sub_eq_zero.2 e))
  rw [slope_def_field, h0, sub_zero] at this
  have h2 := mul_pos this (mul_self_pos.2 hvs)
  field_simp at h2
  linarith

variable (hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
  L.radialSpeed c i s ≠ 0)
include hne

private theorem radialSpeed_ne_zero {i : Fin L.numComponents} {s : ℝ} (h : L.excess c r i s = 0) :
    L.radialSpeed c i s ≠ 0 :=
  hne i s (sub_eq_zero.1 h)

/-- A component in the closed disc is in the open one. -/
private theorem excess_neg {i : Fin L.numComponents} (h : ∀ s, L.excess c r i s ≤ 0) (s : ℝ) :
    L.excess c r i s < 0 := by
  refine (h s).lt_of_ne fun e => radialSpeed_ne_zero hne e ?_
  have hmax : IsLocalMax (L.excess c r i) s := Eventually.of_forall fun v => e ▸ h v
  linarith [hmax.hasDerivAt_eq_zero (hasDerivAt_excess i s)]

/-- An entry is followed within a turn by an exit. -/
private theorem exists_exit {i : Fin L.numComponents} {s : ℝ} (h0 : L.excess c r i s = 0)
    (hin : L.radialSpeed c i s < 0) :
    ∃ τ, s < τ ∧ τ < s + 1 ∧ L.excess c r i τ = 0 ∧ 0 < L.radialSpeed c i τ ∧
      ∀ v ∈ Ioo s τ, L.excess c r i v < 0 := by
  set g := L.excess c r i
  obtain ⟨δ, hδ, hsides⟩ := exists_sides (hasDerivAt_excess i s) h0
    (mul_ne_zero two_ne_zero hin.ne)
  have hafter : ∀ v, s < v → v ≤ s + δ → g v < 0 := fun v hv hle => by
    have := hsides v (abs_pos.2 (sub_ne_zero.2 hv.ne')) (by rw [abs_of_pos] <;> linarith)
    by_contra hn
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 hin.le) (sub_nonneg.2 hv.le)) (not_lt.1 hn)]
  set d := min δ (1 / 2)
  have hd : 0 < d := lt_min hδ (by norm_num)
  have hd2 : d ≤ 1 / 2 := min_le_right _ _
  have hbefore : 0 < g (s + 1 - d) := by
    have hv : g (s + 1 - d) = g (s - d) := by
      rw [show s + 1 - d = (s - d) + ((1 : ℤ) : ℝ) by push_cast; ring]
      exact excess_add_int i _ 1
    rw [hv]
    have := hsides (s - d) (by simp [hd.ne']) (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hd]; exact min_le_left _ _)
    rw [sub_sub_cancel_left] at this
    by_contra hn
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 hin.le) hd.le) (neg_nonneg.2 (not_lt.1 hn))]
  obtain ⟨τ, ⟨hτI, hτ0⟩, hmin⟩ := ((isCompact_Icc (a := s + d) (b := s + 1 - d)).inter_right
    (isClosed_le continuous_const (continuous_excess (L := L) (c := c) (r := r) i))).exists_isLeast
    ⟨s + 1 - d, ⟨by linarith, le_rfl⟩, hbefore.le⟩
  have hneg : ∀ v ∈ Ioo s τ, g v < 0 := fun v hv => by
    rcases le_or_gt v (s + d) with e | e
    · exact hafter v hv.1 (e.trans (by linarith [min_le_left δ (1 / 2 : ℝ)]))
    · by_contra hn
      linarith [hmin (a := v) ⟨⟨e.le, hv.2.le.trans hτI.2⟩, not_lt.1 hn⟩, hv.2]
  have hlt : s + d < τ := hτI.1.lt_of_ne fun e => absurd hτ0
    (not_le.2 (e ▸ hafter (s + d) (by linarith) (by linarith [min_le_left δ (1 / 2 : ℝ)])))
  have hzero : g τ = 0 := by
    refine le_antisymm ?_ hτ0
    have hcl : τ ∈ closure (Ioo s τ) := by
      rw [closure_Ioo (by linarith)]; exact right_mem_Icc.2 (by linarith)
    exact closure_minimal (fun v hv => (hneg v hv).le)
      (isClosed_le (continuous_excess i) continuous_const) hcl
  refine ⟨τ, by linarith, by linarith [hτI.2], hzero, ?_, hneg⟩
  obtain ⟨ε, hε, hs⟩ := exists_sides (hasDerivAt_excess i τ) hzero
    (mul_ne_zero two_ne_zero (radialSpeed_ne_zero hne hzero))
  set e := min ε ((τ - s) / 2)
  have he : 0 < e := lt_min hε (by linarith)
  have := hs (τ - e) (by simp [he.ne']) (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos he]; exact min_le_left _ _)
  rw [sub_sub_cancel_left] at this
  have hv := hneg (τ - e) ⟨by linarith [min_le_right ε ((τ - s) / 2)], by linarith⟩
  by_contra hn
  nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) he.le) (neg_nonneg.2 hv.le)]

/-- A point of the closed disc on a component that leaves it follows an entry within a turn. -/
private theorem exists_entry {i : Fin L.numComponents} {u : ℝ} (hu : L.excess c r i u ≤ 0)
    {w : ℝ} (hw : 0 < L.excess c r i w) :
    ∃ s ≤ u, L.excess c r i s = 0 ∧ L.radialSpeed c i s < 0 ∧
      ∀ v ∈ Ioo s u, L.excess c r i v < 0 := by
  set g := L.excess c r i
  have key : ∀ u, g u < 0 →
      ∃ s < u, g s = 0 ∧ L.radialSpeed c i s < 0 ∧ ∀ v ∈ Ioc s u, g v < 0 := by
    intro u hu
    obtain ⟨k, hk⟩ : ∃ k : ℤ, w + k ≤ u := ⟨⌊u - w⌋, by linarith [Int.floor_le (u - w)]⟩
    have hwk : 0 < g (w + k) := by simpa [g, excess_add_int] using hw
    obtain ⟨s, ⟨hsI, hs0⟩, hmax⟩ := ((isCompact_Icc (a := w + k) (b := u)).inter_right
      (isClosed_le continuous_const
        (continuous_excess (L := L) (c := c) (r := r) i))).exists_isGreatest
      ⟨w + k, left_mem_Icc.2 hk, hwk.le⟩
    have hsu : s < u := hsI.2.lt_of_ne fun e => absurd hs0 (not_le.2 (e ▸ hu))
    have hneg : ∀ v ∈ Ioc s u, g v < 0 := fun v hv => by
      by_contra hn
      linarith [hmax (a := v) ⟨⟨hsI.1.trans hv.1.le, hv.2⟩, not_lt.1 hn⟩, hv.1]
    have hzero : g s = 0 := by
      refine le_antisymm ?_ hs0
      have hcl : s ∈ closure (Ioo s u) := by
        rw [closure_Ioo hsu.ne]; exact left_mem_Icc.2 hsu.le
      exact closure_minimal (fun v hv => (hneg v ⟨hv.1, hv.2.le⟩).le)
        (isClosed_le (continuous_excess i) continuous_const) hcl
    refine ⟨s, hsu, hzero, ?_, hneg⟩
    obtain ⟨ε, hε, hsd⟩ := exists_sides (hasDerivAt_excess i s) hzero
      (mul_ne_zero two_ne_zero (radialSpeed_ne_zero hne hzero))
    set e := min ε (u - s)
    have he : 0 < e := lt_min hε (sub_pos.2 hsu)
    have := hsd (s + e) (by simp [he.ne']) (by
      rw [add_sub_cancel_left, abs_of_pos he]; exact min_le_left _ _)
    rw [add_sub_cancel_left] at this
    have hv := hneg (s + e) ⟨by linarith, by linarith [min_le_right ε (u - s)]⟩
    by_contra hn
    nlinarith [mul_nonneg (mul_nonneg (not_lt.1 hn) he.le) (neg_nonneg.2 hv.le)]
  rcases hu.lt_or_eq with hlt | heq
  · obtain ⟨s, h₁, h₂, h₃, h₄⟩ := key u hlt
    exact ⟨s, h₁.le, h₂, h₃, fun v hv => h₄ v ⟨hv.1, hv.2.le⟩⟩
  rcases (radialSpeed_ne_zero hne heq).lt_or_gt with hin | hout
  · exact ⟨u, le_rfl, heq, hin, fun v hv => absurd (hv.1.trans hv.2) (lt_irrefl u)⟩
  -- just before an exit the point is inside
  obtain ⟨δ, hδ, hsides⟩ := exists_sides (hasDerivAt_excess i u) heq
    (mul_ne_zero two_ne_zero hout.ne')
  have hbefore : ∀ v, u - δ ≤ v → v < u → g v < 0 := fun v h₁ h₂ => by
    have := hsides v (abs_pos.2 (sub_ne_zero.2 h₂.ne)) (by rw [abs_of_neg] <;> linarith)
    by_contra hn
    nlinarith [mul_nonneg (mul_nonneg hout.le (sub_nonneg.2 h₂.le)) (not_lt.1 hn)]
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := key (u - δ) (hbefore _ le_rfl (by linarith))
  refine ⟨s, by linarith, h₂, h₃, fun v hv => ?_⟩
  rcases le_or_gt v (u - δ) with e | e
  exacts [h₄ v ⟨hv.1, e⟩, hbefore v e.le hv.2]

/-- The arcs `comp j` from `lo j` to `hi j` are the pieces over the closed disc of the components
that leave it: they run from rim to rim inside it, are simple and disjoint, and cover these
components over it. -/
structure IsRimArcs {m : ℕ} (L : Link) (c : ℝ × ℝ) (r : ℝ) (comp : Fin m → Fin L.numComponents)
    (lo hi : Fin m → ℝ) : Prop where
  /-- The arcs are not points. -/
  lt : ∀ j, lo j < hi j
  /-- They begin and end over the rim. -/
  rim : ∀ j, ∀ u ∈ ({lo j, hi j} : Set ℝ),
    ((L.shadow (comp j) u).1 - c.1) ^ 2 + ((L.shadow (comp j) u).2 - c.2) ^ 2 = r ^ 2
  /-- They lie over the disc. -/
  mem_disc : ∀ j, ∀ u ∈ Icc (lo j) (hi j), L.shadow (comp j) u ∈ roundDisc c r
  /-- They are simple and disjoint. -/
  eq_imp : ∀ j j', ∀ u ∈ Icc (lo j) (hi j), ∀ u' ∈ Icc (lo j') (hi j'),
    L.curve (comp j) u = L.curve (comp j') u' → j = j' ∧ u = u'
  /-- They cover what is over the disc of a component that leaves it. -/
  cover : ∀ i u, (∃ w, L.shadow i w ∉ roundDisc c r) → L.shadow i u ∈ roundDisc c r →
    ∃ j, ∃ k : ℤ, comp j = i ∧ u + k ∈ Icc (lo j) (hi j)

/-- A link that crosses the rim of a disc transversally has one arc over the disc from each entry
to the next exit. -/
theorem exists_isRimArcs : ∃ (m : ℕ) (comp : Fin m → Fin L.numComponents) (lo hi : Fin m → ℝ),
    L.IsRimArcs c r comp lo hi := by
  classical
  let g := L.excess c r
  have hmem : ∀ i s, L.shadow i s ∈ roundDisc c r ↔ g i s ≤ 0 := fun i s => by
    simp [g, excess, roundDisc]
  -- the entries in one period
  let E := {e : Fin L.numComponents × ℝ //
    e.2 ∈ Ico (0 : ℝ) 1 ∧ g e.1 e.2 = 0 ∧ L.radialSpeed c e.1 e.2 < 0}
  have hfin : {e : Fin L.numComponents × ℝ |
      e.2 ∈ Ico (0 : ℝ) 1 ∧ g e.1 e.2 = 0 ∧ L.radialSpeed c e.1 e.2 < 0}.Finite :=
    (finite_univ.prod (finite_iUnion fun i => L.finite_rimParams hne i)).subset fun e he =>
      ⟨mem_univ _, mem_iUnion.2 ⟨e.1, Ico_subset_Icc_self he.1, sub_eq_zero.1 he.2.1⟩⟩
  have : Fintype E := hfin.fintype
  choose τ hsτ hτ1 hτ0 hτout hneg using fun e : E => exists_exit hne e.2.2.1 e.2.2.2
  let f := (Fintype.equivFin E).symm
  refine ⟨_, fun j => (f j).1.1, fun j => (f j).1.2, fun j => τ (f j), ⟨fun j => hsτ _,
    fun j u hu => ?_, fun j u hu => (hmem _ _).2 ?_, fun j j' a ha a' ha' h => ?_,
    fun i u hout hu => ?_⟩⟩
  · rcases hu with rfl | rfl
    exacts [sub_eq_zero.1 (f j).2.2.1, sub_eq_zero.1 (hτ0 (f j))]
  · rcases hu.1.eq_or_lt with h | h
    · exact (h ▸ (f j).2.2.1).le
    rcases hu.2.eq_or_lt with h' | h'
    exacts [(h' ▸ hτ0 (f j)).le, (hneg (f j) u ⟨h, h'⟩).le]
  · obtain ⟨hi, k, hk⟩ := L.eq_imp _ _ _ _ h
    have side : ∀ (e e' : E) (k : ℤ), e.1.1 = e'.1.1 → ∀ x ∈ Icc e.1.2 (τ e),
        x + k ∈ Icc e'.1.2 (τ e') → ¬ e.1.2 + k < e'.1.2 := by
      intro e e' k hi x hx hx' hlt
      have hge : g e.1.1 (e'.1.2 - k) = 0 := by
        rw [sub_eq_add_neg, ← Int.cast_neg]
        exact (excess_add_int _ _ _).trans (hi ▸ e'.2.2.1)
      rcases (show e'.1.2 - k ≤ τ e by linarith [hx.2, hx'.1]).eq_or_lt with h | h
      · have h1 := hτout e
        rw [← h, sub_eq_add_neg, ← Int.cast_neg, radialSpeed_add_int, hi] at h1
        linarith [e'.2.2.2]
      · linarith [hneg e _ ⟨by linarith, h⟩]
    have h₁ := side (f j) (f j') k hi a ha (hk ▸ ha')
    have h₂ := side (f j') (f j) (-k) hi.symm a' ha' (by rw [hk]; push_cast; simpa using ha)
    push_cast at h₂
    have hs : (f j').1.2 = (f j).1.2 + k := by linarith
    have h0 : ((-1 : ℤ) : ℝ) < k ∧ (k : ℝ) < ((1 : ℤ) : ℝ) := by
      constructor <;> push_cast <;>
        linarith [(f j).2.1.1, (f j).2.1.2, (f j').2.1.1, (f j').2.1.2]
    rw [Int.cast_lt, Int.cast_lt] at h0
    obtain rfl : k = 0 := by omega
    simp only [Int.cast_zero, add_zero] at hs hk
    exact ⟨f.injective (Subtype.ext (Prod.ext hi hs.symm)), hk.symm⟩
  · obtain ⟨w, hw⟩ := hout
    obtain ⟨s, hsu, hs0, hsin, hsneg⟩ :=
      exists_entry hne ((hmem i u).1 hu) (not_le.1 fun h => hw ((hmem i w).2 h))
    have hsk : L.excess c r i (s - ⌊s⌋) = 0 ∧ L.radialSpeed c i (s - ⌊s⌋) < 0 := by
      rw [sub_eq_add_neg, ← Int.cast_neg, excess_add_int, radialSpeed_add_int]
      exact ⟨hs0, hsin⟩
    let e : E := ⟨(i, s - ⌊s⌋), ⟨by linarith [Int.floor_le s],
      by linarith [Int.lt_floor_add_one s]⟩, hsk⟩
    obtain ⟨j, hj⟩ := f.surjective e
    refine ⟨j, -⌊s⌋, by rw [hj], ?_⟩
    simp only [hj]
    push_cast
    refine ⟨by linarith, not_lt.1 fun h => ?_⟩
    have h1 := hsneg (τ e + ⌊s⌋) ⟨by linarith [show s - ⌊s⌋ < τ e from hsτ e],
      by linarith [show τ e < u + -(⌊s⌋ : ℝ) from h]⟩
    rw [excess_add_int] at h1
    linarith [show L.excess c r i (τ e) = 0 from hτ0 e]

/-- An arc over the disc meets the rim at its two ends only. -/
theorem IsRimArcs.eq_or_eq_of_mem_rim {m : ℕ} {comp : Fin m → Fin L.numComponents}
    {lo hi : Fin m → ℝ} (h : L.IsRimArcs c r comp lo hi) {j : Fin m} {u : ℝ}
    (hu : u ∈ Icc (lo j) (hi j))
    (hr : ((L.shadow (comp j) u).1 - c.1) ^ 2 + ((L.shadow (comp j) u).2 - c.2) ^ 2 = r ^ 2) :
    u = lo j ∨ u = hi j := by
  by_contra hne'
  push Not at hne'
  have h0 : L.excess c r (comp j) u = 0 := sub_eq_zero.2 hr
  refine radialSpeed_ne_zero hne h0 ?_
  have hmax : IsLocalMax (L.excess c r (comp j)) u := by
    filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hu.1 hne'.1.symm) (lt_of_le_of_ne hu.2 hne'.2)]
      with v hv
    exact h0.symm ▸ sub_nonpos.2 (h.mem_disc j v hv)
  linarith [hmax.hasDerivAt_eq_zero (hasDerivAt_excess (comp j) u)]

/-- A component over a closed disc whose rim it crosses transversally is over the open disc. -/
theorem mem_openRoundDisc_of_forall_mem {i : Fin L.numComponents}
    (h : ∀ s, L.shadow i s ∈ roundDisc c r) (s : ℝ) : L.shadow i s ∈ openRoundDisc c r :=
  show _ < r ^ 2 from sub_neg.1 (excess_neg hne (fun v => sub_nonpos.2 (h v)) s)

end Link

namespace LinkCobordism

variable {L₀ L₁ L : Link} {T : LinkCobordism L₀ L₁} {t : ℝ} {c : ℝ × ℝ} {r : ℝ}

/-- Over a disc whose rim it crosses transversally and over which no two of its points lie, a
slice in general position is a steadily descending tangle, with as many circles as components
within the disc. -/
theorem IsSliceAt.isSteadilyDescendingOver_of_injective (hL : T.IsSliceAt t L)
    (hgen : T.IsGenericOver t univ)
    (hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0)
    (hinj : ∀ i j s u, L.shadow i s ∈ roundDisc c r → L.shadow i s = L.shadow j u →
      L.curve i s = L.curve j u) :
    T.IsSteadilyDescendingOver t c r
      (Nat.card {i : Fin L.numComponents // ∀ s, L.shadow i s ∈ roundDisc c r}) := by
  classical
  obtain ⟨m, comp, lo, hi, harc⟩ := Link.exists_isRimArcs hne
  have hcar : ∀ i s, ((L.curve i s, t) : SpaceTime) ∈ T.carrier := fun i s =>
    hL.1.superset (mem_iUnion.2 ⟨i, s, rfl⟩)
  have himm : ∀ i s, T.HasNoVerticalTangent (L.curve i s, t) := fun i s =>
    (hgen.1 _ ⟨hcar i s, rfl, mem_univ _⟩).2
  let ι := Fin m ⊕ {i : Fin L.numComponents // ∀ s, L.shadow i s ∈ roundDisc c r}
  let param : Fin m → ℝ → ℝ := fun j x => lo j + x * (hi j - lo j)
  let γ : ι → ℝ → R3 := Sum.elim (fun j x => L.curve (comp j) (param j x)) fun i x => L.curve i.1 x
  have hparam : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, param j x ∈ Icc (lo j) (hi j) := fun j x hx =>
    ⟨le_add_of_nonneg_right (mul_nonneg hx.1 (sub_nonneg.2 (harc.lt j).le)), by
      show lo j + x * (hi j - lo j) ≤ hi j
      nlinarith [hx.2, harc.lt j]⟩
  have hdiscE : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, L.shadow (comp j) (param j x) ∈ roundDisc c r :=
    fun j x hx => harc.mem_disc j _ (hparam j x hx)
  -- a component within the disc meets no rim
  have hinside : ∀ i : {i : Fin L.numComponents // ∀ s, L.shadow i s ∈ roundDisc c r}, ∀ j,
      comp j ≠ i.1 := fun i j h => by
    have hle : ∀ s, L.excess c r i.1 s ≤ 0 := fun s => sub_nonpos.2 (i.2 s)
    exact (Link.excess_neg hne hle (lo j)).ne (sub_eq_zero.2 (h ▸ harc.rim j _ (.inl rfl)))
  have hshadow : ∀ z z' : ι, ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1,
      (γ z x 0, γ z x 1) = (γ z' x' 0, γ z' x' 1) → γ z x = γ z' x' := by
    rintro (e | i) (e' | i') x hx x' hx' h
    exacts [hinj _ _ _ _ (hdiscE e x hx) h, hinj _ _ _ _ (hdiscE e x hx) h,
      hinj _ _ _ _ (i.2 x) h, hinj _ _ _ _ (i.2 x) h]
  have hsame : ∀ z z' : ι, ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1,
      γ z x = γ z' x' → z = z' := by
    rintro (e | i) (e' | i') x hx x' hx' h
    · rw [(harc.eq_imp e e' _ (hparam e x hx) _ (hparam e' x' hx') h).1]
    · exact absurd (L.eq_imp _ _ _ _ h).1 (hinside i' e)
    · exact absurd (L.eq_imp _ _ _ _ h).1.symm (hinside i e')
    · exact congrArg Sum.inr (Subtype.ext (L.eq_imp _ _ _ _ h).1)
  have hres := exists_steadyListing_of_pieces (T := T) (t := t) (centre := c) (radius := r)
    (Finset.univ.map Embedding.inr : Finset ι) γ (fun _ => 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨e, f, hlist, -⟩ := hres
    exact ⟨_, _, _, by simp [Nat.card_eq_fintype_card], hlist⟩
  · rintro (e | i)
    exacts [((L.smooth _).continuous.comp (by fun_prop)).continuousOn,
      (L.smooth i.1).continuous.continuousOn]
  · refine subset_antisymm ?_ (iUnion_subset fun z => ?_)
    · rintro y ⟨hy, hyd⟩
      obtain ⟨i, u, rfl⟩ := mem_iUnion.1 (hL.1.subset hy)
      by_cases hall : ∀ s, L.shadow i s ∈ roundDisc c r
      · exact mem_iUnion.2 ⟨.inr ⟨i, hall⟩, Int.fract u,
          ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, by
            show L.curve i (Int.fract u) = L.curve i u
            rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int]⟩
      push Not at hall
      obtain ⟨j, k, rfl, hk⟩ := harc.cover i u hall hyd
      have hd : 0 < hi j - lo j := sub_pos.2 (harc.lt j)
      refine mem_iUnion.2 ⟨.inl j, (u + k - lo j) / (hi j - lo j),
        ⟨div_nonneg (by linarith [hk.1]) hd.le, (div_le_one hd).2 (by linarith [hk.2])⟩, ?_⟩
      show L.curve (comp j) (lo j + (u + k - lo j) / (hi j - lo j) * (hi j - lo j)) = _
      rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel, L.curve_add_int]
    · rintro _ ⟨x, hx, rfl⟩
      rcases z with e | i
      exacts [⟨hcar _ _, hdiscE e x hx⟩, ⟨hcar _ _, i.2 x⟩]
  · rintro (e | i) hi x hx x' hx' h
    · have h' := (harc.eq_imp e e _ (hparam e x hx) _ (hparam e x' hx') h).2
      exact mul_right_cancel₀ (sub_pos.2 (harc.lt e)).ne' (add_left_cancel h')
    · exact absurd (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩) hi
  · rintro (e | i) hi
    · obtain ⟨_, -, he⟩ := Finset.mem_map.1 hi; cases he
    refine ⟨⟨?_, fun x hx x' hx' h => ?_⟩, fun x _ => himm _ _⟩
    · show L.curve i.1 0 = L.curve i.1 1
      rw [show (1 : ℝ) = 0 + ((1 : ℤ) : ℝ) by simp, L.curve_add_int]
    · obtain ⟨-, k, hk⟩ := L.eq_imp _ _ _ _
        (hshadow (.inr i) (.inr i) x (Ico_subset_Icc_self hx) x' (Ico_subset_Icc_self hx') h)
      have h0 : ((-1 : ℤ) : ℝ) < k ∧ (k : ℝ) < ((1 : ℤ) : ℝ) := by
        constructor <;> push_cast <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
      rw [Int.cast_lt, Int.cast_lt] at h0
      obtain rfl : k = 0 := by omega
      simpa using hk.symm
  · rintro (e | i) hi s hs
    · rcases hs with rfl | rfl
      · simpa [γ, param, Link.shadow] using harc.rim e _ (.inl rfl)
      · simpa [γ, param, Link.shadow] using harc.rim e _ (.inr rfl)
    · exact absurd (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩) hi
  · rintro (e | i) hi
    · refine .inl ⟨fun x hx x' hx' h => ?_, fun x _ => himm _ _⟩
      have h' := (harc.eq_imp e e _ (hparam e x hx) _ (hparam e x' hx')
        (hshadow (.inl e) (.inl e) x hx x' hx' h)).2
      exact mul_right_cancel₀ (sub_pos.2 (harc.lt e)).ne' (add_left_cancel h')
    · exact absurd (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩) hi
  · exact fun z z' hzz x hx x' hx' h =>
      absurd (hsame z z' x hx x' hx' (hshadow z z' x hx x' hx' h)) hzz

end LinkCobordism

end Canon
