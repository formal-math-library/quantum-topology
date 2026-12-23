import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.ArcSlots
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Existence

/-!
# Descending arcs over a disc

Arcs of a link over a round disc, each read in one of the two directions, that are descending: of
two points over one place the later is the higher. Next to the rim, outside a slightly smaller
disc, such arcs run radially outwards and project injectively.

## Main definitions

* `Link.DescendingArcs`: the arcs, as intervals of parameters with directions;
* `Link.DescendingArcs.IsCore`: the parts of the arcs over a smaller disc.

## Main results

* `Link.DescendingArcs.exists_isCore`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}

/-- The square of the distance of the shadow from a place. -/
def sqDist (L : Link) (c : ℝ × ℝ) (i : Fin L.numComponents) (s : ℝ) : ℝ :=
  ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2

/-- The square of the distance changes with twice the radial speed. -/
theorem hasDerivAt_sqDist_self (L : Link) (c : ℝ × ℝ) (i : Fin L.numComponents) (s : ℝ) :
    HasDerivAt (L.sqDist c i) (2 * L.radialSpeed c i s) s := by
  have h := ((L.contDiff_shadow_infty i).differentiable (by simp) s).hasDerivAt
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  refine (((h₁.sub_const c.1).pow 2).add ((h₂.sub_const c.2).pow 2)).congr_deriv ?_
  simp [radialSpeed]
  ring

theorem continuous_sqDist (L : Link) (c : ℝ × ℝ) (i : Fin L.numComponents) :
    Continuous (L.sqDist c i) :=
  continuous_iff_continuousAt.2 fun s => (L.hasDerivAt_sqDist_self c i s).continuousAt

theorem continuous_radialSpeed (L : Link) (c : ℝ × ℝ) (i : Fin L.numComponents) :
    Continuous (L.radialSpeed c i) := by
  have h := (L.contDiff_shadow_infty i).continuous
  have h' := (L.contDiff_shadow_infty i).continuous_deriv (by simp)
  exact ((h.fst.sub continuous_const).mul h'.fst).add ((h.snd.sub continuous_const).mul h'.snd)

/-- Descending arcs of a link over a disc: the parameters over the disc are those of the
intervals `[lo j, hi j]`, the arc `j` is read in the direction `dir j`, and of two points over one
place the later is the higher; where the shadow stops the height grows. -/
structure DescendingArcs (L : Link) (c : ℝ × ℝ) (r : ℝ) (m : ℕ) where
  /-- The component of each arc. -/
  comp : Fin m → Fin L.numComponents
  /-- The first parameter of each arc. -/
  lo : Fin m → ℝ
  /-- The last parameter of each arc. -/
  hi : Fin m → ℝ
  /-- The direction in which each arc is read. -/
  dir : Fin m → ℝ
  dir_eq : ∀ j, dir j = 1 ∨ dir j = -1
  radius_pos : 0 < r
  lo_lt : ∀ j, lo j < hi j
  hi_lt : ∀ j, hi j < lo j + 1
  /-- Every point over the disc lies on an arc. -/
  cover : ∀ i s, L.shadow i s ∈ roundDisc c r →
    ∃ j, comp j = i ∧ ∃ k : ℤ, s + k ∈ Icc (lo j) (hi j)
  /-- The arcs are disjoint. -/
  inj : ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo j') (hi j'),
    L.curve (comp j) s = L.curve (comp j') u → j = j' ∧ s = u
  mem_open : ∀ j, ∀ s ∈ Ioo (lo j) (hi j), L.shadow (comp j) s ∈ openRoundDisc c r
  sqDist_lo : ∀ j, L.sqDist c (comp j) (lo j) = r ^ 2
  sqDist_hi : ∀ j, L.sqDist c (comp j) (hi j) = r ^ 2
  /-- An arc enters transversally. -/
  speed_lo : ∀ j, L.radialSpeed c (comp j) (lo j) < 0
  /-- An arc leaves transversally. -/
  speed_hi : ∀ j, 0 < L.radialSpeed c (comp j) (hi j)
  /-- No crossing lies on the rim. -/
  rim_injective : ∀ j j', ∀ s ∈ ({lo j, hi j} : Set ℝ), ∀ u ∈ ({lo j', hi j'} : Set ℝ),
    L.shadow (comp j) s = L.shadow (comp j') u → j = j' ∧ s = u
  /-- The later is the higher. -/
  later_higher : ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo j') (hi j'),
    (j < j' ∨ j = j' ∧ dir j * s < dir j * u) → L.shadow (comp j) s = L.shadow (comp j') u →
      L.curve (comp j) s 2 < L.curve (comp j') u 2
  /-- Where the shadow stops the height grows. -/
  steady : ∀ j, ∀ s ∈ Icc (lo j) (hi j),
    deriv (L.shadow (comp j)) s ≠ 0 ∨ 0 < dir j * deriv (fun t => L.curve (comp j) t 2) s

namespace DescendingArcs

variable (A : L.DescendingArcs c r m)

/-- The parameters from `a j` to `b j` are those of the arcs over the smaller disc of radius `ρ`;
the arcs run outwards to the rim from there, and nothing lies over the points between. -/
structure IsCore (ρ : ℝ) (a b : Fin m → ℝ) : Prop where
  pos : 0 < ρ
  lt : ρ < r
  lo_lt : ∀ j, A.lo j < a j
  lt_b : ∀ j, a j < b j
  b_lt : ∀ j, b j < A.hi j
  sqDist_a : ∀ j, L.sqDist c (A.comp j) (a j) = ρ ^ 2
  sqDist_b : ∀ j, L.sqDist c (A.comp j) (b j) = ρ ^ 2
  speed_neg : ∀ j, ∀ s ∈ Icc (A.lo j) (a j), L.radialSpeed c (A.comp j) s < 0
  speed_pos : ∀ j, ∀ s ∈ Icc (b j) (A.hi j), 0 < L.radialSpeed c (A.comp j) s
  mem_iff : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j),
    L.shadow (A.comp j) s ∈ openRoundDisc c ρ ↔ s ∈ Ioo (a j) (b j)
  simple : ∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ u ∈ Icc (A.lo j') (A.hi j'),
    L.shadow (A.comp j) s = L.shadow (A.comp j') u → s ∉ Ioo (a j) (b j) → j = j' ∧ s = u

/-- The outermost parameters of the arcs: the last for `true`, the first for `false`. -/
def endParam (e : Fin m × Bool) : ℝ := if e.2 then A.hi e.1 else A.lo e.1

theorem endParam_mem (e : Fin m × Bool) :
    A.endParam e ∈ ({A.lo e.1, A.hi e.1} : Set ℝ) := by
  obtain ⟨j, b⟩ := e; cases b <;> simp [endParam]

/-- Near its ends an arc runs outwards, and the pieces next to different ends have disjoint
shadows. -/
private lemma exists_endLength {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : ∃ δ > 0, δ < δ₀ ∧
    (∀ j, δ < (A.hi j - A.lo j) / 2) ∧
    (∀ j, ∀ s ∈ Icc (A.lo j) (A.lo j + δ), L.radialSpeed c (A.comp j) s < 0) ∧
    (∀ j, ∀ s ∈ Icc (A.hi j - δ) (A.hi j), 0 < L.radialSpeed c (A.comp j) s) ∧
    ∀ e e' : Fin m × Bool, e ≠ e' → ∀ x y : ℝ, |x - A.endParam e| ≤ δ → |y - A.endParam e'| ≤ δ →
      L.shadow (A.comp e.1) x ≠ L.shadow (A.comp e'.1) y := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ < (A.hi j - A.lo j) / 2 := eventually_all.2 fun j =>
    nhdsWithin_le_nhds (gt_mem_nhds (by linarith [A.lo_lt j]))
  have hball : ∀ {P : ℝ → Prop} {x : ℝ}, (∀ᶠ s in 𝓝 x, P s) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s, |s - x| ≤ δ → P s := by
    intro P x h
    obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hε)] with δ hδ s hs
    exact hP (by rw [Real.dist_eq]; exact hs.trans_lt hδ)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ∀ s, |s - A.lo j| ≤ δ →
      L.radialSpeed c (A.comp j) s < 0 := eventually_all.2 fun j =>
    hball ((L.continuous_radialSpeed c (A.comp j)).continuousAt.eventually
      (gt_mem_nhds (A.speed_lo j)))
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ∀ s, |s - A.hi j| ≤ δ →
      0 < L.radialSpeed c (A.comp j) s := eventually_all.2 fun j =>
    hball ((L.continuous_radialSpeed c (A.comp j)).continuousAt.eventually
      (lt_mem_nhds (A.speed_hi j)))
  have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e e' : Fin m × Bool, e ≠ e' → ∀ x y : ℝ,
      |x - A.endParam e| ≤ δ → |y - A.endParam e'| ≤ δ →
        L.shadow (A.comp e.1) x ≠ L.shadow (A.comp e'.1) y := by
    refine eventually_all.2 fun e => eventually_all.2 fun e' => ?_
    by_cases he : e = e'
    · exact .of_forall fun δ h => absurd he h
    have hne : L.shadow (A.comp e.1) (A.endParam e) ≠ L.shadow (A.comp e'.1) (A.endParam e') := by
      intro h
      obtain ⟨hj, hs⟩ := A.rim_injective _ _ _ (A.endParam_mem e) _ (A.endParam_mem e') h
      obtain ⟨j, b⟩ := e
      obtain ⟨j', b'⟩ := e'
      obtain rfl : j = j' := hj
      refine he (Prod.ext rfl ?_)
      cases b <;> cases b' <;>
        simp only [endParam, Bool.false_eq_true, if_false, if_true] at hs ⊢ <;>
          linarith [A.lo_lt j]
    obtain ⟨U, V, hU, hV, hd⟩ := t2_separation_nhds hne
    filter_upwards [hball ((L.contDiff_shadow_infty _).continuous.continuousAt.preimage_mem_nhds
        hU),
      hball ((L.contDiff_shadow_infty _).continuous.continuousAt.preimage_mem_nhds hV)]
      with δ hx hy _ x y hxd hyd h
    exact Set.disjoint_left.1 hd (hx x hxd) (h ▸ hy y hyd : _ ∈ V)
  obtain ⟨δ, hδ, e0, e1, e2, e3, e4⟩ :=
    (eventually_nhdsWithin_of_forall (s := Ioi (0 : ℝ)) (a := (0 : ℝ)) fun δ hδ => hδ).and
      ((Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hδ₀)).and
        (h1.and (h2.and (h3.and h4)))) |>.exists
  exact ⟨δ, hδ, e0, e1, fun j s hs => e2 j s (abs_le.2 ⟨by linarith [hs.1, hδ.out], by linarith
      [hs.2]⟩),
    fun j s hs => e3 j s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2, hδ.out]⟩), e4⟩

/-- Near the rim the arcs run radially and are simple, so they have cores of any radius close
enough to the rim, with ends arbitrarily near theirs. -/
theorem exists_isCore {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {ρ₀ : ℝ} (hρ₀ : ρ₀ < r) :
    ∃ ρ a b, A.IsCore ρ a b ∧ ρ₀ < ρ ∧ ∀ j, a j < A.lo j + δ₀ ∧ A.hi j - δ₀ < b j := by
  obtain ⟨δ, hδ, hδδ₀, hlen, hneg, hpos, hsep⟩ := A.exists_endLength hδ₀
  set D := fun j => L.sqDist c (A.comp j) with hD
  have hcont : ∀ j, Continuous (D j) := fun j => L.continuous_sqDist c (A.comp j)
  -- the middle parts stay away from the rim
  have hmax : ∀ j, ∀ᶠ ρ in 𝓝[<] r, ∀ s ∈ Icc (A.lo j + δ) (A.hi j - δ), D j s < ρ ^ 2 := by
    intro j
    obtain ⟨s₀, hs₀, hle⟩ := (isCompact_Icc (a := A.lo j + δ) (b := A.hi j - δ)).exists_isMaxOn
      (nonempty_Icc.2 (by linarith [hlen j])) (hcont j).continuousOn
    have h0 : D j s₀ < r ^ 2 :=
      A.mem_open j s₀ ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    filter_upwards [nhdsWithin_le_nhds (s := Iio r)
      ((continuous_pow 2).continuousAt.eventually (lt_mem_nhds h0))] with ρ hρ s hs
    exact (hle hs).trans_lt hρ
  obtain ⟨ρ, hρm, ⟨hρ0, hρρ₀⟩, hρr⟩ : ∃ ρ,
      (∀ j, ∀ s ∈ Icc (A.lo j + δ) (A.hi j - δ), D j s < ρ ^ 2) ∧ (0 < ρ ∧ ρ₀ < ρ) ∧ ρ < r :=
    ((eventually_all.2 hmax).and
      ((Eventually.filter_mono nhdsWithin_le_nhds
        ((eventually_gt_nhds A.radius_pos).and (eventually_gt_nhds hρ₀))).and
        eventually_mem_nhdsWithin)).exists
  have hρ2 : ρ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hρr hρ0.le two_ne_zero
  have hanti : ∀ j, StrictAntiOn (D j) (Icc (A.lo j) (A.lo j + δ)) := fun j =>
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont j).continuousOn fun s hs => by
      rw [interior_Icc] at hs
      rw [(L.hasDerivAt_sqDist_self c _ s).deriv]
      linarith [hneg j s (Ioo_subset_Icc_self hs)]
  have hmono : ∀ j, StrictMonoOn (D j) (Icc (A.hi j - δ) (A.hi j)) := fun j =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont j).continuousOn fun s hs => by
      rw [interior_Icc] at hs
      rw [(L.hasDerivAt_sqDist_self c _ s).deriv]
      linarith [hpos j s (Ioo_subset_Icc_self hs)]
  have hmid : ∀ j s, s = A.lo j + δ ∨ s = A.hi j - δ → D j s < ρ ^ 2 := fun j s hs =>
    hρm j s (by rcases hs with rfl | rfl <;> constructor <;> linarith [hlen j])
  choose a ha hDa using fun j => intermediate_value_Ioo' (by linarith)
    (hcont j).continuousOn (show ρ ^ 2 ∈ Ioo (D j (A.lo j + δ)) (D j (A.lo j)) from
      ⟨hmid j _ (.inl rfl), by simpa [hD, A.sqDist_lo j] using hρ2⟩)
  choose b hb hDb using fun j => intermediate_value_Ioo (by linarith)
    (hcont j).continuousOn (show ρ ^ 2 ∈ Ioo (D j (A.hi j - δ)) (D j (A.hi j)) from
      ⟨hmid j _ (.inr rfl), by simpa [hD, A.sqDist_hi j] using hρ2⟩)
  have hiff : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), D j s < ρ ^ 2 ↔ s ∈ Ioo (a j) (b j) := by
    intro j s hs
    have hab : a j < b j := by linarith [(ha j).2, (hb j).1, hlen j]
    rcases le_or_gt s (A.lo j + δ) with h | h
    · rw [← hDa j, (hanti j).lt_iff_gt ⟨hs.1, h⟩ (Ioo_subset_Icc_self (ha j))]
      exact ⟨fun hlt => ⟨hlt, by linarith [(hb j).1, hlen j]⟩, fun h' => h'.1⟩
    rcases le_or_gt (A.hi j - δ) s with h' | h'
    · rw [← hDb j, (hmono j).lt_iff_lt ⟨h', hs.2⟩ (Ioo_subset_Icc_self (hb j))]
      exact ⟨fun hlt => ⟨by linarith [(ha j).2], hlt⟩, fun hh => hh.2⟩
    · exact ⟨fun _ => ⟨by linarith [(ha j).2], by linarith [(hb j).1]⟩,
        fun _ => hρm j s ⟨h.le, h'.le⟩⟩
  refine ⟨ρ, a, b, ⟨hρ0, hρr, fun j => (ha j).1, fun j => by linarith [(ha j).2, (hb j).1, hlen j],
    fun j => (hb j).2, hDa, hDb, fun j s hs => hneg j s ⟨hs.1, by linarith [hs.2, (ha j).2]⟩,
    fun j s hs => hpos j s ⟨by linarith [hs.1, (hb j).1], hs.2⟩, hiff,
    fun j j' s hs u hu heq hout => ?_⟩, hρρ₀,
    fun j => ⟨by linarith [(ha j).2], by linarith [(hb j).1]⟩⟩
  -- a parameter off the core is next to an end
  have near : ∀ j s, s ∈ Icc (A.lo j) (A.hi j) → s ∉ Ioo (a j) (b j) →
      ∃ e : Bool, |s - A.endParam (j, e)| ≤ δ ∧
        (if e then s ∈ Icc (A.hi j - δ) (A.hi j) else s ∈ Icc (A.lo j) (A.lo j + δ)) := by
    intro j s hs hn
    rcases not_and_or.1 hn with h | h
    · refine ⟨false, ?_, hs.1, by linarith [(ha j).2]⟩
      simp only [endParam, Bool.false_eq_true, if_false]
      exact abs_le.2 ⟨by linarith [hs.1], by linarith [(ha j).2]⟩
    · refine ⟨true, ?_, by linarith [(hb j).1], hs.2⟩
      simp only [endParam, if_true]
      exact abs_le.2 ⟨by linarith [(hb j).1], by linarith [hs.2]⟩
  have hDeq : D j s = D j' u := by simp only [hD, sqDist, heq]
  have hout' : u ∉ Ioo (a j') (b j') := fun h =>
    hout ((hiff j s hs).1 (hDeq ▸ (hiff j' u hu).2 h))
  obtain ⟨e, hse, hS⟩ := near j s hs hout
  obtain ⟨e', hue, hU⟩ := near j' u hu hout'
  by_cases hee : (j, e) = (j', e')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hee
    refine ⟨rfl, ?_⟩
    cases e
    · exact (hanti j).injOn hS hU hDeq
    · exact (hmono j).injOn hS hU hDeq
  · exact absurd heq (hsep _ _ hee s u hse hue)

end DescendingArcs

end Canon.Link

end
