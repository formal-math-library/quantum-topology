/-
The standard places of the ends of a tangle depend on their order alone.
-/
import Canon.Lemmas.RefinedNotions.BalancedTangle.Families
import Canon.Lemmas.RefinedNotions.BalancedTangle.Standard

/-!
# The standard places of the ends

If the values of `tilt θ` at the ends keep a distance `δ`, the map `slide` brings each end to the
place given by the number of ends before it in its disc. So it moves the tangle to a tangle, and the
places of the ends do not change as long as their order is kept.

## Main definitions and results

* `RefinedNotions.BalancedTangle.Fits`: the values of `tilt θ` keep the distance `δ`.
* `RefinedNotions.BalancedTangle.slide_end`: where the ends go.
* `RefinedNotions.BalancedTangle.moves_slide`: tangles are moved to tangles.
* `RefinedNotions.BalancedTangle.exists_fits`: suitable `θ` and `δ` exist for a whole family.
-/

open Set Metric Knot Filter Topology FurtherTheory.TangleClosure
open scoped ContDiff

noncomputable section

namespace RefinedNotions.BalancedTangle

variable {n c : ℕ}

/-- The values of `tilt θ` at the points of the family `e`, one height at a time, keep the distance
`δ` in the order of the points. -/
def Fits (e : Fin n × Bool → ℂ × ℝ) (θ δ : ℝ) : Prop :=
  ∀ k l, (e k).2 = (e l).2 → Precedes (e k).1 (e l).1 → δ ≤ tilt θ (e l).1 - tilt θ (e k).1

/-- The points of the family `e` at the height of `e k` that come before `e k`. -/
def before (e : Fin n × Bool → ℂ × ℝ) (k : Fin n × Bool) : Set (Fin n × Bool) :=
  {l | (e l).2 = (e k).2 ∧ Precedes (e l).1 (e k).1}

/-- The standard place of the end `e k`. -/
def place (e : Fin n × Bool → ℂ × ℝ) (k : Fin n × Bool) : ℝ := (before e k).ncard / (8 * (n + 1))

section Ends

variable {e : Fin n × Bool → ℂ × ℝ} {θ δ s : ℝ}

/-- The smoothed number of ends before an end is their number. -/
theorem rank_end (he : ∀ k, (e k).2 = 0 ∨ (e k).2 = 1) (hδ : 0 < δ) (hf : Fits e θ δ)
    (k : Fin n × Bool) : rank e θ δ (e k).2 (tilt θ (e k).1) = place e k := by
  classical
  have key : ∀ l, ((1 - (e l).2) * (1 - (e k).2) + (e l).2 * (e k).2) *
      Real.smoothTransition ((tilt θ (e k).1 - tilt θ (e l).1) / δ) =
        if l ∈ before e k then 1 else 0 := fun l => by
    have hw : (1 - (e l).2) * (1 - (e k).2) + (e l).2 * (e k).2 =
        if (e l).2 = (e k).2 then 1 else 0 := by
      rcases he l with h | h <;> rcases he k with h' | h' <;> simp [h, h']
    rw [hw]
    split_ifs with h1 h2 h2
    · rw [one_mul, Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (hf l k h1 h2.2))]
    · rw [one_mul]
      refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hδ.le)
      by_cases h3 : (e l).1 = (e k).1
      · rw [h3, sub_self]
      · linarith [hf k l h1.symm ((precedes_or_precedes h3).resolve_left fun h => h2 ⟨h1, h⟩)]
    · exact absurd h2.1 h1
    · exact zero_mul _
  rw [rank, place, Finset.sum_congr rfl fun l _ => key l, Finset.sum_boole,
    Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_subtype]

/-- **Where the ends go.** -/
theorem slide_end (he : ∀ k, (e k).2 = 0 ∨ (e k).2 = 1) (hδ : 0 < δ) (hf : Fits e θ δ) (s : ℝ)
    (k : Fin n × Bool) : slide e θ δ s (e k) = (1 - s) * (e k).1 + s * place e k := by
  have hm : (e k).2 * (1 - (e k).2) = 0 := by rcases he k with h | h <;> simp [h]
  refine Complex.ext ?_ ?_
  · rw [slide_re, slideRe, hm, rank_end he hδ hf]
    simp
  · rw [slide_im, slideIm, hm]
    simp

/-- Different ends of one disc have different places. -/
theorem place_inj {k l : Fin n × Bool} (h2 : (e k).2 = (e l).2) (h : place e k = place e l) :
    e k = e l := by
  have hn : (8 * (n + 1) : ℝ) ≠ 0 := by positivity
  have hc : (before e k).ncard = (before e l).ncard := by
    exact_mod_cast (div_left_inj' hn).1 h
  have key : ∀ {k l}, (e k).2 = (e l).2 → Precedes (e k).1 (e l).1 →
      (before e k).ncard < (before e l).ncard := fun {k l} h2 h =>
    Set.ncard_lt_ncard ⟨fun j hj => ⟨hj.1.trans h2, hj.2.trans h⟩,
      fun hs => not_precedes_self _ (hs (show k ∈ before e l from ⟨h2, h⟩)).2⟩ (Set.toFinite _)
  refine Prod.ext (by_contra fun hne => ?_) h2
  rcases precedes_or_precedes hne with h' | h'
  exacts [(key h2 h').ne hc, (key h2.symm h').ne hc.symm]

end Ends

/-- The points of a tangle lie in the open disc, at heights between `0` and `1`. -/
theorem norm_lt_of_mem (T : BalancedTangle n c) {p : ℂ × ℝ} (hp : p ∈ T.carrier) :
    ‖p.1‖ < 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  rcases mem_openCylinder_or T hp with h | h
  · exact ⟨mem_ball_zero_iff.1 h.1, Ioo_subset_Icc_self h.2⟩
  · refine ⟨mem_ball_zero_iff.1 h.1, ?_⟩
    rcases h.2 with h | h <;> rw [h] <;> simp

/-- **The map moves tangles to tangles**, if its ends are those of the tangle. -/
theorem moves_slide {T : BalancedTangle n c} {e : Fin n × Bool → ℂ × ℝ}
    (hT : range e = range (endPoint T)) {θ δ s : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hf : Fits e θ δ) : Moves T (slide e θ δ s) := by
  have he : ∀ k, (e k).2 = 0 ∨ (e k).2 = 1 := fun k => by
    obtain ⟨l, hl⟩ := hT.subset ⟨k, rfl⟩
    exact hl ▸ (endPoint_mem T l).2
  refine ⟨contDiff_slide (e := fun k _ => e k) (fun _ => contDiff_const) contDiff_const
    contDiff_const (fun _ => hδ.ne') contDiff_const contDiff_id,
    fun p hp => norm_slide_lt he hθ hs (norm_lt_of_mem T hp).1 (norm_lt_of_mem T hp).2,
    fun p hp q hq h2 h => ?_, fun p hp v hv => fderiv_slide_ne he hδ hs hp.2 hv⟩
  by_cases h1 : s < 1 ∨ p.2 ∈ Ioo (0 : ℝ) 1
  · exact slide_inj he hδ hs (norm_lt_of_mem T hp).2 h1 h2 h
  · rw [not_or] at h1
    obtain rfl : s = 1 := le_antisymm hs.2 (not_lt.1 h1.1)
    have hp2 : p.2 = 0 ∨ p.2 = 1 := ((mem_openCylinder_or T hp).resolve_left fun h => h1.2 h.2).2
    obtain ⟨k', hk'⟩ := (mem_carrier_iff_endPoint T hp2).1 hp
    obtain ⟨l', hl'⟩ := (mem_carrier_iff_endPoint T (h2 ▸ hp2)).1 hq
    obtain ⟨k, rfl⟩ := hT.superset ⟨k', hk'⟩
    obtain ⟨l, rfl⟩ := hT.superset ⟨l', hl'⟩
    rw [slide_end he hδ hf, slide_end he hδ hf] at h
    exact place_inj h2 (by simpa using h)

/-- If the difference of two moving points keeps its sign in the order of the plane, so do the
values of `tilt θ` for small positive `θ`. -/
theorem eventually_tilt_pos {D : ℝ → ℂ} (hD : Continuous D)
    (h : ∀ u, 0 < (D u).re ∨ (D u).re = 0 ∧ 0 < (D u).im) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, 0 < tilt θ (D u) := by
  have hre : Continuous fun q : ℝ × ℝ => (D q.2).re :=
    Complex.continuous_re.comp (hD.comp continuous_snd)
  have him : Continuous fun q : ℝ × ℝ => (D q.2).im :=
    Complex.continuous_im.comp (hD.comp continuous_snd)
  have hc : Continuous fun q : ℝ × ℝ => tilt q.1 (D q.2) := hre.add (continuous_fst.mul him)
  have key : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, 0 < θ → 0 < tilt θ (D u) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun θ u => 0 < θ → 0 < tilt θ (D u)) fun u _ => ?_
    rcases h u with h0 | ⟨-, h0⟩
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 0 < tilt 0 (D u) by
        simpa [tilt] using h0))] with q hq _ using hq
    · filter_upwards [him.continuousAt.eventually (lt_mem_nhds h0)] with q hq hθ
      have hre : 0 ≤ (D q.2).re := (h q.2).elim le_of_lt fun h => h.1.ge
      exact add_pos_of_nonneg_of_pos hre (mul_pos hθ hq)
  filter_upwards [nhdsWithin_le_nhds key, self_mem_nhdsWithin] with θ hθ h0 u hu using hθ u hu h0

section Family

variable {F : ℝ → BalancedTangle n c}

/-- The ends of a smooth family of tangles move smoothly. -/
theorem contDiff_endPoint (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (k : Fin n × Bool) : ContDiff ℝ ∞ fun u => endPoint (F u) k :=
  (hF k.1).comp (contDiff_id.prodMk contDiff_const)

/-- Ends that keep their order keep it in terms of `endPoint`. -/
theorem precedes_endPoint (hk : BalancedTangle.KeepsEndOrder F) (u v : ℝ) {k l : Fin n × Bool}
    (h2 : (endPoint (F u) k).2 = (endPoint (F u) l).2)
    (h : Precedes (endPoint (F u) k).1 (endPoint (F u) l).1) :
    Precedes (endPoint (F v) k).1 (endPoint (F v) l).1 :=
  hk u v k.1 l.1 _ (by cases k.2 <;> simp) _ (by cases l.2 <;> simp) h2 h

/-- **Suitable `θ` and `δ` exist** for a family of tangles whose ends keep their order. -/
theorem exists_fits (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (hk : BalancedTangle.KeepsEndOrder F) :
    ∃ θ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, Fits (endPoint (F u)) θ δ := by
  have hsub : ∀ θ z w, tilt θ z - tilt θ w = tilt θ (z - w) := fun θ z w => by simp [tilt]; ring
  have hD : ∀ k l, Continuous fun u => (endPoint (F u) l).1 - (endPoint (F u) k).1 := fun k l =>
    (continuous_fst.comp (contDiff_endPoint hF l).continuous).sub
      (continuous_fst.comp (contDiff_endPoint hF k).continuous)
  have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ k l, (endPoint (F 0) k).2 = (endPoint (F 0) l).2 →
      Precedes (endPoint (F 0) k).1 (endPoint (F 0) l).1 →
        ∀ u ∈ Icc (0 : ℝ) 1, 0 < tilt θ ((endPoint (F u) l).1 - (endPoint (F u) k).1) := by
    refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
    by_cases h : (endPoint (F 0) k).2 = (endPoint (F 0) l).2 ∧
      Precedes (endPoint (F 0) k).1 (endPoint (F 0) l).1
    · filter_upwards [eventually_tilt_pos (hD k l) fun u => by
        rcases precedes_endPoint hk 0 u h.1 h.2 with h | ⟨h, h'⟩
        exacts [Or.inl (sub_pos.2 h), Or.inr ⟨sub_eq_zero.2 h.symm, sub_pos.2 h'⟩]]
        with θ hθ _ _ using hθ
    · exact .of_forall fun θ h2 h' => absurd ⟨h2, h'⟩ h
  have hle : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  obtain ⟨θ, hθ, h0 : 0 < θ, hθ1⟩ := (h1.and (eventually_mem_nhdsWithin.and hle)).exists
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k l, (endPoint (F 0) k).2 = (endPoint (F 0) l).2 →
      Precedes (endPoint (F 0) k).1 (endPoint (F 0) l).1 →
        ∀ u ∈ Icc (0 : ℝ) 1, δ ≤ tilt θ ((endPoint (F u) l).1 - (endPoint (F u) k).1) := by
    refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
    by_cases h : (endPoint (F 0) k).2 = (endPoint (F 0) l).2 ∧
      Precedes (endPoint (F 0) k).1 (endPoint (F 0) l).1
    · have hc : Continuous fun u => tilt θ ((endPoint (F u) l).1 - (endPoint (F u) k).1) :=
        (Complex.continuous_re.comp (hD k l)).add
          (continuous_const.mul (Complex.continuous_im.comp (hD k l)))
      obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
        hc.continuousOn
      filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds (hθ k l h.1 h.2 v hv))]
        with δ hδ _ _ u hu using hδ.trans (hmin hu)
    · exact .of_forall fun δ h2 h' => absurd ⟨h2, h'⟩ h
  obtain ⟨δ, hδ, hδ0⟩ := (h2.and eventually_mem_nhdsWithin).exists
  refine ⟨θ, ⟨h0.le, hθ1⟩, δ, hδ0, fun u hu k l h h' => ?_⟩
  rw [hsub]
  exact hδ k l (by rw [height_endPoint_eq hF 0 u, h, height_endPoint_eq hF 0 u])
    (precedes_endPoint hk u 0 h h') u hu

/-- The standard places of the ends do not change while the ends keep their order. -/
theorem place_eq (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (hk : BalancedTangle.KeepsEndOrder F) (u v : ℝ) (k : Fin n × Bool) :
    place (endPoint (F u)) k = place (endPoint (F v)) k := by
  have key : ∀ u v, before (endPoint (F u)) k ⊆ before (endPoint (F v)) k := fun u v l hl =>
    ⟨by rw [height_endPoint_eq hF v u, hl.1, height_endPoint_eq hF v u],
      precedes_endPoint hk u v hl.1 hl.2⟩
  rw [place, place, (key u v).antisymm (key v u)]

end Family

end RefinedNotions.BalancedTangle
