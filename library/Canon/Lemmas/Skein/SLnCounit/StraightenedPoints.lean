/-
The framed points of straightened readings.
-/
import Canon.Lemmas.Skein.SLnCounit.Straightened

/-!
# The framed points of a straightened reading

A straightened reading has the framed points of the reading away from the margins at the ends;
in the margins it stays near the ends and depends only on the germs there, and it does not move
straight germs.

## Main definitions

* `Skein.SLnCounit.Reading.IsMargin`: margins small for given neighbourhoods of the ends.

## Main results

* `Skein.SLnCounit.Reading.IsMargin.framedPoints_cases`: the two kinds of framed points.
* `Skein.SLnCounit.Reading.IsMargin.mem_framedPoints`: points away from the margins stay.
-/

open Set Filter Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N : Net n}

namespace Reading

/-- **The margin `δ` is small for the sets `U` at the ends**: there the reading and the straightened
drawing stay in the sets and the field has its value at the end. -/
structure IsMargin (γ : Reading N) (H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (h : Fin N.edges → ℝ → ℝ × ℝ × ℝ) (τ δ : ℝ)
    (U : Fin N.edges × Bool → Set (ℝ × ℝ × ℝ)) : Prop where
  /-- The margin is positive. -/
  pos : 0 < δ
  /-- The margins at the two ends of an edge are apart. -/
  le : δ ≤ 1 / 8
  /-- In the margins everything is near the ends. -/
  zone : ∀ x : Fin N.edges × Bool, ∀ u ∈ Icc 0 (2 * δ),
    γ.edge x.1 (intoTime x.2 u) ∈ U x ∧
      (γ.straightened H h τ δ).edge x.1 (intoTime x.2 u) ∈ U x ∧
      H (γ.edge x.1 (intoTime x.2 u)) = H (γ.pos x)

variable {γ : Reading N} {H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {h : Fin N.edges → ℝ → ℝ × ℝ × ℝ}
  {τ δ : ℝ} {U : Fin N.edges × Bool → Set (ℝ × ℝ × ℝ)}

/-- Small margins are small for given neighbourhoods. -/
theorem eventually_isMargin (hγ : γ.IsWeb) (hhγ : ∀ j, EqOn (h j) (γ.edge j) (Icc 0 1))
    (hU : ∀ x, U x ∈ 𝓝 (γ.pos x)) (hH : ∀ x, ∀ᶠ q in 𝓝 (γ.pos x), H q = H (γ.pos x)) (τ : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), γ.IsMargin H h τ δ U := by
  have key : ∀ x, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc 0 (2 * δ),
      γ.edge x.1 (intoTime x.2 u) ∈ U x ∧
        (γ.straightened H h τ δ).edge x.1 (intoTime x.2 u) ∈ U x ∧
        H (γ.edge x.1 (intoTime x.2 u)) = H (γ.pos x) := by
    intro x
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU x) (hH x))
    have hγc : ∀ᶠ u in 𝓝[Icc 0 1] 0, γ.edge x.1 (intoTime x.2 u) ∈ Metric.ball (γ.pos x) r := by
      have hc : ContinuousWithinAt (fun u => γ.edge x.1 (intoTime x.2 u)) (Icc 0 1) 0 :=
        ((hγ.edge_continuousOn x.1).comp (by unfold intoTime; fun_prop)
          fun _ => intoTime_mem_Icc x.2) 0 ⟨le_rfl, zero_le_one⟩
      have hc' := hc.tendsto
      rw [intoTime_zero] at hc'
      exact hc'.eventually_mem (Metric.ball_mem_nhds _ hr)
    have hl : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0,
        γ.pos x + (u : ℝ) • γ.endTilt τ x ∈ Metric.ball (γ.pos x) r :=
      (((by fun_prop : Continuous fun u : ℝ => γ.pos x + u • γ.endTilt τ x).continuousAt).eventually
        (Metric.isOpen_ball.mem_nhds (by simpa using hr))).filter_mono nhdsWithin_le_nhds
    obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hγc.and hl))
    filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos he) (show (0 : ℝ) < 1 / 8 by norm_num))]
      with δ hδ u hu
    have hδe : δ < e / 2 := hδ.2.trans_le (min_le_left _ _)
    have hδ8 : δ < 1 / 8 := hδ.2.trans_le (min_le_right _ _)
    obtain ⟨h1, h2⟩ := hb (y := u)
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2])
      ⟨hu.1, by linarith [hu.2]⟩
    refine ⟨(hball h1).1, ?_, (hball h1).2⟩
    refine (hball ?_).1
    rw [(straightened_intoTime hδ.1 x (by linarith [hu.2])).1,
      hhγ x.1 (intoTime_mem_Icc x.2 ⟨hu.1, by linarith [hu.2]⟩)]
    exact convex_ball _ _ h1 h2 (smoothStep_nonneg _ _ _)
      (sub_nonneg.2 (smoothStep_le_one _ _ _)) (add_sub_cancel _ _)
  filter_upwards [eventually_all.2 key, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)]
    with δ hδ hδ'
  exact ⟨hδ'.1, hδ'.2.le, hδ⟩

namespace IsMargin

variable (hm : γ.IsMargin H h τ δ U)
include hm

/-- The straight piece has the field at the end as framing. -/
theorem edgeFraming_eq (x : Fin N.edges × Bool) {u : ℝ} (hu : u ∈ Icc 0 (2 * δ)) :
    (γ.straightened H h τ δ).edgeFraming x.1 (intoTime x.2 u) = H (γ.pos x) := by
  rw [(straightened_intoTime hm.pos x (by linarith [hu.2, hm.le])).2, (hm.zone x u hu).2.2,
    ← add_smul, add_sub_cancel, one_smul]

omit hm in
/-- The times outside both margins form a neighbourhood of a time beyond them. -/
theorem eventually_le_inward {s : ℝ} (hs : ∀ b, 2 * δ < inward b s) :
    ∀ᶠ t in 𝓝 s, ∀ b, 2 * δ ≤ inward b t :=
  eventually_all.2 fun b =>
    ((hasDerivAt_inward b s).continuousAt.eventually (eventually_gt_nhds (hs b))).mono
      fun _ ht => ht.le

variable (hγ : γ.IsWeb) (hhγ : ∀ j, EqOn (h j) (γ.edge j) (Icc 0 1))
  (hfl : ∀ i t, γ.loopFraming i t = H (γ.loop i t))
  (hfe : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ.edgeFraming j t = H (γ.edge j t))
include hγ hhγ

/-- Outside the margins the straightened edge is the edge, with its velocity. -/
theorem edge_eq {j : Fin N.edges} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : ∀ b, 2 * δ < inward b s) :
    (γ.straightened H h τ δ).edge j s = γ.edge j s ∧
      deriv ((γ.straightened H h τ δ).edge j) s = γ.edgeVel j s ∧
      (γ.straightened H h τ δ).edgeFraming j s = H (γ.edge j s) := by
  obtain ⟨e1, e2⟩ := straightened_of_inward (γ := γ) (H := H) (h := h) (τ := τ) hm.pos j
    fun b => (hs' b).le
  refine ⟨e1.trans (hhγ j hs), ?_, e2⟩
  have h0 := hs' false
  have h1 := hs' true
  simp only [inward_false, inward_true] at h0 h1
  have hev : (γ.straightened H h τ δ).edge j =ᶠ[𝓝 s] γ.edge j := by
    filter_upwards [eventually_le_inward hs', Icc_mem_nhds (by linarith [hm.pos] : (0 : ℝ) < s)
      (by linarith [hm.pos] : s < 1)] with t ht htI
    exact (straightened_of_inward hm.pos j ht).1.trans (hhγ j htI)
  rw [hev.deriv_eq]
  exact ((hγ.edge_hasDeriv j s hs).hasDerivAt
    (Icc_mem_nhds (by linarith [hm.pos]) (by linarith [hm.pos]))).deriv

include hfl hfe

/-- **A framed point of the straightened drawing is one of the reading away from the margins or
one in a margin.** -/
theorem framedPoints_cases {z}
    (hz : z ∈ (γ.straightened H h τ δ).reading.framedPoints) :
    (z ∈ γ.framedPoints ∧ ∀ x : Fin N.edges × Bool, ∀ u ∈ Icc 0 (2 * δ),
        z.1 ≠ γ.edge x.1 (intoTime x.2 u)) ∨
      ∃ x : Fin N.edges × Bool, ∃ u ∈ Icc 0 (2 * δ),
        z.1 = (γ.straightened H h τ δ).edge x.1 (intoTime x.2 u) ∧
        SameFrame (deriv ((γ.straightened H h τ δ).edge x.1) (intoTime x.2 u)) (H (γ.pos x))
          z.2.1 z.2.2 := by
  have hI : ∀ x : Fin N.edges × Bool, ∀ u ∈ Icc 0 (2 * δ), intoTime x.2 u ∈ Icc (0 : ℝ) 1 :=
    fun x u hu => intoTime_mem_Icc _ ⟨hu.1, by linarith [hu.2, hm.le]⟩
  rcases hz with hz | hz <;> obtain ⟨j, s, hs, hp, hf⟩ := mem_iUnion.1 hz
  · refine Or.inl ⟨?_, fun x u hu e => hγ.loop_edge j x.1 s hs _ (hI x u hu)
      (hp.symm.trans e)⟩
    refine Or.inl (mem_iUnion.2 ⟨j, s, hs, hp, ?_⟩)
    rw [hfl, ← (hγ.loop_hasDeriv j s).deriv]
    exact hf
  · by_cases hzone : ∀ b, 2 * δ < inward b s
    · obtain ⟨e1, e2, e3⟩ := hm.edge_eq hγ hhγ hs hzone
      dsimp only [Drawing.reading] at hp hf
      rw [e1] at hp
      rw [e2, e3, ← hfe j s hs] at hf
      refine Or.inl ⟨Or.inr (mem_iUnion.2 ⟨j, s, hs, hp, hf⟩), fun x u hu e => ?_⟩
      rcases hγ.edge_injective j x.1 s hs _ (hI x u hu) (hp.symm.trans e) with
        ⟨-, hsu⟩ | ⟨b, b', -, hb, -, -, -⟩
      · have := hzone x.2
        rw [hsu, inward_intoTime] at this
        linarith [hu.2]
      · have := hzone b
        simp [hb, inward] at this
        linarith [hm.pos]
    · push Not at hzone
      obtain ⟨b, hb⟩ := hzone
      have hu0 : 0 ≤ inward b s := by rw [inward_eq_abs b hs]; exact abs_nonneg _
      refine Or.inr ⟨(j, b), inward b s, ⟨hu0, hb⟩, by rw [intoTime_inward]; exact hp, ?_⟩
      rw [intoTime_inward, ← hm.edgeFraming_eq (j, b) ⟨hu0, hb⟩, intoTime_inward]
      exact hf

/-- **Away from the margins the framed points of the reading stay.** -/
theorem mem_framedPoints {z} (hz : z ∈ γ.framedPoints)
    (hout : ∀ x : Fin N.edges × Bool, ∀ u ∈ Icc 0 (2 * δ),
      z.1 ≠ γ.edge x.1 (intoTime x.2 u)) :
    z ∈ (γ.straightened H h τ δ).reading.framedPoints := by
  rcases hz with hz | hz <;> obtain ⟨j, s, hs, hp, hf⟩ := mem_iUnion.1 hz
  · refine Or.inl (mem_iUnion.2 ⟨j, s, hs, hp, ?_⟩)
    show SameFrame (deriv (γ.loop j) s) (H (γ.loop j s)) _ _
    rw [(hγ.loop_hasDeriv j s).deriv, ← hfl]
    exact hf
  · have hzone : ∀ b, 2 * δ < inward b s := fun b => not_le.1 fun hb => hout (j, b) (inward b s)
      ⟨by rw [inward_eq_abs b hs]; exact abs_nonneg _, hb⟩ (by rw [intoTime_inward]; exact hp)
    obtain ⟨e1, e2, e3⟩ := hm.edge_eq hγ hhγ hs hzone
    refine Or.inr (mem_iUnion.2 ⟨j, s, hs, ?_, ?_⟩)
    · exact hp.trans e1.symm
    · show SameFrame (deriv ((γ.straightened H h τ δ).edge j) s)
        ((γ.straightened H h τ δ).edgeFraming j s) _ _
      rw [e2, e3, ← hfe j s hs]
      exact hf

end IsMargin

/-! ### Common germs -/

/-- **The straightened drawings of equal germs are equal near the ends.** -/
theorem straightened_germ_eq {N' : Net n} {γ' : Reading N'} {H' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {h' : Fin N'.edges → ℝ → ℝ × ℝ × ℝ} {x : Fin N.edges × Bool} {y : Fin N'.edges × Bool}
    (hδ : 0 < δ) (hhγ : ∀ j, EqOn (h j) (γ.edge j) (Icc 0 1))
    (hhγ' : ∀ j, EqOn (h' j) (γ'.edge j) (Icc 0 1)) (hside : y.2 = x.2)
    (hpos : γ'.pos y = γ.pos x) (htilt : γ'.endTilt τ y = γ.endTilt τ x) {ε : ℝ}
    (hε : ε ≤ 1 - 2 * δ) (hgerm : ∀ u, 0 ≤ u → u < ε →
      γ'.edge y.1 (intoTime y.2 u) = γ.edge x.1 (intoTime x.2 u)) {u : ℝ} (hu : u < ε) :
    (γ'.straightened H' h' τ δ).edge y.1 (intoTime y.2 u) =
        (γ.straightened H h τ δ).edge x.1 (intoTime x.2 u) ∧
      deriv ((γ'.straightened H' h' τ δ).edge y.1) (intoTime y.2 u) =
        deriv ((γ.straightened H h τ δ).edge x.1) (intoTime x.2 u) := by
  have key : ∀ w < ε, (γ'.straightened H' h' τ δ).edge y.1 (intoTime y.2 w) =
      (γ.straightened H h τ δ).edge x.1 (intoTime x.2 w) := by
    intro w hw
    rw [(straightened_intoTime hδ y (by linarith)).1, (straightened_intoTime hδ x (by linarith)).1,
      hpos, htilt]
    rcases lt_or_ge w 0 with h0 | h0
    · simp [smoothStep_of_le (show δ < 2 * δ by linarith) (show w ≤ δ by linarith)]
    · have hw1 : w ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
      rw [hhγ' y.1 (intoTime_mem_Icc y.2 hw1), hgerm w h0 hw,
        hhγ x.1 (intoTime_mem_Icc x.2 hw1)]
  refine ⟨key u hu, ?_⟩
  have hev : (fun s => (γ'.straightened H' h' τ δ).edge y.1 s) =ᶠ[𝓝 (intoTime x.2 u)]
      fun s => (γ.straightened H h τ δ).edge x.1 s := by
    filter_upwards [((hasDerivAt_inward x.2 (intoTime x.2 u)).continuousAt).eventually
      (eventually_lt_nhds
        (show inward x.2 (intoTime x.2 u) < ε by rwa [inward_intoTime]))] with s hs
    have := key _ hs
    rwa [hside, intoTime_inward] at this
  rw [hside]
  exact hev.deriv_eq

/-- The straightened drawing does not move a straight germ. -/
theorem straightened_line (hγ : γ.IsWeb) (hhγ : ∀ j, EqOn (h j) (γ.edge j) (Icc 0 1))
    (hδ : 0 < δ) {x : Fin N.edges × Bool} (htilt : γ.endTilt τ x = γ.endDir x) {ε : ℝ}
    (hε : ε ≤ 1 - 2 * δ)
    (hline : ∀ u, 0 ≤ u → u < ε → γ.edge x.1 (intoTime x.2 u) = γ.pos x + u • γ.endDir x)
    {u : ℝ} (hu0 : 0 ≤ u) (hu : u < ε) :
    (γ.straightened H h τ δ).edge x.1 (intoTime x.2 u) = γ.edge x.1 (intoTime x.2 u) ∧
      deriv ((γ.straightened H h τ δ).edge x.1) (intoTime x.2 u) =
        γ.edgeVel x.1 (intoTime x.2 u) := by
  have key : ∀ w < ε, (γ.straightened H h τ δ).edge x.1 (intoTime x.2 w) =
      γ.pos x + w • γ.endDir x := by
    intro w hw
    rw [(straightened_intoTime hδ x (by linarith)).1, htilt]
    rcases lt_or_ge w 0 with h0 | h0
    · simp [smoothStep_of_le (show δ < 2 * δ by linarith) (show w ≤ δ by linarith)]
    · rw [hhγ x.1 (intoTime_mem_Icc x.2 ⟨h0, by linarith⟩), hline w h0 hw, ← add_smul,
        add_sub_cancel, one_smul]
  refine ⟨(key u hu).trans (hline u hu0 hu).symm, ?_⟩
  set g : ℝ → ℝ × ℝ × ℝ := fun s => γ.pos x + inward x.2 s • γ.endDir x
  have hg : HasDerivAt g ((-outward x.2) • γ.endDir x) (intoTime x.2 u) :=
    ((hasDerivAt_inward x.2 _).smul_const _).const_add _
  have hev : (γ.straightened H h τ δ).edge x.1 =ᶠ[𝓝 (intoTime x.2 u)] g := by
    filter_upwards [((hasDerivAt_inward x.2 (intoTime x.2 u)).continuousAt).eventually
      (eventually_lt_nhds
        (show inward x.2 (intoTime x.2 u) < ε by rwa [inward_intoTime]))] with s hs
    have := key _ hs
    rwa [intoTime_inward] at this
  rw [hev.deriv_eq, hg.deriv]
  have hI : intoTime x.2 u ∈ Icc (0 : ℝ) 1 := intoTime_mem_Icc x.2 ⟨hu0, by linarith⟩
  refine (uniqueDiffOn_Icc zero_lt_one _ hI).eq_deriv _ (hg.hasDerivWithinAt.congr_of_eventuallyEq
    ?_ ?_) (hγ.edge_hasDeriv x.1 _ hI)
  · filter_upwards [((hasDerivAt_inward x.2 (intoTime x.2 u)).continuousAt).continuousWithinAt
      |>.tendsto.eventually (eventually_lt_nhds
        (show inward x.2 (intoTime x.2 u) < ε by rwa [inward_intoTime])), self_mem_nhdsWithin]
      with s hs hsI
    have := hline _ (by rw [inward_eq_abs x.2 hsI]; exact abs_nonneg _) hs
    rwa [intoTime_inward] at this
  · show γ.edge x.1 _ = γ.pos x + _
    rw [inward_intoTime]
    exact hline u hu0 hu

end Reading

end Skein.SLnCounit

end
