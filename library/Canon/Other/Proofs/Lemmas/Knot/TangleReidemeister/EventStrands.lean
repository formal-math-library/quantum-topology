import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.EventWindows

/-!
# The strands in the disc round an event

Members near the time of an event are equivalent to tangles that agree outside the disc round the
event and have there the crossings that the members have in the windows.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon.Tangle.Motion

variable {n m : ℕ} {T : Tangle n m} {k : ℕ} {H : T.Motion} {τ₀ : ℝ}
  {a : Fin k → T.Component × ℝ} {w : ℝ}

variable (H) in
/-- The strands `σ` of the tangle with the curves `γ` cross as the branches of the member at `τ`
do in the windows, with the same points over. -/
def Carries (τ : ℝ) (a : Fin k → T.Component × ℝ) (w : ℝ)
    (σ : Fin k → T.Component × ℝ × ℝ) (γ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3))
    (hγ : T.Admits γ) : Prop :=
  ∀ i j, (T.withCurves γ hγ).strandCrossings σ i j = H.windowCrossings τ a w i j ∧
    ((∀ p ∈ H.windowCrossings τ a w i j,
        H.curve (a i).1 (τ, p.1) 1 < H.curve (a j).1 (τ, p.2) 1) →
      (T.withCurves γ hγ).StrandOver σ i j)

/-- Near the time of the event two generic members are equivalent to tangles that agree outside
the disc and carry their crossings. -/
theorem IsWindowAt.exists_strands [NeZero k] (h : H.IsWindowAt τ₀ a w) :
    ∃ σ : Fin k → T.Component × ℝ × ℝ, ∀ᶠ q : ℝ × ℝ in 𝓝 (τ₀, τ₀),
      ∀ (hu : q.1 ∈ Icc (0 : ℝ) 1) (hv : q.2 ∈ Icc (0 : ℝ) 1),
      (H.member hu).IsGeneric → (H.member hv).IsGeneric →
      ∃ (γ γ' : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : T.Admits γ)
        (hγ' : T.Admits γ'),
        (T.withCurves γ hγ).IsGeneric ∧ (T.withCurves γ' hγ').IsGeneric ∧
        (T.withCurves γ hγ).ReidemeisterEquiv (H.member hu) ∧
        (T.withCurves γ' hγ').ReidemeisterEquiv (H.member hv) ∧
        (T.withCurves γ hγ).AgreeOutsideDisc (T.withCurves γ' hγ') σ σ ∧
        (T.withCurves γ' hγ').AgreeOutsideDisc (T.withCurves γ hγ) σ σ ∧
        (∀ l, γ (σ l).1 (σ l).2.1 = γ' (σ l).1 (σ l).2.1) ∧
        H.Carries q.1 a w σ γ hγ ∧ H.Carries q.2 a w σ γ' hγ' := by
  obtain ⟨r, L, U, hr, hLU, hrim, hins, hout⟩ := h.exists_disc
  obtain ⟨z, hzdef⟩ : ∃ z, z = H.plane (a 0).1 (τ₀, (a 0).2) := ⟨_, rfl⟩
  have hz : ∀ l, H.plane (a l).1 (τ₀, (a l).2) = z := fun l =>
    (h.event.meets l 0).trans hzdef.symm
  simp only [hz] at hrim hins hout
  obtain ⟨ε, hε, hεw, hεLU⟩ : ∃ ε > 0, ε ≤ w ∧ ∀ l, L l + ε < (a l).2 ∧ (a l).2 + ε < U l := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ w ∧ ∀ l, L l + ε < (a l).2 ∧ (a l).2 + ε < U l :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds h.pos)).and
        (eventually_all.2 fun l => by
          filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 (hLU l).2.1) (sub_pos.2 (hLU l).2.2.1))]
            with ε hε
          obtain ⟨h₁, h₂⟩ := lt_min_iff.1 hε.2
          exact ⟨by linarith, by linarith⟩)
    obtain ⟨ε, hε, hε₀⟩ :=
      (hev.and (eventually_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0)).exists
    exact ⟨ε, hε₀, hε⟩
  have hε4 : ε ≤ 1 / 4 := by linarith [h.lt]
  have hnear : ∀ l x, x ∈ Icc (L l) (U l) → |x - (a l).2| ≤ w := fun l x hx =>
    abs_le.2 ⟨by linarith [hx.1, (hLU l).1], by linarith [hx.2, (hLU l).2.2.2]⟩
  refine ⟨fun l => ((a l).1, L l, U l), ?_⟩
  set σ : Fin k → T.Component × ℝ × ℝ := fun l => ((a l).1, L l, U l) with hσ
  -- inside the smaller windows the blended curves stay in the disc
  have hinside : ∀ᶠ τ in 𝓝 τ₀, ∀ l, ∀ x ∈ Icc ((a l).2 - ε) ((a l).2 + ε),
      sqDist z (frontProjection (H.blend τ₀ a ε (τ, 0) (a l).1 x)) < r ^ 2 := by
    refine eventually_all.2 fun l => isCompact_Icc.eventually_forall_of_forall_eventually
      fun x hx => ?_
    have hc : Continuous fun p : ℝ × ℝ =>
        sqDist z (frontProjection (H.blend τ₀ a ε (p.1, 0) (a l).1 p.2)) :=
      (continuous_sqDist z).comp (frontProjection.continuous.comp
        ((H.contDiff_blend τ₀ a hε hε4 (a l).1).continuous.comp
          (f := fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), p.2)) (by fun_prop)))
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    show sqDist z (frontProjection (H.blend τ₀ a ε (τ₀, 0) (a l).1 x)) < r ^ 2
    rw [H.blend_self]
    rcases (hεLU l) with ⟨h₁, h₂⟩
    by_cases hx' : x ∈ Ioo (L l) (U l)
    · exact (hins l).2.2 x hx'
    · exact absurd ⟨by linarith [hx.1, h₁], by linarith [hx.2, h₂]⟩ hx'
  -- the data of one member
  have hone : ∀ᶠ τ in 𝓝 τ₀, ∀ hu : τ ∈ Icc (0 : ℝ) 1, (H.member hu).IsGeneric →
      ∃ hγ : T.Admits (H.blend τ₀ a ε (τ, 0)),
        (T.withCurves _ hγ).IsGeneric ∧
        (T.withCurves _ hγ).ReidemeisterEquiv (H.member hu) ∧
        (T.withCurves _ hγ).IsStrandSystem z r σ ∧
        (∀ p : EuclideanSpace ℝ (Fin 3), r ^ 2 ≤ discSq z (p 0, p 2) →
          (p ∈ (T.withCurves _ hγ).image ↔ p ∈ (H.member h.mem_Icc).image)) ∧
        (∀ l, H.blend τ₀ a ε (τ, 0) (a l).1 (L l) = H.curve (a l).1 (τ₀, L l) ∧
          H.blend τ₀ a ε (τ, 0) (a l).1 (U l) = H.curve (a l).1 (τ₀, U l)) ∧
        H.Carries τ a w σ _ hγ := by
    filter_upwards [h.eventually_blend hε hε4, h.eventually_near hε hε4 (half_pos hε),
      hinside] with τ hbl hcr hin hu hg
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    obtain ⟨hA, -⟩ := hbl.2 0 h0
    set γ := H.blend τ₀ a ε (τ, 0) with hγdef
    have hcore : ∀ s : ℝ, ∀ c, EqOn (H.blend τ₀ a ε (τ, s) c) (fun t => H.curve c (τ, t))
        (cores a (ε / 2) c) := by
      rintro s c t ⟨l, hl, j, -, hlt⟩
      exact H.blend_eq_curve τ₀ a hε hε4 hl hlt.le (τ, s)
    have hgen : ∀ s ∈ Icc (0 : ℝ) 1, T.IsGenericOff (H.blend τ₀ a ε (τ, s)) fun _ => ∅ :=
      fun s hs => (hbl.2 s hs).2.of_eqOn (isOpen_cores a _) ((H.isGeneric_member_iff hu).1 hg)
        (hcore s)
    have hzero : ∀ c t, cutoff a ε c t = 0 → γ c t = H.curve c (τ₀, t) := fun c t ht => by
      simp [hγdef, blend, ht]
    have hoff : ∀ l x, |x - (a l).2| ≤ w → ε ≤ |x - (a l).2| →
        γ (a l).1 x = H.curve (a l).1 (τ₀, x) := fun l x hx hxε => hzero _ _ <| by
      by_contra hne
      obtain ⟨l', hl', j, hj⟩ := exists_of_cutoff_ne_zero a hε hne
      have hjp := h.isPeriod hl' (h.mem_paramSet l hx) (hj.le.trans hεw)
      obtain ⟨rfl, rfl⟩ := h.eq_of_translate hl'.symm hjp hx (hj.le.trans hεw)
      rw [Int.cast_zero, add_zero] at hj
      exact hj.not_ge hxε
    have hrimL : ∀ l, γ (a l).1 (L l) = H.curve (a l).1 (τ₀, L l) := fun l =>
      hoff l _ (hnear l _ ⟨le_rfl, by linarith [(hLU l).2.1, (hLU l).2.2.1]⟩) (by
        rw [abs_of_neg (sub_neg.2 (hLU l).2.1)]
        linarith [(hεLU l).1])
    have hrimU : ∀ l, γ (a l).1 (U l) = H.curve (a l).1 (τ₀, U l) := fun l =>
      hoff l _ (hnear l _ ⟨by linarith [(hLU l).2.1, (hLU l).2.2.1], le_rfl⟩) (by
        rw [abs_of_pos (sub_pos.2 (hLU l).2.2.1)]
        linarith [(hεLU l).2])
    have hint : ∀ l, ∀ x ∈ Ioo (L l) (U l), sqDist z (frontProjection (γ (a l).1 x)) < r ^ 2 :=
      fun l x hx => by
        rcases le_or_gt |x - (a l).2| ε with hxε | hxε
        · rw [abs_le] at hxε
          exact hin l x ⟨by linarith [hxε.1], by linarith [hxε.2]⟩
        · rw [hoff l x (hnear l x (Ioo_subset_Icc_self hx)) hxε.le]
          exact (hins l).2.2 x hx
    -- a changed parameter has a translate in a smaller window
    have hchanged : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, cutoff a ε c t ≠ 0 → ∃ l, (a l).1 = c ∧
        ∃ j : ℤ, T.IsPeriod c j ∧ t + j ∈ Ioo (L l) (U l) := by
      intro c t ht hne
      obtain ⟨l, hl, j, hj⟩ := exists_of_cutoff_ne_zero a hε hne
      refine ⟨l, hl, j, h.isPeriod hl (T.Icc_subset_paramSet c ht) (hj.le.trans hεw), ?_⟩
      rw [abs_lt] at hj
      exact ⟨by linarith [hj.1, (hεLU l).1], by linarith [hj.2, (hεLU l).2]⟩
    have hdom : ∀ (c : T.Component), T.domain c ⊆ Icc (0 : ℝ) 1 := fun c => by
      cases c
      exacts [subset_rfl, Ico_subset_Icc_self]
    refine ⟨hA, (isGeneric_withCurves_iff hA).2 (hgen 0 h0), ?_, ?_, fun p hp => ?_,
      fun l => ⟨hrimL l, hrimU l⟩, ?_⟩
    · refine .rel _ _ ⟨(isGeneric_withCurves_iff hA).2 (hgen 0 h0), hg, Or.inl ?_⟩
      have hiso := isDiagramIsotopic_of_family
        (γ := fun c p => H.blend τ₀ a ε (τ, p.1) c p.2)
        (fun c => (H.contDiff_blend τ₀ a hε hε4 c).comp
          ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
        (fun s hs => (hbl.2 s hs).1) hgen
      convert hiso using 2
      simp [member]
    · refine ⟨fun l => ⟨?_, ?_, fun i hi => ?_, ?_, ?_, fun x hx => ?_⟩, ?_, ?_,
        fun c t ht hd => ?_⟩
      · show L l < U l
        linarith [(hLU l).2.1, (hLU l).2.2.1]
      · show U l < L l + 1
        linarith [(hLU l).1, (hLU l).2.2.2, h.lt]
      · obtain ⟨i₀, i₁⟩ := h.arc l i hi
        exact ⟨show 0 ≤ L l by linarith [(hLU l).1], show U l ≤ 1 by linarith [(hLU l).2.2.2]⟩
      · show sqDist z (frontProjection ((T.withCurves γ hA).curve (a l).1 (L l))) = _
        rw [curve_withCurves, hrimL l]
        exact (hins l).1
      · show sqDist z (frontProjection ((T.withCurves γ hA).curve (a l).1 (U l))) = _
        rw [curve_withCurves, hrimU l]
        exact (hins l).2.1
      · show sqDist z (frontProjection ((T.withCurves γ hA).curve (a l).1 x)) < _
        rw [curve_withCurves]
        exact hint l x hx
      · intro p q hpq
        have hne : ∀ p : Fin k × Bool, (if p.2 then U p.1 else L p.1) ≠ (a p.1).2 ∧
            |(if p.2 then U p.1 else L p.1) - (a p.1).2| ≤ w ∧
            (T.withCurves γ hA).shadow (σ p.1).1 (if p.2 then (σ p.1).2.2 else (σ p.1).2.1) =
              H.plane (a p.1).1 (τ₀, if p.2 then U p.1 else L p.1) := by
          rintro ⟨l, b⟩
          have hLle : L l ≤ U l := by linarith [(hLU l).2.1, (hLU l).2.2.1]
          cases b
          · refine ⟨(hLU l).2.1.ne, hnear l _ ⟨le_rfl, hLle⟩, ?_⟩
            show frontProjection ((T.withCurves γ hA).curve (a l).1 (L l)) = _
            rw [curve_withCurves, hrimL l]
            rfl
          · refine ⟨(hLU l).2.2.1.ne', hnear l _ ⟨hLle, le_rfl⟩, ?_⟩
            show frontProjection ((T.withCurves γ hA).curve (a l).1 (U l)) = _
            rw [curve_withCurves, hrimU l]
            rfl
        obtain ⟨p₁, p₂, p₃⟩ := hne p
        obtain ⟨-, q₂, q₃⟩ := hne q
        simp only [p₃, q₃] at hpq
        rcases h.separated p.1 q.1 _ _ p₂ q₂ hpq with ⟨hl, he⟩ | ⟨he, -⟩
        · obtain ⟨l, b⟩ := p
          obtain ⟨l', b'⟩ := q
          simp only at hl
          subst hl
          have := (hLU l).2.1
          have := (hLU l).2.2.1
          cases b <;> cases b' <;> simp only [if_true, Bool.false_eq_true, if_false] at he ⊢ <;>
            linarith
        · exact absurd he p₁
      · intro l l' hll
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
        simp only [curve_withCurves, hσ] at hx hy he
        obtain ⟨i, hi, hiI⟩ := h.exists_translate l (hnear l x hx)
        obtain ⟨i', hi', hiI'⟩ := h.exists_translate l' (hnear l' y hy)
        obtain ⟨hc, j, hj, hjt⟩ := hA.eq_imp _ _ _ hiI _ hiI'
          (by rw [hA.add_period hi, hA.add_period hi', he])
        refine hll (h.eq_of_translate hc (j := i + j + -i') ((hi.add hj).add (hc ▸ hi').neg)
          (hnear l x hx) ?_).1
        have hy' := hnear l' y hy
        have : x + ((i + j + -i' : ℤ) : ℝ) = y := by push_cast; linarith
        rwa [this]
      · have htI := hdom c ht
        change sqDist z (frontProjection ((T.withCurves γ hA).curve c t)) ≤ r ^ 2 at hd
        rw [congrFun (curve_withCurves hA c) t] at hd
        obtain ⟨l, hl, j, hj, hmem⟩ : ∃ l, (a l).1 = c ∧ ∃ j : ℤ, T.IsPeriod c j ∧
            t + j ∈ Icc (L l) (U l) := by
          by_cases hne : cutoff a ε c t = 0
          · rw [hzero c t hne] at hd
            exact hout 0 c t htI hd
          · obtain ⟨l, hl, j, hj, hmem⟩ := hchanged c t htI hne
            exact ⟨l, hl, j, hj, Ioo_subset_Icc_self hmem⟩
        refine ⟨l, t + j, hmem, ?_⟩
        refine (congrFun (curve_withCurves hA (a l).1) _).trans ?_
        rw [hl, congrFun (curve_withCurves hA c) t]
        exact hA.add_period hj t
    · constructor
      · intro hpA
        rw [image_eq_iUnion_Icc, mem_iUnion] at hpA ⊢
        obtain ⟨c, t, ht, rfl⟩ := hpA
        refine ⟨c, t, ht, ?_⟩
        simp only [member] at hp ⊢
        rw [congrFun (curve_withCurves hA c) t] at hp
        refine ((congrFun (curve_withCurves h.admits c) t).trans
          (hzero c t (by_contra fun hne => ?_)).symm).trans
          (congrFun (curve_withCurves hA c) t).symm
        obtain ⟨l, rfl, j, hj, hmem⟩ := hchanged c t ht hne
        have := hint l _ hmem
        rw [hA.add_period hj t] at this
        exact hp.not_gt this
      · intro hpA
        rw [image_eq_iUnion_Icc, mem_iUnion] at hpA ⊢
        obtain ⟨c, t, ht, rfl⟩ := hpA
        refine ⟨c, t, ht, ?_⟩
        simp only [member] at hp ⊢
        rw [congrFun (curve_withCurves h.admits c) t] at hp
        refine ((congrFun (curve_withCurves hA c) t).trans
          (hzero c t (by_contra fun hne => ?_))).trans
          (congrFun (curve_withCurves h.admits c) t).symm
        obtain ⟨l, rfl, j, hj, hmem⟩ := hchanged c t ht hne
        have := (hins l).2.2 _ hmem
        rw [show H.plane (a l).1 (τ₀, t + j) = frontProjection (H.curve (a l).1 (τ₀, t)) from
          congrArg frontProjection (h.admits.add_period hj t)] at this
        exact hp.not_gt this
    · intro i j
      have hsmall : ∀ l x, |x - (a l).2| < ε / 2 → x ∈ Icc (L l) (U l) ∧
          γ (a l).1 x = H.curve (a l).1 (τ, x) := fun l x hx => by
        refine ⟨?_, H.blend_eq_curve τ₀ a hε hε4 rfl (j := 0)
          (by simpa using hx.le) (τ, 0)⟩
        rw [abs_lt] at hx
        exact ⟨by linarith [hx.1, (hεLU l).1], by linarith [hx.2, (hεLU l).2]⟩
      have hnot : ∀ p : ℝ × ℝ, (i = j → p.1 < p.2) → ¬ (i = j ∧ p.1 = p.2) :=
        fun p h ⟨e, e'⟩ => (h e).ne e'
      have heq : (T.withCurves γ hA).strandCrossings σ i j = H.windowCrossings τ a w i j := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨hx, hy, hm, hlt⟩
          change frontProjection ((T.withCurves γ hA).curve (a i).1 x) =
            frontProjection ((T.withCurves γ hA).curve (a j).1 y) at hm
          simp only [curve_withCurves] at hm
          obtain ⟨hxc, hyc⟩ := (hcr 0 h0 i j x y (hnear i x hx) (hnear j y hy) hm).resolve_left
            (hnot (x, y) hlt)
          rw [(hsmall i x hxc).2, (hsmall j y hyc).2] at hm
          exact ⟨hnear i x hx, hnear j y hy, hm, hlt⟩
        · rintro ⟨hx, hy, hm, hlt⟩
          obtain ⟨hxc, hyc⟩ := (hcr 1 h1 i j x y hx hy
            (by simpa [plane] using hm)).resolve_left (hnot (x, y) hlt)
          refine ⟨(hsmall i x hxc).1, (hsmall j y hyc).1, ?_, hlt⟩
          show frontProjection ((T.withCurves γ hA).curve (a i).1 x) =
            frontProjection ((T.withCurves γ hA).curve (a j).1 y)
          simp only [curve_withCurves, (hsmall i x hxc).2, (hsmall j y hyc).2]
          exact hm
      refine ⟨heq, fun hover p hp => ?_⟩
      rw [heq] at hp
      have hm := hover p hp
      obtain ⟨hx, hy, hmeet, hlt⟩ := hp
      obtain ⟨hxc, hyc⟩ := (hcr 1 h1 i j p.1 p.2 hx hy
        (by simpa [plane] using hmeet)).resolve_left (hnot p hlt)
      show (T.withCurves γ hA).curve (a i).1 p.1 1 < (T.withCurves γ hA).curve (a j).1 p.2 1
      simp only [curve_withCurves, (hsmall i _ hxc).2, (hsmall j _ hyc).2]
      exact hm
  rw [nhds_prod_eq]
  filter_upwards [hone.prod_mk hone] with q hq hu hv gu gv
  obtain ⟨hγ, g, e, s, im, rim, c⟩ := hq.1 hu gu
  obtain ⟨hγ', g', e', s', im', rim', c'⟩ := hq.2 hv gv
  have hst : ∀ l, H.blend τ₀ a ε (q.1, 0) (σ l).1 (σ l).2.1 =
      H.blend τ₀ a ε (q.2, 0) (σ l).1 (σ l).2.1 := fun l => (rim l).1.trans (rim' l).1.symm
  have hfi : ∀ l, H.blend τ₀ a ε (q.1, 0) (σ l).1 (σ l).2.2 =
      H.blend τ₀ a ε (q.2, 0) (σ l).1 (σ l).2.2 := fun l => (rim l).2.trans (rim' l).2.symm
  refine ⟨_, _, hγ, hγ', g, g', e, e',
    ⟨z, r, hr, (hrim 0).1, (hrim 0).2, s, s',
      fun p hp => (im p hp).trans (im' p hp).symm,
      fun l => by simp only [curve_withCurves, hst l, hfi l]⟩,
    ⟨z, r, hr, (hrim 0).1, (hrim 0).2, s', s,
      fun p hp => (im' p hp).trans (im p hp).symm,
      fun l => by simp only [curve_withCurves, hst l, hfi l]⟩, hst, c, c'⟩

/-- Near a time at which the projection is not generic, the members are equivalent if the
members before it are equivalent to those after it. -/
theorem exists_nhds_of_step (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1)
    (hng : ¬ (H.member (Ioo_subset_Icc_self hτ₀)).IsGeneric)
    (hgen : ∀ᶠ τ in 𝓝 τ₀, τ ≠ τ₀ → ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (H.member hτ).IsGeneric)
    (hstep : ∀ᶠ q : ℝ × ℝ in 𝓝 (τ₀, τ₀), q.1 < τ₀ → τ₀ < q.2 →
      ∀ (hu : q.1 ∈ Icc (0 : ℝ) 1) (hv : q.2 ∈ Icc (0 : ℝ) 1),
        (H.member hu).IsGeneric → (H.member hv).IsGeneric →
          (H.member hu).ReidemeisterEquiv (H.member hv)) :
    ∃ U ∈ 𝓝 τ₀, (∀ u ∈ U, ∀ hu : u ∈ Icc (0 : ℝ) 1, u ≠ τ₀ → (H.member hu).IsGeneric) ∧
      ∀ u ∈ U, ∀ v ∈ U, ∀ (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1),
        (H.member hu).IsGeneric → (H.member hv).IsGeneric →
          (H.member hu).ReidemeisterEquiv (H.member hv) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 hgen
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.1 hstep
  refine ⟨Metric.ball τ₀ (min δ₁ δ₂), Metric.ball_mem_nhds _ (lt_min hδ₁ hδ₂),
    fun u hu hI hne => h₁ (lt_of_lt_of_le hu (min_le_left _ _)) hne hI, ?_⟩
  intro u hu v hv hI hI' gu gv
  have hne : ∀ {u} (hI : u ∈ Icc (0 : ℝ) 1), (H.member hI).IsGeneric → u ≠ τ₀ := fun {u} hI g e => by
    subst e
    exact hng g
  have hpair : ∀ u ∈ Metric.ball τ₀ (min δ₁ δ₂), ∀ v ∈ Metric.ball τ₀ (min δ₁ δ₂), u < τ₀ →
      τ₀ < v → ∀ (hI : u ∈ Icc (0 : ℝ) 1) (hI' : v ∈ Icc (0 : ℝ) 1),
      (H.member hI).IsGeneric → (H.member hI').IsGeneric →
      (H.member hI).ReidemeisterEquiv (H.member hI') := fun u hu v hv => h₂ (y := (u, v)) (by
    rw [Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hu (min_le_right _ _)) (lt_of_lt_of_le hv (min_le_right _ _)))
  have hside : τ₀ ∉ uIcc u v → (H.member hI).ReidemeisterEquiv (H.member hI') := fun hn =>
    reidemeisterEquiv_of_segment hI hI' fun x hx hxm => h₁
      (lt_of_lt_of_le ((convex_ball τ₀ _).ordConnected.uIcc_subset hu hv hxm) (min_le_left _ _))
      (fun e => hn (e ▸ hxm)) hx
  rcases (hne hI gu).lt_or_gt with hu₀ | hu₀ <;> rcases (hne hI' gv).lt_or_gt with hv₀ | hv₀
  · exact hside fun hm => by rcases mem_uIcc.1 hm with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · exact hpair u hu v hv hu₀ hv₀ hI hI' gu gv
  · exact .symm _ _ (hpair v hv u hu hv₀ hu₀ hI' hI gv gu)
  · exact hside fun hm => by rcases mem_uIcc.1 hm with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

end Canon.Tangle.Motion
