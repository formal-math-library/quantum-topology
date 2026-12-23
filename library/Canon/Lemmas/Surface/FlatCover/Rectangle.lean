/-
The rectangle filled by the runs of a chamber between two sides.
-/
import Canon.Lemmas.Surface.FlatCover.Breaks
import Canon.Lemmas.Surface.FlatCover.Injective

/-!
# The rectangle between two sides

When all runs of one side of a chamber leave through a second side by one translation, a segment
outside the chamber between ends of the two sides is the limit of the runs: it can neither be
shorter or longer, nor can the runs pass a special point at this height.  The runs and the two
segments at the ends then fill a natural embedded rectangle.

* `Surface.FlatCover.Chamber.eq_limit_of_exits`: the segment at a limit of runs.
* `Surface.FlatCover.Chamber.exists_rectangle_of_exits`: the rectangle.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover.Chamber

variable {X : Type*} [TopologicalSpace X] [T2Space X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {C : Chamber D} {i j : C.ι}

/-- **The segment at a limit of runs.** A segment from the point of the side `i` at a height `w` to
the limit of the ends of the runs on the side `τ` of `w` has their length and starts as they do. -/
theorem eq_limit_of_exits (hns : D.NoSaddle) (hnl : D.NoInvariantLeaf) {w c T l : ℝ} (hT : 0 < T)
    (hw : w ∈ Icc 0 (C.len i)) (hcw : c - w ∈ Icc 0 (C.len j)) (τ : ℤˣ)
    (hex : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      C.Exits i (w + (τ : ℤ) * d) T j (c - (w + (τ : ℤ) * d)))
    {p : ℝ → X} (hl : 0 < l) (hp : D.IsHSeg p (Icc 0 l)) (hpi : InjOn p (Icc 0 l))
    (hp0 : p 0 = C.side i (w * I)) (hpl : p l = C.side j ((c - w : ℝ) * I)) :
    l = T ∧ p =ᶠ[𝓝[≥] 0] fun x : ℝ => C.side i (x + w * I) := by
  -- a ray which reaches the length of the runs is the segment
  have closed : ∀ h : ℝ → X, D.IsHSeg h (Icc 0 T) →
      (h =ᶠ[𝓝[≥] 0] fun x : ℝ => C.side i (x + w * I)) →
      l = T ∧ p =ᶠ[𝓝[≥] 0] fun x : ℝ => C.side i (x + w * I) := by
    intro h hh hs
    obtain ⟨δ, hδ, Ψ, hΨ, hF, hΨh⟩ := FlatCover.exists_sweep (C.isOpen_strip i) (C.side_natural i)
      (C.mul_I_mem_strip hw) hT hh hs
    set R := {z : ℂ | z.re ∈ Ioo (-δ) (T + δ) ∧ |z.im - w| < δ}
    have hRo : IsOpen R := (isOpen_Ioo.preimage continuous_re).inter
      (isOpen_lt (continuous_im.sub continuous_const).abs continuous_const)
    have hend : h T = C.side j ((c - w : ℝ) * I) := by
      rw [← hΨh T ⟨hT.le, le_rfl⟩]
      set e : ℝ → ℝ := fun d => w + (τ : ℤ) * d
      have he : Tendsto e (𝓝[>] 0) (𝓝 w) :=
        (Continuous.tendsto' (by fun_prop) 0 w (by simp [e])).mono_left nhdsWithin_le_nhds
      have hz : (T : ℂ) + w * I ∈ R := ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using hδ⟩
      refine tendsto_nhds_unique_of_eventuallyEq
        (f := fun d => Ψ (T + e d * I)) (g := fun d => C.side j ((c - e d : ℝ) * I))
        ((hΨ.continuousOn.continuousAt (hRo.mem_nhds hz)).tendsto.comp
          ((Continuous.tendsto' (f := fun y : ℝ => (T : ℂ) + y * I) (by fun_prop) w _ rfl).comp he))
        (((C.side_natural j).continuousOn.continuousAt
          ((C.isOpen_strip j).mem_nhds (C.mul_I_mem_strip hcw))).tendsto.comp
          ((Continuous.tendsto' (f := fun y : ℝ => ((c - y : ℝ) : ℂ) * I) (by fun_prop) w _
            rfl).comp he)) ?_
      filter_upwards [hex, ((Continuous.tendsto' (f := fun y : ℝ => (y : ℂ) * I) (by fun_prop) w _
        rfl).comp he).eventually hF.eventually_nhds,
        he.eventually (Ioo_mem_nhds (by linarith : w - δ < w) (by linarith : w < w + δ))]
        with d hd hFd hdδ
      obtain ⟨-, -, r, hr, hrT⟩ := hd
      rw [← hrT]
      refine (hr.2.1.eqOn_of_start (isHSeg_line hΨ _ fun x hx => ⟨⟨?_, ?_⟩, ?_⟩) isPreconnected_Icc
        ⟨le_rfl, hT.le⟩ Icc_subset_Ici_self (hr.2.2.1.trans ?_) ⟨hT.le, le_rfl⟩).symm
      · simp; linarith [hx.1]
      · simp; linarith [hx.2]
      · simp [abs_lt]; constructor <;> linarith [hdδ.1, hdδ.2]
      · exact ((Continuous.tendsto' (f := fun x : ℝ => (x : ℂ) + e d * I) (by fun_prop) 0 _
          (by simp)).mono_left nhdsWithin_le_nhds).eventually (hFd.mono fun v hv => hv.symm)
    have h0 : p 0 = h 0 := by
      rw [hp0, hs.self_of_nhdsWithin self_mem_Ici]
      simp
    rcases hp.eqOn_or_glue hh hl hT h0 with he | hg
    · have hlT : l = T := by
        rcases le_total l T with hle | hle
        · exact hh.injOn hnl ordConnected_Icc ⟨hl.le, hle⟩ ⟨hT.le, le_rfl⟩
            (by rw [← he ⟨hl.le, le_min le_rfl hle⟩, hpl, hend])
        · exact hpi ⟨hl.le, le_rfl⟩ ⟨hT.le, hle⟩
            (by rw [he ⟨hT.le, le_min hle le_rfl⟩, hend, hpl])
      refine ⟨hlT, ?_⟩
      filter_upwards [hs, Icc_mem_nhdsGE hl] with x hx hxl
      rw [he ⟨hxl.1, le_min hxl.2 (hlT ▸ hxl.2)⟩, hx]
    · have := hg.injOn hnl ordConnected_Icc (⟨le_rfl, by linarith⟩ : -l ∈ Icc (-l) T)
        ⟨by linarith, le_rfl⟩ (by
          simp only [if_neg (by linarith : ¬(0 : ℝ) ≤ -l), if_pos hT.le, neg_neg]
          rw [hpl, hend])
      linarith
  rcases exists_ray (C.isOpen_strip i) (C.side_natural i) (C.mul_I_mem_strip hw) with
    ⟨h, hh, hs⟩ | ⟨L, hL, h, hh, hs, q, k, hgerm⟩
  · exact closed h (hh.mono Icc_subset_Ici_self) hs
  rcases lt_or_ge T L with hTL | hLT
  · exact closed h (hh.mono fun x hx => ⟨hx.1, hx.2.trans_lt hTL⟩) hs
  exfalso
  obtain ⟨hLT', r, hr, hrgerm, hrend⟩ :=
    exists_past hns hw hcw hL hh hs (fun hx => absurd hx.2 hLT.not_gt) hgerm τ hex
  set v := T - L
  have hv : 0 < v := sub_pos.2 hLT'
  have hrv : r v = C.side j ((c - w : ℝ) * I) := by
    simpa [v] using hrend.self_of_nhdsWithin self_mem_Ici
  have hdiv : ¬(D.period q : ℤ) ∣ 2 * (k - (τ : ℤ)) - 2 * k := by
    rw [show 2 * (k - (τ : ℤ)) - 2 * k = -(2 * (τ : ℤ)) by ring, dvd_neg]
    intro hd
    have h2 : |2 * (τ : ℤ)| = 2 := by rcases Int.units_eq_one_or τ with rfl | rfl <;> simp
    rcases Nat.eq_zero_or_pos (D.period q) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_dvd_iff] at hd
      simp [hd] at h2
    · have := Int.eq_zero_of_abs_lt_dvd hd (h2.trans_lt
        (by exact_mod_cast (by linarith [D.six_le_period q h0.ne'] : 2 < D.period q)))
      simp [this] at h2
  -- a little more of the segment
  obtain ⟨δ, hδ, F, hF, hFp⟩ := hp.exists_strip hl.le
  set l' := l + δ / 2 with hl'
  set p' : ℝ → X := fun x => F ((x : ℂ) + 0)
  have hp' : D.IsHSeg p' (Icc 0 l') := isHSeg_line hF 0 fun x hx =>
    ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, by simpa using hδ⟩
  have hpp' : ∀ x ∈ Icc 0 l, p' x = p x := fun x hx => by simpa [p'] using hFp x hx
  have h0 : p' 0 = h 0 := by
    rw [hpp' 0 ⟨le_rfl, hl.le⟩, hp0, hs.self_of_nhdsWithin self_mem_Ici]
    simp
  have hkey : ∀ x, p' x = p l → x ∈ Ioo 0 L → EqOn p' h (Icc 0 x) → False := fun x hx hxL he =>
    prong_ne hdiv (hh.mono Ioo_subset_Ico_self) hgerm hr hrgerm hxL hv
      (by rw [← he ⟨hxL.1.le, le_rfl⟩, hx, hpl, hrv])
  rcases hp'.eqOn_or_glue (hh.mono (s' := Icc 0 (L / 2)) fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    (by linarith) (half_pos hL) h0 with he | hg
  · have hstart : p' =ᶠ[𝓝[≥] 0] h := by
      filter_upwards [Icc_mem_nhdsGE (lt_min (show 0 < l' by linarith) (half_pos hL))] with x hx
      exact he hx
    rcases lt_or_ge l L with hlL | hLl
    · exact hkey l (hpp' l ⟨hl.le, le_rfl⟩) ⟨hl, hlL⟩ ((hp'.mono
        (Icc_subset_Icc_right (by linarith))).eqOn_of_start
        (hh.mono fun x hx => ⟨hx.1, hx.2.trans_lt hlL⟩) isPreconnected_Icc ⟨le_rfl, hl.le⟩
        Icc_subset_Ici_self hstart)
    · refine (hp'.mono (Icc_subset_Icc_right (show L ≤ l' by linarith))).not_germ hL q (2 * k) ?_
      have he' : EqOn p' h (Ico 0 L) :=
        (hp'.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩).eqOn_of_start hh isPreconnected_Ico
          ⟨le_rfl, hL⟩ Ico_subset_Ici_self hstart
      filter_upwards [hgerm, Ioo_mem_nhdsGT hL] with u hu hu'
      rw [← hu, he' ⟨by linarith [hu'.2], by linarith [hu'.1]⟩]
  · -- the glued segment runs into the special point
    set g : ℝ → X := fun u => if 0 ≤ u then h u else p' (-u) with hgdef
    have hseg : D.IsHSeg g (Ioo (-l') L) := IsHSeg.of_nhdsWithin fun t ht => by
      rcases lt_or_ge t (L / 2) with htL | htL
      · exact ⟨Ioo (-l') (L / 2), ⟨ht.1, htL⟩, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 htL),
          hg.mono Ioo_subset_Icc_self⟩
      · refine ⟨Ioo 0 L, ⟨by linarith, ht.2⟩,
          mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) ht.2),
          (hh.mono Ioo_subset_Ico_self).congr fun u hu => ?_⟩
        rw [hgdef]
        exact (if_pos hu.1.le).symm
    refine prong_ne hdiv hseg ?_ hr hrgerm (x := -l) ⟨by linarith, by linarith⟩ hv ?_
    · filter_upwards [hgerm, Ioo_mem_nhdsGT hL] with u hu hu'
      rw [hgdef]
      simp only [if_pos (by linarith [hu'.2] : 0 ≤ L - u)]
      exact hu
    · simp only [hgdef, if_neg (by linarith : ¬(0 : ℝ) ≤ -l), neg_neg]
      rw [hpp' l ⟨hl.le, le_rfl⟩, hpl, hrv]

/-- **The rectangle.** When all runs of the side `i` leave through `j` by the translation of
length `T`, the horizontal segments outside at both ends have length `T` and the runs fill a
rectangle with the four segments as edges. -/
theorem exists_rectangle_of_exits (hns : D.NoSaddle) (hnl : D.NoInvariantLeaf) (hij : i ≠ j)
    {b T l l' : ℝ} (hi : C.len i = b) (hj : C.len j = b)
    (H : ∀ t ∈ Ioo 0 b, C.Exits i t T j (b - t)) {p p' : ℝ → X} (hl : 0 < l) (hl' : 0 < l')
    (hp : D.IsHSeg p (Icc 0 l)) (hp' : D.IsHSeg p' (Icc 0 l')) (hp0 : p 0 = C.side i 0)
    (hpl : p l = C.side j (b * I)) (hp'0 : p' 0 = C.side i (b * I)) (hp'l : p' l' = C.side j 0)
    (hpi : InjOn p (Icc 0 l)) (hpi' : InjOn p' (Icc 0 l'))
    (hpp : Disjoint (p '' Icc 0 l) (p' '' Icc 0 l'))
    (hout : Disjoint C.inner (p '' Icc 0 l ∪ p' '' Icc 0 l'))
    (hoff : ∀ k, ∀ x ∈ Ioo (-C.width) C.width, ∀ y ∈ Ioo 0 (C.len k),
      C.side k (x + y * I) ∉ p '' Icc 0 l ∪ p' '' Icc 0 l') :
    l = T ∧ l' = T ∧ ∃ Ψ : ℂ → X,
      IsNatural D.charts Ψ {z | z.re ∈ Icc 0 T ∧ z.im ∈ Icc 0 b} ∧
      InjOn Ψ {z | z.re ∈ Icc 0 T ∧ z.im ∈ Icc 0 b} ∧
      (∀ x ∈ Icc 0 T, Ψ (x : ℂ) = p x ∧ Ψ (x + b * I) = p' x) ∧
      ∀ y ∈ Icc 0 b, Ψ (y * I) = C.side i (y * I) ∧
        Ψ (T + y * I) = C.side j ((b - y : ℝ) * I) := by
  classical
  have hb : 0 < b := hi ▸ C.len_pos i
  have hT : 0 < T := by
    obtain ⟨-, -, r, hr, -⟩ := H (b / 2) ⟨half_pos hb, half_lt_self hb⟩
    exact hr.1
  obtain ⟨hlT, hps⟩ := eq_limit_of_exits (C := C) (i := i) (j := j) (w := 0) (c := b) hns hnl hT
    ⟨le_rfl, (C.len_pos i).le⟩ (by simp [hj, hb.le]) 1 (by
      filter_upwards [Ioo_mem_nhdsGT hb] with d hd
      simpa using H d hd) hl hp hpi (by simpa using hp0) (by simpa using hpl)
  obtain ⟨hlT', hps'⟩ := eq_limit_of_exits (C := C) (i := i) (j := j) (w := b) (c := b) hns hnl hT
    (by simp [hi, hb.le]) (by simp [(C.len_pos j).le]) (-1) (by
      filter_upwards [Ioo_mem_nhdsGT hb] with d hd
      simpa [sub_eq_add_neg] using H (b + -d) ⟨by linarith [hd.2], by linarith [hd.1]⟩)
    hl' hp' hpi' (by simpa using hp'0) (by simpa using hp'l)
  rw [hlT] at hp hpi hpl hpp hout hoff
  rw [hlT'] at hp' hpi' hp'l hpp hout hoff
  have hR : ∀ t ∈ Icc 0 b, ∃ r : ℝ → X, D.IsHSeg r (Icc 0 T) ∧
      (r =ᶠ[𝓝[≥] 0] fun x : ℝ => C.side i (x + t * I)) ∧ r T = C.side j ((b - t : ℝ) * I) ∧
      (t ∈ Ioo 0 b → C.IsRun i t T r) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · exact ⟨p, hp, hps, by simpa using hpl, fun h => absurd h.1 (lt_irrefl 0)⟩
    rcases ht.2.eq_or_lt with rfl | hb'
    · exact ⟨p', hp', hps', by simpa using hp'l, fun h => absurd h.2 (lt_irrefl t)⟩
    · obtain ⟨-, -, r, hr, he⟩ := H t ⟨h0, hb'⟩
      exact ⟨r, hr.2.1, hr.2.2.1, he, fun _ => hr⟩
  choose R hRseg hRs hRT hRrun using hR
  set Ψ : ℂ → X := fun z => if hz : z.im ∈ Icc 0 b then R z.im hz z.re else C.side i 0 with hΨdef
  set Q := {z : ℂ | z.re ∈ Icc 0 T ∧ z.im ∈ Icc 0 b}
  have hline : ∀ (x t : ℝ) (ht : t ∈ Icc 0 b), Ψ (x + t * I) = R t ht x := fun x t ht => by
    simp only [hΨdef]
    simp [ht]
  have hnat : IsNatural D.charts Ψ Q := IsNatural.of_nhdsWithin fun z hz => by
    set t₀ := z.im
    obtain ⟨δ, hδ, Φ, hΦ, hF, -⟩ := FlatCover.exists_sweep (C.isOpen_strip i) (C.side_natural i)
      (C.mul_I_mem_strip (show t₀ ∈ Icc 0 (C.len i) from hi ▸ hz.2)) hT (hRseg t₀ hz.2)
      (hRs t₀ hz.2)
    obtain ⟨ε, hε, hFε⟩ := Metric.eventually_nhds_iff.1 ((Continuous.tendsto'
      (f := fun y : ℝ => (y : ℂ) * I) (by fun_prop) t₀ _ rfl).eventually hF.eventually_nhds)
    set V := {v : ℂ | v ∈ Q ∧ |v.im - t₀| < min δ ε}
    have hVo : V ∈ 𝓝[Q] z := inter_mem_nhdsWithin Q
      ((isOpen_lt (continuous_im.sub continuous_const).abs continuous_const).mem_nhds
        (show |z.im - t₀| < min δ ε by simp [t₀, lt_min hδ hε]))
    refine ⟨V, ⟨hz, by simp [t₀, lt_min hδ hε]⟩, hVo, (hΦ.mono fun v hv => ?_).congr
      fun v hv => ?_⟩
    · exact ⟨⟨by linarith [hv.1.1.1], by linarith [hv.1.1.2]⟩,
        hv.2.trans_le (min_le_left _ _)⟩
    · obtain ⟨⟨hx, ht⟩, hvd⟩ := hv
      have heq := (hRseg v.im ht).eqOn_of_start (isHSeg_line hΦ (v.im * I) fun x hx =>
        ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩,
          by simpa using hvd.trans_le (min_le_left _ _)⟩) isPreconnected_Icc ⟨le_rfl, hT.le⟩
        Icc_subset_Ici_self ((hRs v.im ht).trans (((Continuous.tendsto'
          (f := fun x : ℝ => (x : ℂ) + v.im * I) (by fun_prop) 0 _ (by simp)).mono_left
            nhdsWithin_le_nhds).eventually ((hFε (show dist v.im t₀ < ε by
              rw [Real.dist_eq]; exact hvd.trans_le (min_le_right _ _))).mono fun u hu => hu.symm)))
      simp only [hΨdef, dif_pos ht]
      rw [heq hx]
      simp [re_add_im]
  -- where the points of the rectangle lie
  have hin : ∀ t (ht : t ∈ Icc 0 b), t ∈ Ioo 0 b → ∀ x ∈ Ioo 0 T, R t ht x ∈ C.inner :=
    fun t ht ht' x hx => (hRrun t ht ht').2.2.2 x hx
  have hstartp : ∀ (h : (0 : ℝ) ∈ Icc 0 b), EqOn (R 0 h) p (Icc 0 T) := fun h =>
    (hRseg 0 h).eqOn_of_start hp isPreconnected_Icc ⟨le_rfl, hT.le⟩ Icc_subset_Ici_self
      ((hRs 0 h).trans hps.symm)
  have hstartp' : ∀ (h : b ∈ Icc 0 b), EqOn (R b h) p' (Icc 0 T) := fun h =>
    (hRseg b h).eqOn_of_start hp' isPreconnected_Icc ⟨le_rfl, hT.le⟩ Icc_subset_Ici_self
      ((hRs b h).trans hps'.symm)
  have hR0 : ∀ t (ht : t ∈ Icc 0 b), R t ht 0 = C.side i (t * I) := fun t ht => by
    simpa using (hRs t ht).self_of_nhdsWithin self_mem_Ici
  have hedge : ∀ t (ht : t ∈ Icc 0 b), t ∈ Ioo 0 b → ∀ x ∈ Icc 0 T, x ∉ Ioo 0 T →
      ∃ k, ∃ y ∈ Ioo 0 (C.len k), R t ht x = C.side k (y * I) ∧
        ((k = i ∧ y = t ∧ x = 0) ∨ (k = j ∧ y = b - t ∧ x = T)) := by
    intro t ht ht' x hx hxI
    rcases hx.1.eq_or_lt with rfl | h0
    · exact ⟨i, t, hi ▸ ht', hR0 t ht, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · obtain rfl : x = T := le_antisymm hx.2 (not_lt.1 fun h => hxI ⟨h0, h⟩)
      exact ⟨j, b - t, by rw [hj]; exact ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, hRT t ht,
        Or.inr ⟨rfl, rfl, rfl⟩⟩
  have hrim : ∀ t (ht : t ∈ Icc 0 b), t ∉ Ioo 0 b → ∀ x ∈ Icc 0 T,
      (t = 0 ∧ R t ht x = p x) ∨ (t = b ∧ R t ht x = p' x) := by
    intro t ht htI x hx
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inl ⟨rfl, hstartp ht hx⟩
    · obtain rfl : t = b := le_antisymm ht.2 (not_lt.1 fun h => htI ⟨h0, h⟩)
      exact Or.inr ⟨rfl, hstartp' ht hx⟩
  have hrimP : ∀ t (ht : t ∈ Icc 0 b), t ∉ Ioo 0 b → ∀ x ∈ Icc 0 T,
      R t ht x ∈ p '' Icc 0 T ∪ p' '' Icc 0 T := fun t ht htI x hx => by
    rcases hrim t ht htI x hx with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [Or.inl ⟨x, hx, rfl⟩, Or.inr ⟨x, hx, rfl⟩]
  -- an open run meets nothing else
  have hopen : ∀ t (ht : t ∈ Icc 0 b), t ∈ Ioo 0 b → ∀ x ∈ Icc 0 T,
      ∀ t' (ht' : t' ∈ Icc 0 b), ∀ x' ∈ Icc 0 T, R t ht x = R t' ht' x' → x = x' ∧ t = t' := by
    intro t ht htI x hx t' ht' x' hx' e
    by_cases htI' : t' ∈ Ioo 0 b
    · by_cases hxI : x ∈ Ioo 0 T
      · by_cases hxI' : x' ∈ Ioo 0 T
        · rcases (hRrun t ht htI).eq_or_exits (hRrun t' ht' htI') (hi ▸ htI) (hi ▸ htI') hxI hxI'
            (Or.inr (by
              rw [hRT]
              exact side_notMem (by rw [hj]; exact ⟨by linarith [htI.2], by linarith [htI.1]⟩)))
            e with ⟨-, h1, h2⟩ | hx2
          · exact ⟨h2, h1⟩
          · exact absurd ((H t htI).eq hx2).2.1.symm hij
        · obtain ⟨k, y, hy, e', -⟩ := hedge t' ht' htI' x' hx' hxI'
          exact absurd ((e.trans e') ▸ hin t ht htI x hxI) (side_notMem hy)
      · obtain ⟨k, y, hy, e₁, h₁⟩ := hedge t ht htI x hx hxI
        by_cases hxI' : x' ∈ Ioo 0 T
        · exact absurd ((e.symm.trans e₁) ▸ hin t' ht' htI' x' hxI') (side_notMem hy)
        obtain ⟨k', y', hy', e₂, h₂⟩ := hedge t' ht' htI' x' hx' hxI'
        obtain ⟨hk, hyy⟩ := C.side_injective k k' y (Ioo_subset_Icc_self hy) y'
          (Ioo_subset_Icc_self hy') (e₁.symm.trans (e.trans e₂))
        rcases h₁ with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases h₂ with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
        · exact ⟨a3.trans b3.symm, by linarith⟩
        · exact absurd (a1.symm.trans (hk.trans b1)) hij
        · exact absurd (b1.symm.trans (hk.symm.trans a1)) hij
        · exact ⟨a3.trans b3.symm, by linarith⟩
    · have hmem := hrimP t' ht' htI' x' hx'
      rw [← e] at hmem
      by_cases hxI : x ∈ Ioo 0 T
      · exact absurd hmem (disjoint_left.1 hout (hin t ht htI x hxI))
      · obtain ⟨k, y, hy, e₁, -⟩ := hedge t ht htI x hx hxI
        rw [e₁] at hmem
        exact absurd hmem (by simpa using hoff k 0 ⟨neg_lt_zero.2 C.width_pos, C.width_pos⟩ y hy)
  refine ⟨hlT, hlT', Ψ, hnat, ?_, fun x hx => ?_, fun y hy => ?_⟩
  · rintro z ⟨hx, ht⟩ z' ⟨hx', ht'⟩ e
    simp only [hΨdef, dif_pos ht, dif_pos ht'] at e
    suffices h : z.re = z'.re ∧ z.im = z'.im from Complex.ext h.1 h.2
    by_cases htI : z.im ∈ Ioo 0 b
    · exact hopen _ ht htI _ hx _ ht' _ hx' e
    by_cases htI' : z'.im ∈ Ioo 0 b
    · exact (hopen _ ht' htI' _ hx' _ ht _ hx e.symm).imp Eq.symm Eq.symm
    rcases hrim _ ht htI _ hx with ⟨a, ea⟩ | ⟨a, ea⟩ <;>
      rcases hrim _ ht' htI' _ hx' with ⟨a', ea'⟩ | ⟨a', ea'⟩ <;>
      rw [ea, ea'] at e
    · exact ⟨hpi hx hx' e, a.trans a'.symm⟩
    · exact absurd (e ▸ mem_image_of_mem p hx)
        (disjoint_right.1 hpp (mem_image_of_mem p' hx'))
    · exact absurd (e.symm ▸ mem_image_of_mem p hx')
        (disjoint_right.1 hpp (mem_image_of_mem p' hx))
    · exact ⟨hpi' hx hx' e, a.trans a'.symm⟩
  · have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
    have e0 := (hline x 0 h0).trans (hstartp h0 hx)
    exact ⟨by simpa using e0, (hline x b ⟨hb.le, le_rfl⟩).trans (hstartp' _ hx)⟩
  · have e1 := (hline 0 y hy).trans (hR0 y hy)
    exact ⟨by simpa using e1, (hline T y hy).trans (hRT y hy)⟩

end Surface.FlatCover.Chamber
