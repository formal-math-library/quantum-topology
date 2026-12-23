/-
Spanning families of two levels of a band numbered in step.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.Collar
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Basic

/-!
# Spanning families of two levels in step

When the height has no critical point along the edges between two levels, the crossings of the
lower move along the edges to those of the upper.  Spanning arcs of different levels are disjoint,
so, numbered along with the crossings, the arcs of the two levels end with the same shift.

## Main results

* `Manifold3.SeifertIsotopy.exists_levelAlign`
* `Manifold3.SeifertIsotopy.IsBandGraph.shift`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

namespace IsCrossings

variable {f : ℝ → ℝ} {t : ℝ} {θ φ : ℤ → ℝ}

/-- Crossings of a height are those of the opposite height. -/
theorem neg (h : IsCrossings f t θ) : IsCrossings (fun s => -f s) (-t) θ :=
  ⟨h.mono, fun s => by rw [neg_inj]; exact h.iff s⟩

/-- Crossings of a height of the reflected line. -/
theorem reflect (h : IsCrossings f t θ) : IsCrossings (fun s => f (-s)) t fun i => -θ (-i) :=
  ⟨fun i j hij => neg_lt_neg (h.mono (neg_lt_neg hij)), fun s =>
    ⟨fun hs => by
      obtain ⟨i, hi⟩ := (h.iff _).1 hs
      exact ⟨-i, by rw [neg_neg, hi, neg_neg]⟩,
    fun ⟨i, hi⟩ => (h.iff _).2 ⟨-i, by rw [← hi, neg_neg]⟩⟩⟩

/-- The height stays above between a rising crossing and the next. -/
theorem gt_of_deriv_pos (h : IsCrossings f t θ) (hf : Continuous f) {k : ℤ} {d : ℝ}
    (hd : HasDerivAt f d (θ k)) (hpos : 0 < d) {s : ℝ} (hs : s ∈ Ioo (θ k) (θ (k + 1))) :
    t < f s :=
  neg_lt_neg_iff.1 (h.neg.lt_of_deriv_neg hf.neg hd.neg (neg_lt_zero.2 hpos) hs)

/-- The height stays below between a rising crossing and the one before. -/
theorem lt_of_deriv_pos_left (h : IsCrossings f t θ) (hf : Continuous f) {k : ℤ} {d : ℝ}
    (hd : HasDerivAt f d (θ k)) (hpos : 0 < d) {s : ℝ} (hs : s ∈ Ioo (θ (k - 1)) (θ k)) :
    f s < t := by
  have hd' : HasDerivAt (fun s => f (-s)) (-d) (-θ (- -k)) := by
    have h1 := (show HasDerivAt f d (- -θ k) by rwa [neg_neg]).comp (-θ k) (hasDerivAt_neg (-θ k))
    rw [neg_neg, show -d = d * -1 by ring]
    exact h1
  have := h.reflect.lt_of_deriv_neg (hf.comp continuous_neg) (k := -k) hd' (neg_lt_zero.2 hpos)
    (s := -s) (by
      rw [neg_neg, show -(-k + 1) = k - 1 by ring]
      exact ⟨neg_lt_neg hs.2, neg_lt_neg hs.1⟩)
  simpa using this

/-- Two lists of the same crossings differ by a shift of the numbers. -/
theorem exists_shift (h : IsCrossings f t θ) (h' : IsCrossings f t φ) :
    ∃ j, ∀ i, θ i = φ (i + j) := by
  choose π hπ using fun i => (h'.iff (θ i)).1 ((h.iff _).2 ⟨i, rfl⟩)
  have hmono : StrictMono π := fun a b hab => h'.mono.lt_iff_lt.1 (by
    rw [hπ, hπ]
    exact h.mono hab)
  have hsurj : Surjective π := fun m => by
    obtain ⟨i, hi⟩ := (h.iff _).1 ((h'.iff _).2 ⟨m, rfl⟩)
    exact ⟨i, h'.mono.injective ((hπ i).trans hi)⟩
  have hstep : ∀ i, π (i + 1) = π i + 1 := fun i => by
    obtain ⟨x, hx⟩ := hsurj (π i + 1)
    have h1 : i < x := hmono.lt_iff_lt.1 (by omega)
    have := hmono.monotone (show i + 1 ≤ x by omega)
    have := hmono (show i < i + 1 by omega)
    omega
  refine ⟨π 0, fun i => ?_⟩
  have hπi : π i = i + π 0 := by
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => rw [hstep, ih]; ring
    | pred i ih =>
      have := hstep (-(i : ℤ) - 1)
      rw [sub_add_cancel, ih] at this
      omega
  rw [← hπi, hπ]

/-- One of two neighbouring crossings is rising. -/
theorem exists_deriv_pos (h : IsCrossings f t θ) (hf : Continuous f)
    (hd : ∀ i, ∃ d ≠ 0, HasDerivAt f d (θ i)) : ∃ i d, 0 < d ∧ HasDerivAt f d (θ i) := by
  by_contra! hcon
  have hneg : ∀ i, ∃ d < 0, HasDerivAt f d (θ i) := fun i => by
    obtain ⟨d, hd0, hd'⟩ := hd i
    exact ⟨d, hd0.lt_or_gt.resolve_right fun hp => hcon i d hp hd', hd'⟩
  obtain ⟨d₀, hd₀, h₀⟩ := hneg 0
  obtain ⟨d₁, hd₁, h₁⟩ := hneg 1
  set s := (θ 0 + θ 1) / 2
  have hs : s ∈ Ioo (θ 0) (θ 1) := by
    have := h.mono (show (0 : ℤ) < 1 by norm_num)
    constructor <;> simp only [s] <;> linarith
  have hbelow := h.lt_of_deriv_neg hf h₀ hd₀ (s := s) (by simpa using hs)
  have habove := h.neg.lt_of_deriv_pos_left hf.neg h₁.neg (neg_pos.2 hd₁) (s := s)
    (by simpa using hs)
  linarith

end IsCrossings

variable {g : ℝ × ℝ → ℝ} {c ta tb : ℝ} {n n' : ℕ} {τ τ' : ℤ} {θ θ' φ φ' : ℤ → ℝ}
  {w v : ℤ → ℝ → ℝ × ℝ}

/-- **Crossings move along a regular edge**: numbered in step, the crossings of two levels bound
segments of heights between them, met by no other crossing of the lower level. -/
theorem exists_edge_shift (hg : ContDiff ℝ ∞ g) (hper : ∀ z, g (z + (0, 1)) = g z) (hc : |c| = 1)
    (hlt : ta < tb)
    (hedge : ∀ z : ℝ × ℝ, |z.1| = 1 → g z ∈ Icc ta tb → fderiv ℝ g z (0, 1) ≠ 0)
    (hθ : IsCrossings (fun s => g (c, s)) ta θ) (hφ : IsCrossings (fun s => g (c, s)) tb φ)
    (hθp : ∀ i, θ (i + n) = θ i + 1) (hφp : ∀ i, φ (i + n') = φ i + 1) :
    n' = n ∧ ∃ j, IsCrossings (fun s => g (c, s)) tb (fun i => φ (i + j)) ∧
      ∀ i, (∀ s ∈ uIcc (θ i) (φ (i + j)), g (c, s) ∈ Icc ta tb ∧ (g (c, s) = ta → s = θ i)) ∧
        θ (i - 1) < φ (i + j) ∧ φ (i + j) < θ (i + 1) ∧ φ (i + j) ≠ θ i := by
  set G : ℝ × ℝ → ℝ := fun z => g (c, z.2)
  have hG : ContDiff ℝ ∞ G := hg.comp (contDiff_const.prodMk contDiff_snd)
  have hGd : ∀ z : ℝ × ℝ, fderiv ℝ G z (0, 1) = fderiv ℝ g (c, z.2) (0, 1) := fun z =>
    (hasDerivAt_edge hG z.1 z.2).unique (hasDerivAt_edge hg c z.2)
  have hne : ∀ t ∈ Icc ta tb, ∀ z : ℝ × ℝ, G z = t → fderiv ℝ G z (0, 1) ≠ 0 :=
    fun t ht z hz => by
      rw [hGd]
      refine hedge _ hc ?_
      rw [show g (c, z.2) = t from hz]
      exact ht
  have hreg : ∀ t ∈ Icc ta tb, IsRegularLevel G t := fun t ht =>
    { smooth := hG
      period := fun z => by
        show g (c, z.2 + 1) = g (c, z.2)
        simpa using hper (c, z.2)
      regular := fun z _ hzt h0 => hne t ht z hzt (by rw [h0]; rfl)
      edge := fun z _ hzt => hne t ht z hzt }
  obtain ⟨T, hT⟩ := exists_isLevelFlow_of_levels hlt.le hreg
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set ψ := fun i => (T (0, 1, (c, θ i))).2
  have hψ : IsCrossings (fun s => g (c, s)) tb ψ :=
    (hT.isCrossings hc h0 h1 (hθ.congr_zero fun s => by simp [G])).of_zero fun s => by simp [G]
  obtain ⟨j, hj⟩ := hψ.exists_shift hφ
  have hn : n' = n := by
    have h2 : ψ (0 + n) = ψ 0 + 1 := by
      simp only [ψ]
      rw [hθp, show ((c, θ 0 + 1) : ℝ × ℝ) = (c, θ 0) + (0, ((1 : ℤ) : ℝ)) by simp, hT.add_int]
      simp
    rw [hj, hj, ← hφp] at h2
    have := hφ.mono.injective h2
    omega
  refine ⟨hn, j, ⟨fun a b hab => hφ.mono (by omega), fun s => ⟨fun hs => ?_, ?_⟩⟩, fun i => ?_⟩
  · obtain ⟨a, ha⟩ := (hφ.iff s).1 hs
    exact ⟨a - j, by simpa using ha⟩
  · rintro ⟨a, rfl⟩
    exact (hφ.iff _).2 ⟨_, rfl⟩
  have hcov : ∀ s ∈ uIcc (θ i) (φ (i + j)),
      g (c, s) ∈ Icc ta tb ∧ (g (c, s) = ta → s = θ i) := fun s hs => by
    rw [← hj] at hs
    obtain ⟨u, hu, hus⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
      (f := fun u => (T (0, u, (c, θ i))).2) (by fun_prop) (by simpa [ψ, hT.refl] using hs)
    rw [uIcc_of_le zero_le_one] at hu
    have h := (hT.mem 0 h0 u hu (c, θ i) hc.le
      (by simp [G, (hθ.iff _).2 ⟨i, rfl⟩])).2
    simp only [G, hus, sub_eq_zero] at h
    refine ⟨h ▸ segment_height_mem hlt.le hu, fun he => ?_⟩
    obtain rfl : u = 0 := by
      rw [h, add_eq_left, mul_eq_zero] at he
      exact he.resolve_right (sub_pos.2 hlt).ne'
    rw [← hus]
    simp [hT.refl]
  have hnot : ∀ m, m ≠ i → θ m ∉ uIcc (θ i) (φ (i + j)) := fun m hm hs =>
    hm (hθ.mono.injective ((hcov _ hs).2 ((hθ.iff _).2 ⟨m, rfl⟩)))
  have hlti := hθ.mono (sub_one_lt i)
  have hlti' := hθ.mono (lt_add_one i)
  refine ⟨hcov, lt_of_not_ge fun hle => hnot (i - 1) (by omega) ?_,
    lt_of_not_ge fun hle => hnot (i + 1) (by omega) ?_, fun he => ?_⟩
  · exact mem_uIcc.2 (Or.inr ⟨hle, hlti.le⟩)
  · exact mem_uIcc.2 (Or.inl ⟨hlti'.le, hle⟩)
  · exact hlt.ne ((((hθ.iff _).2 ⟨i, rfl⟩).symm.trans (he ▸ (hφ.iff _).2 ⟨_, rfl⟩) :))

/-- **Spanning families of two levels are numbered in step**, with the same shift from the left
edge to the right one, when the height is regular along the edges between the levels. -/
theorem exists_levelAlign (hlt : ta < tb) (hga : IsRegularLevel g ta)
    (hedge : ∀ z : ℝ × ℝ, |z.1| = 1 → g z ∈ Icc ta tb → fderiv ℝ g z (0, 1) ≠ 0)
    (F : IsSpanningFamily g ta n τ θ θ' w) (hθ : IsCrossings (fun s => g (-1, s)) ta θ)
    (hθ' : IsCrossings (fun s => g (1, s)) ta θ') (F' : IsSpanningFamily g tb n' τ' φ φ' v)
    (hφ : IsCrossings (fun s => g (-1, s)) tb φ) (hφ' : IsCrossings (fun s => g (1, s)) tb φ') :
    n' = n ∧ ∃ j j' : ℤ, j + τ' = τ + j' ∧
      IsSpanningFamily g tb n τ (fun i => φ (i + j)) (fun i => φ' (i + j')) (fun i => v (i + j)) ∧
      IsCrossings (fun s => g (-1, s)) tb (fun i => φ (i + j)) ∧
      IsCrossings (fun s => g (1, s)) tb (fun i => φ' (i + j')) ∧
      ∀ i, ({-1} ×ˢ uIcc (θ i) (φ (i + j)) : Set (ℝ × ℝ)) ⊆ bandDomain g ta tb ∧
        ({1} ×ˢ uIcc (θ' i) (φ' (i + j')) : Set (ℝ × ℝ)) ⊆ bandDomain g ta tb := by
  have hg := hga.smooth
  have hp : ∀ {t n τ θ θ'} {w : ℤ → ℝ → ℝ × ℝ}, IsSpanningFamily g t n τ θ θ' w → ∀ i,
      θ (i + n) = θ i + 1 ∧ θ' (i + n) = θ' i + 1 := fun {t n τ θ θ' w} F i => by
    have h1 := congrArg Prod.snd (F.period i (-1))
    have h2 := congrArg Prod.snd (F.period (i - τ) 1)
    rw [F.left, F.left] at h1
    rw [F.right, F.right, show i - τ + n + τ = i + n by ring, sub_add_cancel] at h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  have hl : |(-1 : ℝ)| = 1 := by simp
  have hr : |(1 : ℝ)| = 1 := by simp
  obtain ⟨hn, j, hjφ, hj⟩ := exists_edge_shift hg hga.period hl hlt hedge hθ hφ
    (fun i => (hp F i).1) fun i => (hp F' i).1
  obtain ⟨-, j', hjφ', hj'⟩ := exists_edge_shift hg hga.period hr hlt hedge hθ' hφ'
    (fun i => (hp F i).2) fun i => (hp F' i).2
  -- two crossings of the upper level between a rising crossing of the lower one and the next
  have hd : ∀ i, ∃ d ≠ 0, HasDerivAt (fun s => g (-1, s)) d (θ i) := fun i =>
    ⟨_, hga.edge (-1, θ i) hl ((hθ.iff _).2 ⟨i, rfl⟩), hasDerivAt_edge hg _ _⟩
  have hgc : Continuous fun s => g (-1, s) := hg.continuous.comp (by fun_prop)
  obtain ⟨l, d, hdpos, hdl⟩ := hθ.exists_deriv_pos hgc hd
  have hhigh : ∀ i, g (-1, φ (i + j)) = tb := fun i => (hφ.iff _).2 ⟨_, rfl⟩
  have hnext : ∀ s ∈ Ioo (θ (l + 1)) (θ (l + 1 + 1)), g (-1, s) < ta := fun s hs => by
    obtain ⟨d', hd0, hd'⟩ := hd (l + 1)
    refine hθ.lt_of_deriv_neg hgc hd' (hd0.lt_or_gt.resolve_right fun hpos => ?_) hs
    have hm : (θ l + θ (l + 1)) / 2 ∈ Ioo (θ l) (θ (l + 1)) := by
      have := hθ.mono (lt_add_one l)
      constructor <;> linarith
    have h1 := hθ.gt_of_deriv_pos hgc hdl hdpos hm
    have h2 := hθ.lt_of_deriv_pos_left hgc hd' hpos (k := l + 1) (by simpa using hm)
    linarith
  have hfirst : θ l < φ (l + j) ∧ φ (l + j) < θ (l + 1) := by
    obtain ⟨-, hlo, hhi, hne⟩ := hj l
    refine ⟨(lt_or_gt_of_ne hne).resolve_left fun h => ?_, hhi⟩
    linarith [hθ.lt_of_deriv_pos_left hgc hdl hdpos ⟨hlo, h⟩, hhigh l]
  have hsecond : θ l < φ (l + 1 + j) ∧ φ (l + 1 + j) < θ (l + 1) := by
    obtain ⟨-, hlo, hhi, hne⟩ := hj (l + 1)
    rw [add_sub_cancel_right] at hlo
    refine ⟨hlo, (lt_or_gt_of_ne hne).resolve_right fun h => ?_⟩
    linarith [hnext _ ⟨h, hhi⟩, hhigh (l + 1)]
  -- so the arcs from them end between the same two ends
  have hends : ∀ m, θ l < φ (m + j) → φ (m + j) < θ (l + 1) →
      m + j + τ' - j' = l + τ ∨ m + j + τ' - j' = l + τ + 1 := fun m hm hm' => by
    have hM : φ' (m + j + τ') = φ' (m + j + τ' - j' + j') := by rw [sub_add_cancel]
    obtain ⟨-, hlo, hhi, -⟩ := hj' (m + j + τ' - j')
    rw [← hM] at hlo hhi
    have hdiff : ∀ i, φ' (m + j + τ') ≠ θ' i := fun i he => hlt.ne
      ((((hθ'.iff _).2 ⟨i, rfl⟩).symm.trans (he ▸ (hφ'.iff _).2 ⟨_, rfl⟩) :))
    have hapart : ∀ i, (∀ y ∈ Icc (-1 : ℝ) 1, ∀ y' ∈ Icc (-1 : ℝ) 1, w i y ≠ v (m + j) y') :=
      fun i y hy y' hy' he => hlt.ne
        (by rw [← (F.arc i).level y hy, he, (F'.arc (m + j)).level y' hy'])
    have habove : θ' (l + τ) < φ' (m + j + τ') := by
      refine (lt_or_gt_of_ne (hdiff _)).resolve_left fun h => ?_
      obtain ⟨y, hy, y', hy', he⟩ := exists_meet_of_crossed
        (F.arc l).smooth.continuous.continuousOn (F'.arc (m + j)).smooth.continuous.continuousOn
        (fun _ => (F.arc l).abs_fst_le) (fun _ => (F'.arc (m + j)).abs_fst_le)
        (by rw [F.left]) (by rw [F'.left]) (by rw [F.right]) (by rw [F'.right])
        (by rw [F.left, F'.left]; exact hm) (by rw [F.right, F'.right]; exact h)
      exact hapart l y hy y' hy' he
    have hbelow : φ' (m + j + τ') < θ' (l + τ + 1) := by
      refine (lt_or_gt_of_ne (hdiff _)).resolve_right fun h => ?_
      obtain ⟨y, hy, y', hy', he⟩ := exists_meet_of_crossed
        (F'.arc (m + j)).smooth.continuous.continuousOn
        (F.arc (l + 1)).smooth.continuous.continuousOn
        (fun _ => (F'.arc (m + j)).abs_fst_le) (fun _ => (F.arc (l + 1)).abs_fst_le)
        (by rw [F'.left]) (by rw [F.left]) (by rw [F'.right]) (by rw [F.right])
        (by rw [F.left, F'.left]; exact hm')
        (by rw [F.right, F'.right, add_right_comm l 1 τ]; exact h)
      exact hapart (l + 1) y' hy' y hy he.symm
    have h1 := hθ'.mono.lt_iff_lt.1 (hlo.trans hbelow)
    have h2 := hθ'.mono.lt_iff_lt.1 (habove.trans hhi)
    omega
  have hτ : j + τ' = τ + j' := by
    have h1 := hends l hfirst.1 hfirst.2
    have h2 := hends (l + 1) hsecond.1 hsecond.2
    omega
  refine ⟨hn, j, j', hτ, ⟨fun i => F'.arc _, fun i => F'.left _, fun i => ?_, fun i y => ?_,
    fun a b y hy y' hy' he => ?_⟩, hjφ, hjφ', fun i => ⟨?_, ?_⟩⟩
  · rw [F'.right, show i + j + τ' = i + τ + j' by linarith]
  · subst hn
    rw [add_right_comm, F'.period]
  · exact ⟨add_right_cancel (F'.eq_of_meet _ _ y hy y' hy' he).1,
      (F'.eq_of_meet _ _ y hy y' hy' he).2⟩
  · rintro ⟨x, s⟩ ⟨hx, hs⟩
    obtain rfl : x = -1 := hx
    exact ⟨hl.le, ((hj i).1 s hs).1⟩
  · rintro ⟨x, s⟩ ⟨hx, hs⟩
    obtain rfl : x = 1 := hx
    exact ⟨hr.le, ((hj' i).1 s hs).1⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {γ : ℝ → M}
  {a : ℝ × ℝ → M} {h : M → ℝ} {t : ℝ} {P : Finset {y : M // h y = t}}
  {C : ZMod n → C(unitInterval, {y : M // h y = t})}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The graph of a level numbered from another arc. -/
theorem IsBandGraph.shift {j j' : ℤ} (G : IsBandGraph γ a h t τ' φ φ' v P C)
    (hτ : j + τ' = τ + j') :
    IsBandGraph γ a h t τ (fun i => φ (i + j)) (fun i => φ' (i + j')) (fun i => v (i + j)) P
      fun l => C (l + (j : ZMod n)) where
  family :=
    { arc := fun i => G.family.arc _
      left := fun i => G.family.left _
      right := fun i => by rw [G.family.right, show i + j + τ' = i + τ + j' by linarith]
      period := fun i y => by rw [add_right_comm, G.family.period]
      eq_of_meet := fun a b y hy y' hy' he =>
        ⟨add_right_cancel (G.family.eq_of_meet _ _ y hy y' hy' he).1,
          (G.family.eq_of_meet _ _ y hy y' hy' he).2⟩ }
  regular := G.regular
  left_zero s hs := by
    obtain ⟨i, rfl⟩ := G.left_zero s hs
    exact ⟨i - j, by simp⟩
  right_zero s hs := by
    obtain ⟨i, rfl⟩ := G.right_zero s hs
    exact ⟨i - j', by simp⟩
  vertices := G.vertices
  arcs l s := by
    rw [← G.arcs, Int.cast_add]

end Manifold3.SeifertIsotopy

end
