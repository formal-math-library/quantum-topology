/-
The signed number of zeros is invariant under homotopy.
-/
import Canon.Lemmas.Manifold.SignedZeros.Segment

/-!
# The signed number of zeros of a continuous map

Let `f` be continuous on an open subset of an oriented manifold, with values in the model space,
and let its zeros form a compact set.  The smooth maps near `f` with regular zeros have the same
number of zeros near this set, counted with signs: the number of zeros of `f`.  It does not change
along a homotopy whose zeros form a compact set.

## Main definitions

* `SignedZeros.HasZeroNumber κ V f n`: the number of zeros of `f` in `V` is `n`.

## Main results

* `SignedZeros.IsOrientedAtlas.exists_smooth_regular`: approximation by smooth maps with regular
  zeros.
* `SignedZeros.IsOrientedAtlas.hasZeroNumber_of_regular`: regular zeros are counted with signs.
* `SignedZeros.IsOrientedAtlas.hasZeroNumber_eq_of_homotopy`,
  `SignedZeros.IsOrientedAtlas.hasZeroNumber_of_homotopy`,
  `SignedZeros.IsOrientedAtlas.count_eq_of_homotopy`: homotopy invariance.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SignedZeros

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : X → OpenPartialHomeomorph X E} {K V : Set X} {f g : X → E} {n n' : ℤ}

variable (κ) in
/-- The *number of zeros* of `f` in the open set `V` is `n`: near the zeros the smooth maps close
to `f` that have regular zeros have `n` zeros, with signs. -/
def HasZeroNumber (V : Set X) (f : X → E) (n : ℤ) : Prop :=
  ∃ (K : Set X) (ε : ℝ), IsCompact K ∧ K ⊆ V ∧ (∀ x ∈ V, f x = 0 → x ∈ interior K) ∧ 0 < ε ∧
    ∀ g : X → E, (∀ x ∈ K, SmoothAt κ g x) → (∀ x ∈ K, g x = 0 → jacobianSign κ g x ≠ 0) →
      (∀ x ∈ K, ‖g x - f x‖ < ε) → count κ g K = n

/-- Points where the map is not zero do not matter. -/
theorem HasZeroNumber.mono {V' : Set X} (h : HasZeroNumber κ V f n) (hV : V ⊆ V')
    (h0 : ∀ x ∈ V', f x = 0 → x ∈ V) : HasZeroNumber κ V' f n := by
  obtain ⟨K, ε, hK, hKV, hz, hε, hn⟩ := h
  exact ⟨K, ε, hK, hKV.trans hV, fun x hx hx0 => hz x (h0 x hx hx0) hx0, hε, hn⟩

omit [NormedSpace ℝ E] in
/-- A continuous map without zeros on a compact set is bounded below there. -/
theorem exists_pos_le_norm {C : Set X} (hC : IsCompact C) (hf : ∀ x ∈ C, ContinuousAt f x)
    (h0 : ∀ x ∈ C, f x ≠ 0) : ∃ m > (0 : ℝ), ∀ x ∈ C, m ≤ ‖f x‖ :=
  hC.exists_forall_le' (a := (0 : ℝ)) (fun x hx => (hf x hx).norm.continuousWithinAt)
    fun x hx => norm_pos_iff.2 (h0 x hx)

namespace IsOrientedAtlas

variable [FiniteDimensional ℝ E] (hκ : IsOrientedAtlas κ)
include hκ

/-- Compact sets have compact neighbourhoods in given open sets. -/
theorem exists_isCompact_between {Z : Set X} (hZ : IsCompact Z) (hV : IsOpen V) (hZV : Z ⊆ V) :
    ∃ K, IsCompact K ∧ Z ⊆ interior K ∧ K ⊆ V := by
  have hball : ∀ z ∈ Z, ∃ K, IsCompact K ∧ K ∈ 𝓝 z ∧ K ⊆ V := fun z hz => by
    have hzs := hκ.mem_source z
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
      ((κ z).open_target.mem_nhds ((κ z).map_source hzs))
      ((κ z).tendsto_symm hzs (hV.mem_nhds (hZV hz))))
    refine ⟨(κ z).symm '' closedBall (κ z z) r, (isCompact_closedBall _ _).image_of_continuousOn
      ((κ z).continuousOn_symm.mono fun p hp => (h hp).1), ?_, ?_⟩
    · filter_upwards [(κ z).open_source.mem_nhds hzs,
        (κ z).continuousAt hzs (closedBall_mem_nhds _ hr)] with y hy hy'
      exact ⟨κ z y, hy', (κ z).left_inv hy⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (h hp).2
  choose! L hLc hLn hLV using hball
  obtain ⟨T, hTZ, hT⟩ := hZ.elim_nhds_subcover (fun z => interior (L z))
    fun z hz => interior_mem_nhds.2 (hLn z hz)
  refine ⟨⋃ z ∈ T, L z, T.isCompact_biUnion fun z hz => hLc z (hTZ z hz), fun x hx => ?_,
    iUnion₂_subset fun z hz => hLV z (hTZ z hz)⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hT hx)
  exact interior_mono (subset_biUnion_of_mem (u := L) hz) hxz

variable [T2Space X]

/-- **Approximation** of a continuous map by smooth maps with regular zeros, on a compact set. -/
theorem exists_smooth_regular (hK : IsCompact K) (hf : ∀ x ∈ K, ContinuousAt f x) {ε : ℝ}
    (hε : 0 < ε) : ∃ g : X → E, (∀ x ∈ K, SmoothAt κ g x) ∧
      (∀ x ∈ K, g x = 0 → jacobianSign κ g x ≠ 0) ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hball : ∀ z ∈ K, ∃ r, 0 < r ∧ closedBall (κ z z) r ⊆ (κ z).target ∧
      ∀ p ∈ closedBall (κ z z) r, ‖f z - f ((κ z).symm p)‖ < ε / 2 := fun z hz => by
    have hzs := hκ.mem_source z
    have h2 : ∀ᶠ y in 𝓝 z, ‖f z - f y‖ < ε / 2 :=
      (continuousAt_const.sub (hf z hz)).norm.eventually (gt_mem_nhds (by simpa using half_pos hε))
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
      ((κ z).open_target.mem_nhds ((κ z).map_source hzs)) ((κ z).tendsto_symm hzs h2))
    exact ⟨r, hr, fun p hp => (h hp).1, fun p hp => (h hp).2⟩
  choose! r hr using hball
  choose! ρ hρ using fun z (hz : z ∈ K) => hκ.exists_bump (hr z hz).1 (hr z hz).2.1
  obtain ⟨T, hTK, hT⟩ := hK.elim_nhds_subcover (fun z => {x | ρ z x = 1})
    fun z hz => (hρ z hz).2.2.1
  let S : X → ℝ := fun x => ∑ a ∈ T, ρ a x
  have hS : ∀ x ∈ K, 0 < S x := fun x hx => by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hT hx)
    have hxa' : ρ a x = 1 := hxa
    exact Finset.sum_pos' (fun b hb => ((hρ b (hTK b hb)).2.1 x).1) ⟨a, ha, by simp [hxa']⟩
  let g₀ : X → E := fun x => (S x)⁻¹ • ∑ a ∈ T, ρ a x • f a
  have hg₀ : ∀ x ∈ K, SmoothAt κ g₀ x := fun x hx => by
    have hρs : ∀ a ∈ T, SmoothAt κ (ρ a) x := fun a ha => (hρ a (hTK a ha)).1 x
    refine ContDiffAt.smul (ContDiffAt.inv (ContDiffAt.sum hρs) ?_)
      (ContDiffAt.sum fun a ha => ContDiffAt.smul (hρs a ha) contDiffAt_const)
    rw [(κ x).left_inv (hκ.mem_source x)]
    exact (hS x hx).ne'
  have hclose : ∀ x ∈ K, ‖g₀ x - f x‖ ≤ ε / 2 := fun x hx => by
    have h1 : g₀ x - f x = (S x)⁻¹ • ∑ a ∈ T, ρ a x • (f a - f x) := by
      simp only [g₀, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [show (∑ a ∈ T, ρ a x) = S x from rfl, inv_smul_smul₀ (hS x hx).ne']
    have h2 : ∀ a ∈ T, ‖ρ a x • (f a - f x)‖ ≤ ρ a x * (ε / 2) := fun a ha => by
      rw [norm_smul, Real.norm_of_nonneg ((hρ a (hTK a ha)).2.1 x).1]
      by_cases h : x ∈ (κ a).symm '' closedBall (κ a a) (r a / 2)
      · obtain ⟨p, hp, rfl⟩ := h
        exact mul_le_mul_of_nonneg_left ((hr a (hTK a ha)).2.2 p (closedBall_subset_closedBall
          (by linarith [(hr a (hTK a ha)).1]) hp)).le ((hρ a (hTK a ha)).2.1 _).1
      · simp [(hρ a (hTK a ha)).2.2.2 x h]
    rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg (hS x hx).le, inv_mul_le_iff₀ (hS x hx)]
    exact (norm_sum_le_of_le _ h2).trans_eq (Finset.sum_mul _ _ _).symm
  obtain ⟨v, hv, hvε⟩ := (Measure.dense_of_ae (hκ.ae_regular μ hK hg₀)).inter_nhds_nonempty
    (ball_mem_nhds (0 : E) (half_pos hε))
  refine ⟨fun x => g₀ x - v, fun x hx => ContDiffAt.sub (hg₀ x hx) contDiffAt_const,
    fun x hx h0 => ?_, fun x hx => ?_⟩
  · rw [jacobianSign_sub_const]
    exact hv x hx (sub_eq_zero.1 h0)
  · have h1 := norm_sub_le (g₀ x - f x) v
    have h2 := hclose x hx
    have h3 := mem_ball_zero_iff.1 hvε
    rw [show g₀ x - v - f x = g₀ x - f x - v by abel]
    linarith

/-- The number of zeros is unique. -/
theorem hasZeroNumber_unique (hV : IsOpen V) (hf : ContinuousOn f V) (h : HasZeroNumber κ V f n)
    (h' : HasZeroNumber κ V f n') : n = n' := by
  obtain ⟨K, ε, hK, hKV, hKz, hε, hn⟩ := h
  obtain ⟨K', ε', hK', hKV', hKz', hε', hn'⟩ := h'
  have hfa : ∀ x ∈ K ∪ K', ContinuousAt f x := fun x hx =>
    hf.continuousAt (hV.mem_nhds (union_subset hKV hKV' hx))
  obtain ⟨m, hm, hmf⟩ := exists_pos_le_norm
    ((hK.union hK').diff (isOpen_interior (s := K) |>.inter (isOpen_interior (s := K'))))
    (fun x hx => hfa x hx.1) fun x hx h0 =>
      hx.2 ⟨hKz x (union_subset hKV hKV' hx.1) h0, hKz' x (union_subset hKV hKV' hx.1) h0⟩
  obtain ⟨g, hg, hgr, hgf⟩ := hκ.exists_smooth_regular (hK.union hK') hfa
    (lt_min (lt_min hε hε') hm)
  have hz : ∀ x ∈ K ∪ K', g x = 0 → x ∈ interior K ∩ interior K' := fun x hx h0 => by
    by_contra hx'
    have h1 := hgf x hx
    rw [h0, zero_sub, norm_neg] at h1
    exact absurd (hmf x ⟨hx, hx'⟩) (not_le.2 (h1.trans_le (min_le_right _ _)))
  rw [← hn g (fun x hx => hg x (.inl hx)) (fun x hx => hgr x (.inl hx)) fun x hx =>
      (hgf x (.inl hx)).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
    ← hn' g (fun x hx => hg x (.inr hx)) (fun x hx => hgr x (.inr hx)) fun x hx =>
      (hgf x (.inr hx)).trans_le ((min_le_left _ _).trans (min_le_right _ _))]
  refine finsum_mem_congr (ext fun x => ?_) fun _ _ => rfl
  exact ⟨fun hx => ⟨interior_subset (hz x (.inl hx.1) hx.2).2, hx.2⟩,
    fun hx => ⟨interior_subset (hz x (.inr hx.1) hx.2).1, hx.2⟩⟩

/-- Smooth maps with regular zeros near `f` have the same number of zeros. -/
theorem count_eq_of_norm_lt (hK : IsCompact K) {g g' : X → E} {m : ℝ}
    (hm : ∀ x ∈ K \ interior K, m ≤ ‖f x‖) (hg : ∀ x ∈ K, SmoothAt κ g x)
    (hg' : ∀ x ∈ K, SmoothAt κ g' x) (hgr : ∀ x ∈ K, g x = 0 → jacobianSign κ g x ≠ 0)
    (hgr' : ∀ x ∈ K, g' x = 0 → jacobianSign κ g' x ≠ 0) (hgf : ∀ x ∈ K, ‖g x - f x‖ < m)
    (hgf' : ∀ x ∈ K, ‖g' x - f x‖ < m) : count κ g K = count κ g' K := by
  refine hκ.count_eq_of_segment hK hg hg' (fun x hx s hs h0 => ?_) hgr hgr'
  by_contra hxi
  have h1 : -f x = (1 - s) • (g x - f x) + s • (g' x - f x) := by
    rw [← zero_sub, ← h0]
    module
  have h2 := (convex_ball (0 : E) m) (mem_ball_zero_iff.2 (hgf x hx))
    (mem_ball_zero_iff.2 (hgf' x hx)) (sub_nonneg.2 hs.2) hs.1 (by ring)
  rw [← h1, mem_ball_zero_iff, norm_neg] at h2
  exact absurd (hm x ⟨hx, hxi⟩) (not_le.2 h2)

/-- **Regular zeros** are counted with their signs. -/
theorem hasZeroNumber_of_regular (hV : IsOpen V) (hc : IsCompact (V ∩ f ⁻¹' {0}))
    (hs : ∀ x ∈ V, f x = 0 → (∀ᶠ y in 𝓝 x, SmoothAt κ f y) ∧ jacobianSign κ f x ≠ 0) :
    HasZeroNumber κ V f (count κ f V) := by
  obtain ⟨K, hK, hZK, hKV⟩ := hκ.exists_isCompact_between hc
    (hV.inter (isOpen_setOfPred_eventually_nhds (p := SmoothAt κ f)))
    fun x hx => ⟨hx.1, (hs x hx.1 hx.2).1⟩
  have hfK : ∀ x ∈ K, SmoothAt κ f x := fun x hx => (hKV hx).2.self_of_nhds
  obtain ⟨m, hm, hmf⟩ := exists_pos_le_norm (hK.diff isOpen_interior)
    (fun x hx => hκ.continuousAt (hfK x hx.1)) fun x hx h0 => hx.2 (hZK ⟨(hKV hx.1).1, h0⟩)
  have hfr : ∀ x ∈ K, f x = 0 → jacobianSign κ f x ≠ 0 := fun x hx h0 => (hs x (hKV hx).1 h0).2
  refine ⟨K, m, hK, fun x hx => (hKV hx).1, fun x hx h0 => hZK ⟨hx, h0⟩, hm, fun g hg hgr hgf => ?_⟩
  rw [← hκ.count_eq_of_norm_lt hK hmf hfK hg hfr hgr (fun x _ => by simpa using hm) hgf]
  refine finsum_mem_congr (ext fun x => ?_) fun _ _ => rfl
  exact ⟨fun hx => ⟨(hKV hx.1).1, hx.2⟩, fun hx => ⟨interior_subset (hZK hx), hx.2⟩⟩

variable {Ω : Set (ℝ × X)} {F : ℝ → X → E}

/-- Along a homotopy the number of zeros exists and is locally constant. -/
theorem exists_eventually_hasZeroNumber (hΩ : IsOpen Ω)
    (hF : ContinuousOn (fun q : ℝ × X => F q.1 q.2) Ω)
    (hc : IsCompact {q ∈ Ω | q.1 ∈ Icc (0 : ℝ) 1 ∧ F q.1 q.2 = 0}) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∃ n, ∀ᶠ t in 𝓝[Icc 0 1] t₀, HasZeroNumber κ {x | (t, x) ∈ Ω} (F t) n := by
  have hFa : ∀ q ∈ Ω, ContinuousAt (fun q : ℝ × X => F q.1 q.2) q := fun q hq =>
    hF.continuousAt (hΩ.mem_nhds hq)
  have hFt : ∀ t x, (t, x) ∈ Ω → ContinuousAt (F t) x := fun t x hx =>
    (hFa (t, x) hx).comp (f := fun y => (t, y)) (by fun_prop)
  set Z := {q ∈ Ω | q.1 ∈ Icc (0 : ℝ) 1 ∧ F q.1 q.2 = 0}
  have hZt : IsCompact {x | (t₀, x) ∈ Z} := by
    have h : IsCompact (Z ∩ Prod.fst ⁻¹' {t₀}) :=
      hc.inter_right (isClosed_singleton.preimage continuous_fst)
    convert h.image continuous_snd using 1
    ext x
    exact ⟨fun hx => ⟨(t₀, x), ⟨hx, rfl⟩, rfl⟩, by rintro ⟨⟨t, x⟩, ⟨hx, rfl⟩, rfl⟩; exact hx⟩
  obtain ⟨K, hK, hZK, hKΩ⟩ := hκ.exists_isCompact_between hZt
    (hΩ.preimage (f := fun x => (t₀, x)) (by fun_prop)) fun x hx => hx.1
  obtain ⟨m, hm, hmf⟩ := exists_pos_le_norm (hK.diff isOpen_interior)
    (fun x hx => hFt t₀ x (hKΩ hx.1)) fun x hx h0 => hx.2 (hZK ⟨hKΩ hx.1, ht₀, h0⟩)
  -- the number is that of any regular map near the one at `t₀`
  obtain ⟨n, hn⟩ : ∃ n, ∀ g : X → E, (∀ x ∈ K, SmoothAt κ g x) →
      (∀ x ∈ K, g x = 0 → jacobianSign κ g x ≠ 0) → (∀ x ∈ K, ‖g x - F t₀ x‖ < m) →
      count κ g K = n := by
    obtain ⟨g, hg, hgr, hgf⟩ := hκ.exists_smooth_regular hK (fun x hx => hFt t₀ x (hKΩ hx)) hm
    exact ⟨count κ g K, fun g' hg' hgr' hgf' =>
      hκ.count_eq_of_norm_lt hK hmf hg' hg hgr' hgr hgf' hgf⟩
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, (t, x) ∈ Ω ∧ ‖F t x - F t₀ x‖ < m / 2 := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have h2 : ContinuousAt (fun q : ℝ × X => ‖F q.1 q.2 - F t₀ q.2‖) (t₀, x) :=
      ((hFa (t₀, x) (hKΩ hx)).sub ((hFt t₀ x (hKΩ hx)).comp (f := Prod.snd) (by fun_prop))).norm
    exact inter_mem (hΩ.mem_nhds (hKΩ hx))
      (h2.eventually (gt_mem_nhds (by simpa using half_pos hm)))
  have h2 : ∀ᶠ t in 𝓝 t₀, t ∉ Prod.fst '' (Z ∩ Prod.snd ⁻¹' (interior K)ᶜ) := by
    refine ((hc.inter_right (isOpen_interior.isClosed_compl.preimage continuous_snd)).image
      continuous_fst).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨⟨t, x⟩, ⟨hx, hxK⟩, rfl⟩
    exact hxK (hZK hx)
  refine ⟨n, ?_⟩
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with
    t ht1 ht2 ht
  refine ⟨K, m / 2, hK, fun x hx => (ht1 x hx).1, fun x hx h0 => ?_, half_pos hm,
    fun g hg hgr hgf => hn g hg hgr fun x hx => ?_⟩
  · by_contra hxK
    exact ht2 ⟨(t, x), ⟨⟨hx, ht, h0⟩, hxK⟩, rfl⟩
  · have h3 := norm_add_le (g x - F t x) (F t x - F t₀ x)
    rw [sub_add_sub_cancel] at h3
    linarith [hgf x hx, (ht1 x hx).2]

/-- **Homotopy invariance** of the number of zeros: along a homotopy with compact zero set it is
constant. -/
theorem hasZeroNumber_eq_of_homotopy (hΩ : IsOpen Ω)
    (hF : ContinuousOn (fun q : ℝ × X => F q.1 q.2) Ω)
    (hc : IsCompact {q ∈ Ω | q.1 ∈ Icc (0 : ℝ) 1 ∧ F q.1 q.2 = 0})
    (h : HasZeroNumber κ {x | (0, x) ∈ Ω} (F 0) n)
    (h' : HasZeroNumber κ {x | (1, x) ∈ Ω} (F 1) n') : n = n' := by
  have huniq : ∀ {t n n'}, HasZeroNumber κ {x | (t, x) ∈ Ω} (F t) n →
      HasZeroNumber κ {x | (t, x) ∈ Ω} (F t) n' → n = n' := fun {t _ _} h h' =>
    hκ.hasZeroNumber_unique (hΩ.preimage (f := fun x => (t, x)) (by fun_prop))
      (hF.comp (f := fun x => (t, x)) (by fun_prop) fun _ hx => hx) h h'
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n, HasZeroNumber κ {x | (t, x) ∈ Ω} (F t) n := fun t ht => by
    obtain ⟨n, hn⟩ := hκ.exists_eventually_hasZeroNumber hΩ hF hc ht
    exact ⟨n, hn.self_of_nhdsWithin ht⟩
  choose! d hd using hex
  have hd' : ContinuousOn d (Icc 0 1) := fun t₀ ht₀ => by
    obtain ⟨n, hn⟩ := hκ.exists_eventually_hasZeroNumber hΩ hF hc ht₀
    refine (continuousWithinAt_const (b := n)).congr_of_eventuallyEq ?_
      (huniq (hd t₀ ht₀) (hn.self_of_nhdsWithin ht₀))
    filter_upwards [hn, self_mem_nhdsWithin] with t ht hts using huniq (hd t hts) ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [huniq h (hd 0 h0), huniq h' (hd 1 h1)]
  exact isPreconnected_Icc.constant hd' h0 h1

/-- The number of zeros is carried along a homotopy with compact zero set. -/
theorem hasZeroNumber_of_homotopy (hΩ : IsOpen Ω)
    (hF : ContinuousOn (fun q : ℝ × X => F q.1 q.2) Ω)
    (hc : IsCompact {q ∈ Ω | q.1 ∈ Icc (0 : ℝ) 1 ∧ F q.1 q.2 = 0})
    (h : HasZeroNumber κ {x | (0, x) ∈ Ω} (F 0) n) :
    HasZeroNumber κ {x | (1, x) ∈ Ω} (F 1) n := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨n', hn'⟩ := hκ.exists_eventually_hasZeroNumber hΩ hF hc h1
  rw [hκ.hasZeroNumber_eq_of_homotopy hΩ hF hc h (hn'.self_of_nhdsWithin h1)]
  exact hn'.self_of_nhdsWithin h1

/-- **Homotopy invariance** of the signed number of regular zeros. -/
theorem count_eq_of_homotopy (hΩ : IsOpen Ω)
    (hF : ContinuousOn (fun q : ℝ × X => F q.1 q.2) Ω)
    (hc : IsCompact {q ∈ Ω | q.1 ∈ Icc (0 : ℝ) 1 ∧ F q.1 q.2 = 0})
    (hs : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ x, (t, x) ∈ Ω → F t x = 0 →
      (∀ᶠ y in 𝓝 x, SmoothAt κ (F t) y) ∧ jacobianSign κ (F t) x ≠ 0) :
    count κ (F 0) {x | (0, x) ∈ Ω} = count κ (F 1) {x | (1, x) ∈ Ω} := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 →
      HasZeroNumber κ {x | (t, x) ∈ Ω} (F t) (count κ (F t) {x | (t, x) ∈ Ω}) := by
    refine fun t ht h01 => hκ.hasZeroNumber_of_regular
      (hΩ.preimage (f := fun x => (t, x)) (by fun_prop)) ?_ fun x hx h0 => hs t h01 x hx h0
    have h := (hc.inter_right ((isClosed_singleton (x := t)).preimage continuous_fst)).image
      continuous_snd
    convert h using 1
    ext x
    exact ⟨fun hx => ⟨(t, x), ⟨⟨hx.1, ht, hx.2⟩, rfl⟩, rfl⟩,
      by rintro ⟨⟨t, x⟩, ⟨hx, rfl⟩, rfl⟩; exact ⟨hx.1, hx.2.2⟩⟩
  exact hκ.hasZeroNumber_eq_of_homotopy hΩ hF hc (key 0 (left_mem_Icc.2 zero_le_one) (.inl rfl))
    (key 1 (right_mem_Icc.2 zero_le_one) (.inr rfl))

end IsOrientedAtlas

end SignedZeros
