/-
The ends of a deck transformation beside a complete leaf.
-/
import Canon.Lemmas.Surface.FlatCover.Lines
import Canon.Lemmas.Surface.FlatCover.Crossing.Tails
import Mathlib.GroupTheory.OrderOfElement

/-!
# Ends beside complete leaves

A compact set has only finitely many translates by the powers of a deck transformation of
infinite order on one complete leaf: otherwise nested translates of the leaf at equal distances
would cross one short vertical segment any number of times. So the two ends of the
transformation lie on definite sides of the leaf, independently of the point which is iterated.

* `Surface.FlatCover.finite_smul_inter_leaf`.
* `Surface.FlatCover.endsIn_cases`, `endsIn_iff`, `separates_iff_endsIn`.
* `Surface.FlatCover.separates_iff`, `endsBeside_iff`, `separates_or_endsBeside`,
  `not_endsBeside_of_separates`.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {γ : G}

variable [ContinuousConstSMul G X] [T2Space X] [SimplyConnectedSpace X]
  [LocallyPathConnectedSpace X] {D : FlatCover G X}
  {l : ℝ → X}

omit [ContinuousConstSMul G X] in
/-- A complete leaf has two sides. -/
theorem exists_isSidePair (P : D.IsIrreducible) (hl : D.IsHSeg l univ) :
    ∃ U V, IsSidePair (range l) U V := by
  obtain ⟨e, he, -, -, hs, -⟩ := isHSeg_iff.1 hl 0 (mem_univ 0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hs))
  have hm : D.IsVSeg (fun u => e.symm ((u : ℂ) * I + e (l 0))) (Ioo (-ε) ε) := by
    simpa using isVSeg_comp (D.isNatural_symm he) 1 (e (l 0)) (s := Ioo (-ε) ε)
      fun u hu => hball (by simpa [dist_eq_norm] using abs_lt.2 hu)
  exact ⟨_, _, (leaf_sides P hl ordConnected_Ioo hm (t := 0) (t₁ := -(ε / 2)) (t₂ := ε / 2)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
    ⟨0, by simp [e.left_inv hs]⟩).1⟩

omit [ContinuousConstSMul G X] [T2Space X] [SimplyConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- Different powers of a transformation of infinite order move a leaf to different leaves. -/
theorem eq_of_zpow_image_eq (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ)
    {i k : ℤ} (h : (γ ^ i • ·) '' range l = (γ ^ k • ·) '' range l) : i = k := by
  by_contra hik
  refine (P.noInvariantLeaf l hl).2 (γ ^ (k - i)) (fun e => hγ
    (isOfFinOrder_iff_zpow_eq_one.2 ⟨k - i, sub_ne_zero.2 (Ne.symm hik), e⟩)) ?_
  have := congrArg ((γ ^ (-i) • ·) '' ·) h
  simpa only [image_image, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul, image_id',
    neg_add_eq_sub] using this.symm

omit [ContinuousConstSMul G X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- Translates of a leaf with a common point are one power of the transformation. -/
theorem eq_of_mem_zpow_image (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ)
    {i k : ℤ} {x : X} (hi : x ∈ (γ ^ i • ·) '' range l) (hk : x ∈ (γ ^ k • ·) '' range l) :
    i = k := by
  refine eq_of_zpow_image_eq P hl hγ ?_
  rw [← range_comp] at hi hk ⊢
  rw [← range_comp]
  exact (hl.smul (γ ^ i)).range_eq (hl.smul (γ ^ k)) ⟨x, hi, hk⟩

/-- Only finitely many translates of a leaf by powers of one transformation cross a given
vertical segment. -/
theorem finite_cross (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ)
    {v : ℝ → X} {a b : ℝ} (hv : D.IsVSeg v (Ioo a b)) :
    {k : ℤ | ∃ s ∈ Ioo a b, v s ∈ (γ ^ k • ·) '' range l}.Finite := by
  set L := range l
  set S := {k : ℤ | ∃ s ∈ Ioo a b, v s ∈ (γ ^ k • ·) '' L}
  by_contra hinf
  choose! s hs hsL using show ∀ k ∈ S, ∃ s ∈ Ioo a b, v s ∈ (γ ^ k • ·) '' L from fun k hk => hk
  have hinj : ∀ k ∈ S, ∀ k' ∈ S, s k = s k' → k = k' := fun k hk k' hk' e =>
    eq_of_mem_zpow_image P hl hγ (hsL k hk) (e ▸ hsL k' hk')
  have hconn : ∀ k : ℤ, IsPreconnected ((γ ^ k • ·) '' L) := fun k =>
    (isPreconnected_range hl.continuous).image _ (continuous_const_smul _).continuousOn
  -- two translates which turn the same side up nest the leaf strictly
  have key : ∀ U V, IsSidePair L U V → ∀ i ∈ S, ∀ i' ∈ S, s i < s i' →
      v ((s i + b) / 2) ∈ (γ ^ i • ·) '' U → v ((s i' + b) / 2) ∈ (γ ^ i' • ·) '' U → False := by
    intro U V hUV i hi i' hi' hlt hiU hiU'
    have hpair : ∀ k : ℤ, IsSidePair ((γ ^ k • ·) '' L) ((γ ^ k • ·) '' U) ((γ ^ k • ·) '' V) :=
      fun k => hUV.image (Homeomorph.smul (γ ^ k))
    -- above a crossing the segment is on the upper side, below on the other
    have hside : ∀ k ∈ S, v ((s k + b) / 2) ∈ (γ ^ k • ·) '' U →
        ∀ u ∈ Ioo a b, (s k < u → v u ∈ (γ ^ k • ·) '' U) ∧
          (u < s k → v u ∈ (γ ^ k • ·) '' V) := by
      intro k hk hkU u hu
      have hr : range (fun t => γ ^ k • l t) = (γ ^ k • ·) '' L := range_comp (γ ^ k • ·) l
      obtain ⟨h, hup, hdown⟩ := leaf_sides P (hl.smul (γ ^ k)) ordConnected_Ioo hv
        (t := s k) (t₁ := (a + s k) / 2) (t₂ := (s k + b) / 2)
        ⟨by linarith [(hs k hk).1], by linarith [(hs k hk).1, (hs k hk).2]⟩
        ⟨by linarith [(hs k hk).1, (hs k hk).2], by linarith [(hs k hk).2]⟩
        (by linarith [(hs k hk).1]) (by linarith [(hs k hk).2]) (hr ▸ hsL k hk)
      rw [hr] at h hup hdown
      rw [(hpair k).connectedComponentIn_eq hkU] at h hup
      refine ⟨hup u hu, fun hu' => ?_⟩
      refine (((hpair k).union_eq.symm.subset
        (connectedComponentIn_subset _ _ (hdown u hu hu'))).resolve_left fun hU => ?_)
      exact Set.disjoint_left.1 h.disjoint hU (hdown u hu hu')
    have hne : i ≠ i' := fun e => hlt.ne (e ▸ rfl)
    have hd : Disjoint ((γ ^ i • ·) '' L) ((γ ^ i' • ·) '' L) := Set.disjoint_left.2
      fun x hx hx' => hne (eq_of_mem_zpow_image P hl hγ hx hx')
    have hnest := ((hpair i).subset_of_subset (hpair i').symm
      ((hpair i).subset_of_mem (hconn i') hd.symm (hsL i' hi')
        ((hside i hi hiU (s i') (hs i' hi')).1 hlt))
      ((hpair i').symm.subset_of_mem (hconn i) hd (hsL i hi)
        ((hside i' hi' hiU' (s i) (hs i hi)).2 hlt))).2
    set j := i' - i with hjdef
    have hj : j ≠ 0 := sub_ne_zero.2 hne.symm
    -- positive multiples of `j` carry the leaf into `U`, negative ones out of `U`
    have hpos : ∀ n : ℕ, ∀ z ∈ U ∪ L, γ ^ (((n + 1 : ℕ) : ℤ) * j) • z ∈ U := by
      have h1 : ∀ z ∈ U ∪ L, γ ^ j • z ∈ U := fun z hz => by
        obtain ⟨w, hw, hwz⟩ := hnest (hz.imp (mem_image_of_mem (γ ^ i' • ·))
          (mem_image_of_mem (γ ^ i' • ·)))
        have : γ ^ j • z = w := by
          rw [hjdef, zpow_sub, ← zpow_neg, (Commute.zpow_zpow_self γ i' (-i)).eq, mul_smul,
            show γ ^ i' • z = γ ^ i • w from hwz.symm, zpow_neg, inv_smul_smul]
        exact this ▸ hw
      intro n
      induction n with
      | zero => simpa using h1
      | succ n ih =>
        intro z hz
        rw [show (((n + 1 + 1 : ℕ) : ℤ) * j) = j + ((n + 1 : ℕ) : ℤ) * j by push_cast; ring,
          zpow_add, mul_smul]
        exact h1 _ (Or.inl (ih z hz))
    have hneg : ∀ n : ℕ, ∀ z ∈ L, γ ^ (-(((n + 1 : ℕ) : ℤ) * j)) • z ∈ V := fun n z hz => by
      set w := γ ^ (-(((n + 1 : ℕ) : ℤ) * j)) • z with hw
      have hzw : z = γ ^ (((n + 1 : ℕ) : ℤ) * j) • w := by rw [hw, zpow_neg, smul_inv_smul]
      have hwUL : w ∉ U ∪ L := fun h =>
        hUV.notMem_of_mem_left (hpos n w h) (hzw ▸ hz)
      exact (hUV.union_eq.symm.subset fun h => hwUL (Or.inr h)).resolve_left fun h =>
        hwUL (Or.inl h)
    -- two consecutive translates are always equally far apart
    have hdist : ∀ q ∈ S, q + j ∈ S → |s (q + j) - s q| = |s i' - s i| := by
      have hto : ∀ q c : ℤ, ∀ x, x ∈ (γ ^ (q + c) • ·) '' L →
          γ ^ (-q) • x ∈ range fun t => γ ^ c • l t := by
        rintro q c _ ⟨_, ⟨t, rfl⟩, rfl⟩
        refine ⟨t, ?_⟩
        show γ ^ c • l t = γ ^ (-q) • γ ^ (q + c) • l t
        rw [smul_smul, ← zpow_add, neg_add_cancel_left]
      intro q hq hqj
      refine vdist_eq P hl (hl.smul (γ ^ j))
        ((hv.mono (ordConnected_Ioo.uIcc_subset (hs q hq) (hs _ hqj))).smul (γ ^ (-q)))
        ((hv.mono (ordConnected_Ioo.uIcc_subset (hs i hi) (hs i' hi'))).smul (γ ^ (-i)))
        ?_ (hto q j _ (hsL _ hqj)) ?_ (hto i j _ (by rw [hjdef, add_sub_cancel]; exact hsL i' hi'))
      · simpa using hto q 0 _ (by simpa using hsL q hq)
      · simpa using hto i 0 _ (by simpa using hsL i hi)
    -- many translates with one residue
    obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / |s i' - s i|)
    rw [div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 hlt.ne'))] at hM
    obtain ⟨k, hk, N, hN, hkN⟩ : ∃ k ∈ S, ∃ N : ℕ, M < N ∧ k + (N : ℤ) * j ∈ S := by
      obtain ⟨r, -, hr⟩ : ∃ r ∈ Ico 0 |j|, {k ∈ S | k % j = r}.Infinite := by
        by_contra! h
        refine hinf (((Set.finite_Ico 0 |j|).biUnion fun r hr => h r hr).subset fun k hk => ?_)
        exact mem_biUnion (show k % j ∈ Ico 0 |j| from
          ⟨Int.emod_nonneg k hj, Int.emod_lt_abs k hj⟩) ⟨hk, rfl⟩
      obtain ⟨k₀, hk₀⟩ := hr.nonempty
      obtain ⟨k, hk, hout⟩ :=
        (hr.sdiff (finite_Icc (k₀ - (M + 1) * |j|) (k₀ + (M + 1) * |j|))).nonempty
      obtain ⟨c, hc⟩ : j ∣ k - k₀ :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (hk.2.trans hk₀.2.symm))
      have hcM : (M : ℤ) + 1 < |c| := by
        by_contra! hle
        have h : |k - k₀| ≤ (M + 1) * |j| := by
          rw [hc, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right hle (abs_nonneg j)
        obtain ⟨h1, h2⟩ := abs_sub_le_iff.1 h
        exact hout ⟨by linarith, by linarith⟩
      rcases le_or_gt 0 c with h | h
      · rw [abs_of_nonneg h] at hcM
        refine ⟨k₀, hk₀.1, c.toNat, by omega, ?_⟩
        rw [Int.toNat_of_nonneg h, show k₀ + c * j = k by linarith]
        exact hk.1
      · rw [abs_of_neg h] at hcM
        refine ⟨k, hk.1, (-c).toNat, by omega, ?_⟩
        rw [Int.toNat_of_nonneg (by omega), show k + -c * j = k₀ by linarith]
        exact hk₀.1
    -- everything in between crosses the segment
    have hall : ∀ p : ℕ, p ≤ N → k + (p : ℤ) * j ∈ S := by
      intro p hp
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · simpa using hk
      rcases hp.eq_or_lt with rfl | hpN
      · exact hkN
      set q := k + (p : ℤ) * j
      by_contra hq
      have hoff : Disjoint (v '' uIcc (s k) (s (k + (N : ℤ) * j))) ((γ ^ q • ·) '' L) :=
        Set.disjoint_left.2 fun x ⟨u, hu, hux⟩ hx =>
          hq ⟨u, ordConnected_Ioo.uIcc_subset (hs k hk) (hs _ hkN) hu, hux.symm ▸ hx⟩
      have hmove : ∀ (c : ℤ) (A : Set X) (x : X), (∀ z ∈ L, γ ^ c • z ∈ A) →
          x ∈ (γ ^ (q + c) • ·) '' L → x ∈ (γ ^ q • ·) '' A := by
        rintro c A _ hc ⟨z, hz, rfl⟩
        exact ⟨γ ^ c • z, hc z hz, by simp [smul_smul, ← zpow_add]⟩
      have hU : v (s (k + (N : ℤ) * j)) ∈ (γ ^ q • ·) '' U := by
        refine hmove (((N - p - 1 + 1 : ℕ) : ℤ) * j) U _ (fun z hz => hpos _ z (Or.inr hz)) ?_
        rw [show N - p - 1 + 1 = N - p by omega, Nat.cast_sub hpN.le,
          show q + ((N : ℤ) - p) * j = k + (N : ℤ) * j by ring]
        exact hsL _ hkN
      have hV : v (s k) ∈ (γ ^ q • ·) '' V := by
        refine hmove (-(((p - 1 + 1 : ℕ) : ℤ) * j)) V _ (hneg _) ?_
        rw [show p - 1 + 1 = p by omega, show q + -((p : ℤ) * j) = k by ring]
        exact hsL _ hk
      exact Set.disjoint_left.1 (hpair q).disjoint
        ((hpair q).subset_of_mem (isPreconnected_uIcc.image v (hv.continuousOn.mono
          (ordConnected_Ioo.uIcc_subset (hs k hk) (hs _ hkN)))) hoff
          (mem_image_of_mem v right_mem_uIcc) hU (mem_image_of_mem v left_mem_uIcc)) hV
    -- so the crossings form an arithmetic progression
    set σ : ℕ → ℝ := fun p => s (k + (p : ℤ) * j) with hσ
    have hstep : ∀ p, p < N → |σ (p + 1) - σ p| = |s i' - s i| := fun p hp => by
      have e : k + ((p + 1 : ℕ) : ℤ) * j = k + (p : ℤ) * j + j := by push_cast; ring
      simp only [hσ, e]
      exact hdist _ (hall p hp.le) (e ▸ hall (p + 1) hp)
    have harith : ∀ p, p < N → σ (p + 1) - σ p = σ 1 - σ 0 := by
      intro p
      induction p with
      | zero => exact fun _ => rfl
      | succ p ih =>
        intro hp
        rw [← ih (by omega)]
        rcases abs_eq_abs.1 ((hstep (p + 1) hp).trans (hstep p (by omega)).symm) with h | h
        · exact h
        · exfalso
          have h2 := hinj _ (hall (p + 1 + 1) hp) _ (hall p (by omega))
            (show σ (p + 1 + 1) = σ p by linarith)
          have h3 : (((p + 1 + 1 : ℕ) : ℤ) - p) * j = 0 := by linarith
          rcases mul_eq_zero.1 h3 with h4 | h4
          · omega
          · exact hj h4
    have hsum : ∀ p : ℕ, p ≤ N → σ p - σ 0 = p * (σ 1 - σ 0) := by
      intro p
      induction p with
      | zero => simp
      | succ p ih =>
        intro hp
        push_cast
        linarith [ih (by omega), harith p (by omega)]
    have h1 := congrArg (|·|) (hsum M hN.le)
    simp only [abs_mul, Nat.abs_cast, hstep 0 (by omega)] at h1
    have h2 : |σ M - σ 0| ≤ b - a := abs_sub_le_iff.2
      ⟨by linarith [(hs _ (hall M hN.le)).2, (hs _ (hall 0 (Nat.zero_le N))).1],
        by linarith [(hs _ (hall M hN.le)).1, (hs _ (hall 0 (Nat.zero_le N))).2]⟩
    linarith
  obtain ⟨U, V, hUV⟩ := exists_isSidePair P hl
  -- two of any three crossings turn the same side up
  have htop : ∀ k ∈ S, v ((s k + b) / 2) ∈ (γ ^ k • ·) '' U ∨
      v ((s k + b) / 2) ∈ (γ ^ k • ·) '' V := fun k hk => by
    refine ((hUV.image (Homeomorph.smul (γ ^ k))).union_eq.symm.subset fun h => ?_)
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := h
    obtain ⟨_, ⟨t', rfl⟩, ht'⟩ := hsL k hk
    have := (meet_unique P ordConnected_univ ordConnected_Ioo (hl.smul (γ ^ k)) hv (mem_univ t)
      (mem_univ t') ⟨by linarith [(hs k hk).1, (hs k hk).2], by linarith [(hs k hk).2]⟩ (hs k hk)
      ht ht').2
    linarith [(hs k hk).2]
  have two : ∀ U V, IsSidePair L U V → ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' →
      v ((s i + b) / 2) ∈ (γ ^ i • ·) '' U → v ((s i' + b) / 2) ∈ (γ ^ i' • ·) '' U → False :=
    fun U V h i hi i' hi' hne hiU hiU' => by
      rcases lt_trichotomy (s i) (s i') with hlt | heq | hgt
      · exact key U V h i hi i' hi' hlt hiU hiU'
      · exact hne (hinj i hi i' hi' heq)
      · exact key U V h i' hi' i hi hgt hiU' hiU
  obtain ⟨i₁, h₁⟩ := Set.Infinite.nonempty hinf
  obtain ⟨i₂, h₂, hne₂⟩ := (Set.Infinite.sdiff hinf (finite_singleton i₁)).nonempty
  obtain ⟨i₃, h₃, hne₃⟩ := (Set.Infinite.sdiff hinf (toFinite {i₁, i₂})).nonempty
  simp only [mem_singleton_iff, mem_insert_iff, not_or] at hne₂ hne₃
  rcases htop i₁ h₁ with a | a <;> rcases htop i₂ h₂ with b | b <;>
    rcases htop i₃ h₃ with c | c <;>
    first
      | exact two U V hUV i₂ h₂ i₁ h₁ hne₂ b a
      | exact two V U hUV.symm i₂ h₂ i₁ h₁ hne₂ b a
      | exact two U V hUV i₃ h₃ i₁ h₁ hne₃.1 c a
      | exact two V U hUV.symm i₃ h₃ i₁ h₁ hne₃.1 c a
      | exact two U V hUV i₃ h₃ i₂ h₂ hne₃.2 c b
      | exact two V U hUV.symm i₃ h₃ i₂ h₂ hne₃.2 c b

/-- **Finitely many translates.** Only finitely many translates of a compact set by powers of a
transformation of infinite order meet a complete leaf. -/
theorem finite_smul_inter_leaf (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hγ : ¬ IsOfFinOrder γ) {K : Set X} (hK : IsCompact K) :
    {k : ℤ | ((γ ^ k • ·) '' K ∩ range l).Nonempty}.Finite := by
  choose U hU n v a b R hv hcross using exists_nhds_transversal (D := D)
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover U fun x _ => hU x
  refine ((T.finite_toSet.biUnion fun x _ => finite_iUnion fun i =>
    finite_cross P hl hγ (hv x i)).preimage neg_injective.injOn).subset ?_
  rintro k ⟨_, ⟨z, hz, rfl⟩, t, ht⟩
  obtain ⟨x, hxT, hzU⟩ := mem_iUnion₂.1 (hT hz)
  obtain ⟨i, s, hs, t₀, -, he⟩ := hcross x (fun t => γ ^ (-k) • l t) (hl.smul _) t
    (by simpa [ht] using hzU)
  exact mem_biUnion (show x ∈ (T : Set X) from hxT)
    (mem_iUnion.2 ⟨i, s, hs, l t₀, mem_range_self t₀, he⟩)

variable {U V : Set X} {x y y' : X}

/-- The translates of a path lie, from some time on, on one side of a leaf. -/
theorem eventually_sameSide (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hγ : ¬ IsOfFinOrder γ) (h : IsSidePair (range l) U V) (y y' : X) :
    ∀ᶠ k : ℕ in atTop, γ ^ k • y ∈ U ∧ γ ^ k • y' ∈ U ∨ γ ^ k • y ∈ V ∧ γ ^ k • y' ∈ V := by
  let p := PathConnectedSpace.somePath y y'
  have hfin := (finite_smul_inter_leaf P hl hγ (isCompact_range p.continuous)).preimage
    Nat.cast_injective.injOn
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [hfin.compl_mem_cofinite] with k hk
  have hd : Disjoint ((γ ^ k • ·) '' range p) (range l) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    simpa [zpow_natCast] using hk
  have hy : γ ^ k • y ∈ (γ ^ k • ·) '' range p := ⟨y, ⟨0, p.source⟩, rfl⟩
  have hy' : γ ^ k • y' ∈ (γ ^ k • ·) '' range p := ⟨y', ⟨1, p.target⟩, rfl⟩
  exact (h.subset_or_subset ((isPreconnected_range p.continuous).image _
    (continuous_const_smul _).continuousOn) hd).imp (fun g => ⟨g hy, g hy'⟩)
    fun g => ⟨g hy, g hy'⟩

/-- An end on a side is there for every iterated point. -/
theorem endsIn_iff (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ)
    (h : IsSidePair (range l) U V) : EndsIn γ y U ↔ EndsIn γ y' U := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩ <;> unfold EndsIn at * <;>
    filter_upwards [hy, eventually_sameSide P hl hγ h y y'] with k hk hk'
  · exact (hk'.resolve_right fun g => Set.disjoint_left.1 h.disjoint hk g.1).2
  · exact (hk'.resolve_right fun g => Set.disjoint_left.1 h.disjoint hk g.2).1

/-- **The end is on one of the two sides.** -/
theorem endsIn_cases (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ)
    (h : IsSidePair (range l) U V) (y : X) : EndsIn γ y U ∨ EndsIn γ y V := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_sameSide P hl hγ h y (γ • y))
  have hstep : ∀ k ≥ N, γ ^ k • y ∈ U ∧ γ ^ (k + 1) • y ∈ U ∨
      γ ^ k • y ∈ V ∧ γ ^ (k + 1) • y ∈ V := fun k hk => by
    simpa [pow_succ, mul_smul] using hN k hk
  rcases hstep N le_rfl with h0 | h0
  · refine Or.inl (eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
    induction k, hk using Nat.le_induction with
    | base => exact h0.1
    | succ k hk ih =>
      exact ((hstep k hk).resolve_right fun g => Set.disjoint_left.1 h.disjoint ih g.1).2
  · refine Or.inr (eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
    induction k, hk using Nat.le_induction with
    | base => exact h0.1
    | succ k hk ih =>
      exact ((hstep k hk).resolve_left fun g => Set.disjoint_left.1 h.disjoint g.1 ih).2

/-- The formula of separation at a point says that the two ends are on different sides. -/
theorem eventually_separated_iff (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hγ : ¬ IsOfFinOrder γ) (h : IsSidePair (range l) U V) (y : X) :
    (∀ᶠ k : ℕ in atTop, γ ^ k • y ∉ range l ∧
      γ⁻¹ ^ k • y ∈ (range l)ᶜ \ connectedComponentIn (range l)ᶜ (γ ^ k • y)) ↔
      EndsIn γ y U ∧ EndsIn γ⁻¹ y V ∨ EndsIn γ y V ∧ EndsIn γ⁻¹ y U := by
  have hγ' : ¬ IsOfFinOrder γ⁻¹ := fun hf => hγ (isOfFinOrder_inv_iff.1 hf)
  -- ends on one side do not satisfy the formula
  have hno : ∀ {A B : Set X}, IsSidePair (range l) A B → EndsIn γ y A → EndsIn γ⁻¹ y A →
      ¬ ∀ᶠ k : ℕ in atTop, γ ^ k • y ∉ range l ∧
        γ⁻¹ ^ k • y ∈ (range l)ᶜ \ connectedComponentIn (range l)ᶜ (γ ^ k • y) :=
    fun {A B} hAB h1 h2 hf => by
      obtain ⟨k, ⟨-, -, hk⟩, hk1, hk2⟩ := (hf.and (Filter.Eventually.and h1 h2)).exists
      exact hk (hAB.connectedComponentIn_eq hk1 ▸ hk2)
  have hyes : ∀ {A B : Set X}, IsSidePair (range l) A B → EndsIn γ y A → EndsIn γ⁻¹ y B →
      ∀ᶠ k : ℕ in atTop, γ ^ k • y ∉ range l ∧
        γ⁻¹ ^ k • y ∈ (range l)ᶜ \ connectedComponentIn (range l)ᶜ (γ ^ k • y) :=
    fun {A B} hAB h1 h2 => (Filter.Eventually.and h1 h2).mono fun k hk =>
      ⟨hAB.notMem_of_mem_left hk.1, hAB.symm.notMem_of_mem_left hk.2, fun g =>
        Set.disjoint_left.1 hAB.disjoint (hAB.connectedComponentIn_eq hk.1 ▸ g) hk.2⟩
  refine ⟨fun hf => ?_, fun hf => hf.elim (fun g => hyes h g.1 g.2) fun g => hyes h.symm g.1 g.2⟩
  rcases endsIn_cases P hl hγ h y with a | a <;> rcases endsIn_cases P hl hγ' h y with b | b
  exacts [absurd hf (hno h a b), Or.inl ⟨a, b⟩, Or.inr ⟨a, b⟩, absurd hf (hno h.symm a b)]

/-- **Separation in terms of sides.** -/
theorem separates_iff_endsIn (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hγ : ¬ IsOfFinOrder γ) (h : IsSidePair (range l) U V) (y : X) :
    Separates γ (range l) ↔
      EndsIn γ y U ∧ EndsIn γ⁻¹ y V ∨ EndsIn γ y V ∧ EndsIn γ⁻¹ y U := by
  have hγ' : ¬ IsOfFinOrder γ⁻¹ := fun hf => hγ (isOfFinOrder_inv_iff.1 hf)
  refine ⟨fun ⟨z, hz⟩ => ?_, fun g => ⟨y, (eventually_separated_iff P hl hγ h y).2 g⟩⟩
  exact ((eventually_separated_iff P hl hγ h z).1 hz).imp
    (fun g => ⟨(endsIn_iff P hl hγ h).1 g.1, (endsIn_iff P hl hγ' h.symm).1 g.2⟩)
    fun g => ⟨(endsIn_iff P hl hγ h.symm).1 g.1, (endsIn_iff P hl hγ' h).1 g.2⟩

/-- **Separation does not depend on the point which is iterated.** -/
theorem separates_iff (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ)
    (y : X) :
    Separates γ (range l) ↔ ∀ᶠ k : ℕ in atTop, γ ^ k • y ∉ range l ∧
      γ⁻¹ ^ k • y ∈ (range l)ᶜ \ connectedComponentIn (range l)ᶜ (γ ^ k • y) := by
  obtain ⟨U, V, h⟩ := exists_isSidePair P hl
  rw [separates_iff_endsIn P hl hγ h y, eventually_separated_iff P hl hγ h y]

/-- **Ends beside a leaf do not depend on the point which is iterated.** -/
theorem endsBeside_iff (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ)
    (y : X) :
    EndsBeside γ (range l) x ↔ ∀ᶠ k : ℕ in atTop,
      γ ^ k • y ∈ connectedComponentIn (range l)ᶜ x ∧
        γ⁻¹ ^ k • y ∈ connectedComponentIn (range l)ᶜ x := by
  refine ⟨fun hb => ?_, fun hy => ⟨y, hy⟩⟩
  have hγ' : ¬ IsOfFinOrder γ⁻¹ := fun hf => hγ (isOfFinOrder_inv_iff.1 hf)
  obtain ⟨U, V, h, hxU⟩ : ∃ U V, IsSidePair (range l) U V ∧ x ∈ U := by
    obtain ⟨U, V, h⟩ := exists_isSidePair P hl
    rcases h.union_eq.symm.subset (show x ∈ (range l)ᶜ from hb.notMem) with hx | hx
    exacts [⟨U, V, h, hx⟩, ⟨V, U, h.symm, hx⟩]
  obtain ⟨z, hz⟩ := hb
  rw [h.connectedComponentIn_eq hxU] at hz ⊢
  rw [eventually_and] at hz ⊢
  exact ⟨(endsIn_iff P hl hγ h).1 hz.1, (endsIn_iff P hl hγ' h).1 hz.2⟩

/-- **The dichotomy.** A leaf is separated or has both ends beside it. -/
theorem separates_or_endsBeside (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hγ : ¬ IsOfFinOrder γ) :
    Separates γ (range l) ∨ ∃ x ∉ range l, EndsBeside γ (range l) x := by
  obtain ⟨U, V, h⟩ := exists_isSidePair P hl
  have hγ' : ¬ IsOfFinOrder γ⁻¹ := fun hf => hγ (isOfFinOrder_inv_iff.1 hf)
  have hmk : ∀ {A B : Set X}, IsSidePair (range l) A B → EndsIn γ (l 0) A → EndsIn γ⁻¹ (l 0) A →
      ∃ x ∉ range l, EndsBeside γ (range l) x := fun {A B} hAB h1 h2 => by
    obtain ⟨x, hx⟩ := h1.nonempty
    refine ⟨x, hAB.notMem_of_mem_left hx, l 0, ?_⟩
    rw [hAB.connectedComponentIn_eq hx]
    exact Filter.Eventually.and h1 h2
  rw [separates_iff_endsIn P hl hγ h (l 0)]
  rcases endsIn_cases P hl hγ h (l 0) with a | a <;>
    rcases endsIn_cases P hl hγ' h (l 0) with b | b
  exacts [Or.inr (hmk h a b), Or.inl (Or.inl ⟨a, b⟩), Or.inl (Or.inr ⟨a, b⟩),
    Or.inr (hmk h.symm a b)]

/-- A separated leaf has no side holding both ends. -/
theorem not_endsBeside_of_separates (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hγ : ¬ IsOfFinOrder γ) (hsep : Separates γ (range l)) (x : X) :
    ¬ EndsBeside γ (range l) x := fun hb => by
  obtain ⟨k, ⟨-, -, hk⟩, hk1, hk2⟩ :=
    (((separates_iff P hl hγ (l 0)).1 hsep).and ((endsBeside_iff P hl hγ (l 0)).1 hb)).exists
  exact hk (connectedComponentIn_eq hk1 ▸ hk2)

end Surface.FlatCover
