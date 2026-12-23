/-
Hairs of a plane graph.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.ArcForest
import Canon.Lemmas.Jordan.GraphCut
import Canon.Lemmas.Jordan.StarHalfPlane
import Canon.Lemmas.MarkedSurface.GeneralPosition.TransverseArc
import Canon.Lemmas.Skein.Spider.StarGraph.Basic

/-!
# Hairs of a plane graph

The legs of a plane graph in the lower half plane which end on the real axis form a forest and do
not separate the plane. So the other legs, and the isolated vertices, are reached from the real axis
by an arc off the graph, a hair.

## Main results

* `Skein.IsStarGraph.exists_hair`: a hair to a leg.
* `Skein.IsStarGraph.exists_hair_vertex`: a hair to an isolated vertex.
-/

open Set Complex Jordan ContinuousLog

namespace Skein

/-- A closed set below the real axis is reached from a place between the first `N` integers, off
another closed set that does not separate the plane and is vertical near the real axis. -/
theorem exists_hair_of {N : ℕ} {K F : Set ℂ} (hK : IsClosed K) (hKc : IsPreconnected Kᶜ)
    (hF : IsClosed F) (hK0 : ∀ z ∈ K, z.im ≤ 0) {η : ℝ} (hη : 0 < η) (hFη : ∀ z ∈ F, z.im < -η)
    (hup : ∀ z ∈ K, -η ≤ z.im → ∃ k < N, z.re = (k : ℕ))
    (hplace : ∀ k < N, (⟨k, -η⟩ : ℂ) ∈ K) {w : ℂ} (hwF : w ∈ F) (hwK : w ∉ K) :
    ∃ y ∈ F, ∃ p : ℕ, p ≤ N ∧ ∃ L, IsArc L y ⟨p - 1 / 2, 0⟩ ∧
      (∀ z ∈ L, z ≠ ⟨p - 1 / 2, 0⟩ → z.im < 0) ∧ (∀ z ∈ L, z ∉ K) ∧ ∀ z ∈ L, z ∈ F → z = y := by
  have hI : I ∈ Kᶜ := fun hI => absurd (hK0 I hI) (by simp)
  obtain ⟨A, hAK, hA⟩ := exists_isArc_subset_of_isOpen hK.isOpen_compl hKc hI hwK fun e => by
    have := hFη w hwF
    rw [← e, I_im] at this
    linarith
  obtain ⟨y, hyF, A₁, A₂, hA₁, hA₁F, hA₁A, -⟩ := hA.exists_first_mem_union hF
    (fun h1 => by linarith [hFη I h1, show I.im = 1 from rfl]) ⟨_, hA.right_mem, hwF⟩
  refine ⟨y, hyF, ?_⟩
  obtain ⟨x, hxF, B, B₂, hB, hBF, hBA, -, -, hxi⟩ := hA₁.symm.exists_first_mem_union
    (isClosed_le continuous_const continuous_im : IsClosed {z : ℂ | -η ≤ z.im})
    (fun h1 => (hFη y hyF).not_ge h1) ⟨I, hA₁.left_mem, show -η ≤ I.im by
      rw [I_im]
      linarith⟩
  have hxη : x.im = -η := by
    refine le_antisymm (not_lt.1 fun h1 => hxi ?_) hxF
    have h2 : {z : ℂ | -η < z.im} ⊆ {z | -η ≤ z.im} := fun z hz =>
      show -η ≤ z.im from le_of_lt (show -η < z.im from hz)
    exact interior_maximal h2 (isOpen_lt continuous_const continuous_im) h1
  have hBK : ∀ z ∈ B, z ∉ K := fun z hz => hAK (hA₁A ▸ Or.inl (hBA ▸ Or.inl hz))
  have hBy : ∀ z ∈ B, z ∈ F → z = y := fun z hz hzF => hA₁F.subset ⟨hBA ▸ Or.inl hz, hzF⟩
  have hxy : x ≠ y := fun e => (hFη y hyF).ne (e ▸ hxη)
  -- the place between the ends
  have hxk : ∀ k : ℕ, k < N → x.re ≠ k := fun k hk hxk => hBK x hB.right_mem (by
    rw [show x = ⟨k, -η⟩ from Complex.ext hxk hxη]
    exact hplace k hk)
  set p := min N ⌈x.re⌉₊ with hp
  have hpl : ∀ k : ℕ, k < p → (k : ℝ) < x.re := fun k hk => Nat.lt_ceil.1 (lt_min_iff.1 hk).2
  have hpr : ∀ k : ℕ, p ≤ k → k < N → x.re < k := fun k hk hks =>
    lt_of_le_of_ne (Nat.ceil_le.1 ((min_le_iff.1 hk).resolve_left hks.not_ge)) (hxk k hks)
  set x₀ : ℂ := ⟨p - 1 / 2, 0⟩ with hx₀
  have hxx₀ : x ≠ x₀ := fun e => by
    rw [e] at hxη
    simp only [hx₀] at hxη
    linarith
  have hS : ∀ z ∈ segment ℝ x x₀, -η ≤ z.im ∧ (z ≠ x₀ → z.im < 0) ∧ z ∉ K := by
    intro z hz
    have h1 : -η ≤ z.im := (convex_halfSpace_im_ge (-η)).segment_subset hxη.ge
      (show -η ≤ x₀.im from neg_nonpos.2 hη.le) hz
    refine ⟨h1, fun hzx => ?_, fun hzK => ?_⟩
    · rw [segment_eq_image'] at hz
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
      have ht : t < 1 := ht1.lt_of_ne fun ht => hzx (by simp [ht])
      simp only [add_im, smul_im, sub_im, smul_eq_mul, hxη, hx₀]
      nlinarith
    · obtain ⟨k, h6, h2⟩ := hup z hzK h1
      rcases lt_or_ge k p with h7 | h7
      · have h8 : (k : ℝ) + 1 ≤ p := by exact_mod_cast h7
        exact ((convex_halfSpace_re_gt (k : ℝ)).segment_subset (hpl k h7)
          (show (k : ℝ) < x₀.re by simp only [hx₀]; linarith) hz).ne' h2
      · have h8 : (p : ℝ) ≤ k := by exact_mod_cast h7
        exact ((convex_halfSpace_re_lt (k : ℝ)).segment_subset (hpr k h7 h6)
          (show x₀.re < (k : ℝ) by simp only [hx₀]; linarith) hz).ne h2
  refine ⟨p, min_le_left _ _, B ∪ segment ℝ x x₀, hB.union (isArc_segment hxx₀) ?_, ?_, ?_, ?_⟩
  · exact Subset.antisymm (fun z hz => hBF.subset ⟨hz.1, (hS z hz.2).1⟩)
      (singleton_subset_iff.2 ⟨hB.right_mem, left_mem_segment ℝ _ _⟩)
  · rintro z (hz | hz) hzx
    · by_cases h1 : -η ≤ z.im
      · rw [hBF.subset ⟨hz, h1⟩, hxη]
        linarith
      · linarith
    · exact (hS z hz).2.1 hzx
  · exact fun z hz => hz.elim (hBK z) fun hz => (hS z hz).2.2
  · rintro z (hz | hz) hzF
    · exact hBy z hz hzF
    · exact absurd (hFη z hzF) (hS z hz).1.not_gt

namespace IsStarGraph

variable {Λ : Type*} {N : ℕ} {V : Set ℂ} {a : Λ → Set ℂ} {c f : Λ → ℂ}

/-- The vertices, the centres and the legs which end on the real axis do not separate the plane. -/
theorem isPreconnected_compl_rim [Finite Λ]
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) N V a c f) {V' : Set ℂ} (hV : V' ⊆ V) :
    IsPreconnected (V' ∪ range c ∪ ⋃ n : {n // (f n).im = 0}, a n)ᶜ := by
  classical
  have := Fintype.ofFinite Λ
  have := (h.finite.subset hV).fintype
  set K : Λ ⊕ V' → Set ℂ :=
    Sum.elim (fun n => if (f n).im = 0 then a n else {c n}) fun v => {(v : ℂ)} with hK
  have hKa : ∀ n, K (.inl n) ⊆ a n := fun n => by
    simp only [hK, Sum.elim_inl]
    split_ifs
    · exact Subset.rfl
    · exact singleton_subset_iff.2 (h.isArc n).left_mem
  have hpt : ∀ z : ℂ, IsLogTrivial {z} := fun z g _ hg => ⟨fun _ => log (g z), continuousOn_const,
    fun w hw => by rw [mem_singleton_iff.1 hw, exp_log (hg _ rfl)]⟩
  have hKt : ∀ n, IsLogTrivial (K n) := by
    rintro (n | v)
    · simp only [hK, Sum.elim_inl]
      split_ifs
      exacts [(h.isArc n).isLogTrivial, hpt _]
    · exact hpt _
  have hKc : ∀ n, IsCompact (K n) := by
    rintro (n | v)
    · simp only [hK, Sum.elim_inl]
      split_ifs
      exacts [(h.isArc n).isCompact, isCompact_singleton]
    · exact isCompact_singleton
  have hint : ∀ n m, n ≠ m → K n ∩ K m ⊆ {Sum.elim c Subtype.val n} := by
    rintro (n | v) (m | w) hnm z ⟨hz, hz'⟩
    · have hnm : n ≠ m := fun e => hnm (e ▸ rfl)
      rcases h.inter n m hnm z (hKa n hz) (hKa m hz') with h1 | h1
      · exact h1.1
      · by_cases hn : (f n).im = 0
        · exact absurd (h1.1 ▸ hKa m hz') (h.notMem_of_ne hn hnm.symm)
        · simpa [hK, hn] using hz
    · exact h.vertex n z (hKa n hz) (hV (mem_singleton_iff.1 hz' ▸ w.2))
    · exact hz
    · exact hz
  have hun : V' ∪ range c ∪ ⋃ n : {n // (f n).im = 0}, a n =
      ⋃ n ∈ (Finset.univ : Finset (Λ ⊕ V')), K n := by
    ext z
    simp only [mem_union, mem_range, mem_iUnion, Finset.mem_univ, exists_prop, true_and, hK]
    constructor
    · rintro ((hz | ⟨n, rfl⟩) | ⟨⟨n, hn⟩, hz⟩)
      · exact ⟨.inr ⟨z, hz⟩, rfl⟩
      · refine ⟨.inl n, ?_⟩
        simp only [Sum.elim_inl]
        split_ifs
        · exact (h.isArc n).left_mem
        · rfl
      · exact ⟨.inl n, by rwa [Sum.elim_inl, if_pos hn]⟩
    · rintro ⟨n | v, hz⟩
      · simp only [Sum.elim_inl] at hz
        split_ifs at hz with hn
        · exact Or.inr ⟨⟨n, hn⟩, hz⟩
        · exact Or.inl (Or.inr ⟨n, hz.symm⟩)
      · exact Or.inl (Or.inl (mem_singleton_iff.1 hz ▸ v.2))
  rw [hun]
  exact (isLogTrivial_biUnion hKt (fun n => (hKc n).isClosed) hint _).isPreconnected_compl
    (Finset.univ.isCompact_biUnion fun n _ => hKc n)

/-- An upright leg passes below its end. -/
theorem mk_mem_of_upright (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) N V a c f) {η : ℝ}
    (hη : 0 < η) (hc : ∀ n, (c n).im < -η) (hup : ∀ n, ∀ z ∈ a n, -η ≤ z.im → z.re = (f n).re)
    {k : ℕ} {n : Λ} (hn : f n = k) : (⟨k, -η⟩ : ℂ) ∈ a n := by
  have h1 := (h.isArc n).inter_above_eq_segment (g := fun _ => -η) continuous_const
    (fun _ => neg_lt_zero.2 hη) (by simp [hn]) (hc n)
    fun z hz hz' => ⟨hup n z hz hz', h.im_nonpos hz⟩
  refine (h1.symm.subset ?_).1
  rw [show (⟨k, -η⟩ : ℂ) = ⟨(f n).re, -η⟩ by simp [hn]]
  exact right_mem_segment ℝ _ _

/-- **A hair to a leg** that does not end on the real axis. -/
theorem exists_hair [Finite Λ] (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) N V a c f) {η : ℝ}
    (hη : 0 < η) (hVη : ∀ z ∈ V ∪ range c, z.im < -η)
    (hup : ∀ n, ∀ z ∈ a n, -η ≤ z.im → z.re = (f n).re ∧ (f n).im = 0) {l₀ : Λ}
    (hl₀ : (f l₀).im < 0) :
    ∃ l, (f l).im < 0 ∧ ∃ y ∈ a l, (∀ n, c n ≠ y) ∧ ∃ p : ℕ, p ≤ N ∧ ∃ L,
      IsArc L y ⟨p - 1 / 2, 0⟩ ∧ (∀ z ∈ L, z ≠ ⟨p - 1 / 2, 0⟩ → z.im < 0) ∧ (∀ z ∈ L, z ∉ V) ∧
      ∀ n, ∀ z ∈ L, z ∈ a n → z = y := by
  have hK : IsClosed (V ∪ range c ∪ ⋃ n : {n // (f n).im = 0}, a n) :=
    (h.finite.union (finite_range c)).isClosed.union
      (isClosed_iUnion_of_finite fun n => (h.isArc _).isClosed)
  have hF : IsClosed (⋃ n : {n // (f n).im < 0}, a n) :=
    isClosed_iUnion_of_finite fun n => (h.isArc _).isClosed
  have hK0 : ∀ z ∈ V ∪ range c ∪ ⋃ n : {n // (f n).im = 0}, a n, z.im ≤ 0 := fun z hz => by
    rcases hz with hz | hz
    · exact ((hVη z hz).trans (neg_lt_zero.2 hη)).le
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact h.im_nonpos hn
  have hFη : ∀ z ∈ ⋃ n : {n // (f n).im < 0}, a n, z.im < -η := fun z hz => by
    obtain ⟨⟨n, hn⟩, hz⟩ := mem_iUnion.1 hz
    exact not_le.1 fun h1 => hn.ne (hup n z hz h1).2
  have hKη : ∀ z ∈ V ∪ range c ∪ ⋃ n : {n // (f n).im = 0}, a n, -η ≤ z.im →
      ∃ k < N, z.re = (k : ℕ) := fun z hz hz' => by
    rcases hz with hz | hz
    · exact absurd (hVη z hz) hz'.not_gt
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      obtain ⟨h1, h2⟩ := hup n z hn hz'
      rcases h.foot n with ⟨h3, -⟩ | ⟨k, hk, h3, -⟩
      · exact absurd h2 (show (f n).im < 0 from h3).ne
      · exact ⟨k, hk, by rw [h1, h3, natCast_re]⟩
  have hKk : ∀ k < N, (⟨k, -η⟩ : ℂ) ∈ V ∪ range c ∪ ⋃ n : {n // (f n).im = 0}, a n := fun k hk => by
    obtain ⟨n, hn⟩ := h.place k hk
    exact Or.inr (mem_iUnion.2 ⟨⟨n, by simp [hn]⟩, h.mk_mem_of_upright hη
      (fun m => hVη _ (Or.inr ⟨m, rfl⟩)) (fun m z hz hz' => (hup m z hz hz').1) hn⟩)
  have hfK : f l₀ ∉ V ∪ range c ∪ ⋃ n : {n // (f n).im = 0}, a n := by
    rintro ((hV | ⟨n, hn⟩) | hI)
    · exact h.centre_ne l₀ l₀ (h.vertex l₀ _ (h.isArc l₀).right_mem hV).symm
    · exact h.centre_ne n l₀ hn
    · obtain ⟨⟨n, hn⟩, hfn⟩ := mem_iUnion.1 hI
      have hne : l₀ ≠ n := fun e => hl₀.ne (e ▸ hn)
      rcases h.inter l₀ n hne _ (h.isArc l₀).right_mem hfn with e | e
      · exact h.centre_ne l₀ l₀ e.1.symm
      · exact hl₀.ne (e.2 ▸ hn)
  obtain ⟨y, hyF, p, hp, L, hL, hL0, hLK, hLF⟩ := exists_hair_of hK
    (h.isPreconnected_compl_rim Subset.rfl) hF hK0 hη hFη hKη hKk
    (mem_iUnion.2 ⟨⟨l₀, hl₀⟩, (h.isArc l₀).right_mem⟩) hfK
  obtain ⟨⟨l, hl⟩, hyl⟩ := mem_iUnion.1 hyF
  have hyK := hLK y hL.left_mem
  refine ⟨l, hl, y, hyl, fun n e => hyK (Or.inl (Or.inr ⟨n, e⟩)), p, hp, L, hL, hL0,
    fun z hz hzV => hLK z hz (Or.inl (Or.inl hzV)), fun n z hz hzn => ?_⟩
  rcases h.foot_im n with hn | hn
  · exact hLF z hz (mem_iUnion.2 ⟨⟨n, hn⟩, hzn⟩)
  · exact absurd (Or.inr (mem_iUnion.2 ⟨⟨n, hn⟩, hzn⟩)) (hLK z hz)

/-- **A hair to an isolated vertex** of a graph whose legs all end on the real axis. -/
theorem exists_hair_vertex [Finite Λ]
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) N V a c f) (hf : ∀ n, (f n).im = 0) {η : ℝ}
    (hη : 0 < η) (hVη : ∀ z ∈ V ∪ range c, z.im < -η)
    (hup : ∀ n, ∀ z ∈ a n, -η ≤ z.im → z.re = (f n).re) {v : ℂ} (hv : v ∈ V) (hvc : ∀ n, c n ≠ v) :
    ∃ p : ℕ, p ≤ N ∧ ∃ L, IsArc L v ⟨p - 1 / 2, 0⟩ ∧ (∀ z ∈ L, z ≠ ⟨p - 1 / 2, 0⟩ → z.im < 0) ∧
      (∀ z ∈ L, z ∈ V → z = v) ∧ ∀ n, ∀ z ∈ L, z ∉ a n := by
  set K : Set ℂ := V \ {v} ∪ range c ∪ ⋃ n : {n // (f n).im = 0}, a n
  have hK : IsClosed K := ((h.finite.subset sdiff_subset).union (finite_range c)).isClosed.union
    (isClosed_iUnion_of_finite fun n => (h.isArc _).isClosed)
  have hK0 : ∀ z ∈ K, z.im ≤ 0 := fun z hz => by
    rcases hz with hz | hz
    · exact ((hVη z (hz.imp_left fun h => h.1)).trans (neg_lt_zero.2 hη)).le
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact h.im_nonpos hn
  have hKη : ∀ z ∈ K, -η ≤ z.im → ∃ k < N, z.re = (k : ℕ) := fun z hz hz' => by
    rcases hz with hz | hz
    · exact absurd (hVη z (hz.imp_left fun h => h.1)) hz'.not_gt
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      rcases h.foot n with ⟨h3, -⟩ | ⟨k, hk, h3, -⟩
      · exact absurd (hf n) (show (f n).im < 0 from h3).ne
      · exact ⟨k, hk, by rw [hup n z hn hz', h3, natCast_re]⟩
  have hKk : ∀ k < N, (⟨k, -η⟩ : ℂ) ∈ K := fun k hk => by
    obtain ⟨n, hn⟩ := h.place k hk
    exact Or.inr (mem_iUnion.2 ⟨⟨n, hf n⟩, h.mk_mem_of_upright hη
      (fun m => hVη _ (Or.inr ⟨m, rfl⟩)) hup hn⟩)
  have hvK : v ∉ K := by
    rintro ((hV | ⟨n, hn⟩) | hI)
    · exact hV.2 rfl
    · exact hvc n hn
    · obtain ⟨⟨n, _⟩, hfn⟩ := mem_iUnion.1 hI
      exact hvc n (h.vertex n v hfn hv).symm
  obtain ⟨y, hy, p, hp, L, hL, hL0, hLK, -⟩ := exists_hair_of hK
    (h.isPreconnected_compl_rim sdiff_subset) (isClosed_singleton (x := v)) hK0 hη
    (fun z hz => hVη z (Or.inl (mem_singleton_iff.1 hz ▸ hv))) hKη hKk rfl hvK
  rw [mem_singleton_iff] at hy
  subst hy
  exact ⟨p, hp, L, hL, hL0,
    fun z hz hzV => by_contra fun h1 => hLK z hz (Or.inl (Or.inl ⟨hzV, h1⟩)),
    fun n z hz hzn => hLK z hz (Or.inr (mem_iUnion.2 ⟨⟨n, hf n⟩, hzn⟩))⟩

/-- **A straight hair.** A hair becomes vertical of length one, and the ends of the graph become
upright, by a homeomorphism that fixes the upper half plane. -/
theorem exists_straight_hair [Finite Λ]
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) N V a c f) {x y : ℂ} (hx : x.im = 0)
    {L : Set ℂ} (hL : IsArc L y x) (hL0 : ∀ z ∈ L, z ≠ x → z.im < 0)
    (hLf : ∀ n, (f n).im = 0 → f n ∉ L) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → φ z = z) ∧ φ y = ⟨x.re, -1⟩ ∧
      (∀ z, φ z ∈ segment ℝ (⟨x.re, -1⟩ : ℂ) x ↔ z ∈ L) ∧ ∃ η > 0,
      (∀ z ∈ V ∪ range c, (φ z).im < -η) ∧
      ∀ n, ∀ z ∈ φ '' a n, -η ≤ z.im → z.re = (f n).re ∧ (f n).im = 0 := by
  have hyx : (⟨x.re, -1⟩ : ℂ) ≠ x := fun h1 => by
    have := congrArg im h1
    rw [hx] at this
    norm_num at this
  have hseg : ∀ z ∈ segment ℝ (⟨x.re, -1⟩ : ℂ) x, z ≠ x → z.im < 0 := fun z hz hzx => by
    rw [segment_symm, mem_segment_vertical hx (by norm_num)] at hz
    exact lt_of_le_of_ne hz.2.2 fun h1 => hzx (Complex.ext hz.1 (h1.trans hx.symm))
  obtain ⟨H, hH, hHy, hHL⟩ := exists_homeomorph_star_halfPlane (ι := Unit) (q := fun _ => x)
    (a := fun _ => L) (a' := fun _ => segment ℝ ⟨x.re, -1⟩ x) (c := y) (c' := ⟨x.re, -1⟩)
    (fun _ => hx) (Function.injective_of_subsingleton _) (hL0 y hL.left_mem hL.ne) (fun _ => hL)
    (fun _ => hL0) (fun i j hij => absurd (Subsingleton.elim i j) hij) (by simp)
    (fun _ => isArc_segment hyx) (fun _ => hseg)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hHz : ∀ z, H z ∈ segment ℝ (⟨x.re, -1⟩ : ℂ) x ↔ z ∈ L := fun z => by
    rw [← hHL (), H.injective.mem_set_image]
  obtain ⟨φ, hφ, hφS, η, hη, hVη, hup⟩ := (h.map hH).exists_upright
    (B := segment ℝ ⟨x.re, -1⟩ x) (isArc_segment hyx).isClosed
  refine ⟨H.trans φ, fun z hz => by rw [Homeomorph.trans_apply, hH z hz, hφ z hz], ?_, fun z => ?_,
    η, hη, ?_, fun n z hz h1 => ?_⟩
  · rw [Homeomorph.trans_apply, hHy, hφS _ (left_mem_segment ℝ _ _)]
  · rw [Homeomorph.trans_apply, ← hHz]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rwa [φ.injective (hφS _ h1)] at h1
    · rwa [hφS _ h1]
  · rintro z (hz | ⟨n, rfl⟩)
    exacts [hVη _ (Or.inl (mem_image_of_mem H hz)), hVη _ (Or.inr ⟨n, rfl⟩)]
  · have hn : (H (f n)).im = 0 → H (f n) ∉ segment ℝ (⟨x.re, -1⟩ : ℂ) x := fun h2 h3 => by
      have h4 : (f n).im = 0 := (h.foot_im n).resolve_left fun h4 => (im_neg_of_fix hH h4).ne h2
      exact hLf n h4 ((hHz _).1 h3)
    obtain ⟨h2, h3⟩ := hup n hn z (by rwa [← image_comp]) h1
    have h4 : (f n).im = 0 := (h.foot_im n).resolve_left fun h4 => (im_neg_of_fix hH h4).ne h3
    rw [Function.comp_apply, hH _ h4.ge] at h2
    exact ⟨h2, h4⟩

end IsStarGraph

end Skein
