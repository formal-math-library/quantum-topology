/-
A hair from a joint of a plane A2 web to the real axis.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.ArcFamilyStraightening
import Canon.Lemmas.MarkedSurface.GeneralPosition.TransverseArc
import Canon.Lemmas.Jordan.GraphCut
import Canon.Lemmas.Skein.Spider.A2.StarWebUpright

/-!
# A hair from a joint of a plane A2 web to the real axis

The legs of a plane A2 web in the lower half plane which end on the real axis form a forest and do
not separate the plane. So the other legs are reached from the real axis.

## Main results

* `Skein.A2.IsStarWeb.exists_hair`
-/

open Set Complex Jordan ContinuousLog

namespace Jordan

/-- A finite union of closed logarithmically trivial sets is logarithmically trivial when each of
them meets the others in one point at most. -/
theorem isLogTrivial_biUnion {X ι : Type*} [TopologicalSpace X] {K : ι → Set X} {p : ι → X}
    (hK : ∀ i, IsLogTrivial (K i)) (hKc : ∀ i, IsClosed (K i))
    (h : ∀ i j, i ≠ j → K i ∩ K j ⊆ {p i}) (T : Finset ι) : IsLogTrivial (⋃ i ∈ T, K i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isLogTrivial_empty
  | insert i T hi ih =>
    rw [Finset.set_biUnion_insert]
    refine fun f hf hf0 => HasLogOn.union (hKc i) (isClosed_biUnion_finset fun j _ => hKc j)
      (Set.Subsingleton.isPreconnected (subsingleton_singleton.anti (t := {p i}) ?_))
      (hK i f (hf.mono subset_union_left) fun z hz => hf0 z (Or.inl hz))
      (ih f (hf.mono subset_union_right) fun z hz => hf0 z (Or.inr hz))
    rintro x ⟨hx, hx'⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
    exact h i j (fun e => hi (e ▸ hj)) ⟨hx, hxj⟩

end Jordan

namespace Skein.A2.IsStarWeb

variable {Λ : Type*} {s : List ℤˣ} {a : Λ → Set ℂ} {c f : Λ → ℂ} {σ : Λ → ℤˣ}

/-- The legs which end on the real axis do not separate the plane. -/
theorem isPreconnected_compl_rim [Finite Λ]
    (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ) :
    IsPreconnected (range c ∪ ⋃ n : {n // (f n).im = 0}, a n)ᶜ := by
  classical
  have := Fintype.ofFinite Λ
  set K : Λ → Set ℂ := fun n => if (f n).im = 0 then a n else {c n} with hK
  have hKa : ∀ n, K n ⊆ a n := fun n => by
    simp only [hK]
    split_ifs
    · exact Subset.rfl
    · exact singleton_subset_iff.2 (h.isArc n).left_mem
  have hKt : ∀ n, IsLogTrivial (K n) := fun n => by
    simp only [hK]
    split_ifs
    · exact (h.isArc n).isLogTrivial
    · exact fun g _ hg => ⟨fun _ => log (g (c n)), continuousOn_const, fun z hz => by
        rw [mem_singleton_iff.1 hz, exp_log (hg _ rfl)]⟩
  have hKc : ∀ n, IsCompact (K n) := fun n => by
    simp only [hK]
    split_ifs
    · exact (h.isArc n).isCompact
    · exact isCompact_singleton
  have hint : ∀ n m, n ≠ m → K n ∩ K m ⊆ {c n} := by
    rintro n m hnm z ⟨hz, hz'⟩
    rcases h.inter n m hnm z (hKa n hz) (hKa m hz') with h1 | h1
    · exact h1.1
    · by_cases hn : (f n).im = 0
      · exact absurd (h1.1 ▸ hKa m hz') (h.notMem_of_ne hn hnm.symm)
      · simpa [hK, hn] using hz
  have hun : range c ∪ ⋃ n : {n // (f n).im = 0}, a n = ⋃ n ∈ (Finset.univ : Finset Λ), K n := by
    ext z
    simp only [mem_union, mem_range, mem_iUnion, Finset.mem_univ, exists_prop, true_and, hK]
    constructor
    · rintro (⟨n, rfl⟩ | ⟨⟨n, hn⟩, hz⟩)
      · refine ⟨n, ?_⟩
        split_ifs
        · exact (h.isArc n).left_mem
        · rfl
      · exact ⟨n, by rwa [if_pos hn]⟩
    · rintro ⟨n, hz⟩
      split_ifs at hz with hn
      · exact Or.inr ⟨⟨n, hn⟩, hz⟩
      · exact Or.inl ⟨n, hz.symm⟩
  rw [hun]
  exact (isLogTrivial_biUnion hKt (fun n => (hKc n).isClosed) hint _).isPreconnected_compl
    (Finset.univ.isCompact_biUnion fun n _ => hKc n)

/-- **A hair at a joint.** -/
theorem exists_hair [Finite Λ] (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ) {η : ℝ}
    (hη : 0 < η) (hup : ∀ n, ∀ z ∈ a n, -η ≤ z.im → z.re = (f n).re ∧ (f n).im = 0) {l₀ : Λ}
    (hl₀ : (f l₀).im < 0) :
    ∃ l, (f l).im < 0 ∧ ∃ y ∈ a l, (∀ n, c n ≠ y) ∧ ∃ p : ℕ, p ≤ s.length ∧ ∃ L,
      IsArc L y ⟨p - 1 / 2, 0⟩ ∧ (∀ z ∈ L, z ≠ ⟨p - 1 / 2, 0⟩ → z.im < 0) ∧
      ∀ n, ∀ z ∈ L, z ∈ a n → z = y := by
  have := Fintype.ofFinite Λ
  set K : Set ℂ := range c ∪ ⋃ n : {n // (f n).im = 0}, a n with hK
  have hKcl : IsClosed K := (finite_range c).isClosed.union
    (isClosed_iUnion_of_finite fun n => (h.isArc _).isClosed)
  have hI : I ∈ Kᶜ := by
    rintro (⟨n, hn⟩ | hI)
    · exact absurd (h.im_nonpos (h.isArc n).left_mem) (by simp [hn])
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hI
      exact absurd (h.im_nonpos hn) (by simp)
  have hfK : f l₀ ∈ Kᶜ := by
    rintro (⟨n, hn⟩ | hI)
    · exact h.centre_ne n l₀ hn
    · obtain ⟨⟨n, hn⟩, hfn⟩ := mem_iUnion.1 hI
      have hne : l₀ ≠ n := fun e => hl₀.ne (e ▸ hn)
      rcases h.inter l₀ n hne _ (h.isArc l₀).right_mem hfn with e | e
      · exact h.centre_ne l₀ l₀ e.1.symm
      · exact hl₀.ne (e.2 ▸ hn)
  obtain ⟨A, hAK, hA⟩ := exists_isArc_subset_of_isOpen hKcl.isOpen_compl
    h.isPreconnected_compl_rim hI hfK fun e => by
      rw [← e] at hl₀
      norm_num at hl₀
  set F : Set ℂ := ⋃ n : {n // (f n).im < 0}, a n with hF
  have hFcl : IsClosed F := isClosed_iUnion_of_finite fun n => (h.isArc _).isClosed
  have hFη : ∀ z ∈ F, z.im < -η := fun z hz => by
    obtain ⟨⟨n, hn⟩, hz⟩ := mem_iUnion.1 hz
    exact not_le.1 fun h1 => hn.ne (hup n z hz h1).2
  obtain ⟨y, hyF, A₁, A₂, hA₁, hA₁F, hA₁A, -⟩ := hA.exists_first_mem_union hFcl
    (fun h1 => by linarith [hFη I h1, show I.im = 1 from rfl])
    ⟨_, hA.right_mem, mem_iUnion.2 ⟨⟨l₀, hl₀⟩, (h.isArc l₀).right_mem⟩⟩
  obtain ⟨⟨l, hl⟩, hyl⟩ := mem_iUnion.1 hyF
  have hyK : y ∈ Kᶜ := hAK (hA₁A ▸ Or.inl hA₁.right_mem)
  refine ⟨l, hl, y, hyl, fun n e => hyK (Or.inl ⟨n, e⟩), ?_⟩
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
  have hBa : ∀ n, ∀ z ∈ B, z ∈ a n → z = y := fun n z hz hzn => by
    have hzA : z ∈ A₁ := hBA ▸ Or.inl hz
    rcases h.foot_im n with hn | hn
    · exact hA₁F.subset ⟨hzA, mem_iUnion.2 ⟨⟨n, hn⟩, hzn⟩⟩
    · exact absurd (Or.inr (mem_iUnion.2 ⟨⟨n, hn⟩, hzn⟩)) (hAK (hA₁A ▸ Or.inl hzA))
  have hxy : x ≠ y := fun e => (hFη y hyF).ne (e ▸ hxη)
  -- the place between the ends
  have hxk : ∀ k : ℕ, k < s.length → x.re ≠ k := fun k hk hxk => by
    obtain ⟨n, hn⟩ := h.place k hk
    have hn0 : (f n).im = 0 := by simp [hn]
    have h1 := (h.isArc n).inter_above_eq_segment (g := fun _ => -η) continuous_const
      (fun _ => neg_lt_zero.2 hη) hn0 (h.centre_im_lt fun m _ => hup m) fun z hz hz' =>
      ⟨(hup n z hz hz').1, h.im_nonpos hz⟩
    refine hxy (hBa n x hB.right_mem (h1.symm.subset ?_).1)
    rw [show x = ⟨(f n).re, -η⟩ from Complex.ext (by simp [hxk, hn]) hxη]
    exact right_mem_segment ℝ _ _
  set p := min s.length ⌈x.re⌉₊ with hp
  have hpl : ∀ k : ℕ, k < p → (k : ℝ) < x.re := fun k hk => Nat.lt_ceil.1 (lt_min_iff.1 hk).2
  have hpr : ∀ k : ℕ, p ≤ k → k < s.length → x.re < k := fun k hk hks =>
    lt_of_le_of_ne (Nat.ceil_le.1 ((min_le_iff.1 hk).resolve_left hks.not_ge)) (hxk k hks)
  set x₀ : ℂ := ⟨p - 1 / 2, 0⟩ with hx₀
  have hxx₀ : x ≠ x₀ := fun e => by
    rw [e] at hxη
    simp only [hx₀] at hxη
    linarith
  have hS : ∀ z ∈ segment ℝ x x₀, -η ≤ z.im ∧ (z ≠ x₀ → z.im < 0) ∧ ∀ n, z ∉ a n := by
    intro z hz
    have h1 : -η ≤ z.im := (convex_halfSpace_im_ge (-η)).segment_subset hxη.ge
      (show -η ≤ x₀.im from neg_nonpos.2 hη.le) hz
    refine ⟨h1, fun hzx => ?_, fun n hzn => ?_⟩
    · rw [segment_eq_image'] at hz
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
      have ht : t < 1 := ht1.lt_of_ne fun ht => hzx (by simp [ht])
      simp only [add_im, smul_im, sub_im, smul_eq_mul, hxη, hx₀]
      nlinarith
    · obtain ⟨h2, h3⟩ := hup n z hzn h1
      rcases h.foot n with ⟨h4, -⟩ | ⟨k, h4, h5, -⟩
      · exact (show (f n).im < 0 from h4).ne h3
      · rw [h4, natCast_re] at h2
        have h6 := (List.getElem?_eq_some_iff.1 h5).1
        rcases lt_or_ge k p with h7 | h7
        · have h8 : (k : ℝ) + 1 ≤ p := by exact_mod_cast h7
          exact ((convex_halfSpace_re_gt (k : ℝ)).segment_subset (hpl k h7)
            (show (k : ℝ) < x₀.re by simp only [hx₀]; linarith) hz).ne' h2
        · have h8 : (p : ℝ) ≤ k := by exact_mod_cast h7
          exact ((convex_halfSpace_re_lt (k : ℝ)).segment_subset (hpr k h7 h6)
            (show x₀.re < (k : ℝ) by simp only [hx₀]; linarith) hz).ne h2
  refine ⟨p, min_le_left _ _, B ∪ segment ℝ x x₀, hB.union (isArc_segment hxx₀) ?_, ?_, ?_⟩
  · exact Subset.antisymm (fun z hz => hBF.subset ⟨hz.1, (hS z hz.2).1⟩)
      (singleton_subset_iff.2 ⟨hB.right_mem, left_mem_segment ℝ _ _⟩)
  · rintro z (hz | hz) hzx
    · by_cases h1 : -η ≤ z.im
      · rw [hBF.subset ⟨hz, h1⟩, hxη]
        linarith
      · linarith
    · exact (hS z hz).2.1 hzx
  · rintro n z (hz | hz) hzn
    · exact hBa n z hz hzn
    · exact absurd hzn ((hS z hz).2.2 n)

end Skein.A2.IsStarWeb
