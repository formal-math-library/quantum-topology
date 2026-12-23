/-
Sublevel sets of two functions are isotopic if the region between them is a product.
-/
import Canon.Lemmas.RegularNeighbourhood.ProductPush
import Canon.Lemmas.RegularNeighbourhood.SublevelFlow

/-!
# Sublevel sets with a product between them

Let `{τ ≤ b}` lie in the interior of `{ρ ≤ c}`, for smooth functions without critical points near
these levels, and let the region between the levels be a product from `{ρ = c}` to `{τ = b}`.  With
collars of the two levels, outside and inside, it forms a product through which the larger set is
pushed onto the smaller one.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.isotopic_of_product_between`
-/

open Set Function Filter Topology
open scoped ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.RegularNeighbourhood

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The product structure between two levels, with the interval as second factor, from the upper
level to the lower one or back. -/
theorem exists_levelProduct {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) {c d : ℝ} (hcd : c ≠ d)
    (hK : IsCompact (ρ ⁻¹' uIcc c d)) (hreg : ∀ x, ρ x ∈ uIcc c d → fderiv ℝ ρ x ≠ 0) :
    ∃ F : ↥(ρ ⁻¹' {c}) × I → E, Continuous F ∧ Injective F ∧ range F = ρ ⁻¹' uIcc c d ∧
      (∀ x, F (x, 0) = x) ∧ ∀ p, ρ (F p) = c + p.2 * (d - c) := by
  obtain ⟨H, hH, hHc⟩ := exists_levelHomeomorph hρ (a := min c d) (b := max c d) (c := c)
    left_mem_uIcc hK hreg
  have hmem : ∀ s : I, c + s * (d - c) ∈ uIcc c d := fun s => by
    have h0 := s.2.1
    have h1 := s.2.2
    rcases le_total c d with h | h
    · rw [uIcc_of_le h]
      constructor <;> nlinarith
    · rw [uIcc_of_ge h]
      constructor <;> nlinarith
  have hdc : d - c ≠ 0 := sub_ne_zero.2 hcd.symm
  refine ⟨fun p => H (p.1, ⟨_, hmem p.2⟩), ?_, fun p q h => ?_, ?_, fun x => ?_, fun p => hH _⟩
  · exact continuous_subtype_val.comp (H.continuous.comp (by fun_prop))
  · have h1 := Prod.ext_iff.1 (H.injective (Subtype.ext h))
    refine Prod.ext h1.1 (Subtype.ext ?_)
    have h2 : c + p.2 * (d - c) = c + q.2 * (d - c) := congrArg Subtype.val h1.2
    exact mul_right_cancel₀ hdc (add_left_cancel h2)
  · refine Subset.antisymm (range_subset_iff.2 fun p => (H _).2) fun y hy => ?_
    obtain ⟨⟨x, t⟩, hx⟩ := H.surjective ⟨y, hy⟩
    have hs : (t - c) / (d - c) ∈ Icc (0 : ℝ) 1 := by
      have ht := t.2
      rcases lt_or_gt_of_ne hcd with h | h
      · have ht : (t : ℝ) ∈ uIcc c d := t.2
        rw [uIcc_of_le h.le] at ht
        exact ⟨div_nonneg (by linarith [ht.1]) (by linarith),
          div_le_one_of_le₀ (by linarith [ht.2]) (by linarith)⟩
      · have ht : (t : ℝ) ∈ uIcc c d := t.2
        rw [uIcc_of_ge h.le] at ht
        exact ⟨div_nonneg_of_nonpos (by linarith [ht.2]) (by linarith),
          (div_le_one_of_neg (by linarith)).2 (by linarith [ht.1])⟩
    refine ⟨(x, ⟨_, hs⟩), ?_⟩
    have : (⟨c + (t - c) / (d - c) * (d - c), hmem ⟨_, hs⟩⟩ : Icc (min c d) (max c d)) = t :=
      Subtype.ext (show c + (t - c) / (d - c) * (d - c) = t by
        rw [div_mul_cancel₀ _ hdc, add_sub_cancel])
    exact (congrArg (fun t => (H (x, t) : E)) this).trans (congrArg Subtype.val hx)
  · rw [← hHc x]
    simp

/-- **A product between two sublevel sets gives an isotopy.**  Let `{τ ≤ b}` lie in `{ρ < c}`, let
the functions have no critical points at levels in `[c, c']` and `[b', b]`, and let `G` identify the
region between the two sets with a product, from `{ρ = c}` to `{τ = b}`.  Then the two sublevel sets
are isotopic. -/
theorem isotopic_of_product_between {ρ τ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hτ : ContDiff ℝ ∞ τ)
    {c c' b b' : ℝ} (hc : c < c') (hb : b' < b) (hKρ : IsCompact (ρ ⁻¹' Icc c c'))
    (hKτ : IsCompact (τ ⁻¹' Icc b' b)) (hρ' : ∀ x, ρ x ∈ Icc c c' → fderiv ℝ ρ x ≠ 0)
    (hτ' : ∀ x, τ x ∈ Icc b' b → fderiv ℝ τ x ≠ 0) (hsub : ∀ x, τ x ≤ b → ρ x < c)
    {G : ↥(ρ ⁻¹' {c}) × I → E} (hG : Continuous G) (hGi : Injective G) (hG0 : ∀ x, G (x, 0) = x)
    (hGr : range G = {x | ρ x ≤ c ∧ b ≤ τ x}) (hG1 : range (fun x => G (x, 1)) = τ ⁻¹' {b}) :
    Surface.IsotopicWithCompactSupport {x | ρ x ≤ c} {x | τ x ≤ b} := by
  have : CompactSpace ↥(ρ ⁻¹' {c}) := isCompact_iff_compactSpace.1 (hKρ.of_isClosed_subset
    (isClosed_singleton.preimage hρ.continuous) fun x hx => by
      rw [mem_preimage, mem_singleton_iff] at hx
      exact ⟨hx.ge, hx.le.trans hc.le⟩)
  -- the collar outside
  obtain ⟨F, hF, hFi, hFr, hF0, hFρ⟩ := exists_levelProduct hρ hc.ne (uIcc_of_le hc.le ▸ hKρ)
    (uIcc_of_le hc.le ▸ hρ')
  rw [uIcc_of_le hc.le] at hFr
  -- the collar inside
  obtain ⟨K, hK, hKi, hKr, hK0, hKτ⟩ := exists_levelProduct hτ hb.ne' (uIcc_of_ge hb.le ▸ hKτ)
    (uIcc_of_ge hb.le ▸ hτ')
  rw [uIcc_of_ge hb.le] at hKr
  have hG1' : ∀ x, τ (G (x, 1)) = b := fun x => hG1.subset ⟨x, rfl⟩
  have hGmem : ∀ p, ρ (G p) ≤ c ∧ b ≤ τ (G p) := fun p => hGr.subset ⟨p, rfl⟩
  have hsub' : ∀ x, c ≤ ρ x → b < τ x := fun x hx => not_le.1 fun h => not_lt.2 hx (hsub x h)
  -- the outer collar and the region between
  obtain ⟨H, hH, hHi, hHr, hHF, hHG⟩ := exists_glued_product
    (F := fun p : ↥(ρ ⁻¹' {c}) × I => F (p.1, unitInterval.symm p.2)) (G := G)
    (by fun_prop) hG (fun p q h => by
      have h' := Prod.ext_iff.1 (hFi h)
      exact Prod.ext h'.1 (unitInterval.symm_bijective.1 h'.2)) hGi
    (fun x => by simp only [unitInterval.symm_one, hF0, hG0]) fun p q h => .inl (by
      have h1 := (hGmem q).1
      rw [← h, hFρ, unitInterval.coe_symm_eq] at h1
      refine Subtype.ext (le_antisymm p.2.2.2 ?_)
      show (1 : ℝ) ≤ p.2
      by_contra! h2
      nlinarith)
  have hHτ : ∀ p, b ≤ τ (H p) := fun p => by
    rcases hHr.subset ⟨p, rfl⟩ with h | h
    · obtain ⟨q, hq⟩ := h
      exact (hsub' _ (hFr.subset ⟨_, hq⟩).1).le
    · exact (hGr.subset h).2
  have hup : upperHalf 1 = 1 := Subtype.ext (by rw [coe_upperHalf (by norm_num)]; norm_num)
  -- and the inner collar
  obtain ⟨L, hL, hLi, hLr, hLH, hLK⟩ := exists_glued_product (F := H)
    (G := fun p : ↥(ρ ⁻¹' {c}) × I => K (⟨G (p.1, 1), hG1' p.1⟩, p.2)) hH
    (hK.comp (.prodMk (.subtype_mk (by fun_prop) _) continuous_snd)) hHi (fun p q h => by
      have h' := Prod.ext_iff.1 (hKi h)
      exact Prod.ext (Prod.ext_iff.1 (hGi (congrArg Subtype.val h'.1))).1 h'.2)
    (fun x => by rw [hHG _ (by norm_num), hup, hK0]) fun p q h => .inr (by
      have h1 := hHτ p
      rw [h, hKτ] at h1
      refine Subtype.ext (le_antisymm ?_ q.2.2.1)
      show (q.2 : ℝ) ≤ 0
      by_contra! h2
      nlinarith)
  -- the three parts
  have e1 : ∀ p : ↥(ρ ⁻¹' {c}) × I, (p.2 : ℝ) ≤ 1 / 4 →
      ρ (L p) = c + (1 - 4 * p.2) * (c' - c) := fun p hp => by
    have h1 : (p.2 : ℝ) ≤ 1 / 2 := by linarith
    have h2 := coe_lowerHalf h1
    have h3 : (lowerHalf p.2 : ℝ) ≤ 1 / 2 := by linarith
    rw [hLH p h1, hHF _ h3, hFρ, unitInterval.coe_symm_eq, coe_lowerHalf h3, h2]
    ring
  have e2 : ∀ p : ↥(ρ ⁻¹' {c}) × I, 1 / 4 ≤ (p.2 : ℝ) → (p.2 : ℝ) ≤ 1 / 2 →
      ∃ s : I, (s : ℝ) = 4 * p.2 - 1 ∧ L p = G (p.1, s) := fun p hp hp' => by
    have h2 := coe_lowerHalf hp'
    have h3 : 1 / 2 ≤ (lowerHalf p.2 : ℝ) := by linarith
    refine ⟨upperHalf (lowerHalf p.2), ?_, by rw [hLH p hp', hHG _ h3]⟩
    rw [coe_upperHalf h3, h2]
    ring
  have e3 : ∀ p : ↥(ρ ⁻¹' {c}) × I, 1 / 2 ≤ (p.2 : ℝ) →
      τ (L p) = b + (2 * p.2 - 1) * (b' - b) := fun p hp => by
    rw [hLK p hp, hKτ, coe_upperHalf hp]
  have e2' : ∀ p : ↥(ρ ⁻¹' {c}) × I, 1 / 4 ≤ (p.2 : ℝ) → (p.2 : ℝ) ≤ 1 / 2 →
      ρ (L p) ≤ c ∧ b ≤ τ (L p) := fun p hp hp' => by
    obtain ⟨s, -, hs⟩ := e2 p hp hp'
    exact hs ▸ hGmem _
  have hopen : L '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} = {x | ρ x < c' ∧ b' < τ x} := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp0, hp1⟩, rfl⟩
      have h0 : 0 < (p.2 : ℝ) := unitInterval.pos_iff_ne_zero.2 hp0
      have h1 : (p.2 : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hp1
      rcases le_total (p.2 : ℝ) (1 / 4) with h | h
      · have h2 := e1 p h
        have h3 : c ≤ ρ (L p) := by nlinarith
        exact ⟨by nlinarith, hb.trans (hsub' _ h3)⟩
      · rcases le_total (p.2 : ℝ) (1 / 2) with h' | h'
        · exact ⟨(e2' p h h').1.trans_lt hc, hb.trans_le (e2' p h h').2⟩
        · have h2 := e3 p h'
          have h3 : τ (L p) ≤ b := by nlinarith
          exact ⟨(hsub _ h3).trans hc, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨p, rfl⟩ : x ∈ range L := by
        rw [hLr, hHr]
        rcases le_total c (ρ x) with h | h
        · obtain ⟨q, hq⟩ := hFr.superset ⟨h, h1.le⟩
          exact .inl (.inl ⟨(q.1, unitInterval.symm q.2), by simpa using hq⟩)
        · rcases le_total b (τ x) with h' | h'
          · exact .inl (.inr (hGr.superset ⟨h, h'⟩))
          · obtain ⟨q, hq⟩ := hKr.superset ⟨h2.le, h'⟩
            obtain ⟨y, hy⟩ := hG1.superset q.1.2
            refine .inr ⟨(y, q.2), ?_⟩
            rw [← hq]
            exact congrArg K (Prod.ext (Subtype.ext hy) rfl)
      refine ⟨p, ⟨fun h => ?_, fun h => ?_⟩, rfl⟩
      · have := e1 p (by rw [h]; norm_num)
        rw [h] at this
        simp only [Icc.coe_zero] at this
        linarith
      · have := e3 p (by rw [h]; norm_num)
        rw [h] at this
        simp only [Icc.coe_one] at this
        linarith
  refine isotopic_of_product hL hLi ?_ (a := ⟨1 / 4, by norm_num⟩) (b := ⟨1 / 2, by norm_num⟩)
    (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun p => ?_) (fun p => ?_)
    fun x hx => ?_
  · rw [hopen]
    exact (isOpen_lt hρ.continuous continuous_const).inter
      (isOpen_lt continuous_const hτ.continuous)
  iterate 4
    have := congrArg Subtype.val h
    norm_num at this
  · rw [← Subtype.coe_le_coe]
    show ρ (L p) ≤ c ↔ 1 / 4 ≤ (p.2 : ℝ)
    rcases le_total (p.2 : ℝ) (1 / 4) with h | h
    · rw [e1 p h]
      constructor <;> intro h' <;> nlinarith
    · rcases le_total (p.2 : ℝ) (1 / 2) with h' | h'
      · exact iff_of_true (e2' p h h').1 h
      · have h2 := e3 p h'
        exact iff_of_true (hsub _ (by nlinarith)).le h
  · rw [← Subtype.coe_le_coe]
    show τ (L p) ≤ b ↔ 1 / 2 ≤ (p.2 : ℝ)
    rcases le_total (p.2 : ℝ) (1 / 4) with h | h
    · have h2 := e1 p h
      exact iff_of_false (not_le.2 (hsub' _ (by nlinarith))) (by linarith)
    · rcases le_total (p.2 : ℝ) (1 / 2) with h' | h'
      · obtain ⟨s, hs, hs'⟩ := e2 p h h'
        refine ⟨fun hle => ?_, fun hle => ?_⟩
        · obtain ⟨y, hy⟩ := hG1.superset (le_antisymm hle (e2' p h h').2)
          have := congrArg Subtype.val (Prod.ext_iff.1 (hGi (hy.trans hs'))).2
          simp only [Icc.coe_one] at this
          linarith
        · have : s = 1 := Subtype.ext (by rw [hs, Icc.coe_one]; linarith)
          rw [hs', this, hG1']
      · have h2 := e3 p h'
        exact iff_of_true (by nlinarith) h'
  · have hx' : ¬(ρ x ≤ c ∧ b ≤ τ x) := fun h => hx (by
      rw [hLr, hHr]
      exact .inl (.inr (hGr.superset h)))
    exact ⟨fun h => (not_le.1 fun h' => hx' ⟨h, h'⟩).le, fun h => (hsub x h).le⟩

end ComparisonTheorems.RegularNeighbourhood
