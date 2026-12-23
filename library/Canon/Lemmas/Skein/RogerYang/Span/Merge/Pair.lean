/-
Two straight ends in opposite directions at consecutive heights are a pair of standard strands.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Window
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Ball
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Height
import Canon.Lemmas.Skein.RogerYang.Span.Straighten

/-!
# Two straight ends as standard strands

Two straight ends at a puncture in opposite directions of the chart, with no further end of the
link between their heights, fill a small puncture ball as the standard strands.

## Main statements

* `Skein.RogerYang.Merge.isStrandPair_of_ball`, `exists_isStrandPair`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Merge

open Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {v : Sbar}
  {χ : OpenPartialHomeomorph Sbar ℂ} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
  {a : Fin m → ℝ × ℝ → Sbar × ℝ}

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The points of a link away from two germs of ends, compact and missing a segment over a
puncture which holds no other end, miss a box around it. -/
theorem exists_box_avoid (hP : IsLinkParam V c a) (hχ : IsEndChart V χ v) (hv : v ∈ V)
    {j₁ j₂ : Fin m} {e₁ e₂ : Bool} {δ₁ δ₂ lo hi : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hcons : ∀ k, ∀ p ∈ bandRect, (a k p).1 = v → (a k p).2 ∈ Icc lo hi →
      (k = j₁ ∧ (endFlip e₁ p).1 = 0) ∨ (k = j₂ ∧ (endFlip e₂ p).1 = 0)) :
    ∃ ε > 0, ∀ (z : ℂ) (y : ℝ), ‖z‖ < ε → y ∈ Icc lo hi → (χ.symm z, y) ∉ bandSet c ∧
      ∀ k, ∀ p ∈ bandRect, a k p = (χ.symm z, y) →
        (k = j₁ ∧ (endFlip e₁ p).1 < δ₁) ∨ (k = j₂ ∧ (endFlip e₂ p).1 < δ₂) := by
  classical
  set D : Fin m → Set (ℝ × ℝ) := fun k =>
    bandRect ∩ {p | (k = j₁ → δ₁ ≤ (endFlip e₁ p).1) ∧ (k = j₂ → δ₂ ≤ (endFlip e₂ p).1)}
  have hDc : ∀ k, IsCompact (D k) := fun k => by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact bandRect).inter_right ?_
    have h₁ : ∀ (P : Prop) (δ : ℝ) (e : Bool),
        IsClosed {p : ℝ × ℝ | P → δ ≤ (endFlip e p).1} := fun P δ e => by
      by_cases hP' : P
      · simpa [hP'] using isClosed_le continuous_const
          (continuous_fst.comp (contDiff_endFlip e).continuous)
      · simp [hP']
    exact (h₁ _ _ _).inter (h₁ _ _ _)
  set K := bandSet c ∪ ⋃ k, a k '' D k with hK
  have hKc : IsCompact K :=
    (bandSet_eq_iUnion c ▸ isCompact_iUnion fun i => hP.1.isCompact_band i).union
    (isCompact_iUnion fun k => (hDc k).image_of_continuousOn
      ((hP.2.2.1 k).continuousOn.mono inter_subset_left))
  have hmiss : ({v} : Set Sbar) ×ˢ Icc lo hi ⊆ Kᶜ := by
    rintro ⟨x, y⟩ ⟨rfl : x = v, hy⟩ (hx | hx)
    · exact hP.2.1 _ hx hv
    · obtain ⟨k, p, ⟨hp, hp'⟩, hpe⟩ := mem_iUnion.1 hx
      rcases hcons k p hp (congrArg Prod.fst hpe) (hpe ▸ hy) with ⟨rfl, h0⟩ | ⟨rfl, h0⟩
      · linarith [hp'.1 rfl, h0]
      · linarith [hp'.2 rfl, h0]
  obtain ⟨U₁, U₂, hU₁, -, hvU, hIU, hUK⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc hKc.isClosed.isOpen_compl hmiss
  have h0t : (0 : ℂ) ∈ χ.target := hχ.map_self ▸ χ.map_source hχ.mem_source
  have hpre : χ.target ∩ χ.symm ⁻¹' U₁ ∈ nhds (0 : ℂ) := by
    refine (χ.isOpen_inter_preimage_symm hU₁).mem_nhds ⟨h0t, ?_⟩
    change χ.symm 0 ∈ U₁
    rw [← hχ.map_self, χ.left_inv hχ.mem_source]
    exact hvU rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨ε, hε, fun z y hz hy => ?_⟩
  have hmem : (χ.symm z, y) ∉ K :=
    hUK ⟨(hball (Metric.mem_ball.2 (by rwa [dist_zero_right]))).2, hIU hy⟩
  refine ⟨fun h => hmem (Or.inl h), fun k p hp hpe => ?_⟩
  by_contra hcon
  rw [not_or, not_and, not_and, not_lt, not_lt] at hcon
  exact hmem (Or.inr (mem_iUnion.2 ⟨k, p, ⟨hp, hcon⟩, hpe⟩))

omit [T2Space Sbar] in
/-- Two straight ends in the coordinates of a puncture ball, the higher one in the direction `-σ`
and the lower one in the direction `σ`, with no further point of the link in the ball, are its
standard strands. -/
theorem isStrandPair_of_ball {o : Manifold.Orientation (𝓡 2) Sbar} (hP : IsLinkParam V c a)
    {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} (hφ : IsPunctureBall o V v φ)
    {σ τ r : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1) (hr : 0 < r) {h : ℝ → ℝ} (hh : StrictMono h)
    (hφv : ∀ p ∈ standardBall, (⟨r * σ * p 0, r * τ * p 1⟩ : ℂ) ∈ χ.target ∧
      φ p = (χ.symm ⟨r * σ * p 0, r * τ * p 1⟩, h (p 2)))
    {j₁ j₂ : Fin m} {δ₁ δ₂ ρ₁ ρ₂ m₁ m₂ w₁ w₂ lo hi ε : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hA₁ : IsStraightEnd χ (a j₁ ∘ endFlip true) δ₁ ((-(σ * ρ₁) : ℝ) : ℂ) m₁ w₁)
    (hA₂ : IsStraightEnd χ (a j₂) δ₂ ((σ * ρ₂ : ℝ) : ℂ) m₂ w₂)
    (hup : ∀ s ∈ Icc (-1 : ℝ) 1, h (1 + s / 4) = m₁ + w₁ * s)
    (hdown : ∀ s ∈ Icc (-1 : ℝ) 1, h (-1 + s / 4) = m₂ + w₂ * s)
    (hrange : ∀ z ∈ Icc (-3 : ℝ) 3, h z ∈ Icc lo hi)
    (havoid : ∀ (z : ℂ) (y : ℝ), ‖z‖ < ε → y ∈ Icc lo hi → (χ.symm z, y) ∉ bandSet c ∧
      ∀ k, ∀ p ∈ bandRect, a k p = (χ.symm z, y) →
        (k = j₁ ∧ (endFlip true p).1 < δ₁) ∨ (k = j₂ ∧ (endFlip false p).1 < δ₂))
    (hrε : r ≤ ε / 10) (hrρ₁ : r ≤ ρ₁ / 7) (hrρ₂ : r ≤ ρ₂ / 7) (hrδ₁ : r ≤ ρ₁ * δ₁ / 4)
    (hrδ₂ : r ≤ ρ₂ * δ₂ / 4) :
    IsStrandPair o V v φ c a j₁ j₂ (r / ρ₁) (r / ρ₂) := by
  obtain ⟨⟨hδ₁, -⟩, -, hw₁, hA₁⟩ := hA₁
  obtain ⟨⟨hδ₂, -⟩, -, hw₂, hA₂⟩ := hA₂
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hU : ∀ t s, a j₁ (1 - t, s) = (a j₁ ∘ endFlip true) (t, s) := fun t s => rfl
  -- a point of the first germ in the coordinates of the ball
  have hup' : ∀ x ∈ Icc (-3 : ℝ) 0, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j₁ (1 + r / ρ₁ * x, s) = φ !₂[x, 0, 1 + s / 4] := by
    intro x hx s hs
    have ht : -(r / ρ₁ * x) ∈ Icc (0 : ℝ) δ₁ := by
      refine ⟨by nlinarith [div_pos hr hρ₁, hx.2], ?_⟩
      rw [← mul_neg, div_mul_eq_mul_div, div_le_iff₀ hρ₁]
      nlinarith [hx.1]
    have hball : (!₂[x, 0, 1 + s / 4] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun k => by
      fin_cases k <;> simp [abs_le] <;> constructor <;> linarith [hx.1, hx.2, hs.1, hs.2]
    obtain ⟨-, he⟩ := hA₁ (-(r / ρ₁ * x), s) ⟨ht, hs⟩
    rw [show 1 + r / ρ₁ * x = 1 - -(r / ρ₁ * x) by ring, hU, he, (hφv _ hball).2]
    refine Prod.ext (congrArg χ.symm ?_) (by simpa [straightSnd] using (hup s hs).symm)
    simp only [straightFst]
    refine Complex.ext ?_ ?_ <;> simp
    field_simp
  have hdown' : ∀ x ∈ Icc (0 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j₂ (r / ρ₂ * x, s) = φ !₂[x, 0, -1 + s / 4] := by
    intro x hx s hs
    have ht : r / ρ₂ * x ∈ Icc (0 : ℝ) δ₂ := by
      refine ⟨mul_nonneg (div_nonneg hr.le hρ₂.le) hx.1, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hρ₂]
      nlinarith [hx.2]
    have hball : (!₂[x, 0, -1 + s / 4] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun k => by
      fin_cases k <;> simp [abs_le] <;> constructor <;> linarith [hx.1, hx.2, hs.1, hs.2]
    obtain ⟨-, he⟩ := hA₂ (r / ρ₂ * x, s) ⟨ht, hs⟩
    rw [he, (hφv _ hball).2]
    refine Prod.ext (congrArg χ.symm ?_) (by simpa [straightSnd] using (hdown s hs).symm)
    simp only [straightFst]
    refine Complex.ext ?_ ?_ <;> simp
    field_simp
  have hc₁ : r / ρ₁ ∈ Ioo 0 (1 / 6) :=
    ⟨div_pos hr hρ₁, by rw [div_lt_iff₀ hρ₁]; linarith⟩
  have hc₂ : r / ρ₂ ∈ Ioo 0 (1 / 6) :=
    ⟨div_pos hr hρ₂, by rw [div_lt_iff₀ hρ₂]; linarith⟩
  obtain ⟨-, ψ, h', -, hψ, hval, hmem⟩ := id hφ
  have h0 : (φ 0).1 = v := by
    rw [hval 0]
    simpa using hψ
  refine ⟨hP, hφ.1, hmem, h0, ?_, hc₁, hc₂, hup', hdown'⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hx, q, hq, rfl⟩
    obtain ⟨htgt, hqe⟩ := hφv q hq
    have hz : ‖(⟨r * σ * q 0, r * τ * q 1⟩ : ℂ)‖ < ε := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [abs_mul, hσ, hτ, abs_of_pos hr, mul_one]
      nlinarith [hq 0, hq 1]
    obtain ⟨hK, hgerm⟩ := havoid _ _ hz (hrange _ (abs_le.1 (hq 2)))
    rw [hqe] at hx
    rcases hx with hx | hx
    · exact absurd hx hK
    obtain ⟨k, p, hp, hpe⟩ := mem_iUnion.1 hx
    refine mem_image_of_mem φ ⟨?_, hq⟩
    rcases hgerm k p hp hpe with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
    · have hp' := mapsTo_endFlip true hp
      obtain ⟨htt, he⟩ := hA₁ (endFlip true p) ⟨⟨hp'.1.1, ht.le⟩, hp'.2⟩
      rw [Function.comp_apply, endFlip_endFlip, hpe] at he
      obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
      have he₁' := χ.symm.injOn htgt htt he₁
      simp only [straightFst, Complex.ext_iff] at he₁'
      simp at he₁'
      obtain ⟨hre, him⟩ := he₁'
      have hz' : q 2 = 1 + (endFlip true p).2 / 4 := hh.injective
        ((he₂.trans (by simp [straightSnd])).trans (hup _ hp'.2).symm)
      refine Or.inl ⟨him.resolve_left (not_or.2 ⟨hr.ne', hτ0⟩), ?_, ?_⟩
      · have h0 : r * q 0 = -((endFlip true p).1 * ρ₁) :=
          mul_left_cancel₀ hσ0 (by linear_combination hre)
        nlinarith [hp'.1.1]
      · rw [hz', abs_le]
        constructor <;> linarith [hp'.2.1, hp'.2.2]
    · obtain ⟨htt, he⟩ := hA₂ p ⟨⟨hp.1.1, ht.le⟩, hp.2⟩
      rw [hpe] at he
      obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
      have he₁' := χ.symm.injOn htgt htt he₁
      simp only [straightFst, Complex.ext_iff] at he₁'
      simp at he₁'
      obtain ⟨hre, him⟩ := he₁'
      have hz' : q 2 = -1 + p.2 / 4 := hh.injective
        ((he₂.trans (by simp [straightSnd])).trans (hdown _ hp.2).symm)
      refine Or.inr ⟨him.resolve_left (not_or.2 ⟨hr.ne', hτ0⟩), ?_, ?_⟩
      · have h0 : r * q 0 = p.1 * ρ₂ := mul_left_cancel₀ hσ0 (by linear_combination hre)
        nlinarith [hp.1.1]
      · rw [hz', abs_le]
        constructor <;> linarith [hp.2.1, hp.2.2]
  · rintro _ ⟨q, ⟨hq, hqb⟩, rfl⟩
    refine ⟨Or.inr ?_, mem_image_of_mem φ hqb⟩
    have h0 := abs_le.1 (hqb 0)
    rcases hq with ⟨hy, hx, hz⟩ | ⟨hy, hx, hz⟩
    · have hs : 4 * (q 2 - 1) ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [abs_le.1 hz]
      refine mem_iUnion.2 ⟨j₁, (1 + r / ρ₁ * q 0, 4 * (q 2 - 1)), ⟨⟨?_, ?_⟩, hs⟩, ?_⟩
      · nlinarith [hc₁.1, hc₁.2]
      · nlinarith [hc₁.1, hc₁.2]
      · rw [hup' _ ⟨h0.1, hx⟩ _ hs]
        congr 1
        ext k
        fin_cases k <;> simp [hy]
    · have hs : 4 * (q 2 + 1) ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [abs_le.1 hz]
      refine mem_iUnion.2 ⟨j₂, (r / ρ₂ * q 0, 4 * (q 2 + 1)), ⟨⟨?_, ?_⟩, hs⟩, ?_⟩
      · nlinarith [hc₂.1, hc₂.2]
      · nlinarith [hc₂.1, hc₂.2]
      · rw [hdown' _ ⟨hx, h0.2⟩ _ hs]
        congr 1
        ext k
        fin_cases k <;> simp [hy]

/-- **Two straight ends as standard strands.**  For one sign `σ`, two straight ends at `v`, the
higher one in the direction `-σ` and the lower one in the direction `σ`, with no further end
between their heights, are the standard strands of a puncture ball, after a choice of the
directions of the two arcs. -/
theorem exists_isStrandPair (o : Manifold.Orientation (𝓡 2) Sbar) (hχ : IsEndChart V χ v)
    (hv : v ∈ V) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
      {a : Fin m → ℝ × ℝ → Sbar × ℝ}, IsLinkParam V c a →
      ∀ {j₁ j₂ : Fin m} {e₁ e₂ : Bool} {δ₁ δ₂ ρ₁ ρ₂ m₁ m₂ w₁ w₂ lo hi : ℝ},
        (j₁ ≠ j₂ ∨ e₁ ≠ e₂) → 0 < ρ₁ → 0 < ρ₂ →
        IsStraightEnd χ (a j₁ ∘ endFlip e₁) δ₁ ((-(σ * ρ₁) : ℝ) : ℂ) m₁ w₁ →
        IsStraightEnd χ (a j₂ ∘ endFlip e₂) δ₂ ((σ * ρ₂ : ℝ) : ℂ) m₂ w₂ →
        lo < m₂ - w₂ → m₂ + w₂ < m₁ - w₁ → m₁ + w₁ < hi →
        (∀ k, ∀ p ∈ bandRect, (a k p).1 = v → (a k p).2 ∈ Icc lo hi →
          (k = j₁ ∧ (endFlip e₁ p).1 = 0) ∨ (k = j₂ ∧ (endFlip e₂ p).1 = 0)) →
        ∃ (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (a' : Fin m → ℝ × ℝ → Sbar × ℝ) (c₁ c₂ : ℝ),
          IsPunctureBall o V v φ ∧ IsStrandPair o V v φ c a' j₁ j₂ c₁ c₂ ∧
            bandSystemSet c a' = bandSystemSet c a ∧
            (∀ s ∈ Icc (-1 : ℝ) 1, (φ !₂[0, 0, 1 + s / 4]).2 = m₁ + w₁ * s) ∧
            (∀ p ∈ standardBall, (φ p).1 ∈ χ.source) ∧
              ∃ f : Fin m → Bool, a' = fun k => a k ∘ endFlip (f k) := by
  classical
  obtain ⟨σ, r₀, hσ, hr₀, hballs⟩ := exists_isPunctureBall o hχ hv
  refine ⟨σ, hσ, @fun n m c a hP j₁ j₂ e₁ e₂ δ₁ δ₂ ρ₁ ρ₂ m₁ m₂ w₁ w₂ lo hi hne hρ₁ hρ₂ hA₁ hA₂
    hlo hmid hhi hcons => ?_⟩
  obtain ⟨h, hh, hup, hdown, hrange⟩ := exists_heightScale hA₁.2.2.1 hA₂.2.2.1 hlo hmid hhi
  -- the directions of the arcs
  set f : Fin m → Bool := fun k => if k = j₁ then !e₁ else if k = j₂ then e₂ else false
  set a' : Fin m → ℝ × ℝ → Sbar × ℝ := fun k => a k ∘ endFlip (f k)
  have hf₁ : ∀ p, endFlip e₁ (endFlip (f j₁) p) = endFlip true p := fun p => by
    cases e₁ <;> simp [f, endFlip]
  have hf₂ : f j₂ = e₂ := by
    by_cases hj : j₂ = j₁
    · have he : e₁ ≠ e₂ := hne.resolve_left (not_not.2 hj.symm)
      simp only [f, if_pos hj]
      exact (Bool.eq_not.2 he.symm).symm
    · simp [f, hj]
  have hB₁ : a' j₁ ∘ endFlip true = a j₁ ∘ endFlip e₁ := funext fun p => by
    cases e₁ <;> simp [a', f, endFlip]
  have hB₂ : a' j₂ = a j₂ ∘ endFlip e₂ := by simp only [a', hf₂]
  obtain ⟨ε, hε, havoid⟩ := exists_box_avoid (e₁ := true) (e₂ := false) (j₁ := j₁) (j₂ := j₂)
    (hP.comp_endFlip f) hχ hv hA₁.1.1 hA₂.1.1 (lo := lo) (hi := hi) fun k p hp hpv hpy => by
      rcases hcons k _ (mapsTo_endFlip (f k) hp) hpv hpy with ⟨rfl, h0⟩ | ⟨rfl, h0⟩
      · exact Or.inl ⟨rfl, by rwa [hf₁] at h0⟩
      · exact Or.inr ⟨rfl, by rwa [hf₂, endFlip_endFlip] at h0⟩
  -- the radius
  set r := min (min r₀ (ε / 10)) (min (min (ρ₁ / 7) (ρ₂ / 7)) (min (ρ₁ * δ₁ / 4) (ρ₂ * δ₂ / 4)))
    with hr_def
  have hδ₁ := hA₁.1.1
  have hδ₂ := hA₂.1.1
  have hr : 0 < r := by positivity
  obtain ⟨φ, hφ, hφh, hφv⟩ :=
    hballs r ⟨hr, (min_le_left _ _).trans (min_le_left _ _)⟩ h hh.contDiff hh.deriv_pos
  refine ⟨φ, a', r / ρ₁, r / ρ₂, hφ, isStrandPair_of_ball (hP.comp_endFlip f) hφ hσ
    (τ := 1) abs_one hr (strictMono_of_deriv_pos hh.deriv_pos)
    (fun p hp => by simpa using hφv p hp) hρ₁ hρ₂ (hB₁.symm ▸ hA₁)
    ((congrArg (fun g => IsStraightEnd χ g δ₂ _ m₂ w₂) hB₂).mpr hA₂) hup hdown hrange havoid
    ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
    bandSystemSet_comp_endFlip c a f, fun s hs => by simpa [hφh] using hup s hs,
    fun p hp => by rw [(hφv p hp).2]; exact χ.map_target (hφv p hp).1, f, rfl⟩

end Skein.RogerYang.Merge
