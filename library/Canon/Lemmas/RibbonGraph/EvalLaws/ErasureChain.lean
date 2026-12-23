/-
Chains of erasures of marks of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.AnnularFigure
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordInsert

/-!
# Chains of erasures

A diagram with closed ribbons is presented by a diagram without annular ribbons from which it
is obtained by erasing marks one after the other. This file studies such chains.

* `RibbonGraphB.Diagram.squares`: the set of points of the coupons of a diagram.
* `RibbonGraphB.Diagram.ErasesIn`: one step, the erasure of a mark whose square lies in a given
  set.
* `RibbonGraphB.exists_lift_of_square_chain`: chains of steps lift along chains of steps once
  single steps lift along single steps.
* `RibbonGraphB.Diagram.eq_of_erases`: a quantity invariant under the erasure of one mark is
  invariant along chains.
-/

open CategoryTheory MonoidalCategory Set Relation
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- If a step of a relation `R` can be lifted along a step of a relation `S`, then chains of
steps of `R` can be lifted along a step of `S`. -/
theorem exists_lift_of_square {α : Type*} {R S : α → α → Prop}
    (h : ∀ w y y', R w y → S y' y → ∃ w', S w' w ∧ R w' y') {w y y' : α}
    (hR : ReflTransGen R w y) (hS : S y' y) : ∃ w', S w' w ∧ ReflTransGen R w' y' := by
  induction hR using ReflTransGen.head_induction_on with
  | refl => exact ⟨y', hS, ReflTransGen.refl⟩
  | head hwc _ ih =>
    obtain ⟨c', hc', hc''⟩ := ih
    obtain ⟨w', hw', hw''⟩ := h _ _ _ hwc hc'
    exact ⟨w', hw', ReflTransGen.head hw'' hc''⟩

/-- If a step of a relation `R` can be lifted along a step of a relation `S`, then chains of
steps of `R` can be lifted along chains of steps of `S`. -/
theorem exists_lift_of_square_chain {α : Type*} {R S : α → α → Prop}
    (h : ∀ w y y', R w y → S y' y → ∃ w', S w' w ∧ R w' y') {w y y' : α}
    (hR : ReflTransGen R w y) (hS : ReflTransGen S y' y) :
    ∃ w', ReflTransGen S w' w ∧ ReflTransGen R w' y' := by
  induction hS using ReflTransGen.head_induction_on with
  | refl => exact ⟨w, ReflTransGen.refl, hR⟩
  | head hac _ ih =>
    obtain ⟨wc, hwc, hwc'⟩ := ih
    obtain ⟨w', hw', hw''⟩ := exists_lift_of_square h hwc' hac
    exact ⟨w', ReflTransGen.head hw' hwc, hw''⟩

/-- A closed curve without double points that lies on another one is the whole of it. -/
theorem range_eq_of_range_subset {E : Type*} [TopologicalSpace E] [T2Space E] {γ₁ γ₂ : ℝ → E}
    (h₁ : Continuous γ₁) (hp₁ : Function.Periodic γ₁ 1)
    (hi₁ : ∀ s s', γ₁ s = γ₁ s' → ∃ n : ℤ, s' = s + n) (h₂ : Continuous γ₂)
    (hp₂ : Function.Periodic γ₂ 1) (hi₂ : ∀ s s', γ₂ s = γ₂ s' → ∃ n : ℤ, s' = s + n)
    (hsub : range γ₁ ⊆ range γ₂) : range γ₁ = range γ₂ := by
  refine Subset.antisymm hsub ?_
  rintro _ ⟨s₂, rfl⟩
  by_contra hp
  have hcomp : IsCompact (range γ₁) := by
    have : range γ₁ = γ₁ '' Icc 0 1 := by
      apply Subset.antisymm
      · rintro _ ⟨s, rfl⟩
        refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
        have e : Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) := by
          rw [Int.fract, Int.cast_neg]
          ring
        rw [e]
        simpa using hp₁.int_mul (-⌊s⌋) s
      · exact image_subset_range _ _
    rw [this]
    exact isCompact_Icc.image h₁
  -- an interval of parameters around `s₂` whose points are off the first curve
  have hopen : ∀ᶠ s in 𝓝 s₂, γ₂ s ∉ range γ₁ :=
    h₂.continuousAt.eventually (hcomp.isClosed.isOpen_compl.mem_nhds hp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hopen
  set δ := min ε (1 / 4) with hδ
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hoff : ∀ s, |s - s₂| < δ → γ₂ s ∉ range γ₁ := fun s hs =>
    hball (by rw [Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_left _ _))
  let c : ℝ → E := fun u => γ₂ (s₂ + δ + u * (1 - 2 * δ))
  have hc : ContinuousOn c (Icc 0 1) := (h₂.comp (by fun_prop)).continuousOn
  have hci : InjOn c (Icc 0 1) := by
    intro u hu u' hu' e
    obtain ⟨n, hn⟩ := hi₂ _ _ e
    have h1 : (u' - u) * (1 - 2 * δ) = n := by linarith
    have h2 : |(n : ℝ)| < 1 := by
      rw [← h1, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - 2 * δ)]
      have : |u' - u| ≤ 1 := abs_le.2 ⟨by linarith [hu.2, hu'.1], by linarith [hu.1, hu'.2]⟩
      nlinarith [abs_nonneg (u' - u)]
    have h3 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast h2
      exact Int.abs_lt_one_iff.1 this
    rw [h3] at h1
    have h1' : (u' - u) * (1 - 2 * δ) = 0 := by simpa using h1
    rcases mul_eq_zero.1 h1' with h5 | h5 <;> linarith
  refine not_range_subset_image_Icc hc hci h₁ hp₁ hi₁ ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨s', hs'⟩ := hsub (mem_range_self s)
  -- reduce `s'` to the interval `[s₂, s₂ + 1)`
  set m : ℤ := ⌊s' - s₂⌋ with hm
  set σ := s' - m with hσ
  have hσ1 : s₂ ≤ σ := by
    have := Int.floor_le (s' - s₂)
    rw [← hm] at this
    linarith
  have hσ2 : σ < s₂ + 1 := by
    have := Int.lt_floor_add_one (s' - s₂)
    rw [← hm] at this
    linarith
  have hσγ : γ₂ σ = γ₁ s := by
    rw [← hs']
    have := hp₂.int_mul (-m) s'
    rw [hσ]
    simpa [sub_eq_add_neg] using this
  have hσmem : γ₂ σ ∈ range γ₁ := ⟨s, hσγ.symm⟩
  have hσ3 : s₂ + δ ≤ σ := by
    by_contra hlt
    push Not at hlt
    exact hoff σ (by rw [abs_lt]; constructor <;> linarith) hσmem
  have hσ4 : σ ≤ s₂ + 1 - δ := by
    by_contra hlt
    push Not at hlt
    have : γ₂ (σ - 1) ∈ range γ₁ := by
      have := hp₂.int_mul (-1) σ
      have e : γ₂ (σ - 1) = γ₂ σ := by simpa [sub_eq_add_neg] using this
      rw [e]
      exact hσmem
    exact hoff (σ - 1) (by rw [abs_lt]; constructor <;> linarith) this
  refine ⟨(σ - s₂ - δ) / (1 - 2 * δ), ⟨?_, ?_⟩, ?_⟩
  · apply div_nonneg <;> linarith
  · rw [div_le_one (by linarith)]
    linarith
  · show γ₂ (s₂ + δ + (σ - s₂ - δ) / (1 - 2 * δ) * (1 - 2 * δ)) = γ₁ s
    rw [div_mul_cancel₀ _ (by linarith : (1 : ℝ) - 2 * δ ≠ 0), ← hσγ]
    congr 1
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The set of points of the coupons of a diagram. -/
def squares (D : Diagram A B) : Set (ℝ × ℝ × ℝ) :=
  ⋃ c, D.plaque c '' unitSquare

/-- The set `D.squares` of the points of the coupons of a diagram is closed. -/
theorem isClosed_squares (D : Diagram A B) : IsClosed D.squares :=
  isClosed_iUnion_of_finite fun c =>
    ((isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous).isClosed

/-- The diagram `Y` is the diagram `W` with one mark erased, whose square lies in the set `K`. -/
def ErasesIn (K : Set (ℝ × ℝ × ℝ)) (W Y : Diagram A B) : Prop :=
  ∃ c x₀ x₁, W.IsErasure c x₀ x₁ Y ∧ W.plaque c '' unitSquare ⊆ K

/-- The relation `ErasesIn K` grows with the set `K`: an erasure in `K` is an erasure in every set
that contains `K`. -/
theorem ErasesIn.mono {K K' : Set (ℝ × ℝ × ℝ)} (hK : K ⊆ K') {W Y : Diagram A B}
    (h : ErasesIn K W Y) : ErasesIn K' W Y := by
  obtain ⟨c, x₀, x₁, h1, h2⟩ := h
  exact ⟨c, x₀, x₁, h1, h2.trans hK⟩

namespace IsErasure

variable {W Y : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}

/-- The ribbons of a diagram with a mark are part of the ribbons of the diagram without it. -/
theorem figure_subset (h : W.IsErasure c x₀ x₁ Y) : W.figure.1 ⊆ Y.figure.1 := by
  rw [h.ribbons]
  exact fun z hz => hz.1

/-- Every coupon of the diagram without the mark is a coupon of the diagram with the mark,
other than the mark. -/
theorem exists_plaque_eq (h : W.IsErasure c x₀ x₁ Y) (d : Fin Y.graph.coupons) :
    ∃ c' : Fin W.graph.coupons, c' ≠ c ∧
      unitSquare.domRestrict (W.plaque c') = unitSquare.domRestrict (Y.plaque d) ∧
      Arrow.mk (W.colouring.coupon c') = Arrow.mk (Y.colouring.coupon d) := by
  have h1 : (unitSquare.domRestrict (Y.plaque d), Arrow.mk (Y.colouring.coupon d)) ∈
      Y.figure.2 := ⟨d, rfl⟩
  rw [h.coupons] at h1
  obtain ⟨⟨c', hc'⟩, h2⟩ := h1
  refine ⟨c', ?_, congrArg Prod.fst hc', congrArg Prod.snd hc'⟩
  rintro rfl
  exact h2 hc'.symm

/-- Erasing a mark does not add points of coupons: the squares of the erasure `Y` lie in the squares
of `W`. -/
theorem squares_subset (h : W.IsErasure c x₀ x₁ Y) : Y.squares ⊆ W.squares := by
  intro p hp
  obtain ⟨d, q, hq, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨c', -, h1, -⟩ := h.exists_plaque_eq d
  exact mem_iUnion.2 ⟨c', q, hq, congrFun h1 ⟨q, hq⟩⟩

/-- The square of an erased mark does not meet the remaining coupons. -/
theorem disjoint_squares (h : W.IsErasure c x₀ x₁ Y) :
    Disjoint (W.plaque c '' unitSquare) Y.squares := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ hp
  obtain ⟨d, q', hq', e⟩ := mem_iUnion.1 hp
  obtain ⟨c', hc', h1, -⟩ := h.exists_plaque_eq d
  have h2 : W.plaque c' q' = Y.plaque d q' := congrFun h1 ⟨q', hq'⟩
  exact hc' (W.plaque_injective c' c q' q hq' hq (h2.trans e)).1

/-- The points of the ribbons of the diagram without the mark are those of the diagram with
the mark and the points of the chord. -/
theorem image_fst_subset (h : W.IsErasure c x₀ x₁ Y) :
    (fun z => z.1) '' Y.figure.1 ⊆ (fun z => z.1) '' W.figure.1 ∪
      (fun q => W.plaque c (chord x₀ x₁ q)) '' Icc 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  by_cases hc : z.1 ∈ (fun q => W.plaque c (chord x₀ x₁ q)) '' Ioo 0 1
  · exact Or.inr (image_mono Ioo_subset_Icc_self hc)
  · refine Or.inl ⟨z, ?_, rfl⟩
    rw [h.ribbons]
    exact ⟨hz, hc⟩

/-- A diagram is free of annular ribbons if it is so after the erasure of a mark. -/
theorem annular_eq_false (h : W.IsErasure c x₀ x₁ Y) (hY : ∀ r, Y.graph.annular r = false)
    (r : Fin W.graph.ribbons) : W.graph.annular r = false :=
  Y.annular_eq_false_of_figure_subset W h.figure_subset hY r

end IsErasure

/-- Along a chain of erasures ending at a diagram without annular ribbons, no diagram has an
annular ribbon. -/
theorem annular_eq_false_of_erases {K : Set (ℝ × ℝ × ℝ)} {W Y : Diagram A B}
    (h : ReflTransGen (ErasesIn K) W Y) (hY : ∀ r, Y.graph.annular r = false)
    (r : Fin W.graph.ribbons) : W.graph.annular r = false := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact hY r
  | head hac _ ih =>
    obtain ⟨c, x₀, x₁, h1, -⟩ := hac
    exact h1.annular_eq_false ih r

/-- A quantity that does not change when a mark is erased between diagrams without annular
ribbons is the same at the two ends of a chain of erasures that ends without annular
ribbons. -/
theorem eq_of_erases {H : Type*} {val : Diagram A B → H} {K : Set (ℝ × ℝ × ℝ)}
    (hval : ∀ W Y : Diagram A B, ErasesIn univ W Y → (∀ r, W.graph.annular r = false) →
      (∀ r, Y.graph.annular r = false) → val W = val Y)
    {W Y : Diagram A B} (h : ReflTransGen (ErasesIn K) W Y)
    (hY : ∀ r, Y.graph.annular r = false) : val W = val Y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => rfl
  | head hac hcy ih =>
    exact (hval _ _ (hac.mono (subset_univ _)) (annular_eq_false_of_erases
      (ReflTransGen.head hac hcy) hY) (annular_eq_false_of_erases hcy hY)).trans ih

end Diagram

end RibbonGraphB

end
