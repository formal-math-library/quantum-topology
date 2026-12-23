/-
A closed domain with product neighbourhoods about its frontier is a collared piece.
-/
import Canon.Lemmas.SkeinStructure.Guts.CollaredPiece
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Separation.Regular

/-!
# Frontiers in finitely many product neighbourhoods

Let a closed set be the closure of its interior, with a frontier made of finitely many disjoint
compact connected sets, each the middle of a product neighbourhood.  The set lies on exactly one
side of each, so after shrinking and turning the neighbourhoods it is a collared piece.

## Main results

* `SkeinStructure.Guts.exists_isCollaredPiece`.
-/

open Set Topology Metric

noncomputable section

namespace SkeinStructure.Guts

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

/-- Finitely many disjoint compact sets have disjoint open neighbourhoods. -/
theorem exists_disjoint_nhds {X : Type*} [TopologicalSpace X] [T2Space X] {k : ℕ}
    {A : Fin k → Set X}
    (hA : ∀ i, IsCompact (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ U : Fin k → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, A i ⊆ U i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  have h : ∀ i j, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A i ⊆ U ∧
      (i ≠ j → A j ⊆ V ∧ Disjoint U V) := fun i j => by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, fun h => absurd hij h⟩
    · obtain ⟨U, V, hU, hV, h1, h2, h3⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hA i) (hA j) (hd hij)
      exact ⟨U, V, hU, hV, h1, fun _ => ⟨h2, h3⟩⟩
  choose U V hU hV hAU hAV using h
  refine ⟨fun i => ⋂ j, U i j ∩ {x | i ≠ j → x ∈ V j i},
    fun i => isOpen_iInter_of_finite fun j => ?_,
    fun i => subset_iInter fun j x hx => ⟨hAU i j hx, fun hij => (hAV j i hij.symm).1 hx⟩,
    fun i j hij => disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 (hAV i j hij).2 (mem_iInter.1 hx j).1 ((mem_iInter.1 hx' i).2 hij.symm)⟩
  by_cases hij : i = j
  · simpa [hij] using hU j j
  · simpa [hij] using (hU i j).inter (hV j i)

/-- Near one middle the set lies on one side. -/
theorem exists_side [PreconnectedSpace Z] [Nonempty Z] {C : Set X} (hC : IsClosed C)
    (hreg : closure (interior C) = C) {c : Z × ℝ → X} (hc : IsOpenEmbedding c) {δ : ℝ}
    (hδ : 0 < δ) (h0 : ∀ p, c (p, 0) ∈ frontier C)
    (hne : ∀ p t, |t| < δ → t ≠ 0 → c (p, t) ∉ frontier C) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ p t, |t| < δ → (c (p, t) ∈ C ↔ σ * t ≤ 0) := by
  have hside : ∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, |t| < δ ∧ t ≠ 0) →
      (∀ p, ∀ t ∈ J, c (p, t) ∈ C) ∨ ∀ p, ∀ t ∈ J, c (p, t) ∉ C := fun J hJ hJ' => by
    have hpre : IsPreconnected (c '' (univ ×ˢ J)) :=
      (isPreconnected_univ.prod hJ).image c hc.continuous.continuousOn
    have hsub : c '' (univ ×ˢ J) ⊆ interior C ∪ Cᶜ := by
      rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      by_cases hm : c (p, t) ∈ C
      · exact Or.inl (by_contra fun hi => hne p t (hJ' t ht).1 (hJ' t ht).2 ⟨subset_closure hm, hi⟩)
      · exact Or.inr hm
    rcases hpre.subset_or_subset isOpen_interior hC.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (interior_subset hx)) hsub with h | h
    · exact Or.inl fun p t ht => interior_subset (h (mem_image_of_mem c (mk_mem_prod trivial ht)))
    · exact Or.inr fun p t ht => h (mem_image_of_mem c (mk_mem_prod trivial ht))
  obtain ⟨p₀⟩ := ‹Nonempty Z›
  have hWo : IsOpen (c '' (univ ×ˢ Ioo (-δ) δ)) :=
    hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have h0W : c (p₀, 0) ∈ c '' (univ ×ˢ Ioo (-δ) δ) :=
    mem_image_of_mem c (mk_mem_prod trivial ⟨neg_lt_zero.2 hδ, hδ⟩)
  have hmem : ∀ p, c (p, 0) ∈ C := fun p => hC.frontier_subset (h0 p)
  have hp := hside (Ioo 0 δ) isPreconnected_Ioo fun t ht =>
    ⟨abs_lt.2 ⟨by linarith [ht.1], ht.2⟩, ht.1.ne'⟩
  have hn := hside (Ioo (-δ) 0) isPreconnected_Ioo fun t ht =>
    ⟨abs_lt.2 ⟨ht.1, by linarith [ht.2]⟩, ht.2.ne⟩
  rcases hp with hp | hp <;> rcases hn with hn | hn
  · refine absurd ?_ (h0 p₀).2
    refine interior_maximal ?_ hWo h0W
    rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    rcases lt_trichotomy t 0 with h | rfl | h
    exacts [hn p t ⟨ht.1, h⟩, hmem p, hp p t ⟨h, ht.2⟩]
  · refine ⟨-1, Or.inr rfl, fun p t ht => ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact iff_of_false (hn p t ⟨h1, h⟩) (by simpa using h)
    · simpa using hmem p
    · exact iff_of_true (hp p t ⟨h, h2⟩) (by linarith)
  · refine ⟨1, Or.inl rfl, fun p t ht => ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact iff_of_true (hn p t ⟨h1, h⟩) (by linarith)
    · simpa using hmem p
    · exact iff_of_false (hp p t ⟨h, h2⟩) (by simpa using h)
  · have hcl : c (p₀, 0) ∈ closure (interior C) := hreg.symm ▸ hmem p₀
    obtain ⟨x, ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩, hxi⟩ := mem_closure_iff.1 hcl _ hWo h0W
    rcases lt_trichotomy t 0 with h | rfl | h
    exacts [absurd (interior_subset hxi) (hn p t ⟨ht.1, h⟩), absurd hxi (h0 p).2,
      absurd (interior_subset hxi) (hp p t ⟨h, ht.2⟩)]

/-- The line squeezed into an interval about zero, turned by the sign. -/
def turnSqueeze (a t : ℝ) : ℝ :=
  a * (Homeomorph.unitBall t : ℝ)

/-- The squeezed line is open. -/
theorem isOpenEmbedding_turnSqueeze {a : ℝ} (ha : a ≠ 0) : IsOpenEmbedding (turnSqueeze a) :=
  (Homeomorph.mulLeft₀ a ha).isOpenEmbedding.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)

/-- Squeezing turns the signs by the factor, and stays within it. -/
theorem turnSqueeze_spec {σ δ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ) (t : ℝ) :
    |turnSqueeze (σ * δ) t| < δ ∧ (σ * turnSqueeze (σ * δ) t ≤ 0 ↔ t ≤ 0) ∧
      turnSqueeze (σ * δ) 0 = 0 := by
  have hu : |(Homeomorph.unitBall t : ℝ)| < 1 := mem_ball_zero_iff.1 (Homeomorph.unitBall t).2
  have hval : (Homeomorph.unitBall t : ℝ) = (√(1 + ‖t‖ ^ 2))⁻¹ * t := by
    show (√(1 + ‖t‖ ^ 2))⁻¹ • t = _
    rfl
  refine ⟨?_, ?_, by simp [turnSqueeze]⟩
  · have h1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [turnSqueeze, abs_mul, abs_mul, h1, one_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ hu
  · have : σ * turnSqueeze (σ * δ) t = (δ * (√(1 + ‖t‖ ^ 2))⁻¹) * t := by
      rw [turnSqueeze, hval]
      rcases hσ with rfl | rfl <;> ring
    rw [this]
    have hpos : 0 < δ * (√(1 + ‖t‖ ^ 2))⁻¹ := by positivity
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hpos |>.trans le_rfl,
      fun h => mul_nonpos_of_nonneg_of_nonpos hpos.le h⟩

/-- **A closed domain with finitely many product neighbourhoods about its frontier is a collared
piece**, with the middles it had. -/
theorem exists_isCollaredPiece [T2Space X] [CompactSpace Z] [PreconnectedSpace Z] [Nonempty Z]
    {C : Set X} (hC : IsClosed C) (hreg : closure (interior C) = C) {k : ℕ}
    (e : Fin k → Z × ℝ → X) (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range fun p => e i (p, 0)) (range fun p => e j (p, 0)))
    (hfr : frontier C = ⋃ i, range fun p => e i (p, 0)) :
    ∃ c : (Fin k × Z) × ℝ → X, IsCollaredPiece C c ∧ ∀ i p, c ((i, p), 0) = e i (p, 0) := by
  have hcont : ∀ i, Continuous fun p => e i (p, 0) := fun i =>
    (he i).continuous.comp (Continuous.prodMk_left 0)
  obtain ⟨U, hUo, hAU, hUd⟩ := exists_disjoint_nhds (fun i => isCompact_range (hcont i)) hd
  have hδ : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ p t, |t| < δ → e i (p, t) ∈ U i := fun i => by
    obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Z))
      (isCompact_singleton (x := (0 : ℝ))) ((hUo i).preimage (he i).continuous)
      (fun q hq => by
        obtain ⟨p, t⟩ := q
        obtain rfl : t = 0 := hq.2
        exact hAU i ⟨p, rfl⟩)
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
    exact ⟨δ, hδ, fun p t ht => huv (mk_mem_prod (hu (mem_univ p))
      (hb (by rwa [mem_ball, Real.dist_eq, sub_zero])))⟩
  choose δ hδ0 hδU using hδ
  have hfront : ∀ i p t, |t| < δ i → t ≠ 0 → e i (p, t) ∉ frontier C := fun i p t ht ht0 h => by
    rw [hfr] at h
    obtain ⟨j, q, hq⟩ := mem_iUnion.1 h
    rcases eq_or_ne j i with rfl | hji
    · exact ht0 (congrArg Prod.snd ((he j).injective hq)).symm
    · exact disjoint_left.1 (hUd hji) (hAU j ⟨q, hq⟩) (hδU i p t ht)
  have hσ := fun i => exists_side hC hreg (he i) (hδ0 i)
    (fun p => hfr.symm.subset (mem_iUnion.2 ⟨i, p, rfl⟩)) (hfront i)
  choose σ hσ1 hσC using hσ
  have hsp := fun i t => turnSqueeze_spec (hσ1 i) (hδ0 i) t
  let f : Fin k → Z × ℝ → X := fun i q => e i (q.1, turnSqueeze (σ i * δ i) q.2)
  have hf : ∀ i, IsOpenEmbedding (f i) := fun i => (he i).comp
    (IsOpenEmbedding.id.prodMap (isOpenEmbedding_turnSqueeze
      (mul_ne_zero (by rcases hσ1 i with h | h <;> simp [h]) (hδ0 i).ne')))
  let c : (Fin k × Z) × ℝ → X := fun q => f q.1.1 (q.1.2, q.2)
  have hc0 : ∀ i p, c ((i, p), 0) = e i (p, 0) := fun i p => by
    show e i (p, turnSqueeze (σ i * δ i) 0) = _
    rw [(hsp i 0).2.2]
  refine ⟨c, ⟨hC, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_, ?_⟩, hc0⟩
  · have : Continuous fun q : Fin k × Z × ℝ => f q.1 q.2 :=
      continuous_prod_of_discrete_left.2 fun i => (hf i).continuous
    exact this.comp (by fun_prop : Continuous fun q : (Fin k × Z) × ℝ => (q.1.1, q.1.2, q.2))
  · rintro ⟨⟨i, p⟩, t⟩ ⟨⟨j, q⟩, s⟩ h
    obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hUd hij)
      (hδU i p _ (hsp i t).1) ((show e i (p, _) = e j (q, _) from h) ▸ hδU j q _ (hsp j s).1)
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((hf i).injective (show f i (p, t) = f i (q, s) from h))
    rw [h1, h2]
  · intro O hO
    have : c '' O = ⋃ i, f i '' {q | ((i, q.1), q.2) ∈ O} := by
      ext x
      simp only [mem_image, mem_iUnion]
      exact ⟨fun ⟨⟨⟨i, p⟩, t⟩, h, hx⟩ => ⟨i, ⟨p, t⟩, h, hx⟩,
        fun ⟨i, ⟨p, t⟩, h, hx⟩ => ⟨((i, p), t), h, hx⟩⟩
    rw [this]
    exact isOpen_iUnion fun i => (hf i).isOpenMap _ (hO.preimage (by fun_prop))
  · rw [hfr]
    ext x
    simp only [mem_iUnion, mem_range, hc0, Prod.exists]
  · rintro ⟨i, p⟩ t
    exact (hσC i p _ (hsp i t).1).trans (hsp i t).2.1

end SkeinStructure.Guts
