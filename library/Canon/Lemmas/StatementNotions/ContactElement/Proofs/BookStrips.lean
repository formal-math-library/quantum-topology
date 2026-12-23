/-
The strips of the diagram of an open book as smooth squares in the closed page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.BookDiagram
import Canon.Manifold.Orientation.Interval

/-!
# Smooth squares about the arcs of an open book

The strips of the diagram of an open book are smooth and immersed up to their ends, where they run
into the binding along straight lines.

## Main definitions

* `StatementNotions.AbstractOpenBook.pageSquare`: the middle of a strip as a map of the square.

## Main results

* `StatementNotions.AbstractOpenBook.contMDiff_pageSquare`,
  `StatementNotions.AbstractOpenBook.injective_mfderiv_pageSquare`
* `StatementNotions.AbstractOpenBook.exists_squares`: the squares in the closed page.
-/

open Set Function Topology FarFloer.Contact FurtherProofs.ContactClass
open scoped Manifold unitInterval ContDiff

noncomputable section

namespace StatementNotions.AbstractOpenBook

/-- The inclusion of the segment in the line is an immersion. -/
theorem injective_mfderiv_coe (z : I) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : I → ℝ) z) := by
  have h1 : Injective (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    fun v w h => by
      ext i
      rw [Subsingleton.elim i 0]
      exact h
  rcases lt_or_ge (z : ℝ) 1 with hz | hz
  · rw [(Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 hz).mfderiv]
    exact h1
  · rw [(Manifold.hasMFDerivAt_subtypeVal_Icc_of_le 0 1 hz).mfderiv]
    exact neg_injective.comp h1

/-- The height in the line over the second coordinate of the square, in which the middle has the
height `c`. -/
def squareHeight (c v : ℝ) : ℝ := c + 3 / 4 * (2 * v - 1)

/-- The coordinates of the band across the binding over the square. -/
def bandCoord (c : ℝ) (p : I × I) : ℝ × ℝ := (Real.pi * p.1, squareHeight c p.2)

/-- The middle part of the strip `f`, as a map of the square. -/
def pageSquare {M : Type*} (c : ℝ) (f : ℝ × ℝ → M) (p : I × I) : M :=
  f (p.1, stripHeight (squareHeight c p.2))

theorem contMDiff_bandCoord (c : ℝ) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞ (bandCoord c) := by
  have h0 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : I → ℝ) := contMDiff_subtypeVal_Icc
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => Real.pi * t :=
    (by fun_prop : ContDiff ℝ ∞ _).contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (squareHeight c) := by
    unfold squareHeight
    exact (by fun_prop : ContDiff ℝ ∞ _).contMDiff
  exact ((h1.comp h0).comp contMDiff_fst).prodMk_space ((h2.comp h0).comp contMDiff_snd)

theorem injective_mfderiv_bandCoord (c : ℝ) (p : I × I) :
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) (bandCoord c) p) := by
  have h0 : ∀ z : I, HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : I → ℝ) z
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : I → ℝ) z) := fun z =>
    ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiable (by simp) z).hasMFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi (p.1 : ℝ) := by
    simpa using (hasDerivAt_id (p.1 : ℝ)).const_mul Real.pi
  have h2 : HasDerivAt (squareHeight c) (3 / 4 * 2) (p.2 : ℝ) := by
    unfold squareHeight
    simpa using
      ((((hasDerivAt_id (p.2 : ℝ)).const_mul 2).sub_const 1).const_mul (3 / 4)).const_add c
  have h3 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) (fun p : I × I => Real.pi * (p.1 : ℝ)) p _ :=
    (h1.hasFDerivAt.hasMFDerivAt.comp p.1 (h0 p.1)).comp p (hasMFDerivAt_fst p)
  have h4 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) (fun p : I × I => squareHeight c p.2) p _ :=
    (h2.hasFDerivAt.hasMFDerivAt.comp p.2 (h0 p.2)).comp p (hasMFDerivAt_snd p)
  have h5 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) (bandCoord c) p _ :=
    ⟨h3.1.prodMk h4.1, h3.2.prodMk h4.2⟩
  rw [h5.mfderiv]
  intro v w e
  exact Prod.ext
    (injective_mfderiv_coe p.1 (smul_left_injective ℝ Real.pi_ne_zero (congrArg Prod.fst e)))
    (injective_mfderiv_coe p.2 (smul_left_injective ℝ (by norm_num) (congrArg Prod.snd e)))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L} {δ c : ℝ} {d : ℕ}
  {F : Fin d → ℝ × ℝ → M} {K : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The square is in the band across the binding. -/
theorem pageSquare_eq (c : ℝ) (f : ℝ × ℝ → M) (K : M → M) :
    pageSquare c f = turnBand f K ∘ bandCoord c := funext fun p => by
  have hp := Real.pi_pos
  have h1 : 0 ≤ Real.pi * p.1 ∧ Real.pi * p.1 ≤ Real.pi :=
    ⟨mul_nonneg hp.le p.1.2.1, mul_le_of_le_one_right hp.le p.1.2.2⟩
  rw [comp_apply, turnBand, bandCoord, if_pos (Real.sin_nonneg_of_nonneg_of_le_pi h1.1 h1.2),
    Real.arccos_cos h1.1 h1.2, mul_div_cancel_left₀ _ hp.ne', pageSquare]

theorem contMDiff_pageSquare (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) (i : Fin d)
    (c : ℝ) : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡 3) ∞ (pageSquare c (F i)) := by
  rw [pageSquare_eq c (F i) K]
  exact ContMDiff.comp (fun p => (isImmersedAt_turnBand h hK i p).1) (contMDiff_bandCoord c)

theorem injective_mfderiv_pageSquare (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) (i : Fin d)
    (c : ℝ) (p : I × I) :
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡 3) (pageSquare c (F i)) p) := by
  obtain ⟨h1, h2⟩ := isImmersedAt_turnBand h hK i (bandCoord c p)
  rw [pageSquare_eq c (F i) K, mfderiv_comp p (h1.mdifferentiableAt (by simp))
    ((contMDiff_bandCoord c).mdifferentiable (by simp) p)]
  exact h2.comp (injective_mfderiv_bandCoord c p)

/-- The climbing arc in the square. -/
def squareClimb (c s : ℝ) : ℝ := 1 / 2 - Real.cos (Real.pi * s) / 3 - 2 * c / 3

/-- The middle line of the square has the height `c`. -/
theorem squareHeight_half (c : ℝ) : squareHeight c (1 / 2) = c := by
  rw [squareHeight]
  ring

/-- Over the climbing arc of the square the strip has the height of the climbing arc. -/
theorem stripHeight_squareClimb (c s : ℝ) :
    stripHeight (squareHeight c (squareClimb c s)) = climb s := by
  rw [climb, squareHeight, squareClimb]
  congr 1
  ring

/-- The function of the climbing arc. -/
theorem squareClimb_spec (hc : |c| < 1 / 4) : ContDiff ℝ ∞ (squareClimb c) ∧
    MapsTo (squareClimb c) (Icc 0 1) (Ioo 0 1) ∧ squareClimb c 0 < 1 / 2 ∧ 1 / 2 < squareClimb c 1 ∧
    crossTime c ∈ Icc (0 : ℝ) 1 ∧ 0 < deriv (squareClimb c) (crossTime c) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, squareClimb c t = 1 / 2 ↔ t = crossTime c := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hc
  have ht : crossTime c ∈ Ioo (0 : ℝ) 1 := by
    rw [← crossShift_half]
    exact (crossShift_spec hc).2.2 (mem_image_of_mem _ (by norm_num))
  refine ⟨by unfold squareClimb; fun_prop, fun s _ => ?_, ?_, ?_, Ioo_subset_Icc_self ht, ?_,
    fun t ht' => ⟨fun h => ?_, ?_⟩⟩
  · have := Real.neg_one_le_cos (Real.pi * s)
    have := Real.cos_le_one (Real.pi * s)
    rw [squareClimb]
    constructor <;> linarith
  · rw [squareClimb, mul_zero, Real.cos_zero]
    linarith
  · rw [squareClimb, mul_one, Real.cos_pi]
    linarith
  · have h3 : HasDerivAt (squareClimb c) (Real.sin (Real.pi * crossTime c) * Real.pi / 3)
        (crossTime c) :=
      (((((hasDerivAt_id (crossTime c)).const_mul Real.pi).cos.div_const 3).const_sub
        (1 / 2)).sub_const (2 * c / 3)).congr_deriv (by rw [id]; ring)
    rw [h3.deriv]
    have := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp ht.1) (mul_lt_of_lt_one_right hp ht.2)
    positivity
  · refine strictMonoOn_climb.injOn ht' (Ioo_subset_Icc_self ht) ?_
    rw [climb_crossTime hc, ← stripHeight_squareClimb c, h, squareHeight_half]
  · rintro rfl
    have h3 := strictMono_stripHeight.injective
      ((stripHeight_squareClimb c (crossTime c)).trans (climb_crossTime hc))
    rw [squareHeight] at h3
    linarith

section Images

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The middle line of the square is the level arc. -/
theorem pageSquare_middle (c : ℝ) (f : ℝ × ℝ → M) :
    pageSquare c f '' {p | (p.2 : ℝ) = 1 / 2} = levelArc f c := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq] at hp
    exact ⟨p.1, p.1.2, by rw [pageSquare, hp, squareHeight_half]⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨(⟨s, hs⟩, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, ?_⟩
    show f (s, stripHeight (squareHeight c (1 / 2))) = _
    rw [squareHeight_half]

/-- The graph in the square is the climbing arc. -/
theorem pageSquare_graph (hc : |c| < 1 / 4) (f : ℝ × ℝ → M) :
    pageSquare c f '' {p | (p.2 : ℝ) = squareClimb c p.1} = climbingArc f := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq] at hp
    exact ⟨p.1, p.1.2, by rw [pageSquare, hp, stripHeight_squareClimb]⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨(⟨s, hs⟩, ⟨_, Ioo_subset_Icc_self ((squareClimb_spec hc).2.1 hs)⟩), rfl, ?_⟩
    show f (s, stripHeight (squareHeight c (squareClimb c s))) = _
    rw [stripHeight_squareClimb]

/-- The square is in the middle half of the strip. -/
theorem range_pageSquare_subset (hc : |c| < 1 / 4) (f : ℝ × ℝ → M) :
    range (pageSquare c f) ⊆ f '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) := by
  rintro _ ⟨p, rfl⟩
  have h1 : |squareHeight c p.2| < 1 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hc
    have := p.2.2.1
    have := p.2.2.2
    rw [squareHeight, abs_lt]
    constructor <;> linarith
  obtain ⟨h2, h3⟩ := abs_lt.1 (abs_stripHeight_lt_half h1)
  exact ⟨_, ⟨p.1.2, by linarith, h3.le⟩, rfl⟩

end Images

/-- The point of the strip under a point of the square. -/
theorem squareCoord_mem (c : ℝ) (p : I × I) : ((p.1 : ℝ), stripHeight (squareHeight c p.2)) ∈
    Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨p.1.2, abs_le.1 (abs_stripHeight_lt _).le⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Different points of the square have different heights or different first coordinates. -/
theorem squareCoord_injective (c : ℝ) :
    Injective fun p : I × I => ((p.1 : ℝ), stripHeight (squareHeight c p.2)) := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
  have h3 := strictMono_stripHeight.injective h2
  rw [squareHeight, squareHeight] at h3
  linarith

/-- The square runs into the binding along two of its sides and is in the page elsewhere. -/
theorem pageSquare_mem (h : IsStripSystem ρ T δ F) (i : Fin d) (c : ℝ) (p : I × I) :
    pageSquare c (F i) p ∈ (⋃ i, range (L i)) ∪ {q | ρ q = -1} ∧
      (pageSquare c (F i) p ∈ ⋃ i, range (L i) ↔ p.1 = 0 ∨ p.1 = 1) := by
  have hend : p.1 = 0 ∨ p.1 = 1 → pageSquare c (F i) p ∈ ⋃ i, range (L i) := by
    rintro (hp | hp)
    · obtain ⟨j, t, k, m, -, -, -, he⟩ := h.exists_end_zero i
      refine mem_iUnion.2 ⟨j, t - k * stripHeight (squareHeight c p.2), ?_⟩
      rw [pageSquare, hp, Set.Icc.coe_zero, he 0 ⟨le_rfl, h.pos.le⟩ _ (squareCoord_mem c p).2,
        mul_zero, neg_zero, Complex.ofReal_zero, T.core]
    · obtain ⟨j, t, k, m, -, -, -, he⟩ := h.exists_end_one i
      refine mem_iUnion.2 ⟨j, t + k * stripHeight (squareHeight c p.2), ?_⟩
      rw [pageSquare, hp, Set.Icc.coe_one, he 1 ⟨by linarith [h.pos], le_rfl⟩ _
        (squareCoord_mem c p).2, sub_self, mul_zero, neg_zero, Complex.ofReal_zero, T.core]
  by_cases hp : p.1 = 0 ∨ p.1 = 1
  · exact ⟨Or.inl (hend hp), iff_of_true (hend hp) hp⟩
  · have h1 := h.mem_page i _ ⟨⟨p.1.2.1.lt_of_ne fun e => hp (Or.inl (Subtype.ext e.symm)),
      p.1.2.2.lt_of_ne fun e => hp (Or.inr (Subtype.ext e))⟩, (squareCoord_mem c p).2⟩
    exact ⟨Or.inr h1.1, iff_of_false h1.2 hp⟩

/-- **The squares in the closed page.**  The strips are disjoint squares embedded in the closed
page, with two sides on the boundary. -/
theorem exists_squares {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
    {j : P → M} (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K)
    (hjs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j)
    (hjr : range j = (⋃ i, range (L i)) ∪ {q | ρ q = -1})
    (hjb : (𝓡∂ 2).boundary P = j ⁻¹' ⋃ i, range (L i))
    (hlift : ∀ {g : I × I → P}, ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡 3) ∞ (j ∘ g) →
      ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ g) (c : ℝ) :
    ∃ N : Fin d → I × I → P, (∀ i, j ∘ N i = pageSquare c (F i)) ∧
      (Pairwise fun i i' => Disjoint (range (N i)) (range (N i'))) ∧
      ∀ i, ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ (N i) ∧ Injective (N i) ∧
        (∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) (N i) p)) ∧
        ∀ p, N i p ∈ (𝓡∂ 2).boundary P ↔ p.1 = 0 ∨ p.1 = 1 := by
  have h0 : ∀ i p, ∃ y, j y = pageSquare c (F i) p := fun i p =>
    hjr.ge (pageSquare_mem h i c p).1
  choose N hN using h0
  have hN' : ∀ i, j ∘ N i = pageSquare c (F i) := fun i => funext (hN i)
  have hNs : ∀ i, ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ (N i) := fun i =>
    hlift (hN' i ▸ contMDiff_pageSquare h hK i c)
  have heq : ∀ {i i' p p'}, N i p = N i' p' → i = i' ∧ p = p' := fun {i i' p p'} e => by
    have h1 := congrArg j e
    rw [hN, hN] at h1
    exact (h.eq_of_apply_eq (squareCoord_mem c p) (squareCoord_mem c p') h1).imp_right
      fun h => squareCoord_injective c h
  refine ⟨N, hN', fun i i' hi => ?_, fun i => ⟨hNs i, fun p p' e => (heq e).2, fun p => ?_,
    fun p => ?_⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', e⟩
    exact hi (heq e).1.symm
  · have h1 := injective_mfderiv_pageSquare h hK i c p
    rw [← hN', mfderiv_comp p (hjs.mdifferentiable (by simp) _)
      ((hNs i).mdifferentiable (by simp) p)] at h1
    let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) (N i) p
    have h2 : Injective D := fun v w e =>
      h1 (congrArg (mfderiv (𝓡∂ 2) (𝓡 3) j (N i p)) e)
    exact ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) (by
      simp)).1 h2⟩
  · rw [hjb, mem_preimage, hN]
    exact (pageSquare_mem h i c p).2

end StatementNotions.AbstractOpenBook
