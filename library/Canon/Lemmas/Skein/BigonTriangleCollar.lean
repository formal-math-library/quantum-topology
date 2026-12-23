/-
The collar normal form of the stated tangles of the bigon without a point of its right edge.
-/
import Canon.Lemmas.Skein.BigonCollarFamily
import Canon.Lemmas.Skein.BigonStraightParam
import Canon.Lemmas.Skein.BigonTriangleWallMove
import Canon.Lemmas.Skein.Wall.Framing

/-!
# The collar normal form of the triangle

Every stated tangle of the model triangle, the strip `[0, 1] × ℝ` without the point `(1, 1/2)`
of its right edge, is isotopic to a stated tangle which, read in the strip, is collared for the
triangle (`Skein.BigonTriangle.IsCollaredParam`).

The tangle is read in the strip, with the end locus of the triangle
(`Skein.BigonTriangle.endLocus`).  A shear lifts its ends on the upper right edge over those on
the lower right edge (`Skein.BigonTriangle.exists_isotopicB_separated`), so that it becomes a
stated tangle of the strip proper.  The collar of a germ of this tangle
(`Skein.Bigon.exists_collarWidth`) does not move the ends; it ends at a germ which is straight
near the walls, and a wall move brings the ends to the standard levels without crossing the
removed point (`Skein.BigonTriangle.exists_isCollaredParam_of_isStraightParam`).  All these
isotopies of the strip run through tangles with the end locus of the triangle, so they are
isotopies of the triangle (`Skein.BigonTriangle.exists_isotopicB_of_mapEmbedding`).

## Main results

* `Skein.KRel.IsTangleGerm.mono`, `Skein.KRel.IsTangleGermFamily.mono`: a germ of a tangle whose
  ends lie in a smaller end locus is a germ for this end locus.
* `Skein.BigonTriangle.exists_isCollaredParam`: the collar normal form of the stated tangles of
  the triangle.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace KRel

section Mono

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X X' : Set S} {n m : ℕ}

/-- A germ of a tangle with end locus `X` whose ends lie over the subset `X'` of `X` is a germ
of a tangle with end locus `X'`: the components of `X'` lie in components of `X`. -/
theorem IsTangleGerm.mono {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGerm I X c a) (hX : X' ⊆ X)
    (hends : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (a j (t, 0)).1 ∈ X') : IsTangleGerm I X' c a where
  closed := h.closed
  contMDiffOn := h.contMDiffOn
  injective_mfderivWithin := h.injective_mfderivWithin
  arc_injective := h.arc_injective
  closed_ne_arc := h.closed_ne_arc
  mem_boundary_iff := h.mem_boundary_iff
  end_vertical := fun j t ht s => ⟨(h.end_vertical j t ht s).1, hends j t ht⟩
  end_upward := h.end_upward
  end_height := fun j j' t ht t' ht' hcc he => by
    have hmem : (a j (t, 0)).1 ∈ connectedComponentIn X (a j' (t', 0)).1 :=
      connectedComponentIn_mono _ hX (hcc ▸ mem_connectedComponentIn (hends j t ht))
    exact h.end_height j j' t ht t' ht' (connectedComponentIn_eq hmem).symm he

/-- A family of germs of tangles with end locus `X` whose ends lie over the subset `X'` of `X`
at all times is a family of germs of tangles with end locus `X'`. -/
theorem IsTangleGermFamily.mono {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleGermFamily I X C A) (hX : X' ⊆ X)
    (hends : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (A u j (t, 0)).1 ∈ X') :
    IsTangleGermFamily I X' C A :=
  ⟨h.1, h.2.1, fun u hu => (h.2.2 u hu).mono hX (hends u hu)⟩

end Mono

end KRel

namespace BigonTriangle

/-- **The collar normal form of the triangle.**  Every stated tangle of the model triangle is
isotopic to a stated tangle `T₁` which, read in the strip, is the stated tangle of a
parametrisation of a boundary tangle of the strip that is collared for the triangle. -/
theorem exists_isCollaredParam
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface) :
    ∃ (T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface) (δ : ℝ) (nL nD nU n m : ℕ)
      (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ),
      Relation.ReflTransGen StatedTangle.IsotopicB T T₁ ∧
        IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a ∧
        incl '' T₁.1.1 = bandSystemSet c a ∧ (∀ l, incl '' T₁.1.2 l = bandEnds a σ l) ∧
        IsCollaredParam δ nL nD nU c a := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the tangle read in the strip
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := (T.mapEmbedding isMarkedEmbedding_endLocus).2
  have e₀ : T.mapEmbedding isMarkedEmbedding_endLocus = StatedTangle.ofParam h σ :=
    Subtype.ext (Prod.ext hB he)
  -- the shear which separates the two right edges
  obtain ⟨F, h₁E, iso₁, h₁, hF1, hsep⟩ := exists_isotopicB_separated h σ
  -- the collar of a germ of the sheared tangle; it does not move the ends
  have hg := h₁.isTangleGerm_clampArc
  obtain ⟨δ₀, hδ₀, hδ₀1, hfam⟩ := Bigon.exists_collarWidth hg.isTangleGermFamily_const
  have hfamily := hfam (fun _ => δ₀) Real.smoothTransition (fun _ => 0) contDiff_const
    Real.smoothTransition.contDiff contDiff_const (fun _ => ⟨hδ₀, le_rfl⟩)
    (fun v => ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩)
    (fun _ => ⟨le_rfl, zero_le_one⟩)
  have hend : ∀ (u : ℝ) (j : Fin m), ∀ t ∈ ({0, 1} : Set ℝ),
      Bigon.collarArc δ₀ (Real.smoothTransition u) (clampArc (fun j => F ∘ a j) j) (t, 0) =
        F (a j (t, 0)) := by
    intro u j t ht
    rw [Bigon.collarArc_apply_end _ _ _ ht rfl, clampArc_zero]
    rfl
  have hendE : ∀ (j : Fin m), ∀ t ∈ ({0, 1} : Set ℝ), (F (a j (t, 0))).1 ∈ endLocus :=
    fun j t ht => (h₁E.2.1 j t ht 0 h0).1
  have hfamilyE := hfamily.mono endLocus_subset_boundary fun u _ j t ht => by
    rw [hend u j t ht]
    exact hendE j t ht
  -- the thin bands of the family
  obtain ⟨ε, hε, hpar⟩ := hfamily.exists_pos_forall_isTangleParam_thinBand
  have hw : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  have hparE := fun (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) =>
    (hpar u hu _ hw (min_le_left _ _)).mono endLocus_subset_boundary fun j t ht => by
      rw [thinBand_apply, mul_zero, hend u j t ht]
      exact hendE j t ht
  obtain ⟨h₂E, iso₂⟩ := h₁E.exists_isotopicB_thinBand_clampArc σ
    (T := StatedTangle.ofParam h₁E σ) rfl hw (min_le_right _ _)
  have iso₃ := hfamilyE.isotopicB_thinBand hparE σ
  have e₂ : StatedTangle.ofParam h₂E σ =
      StatedTangle.ofParam (hparE 0 (left_mem_Icc.2 zero_le_one)) σ := by
    refine Subtype.ext ?_
    simp only [StatedTangle.ofParam_val, Real.smoothTransition.zero, Bigon.collarArc_zero,
      Bigon.collarClosed_zero]
  -- at the time `1` the thin bands are straight near the boundary lines
  have hs := Bigon.isStraightEnded_collar hg (δ := δ₀) ⟨hδ₀, hδ₀1⟩
  have hpar1 := hpar 1 h11 _ hw (min_le_left _ _)
  simp only [Real.smoothTransition.one] at hpar1
  obtain ⟨δ, hδ⟩ := Bigon.exists_isStraightParam hpar1
    fun j b t ht s => hs.thinBand_eq (min ε (1 / 2)) j b ht s
  -- the wall move to the levels
  have hcore : ∀ e : Fin m × Bool,
      thinBand (min ε (1 / 2)) (fun j => Bigon.collarArc δ₀ 1 (clampArc (fun j => F ∘ a j) j)) e.1
        (endParam e.2, 0) = F (a e.1 (endParam e.2, 0)) := by
    intro e
    have := hend 1 e.1 _ (endParam_mem e.2)
    rw [Real.smoothTransition.one] at this
    rw [thinBand_apply, mul_zero, this]
  have hparE1 := hparE 1 h11
  simp only [Real.smoothTransition.one] at hparE1
  obtain ⟨nL, nD, nU, G, h₄, h₄E, iso₄, hcol⟩ := exists_isCollaredParam_of_isStraightParam hδ
    hpar1 hparE1 (fun e e' hx hx' hy hy' => by
      rw [hcore e] at hx hy ⊢
      rw [hcore e'] at hx' hy' ⊢
      rw [hF1] at hx hx' hy hy'
      exact hsep e.1 e'.1 _ (endParam_mem e.2) _ (endParam_mem e'.2) hx hx' hy hy') σ
  -- the isotopies of the strip are isotopies of the triangle
  have iso : (T.mapEmbedding isMarkedEmbedding_endLocus).IsotopicB
      (StatedTangle.ofParam h₄E σ) := by
    rw [e₀]
    refine ((iso₁.trans iso₂).trans ?_).trans iso₄
    rw [e₂]
    convert iso₃ using 2 <;> simp only [Real.smoothTransition.one]
  obtain ⟨T₁, hT₁, hT₁e, hiso⟩ := exists_isotopicB_of_mapEmbedding iso
  exact ⟨T₁, δ, nL, nD, nU, n, m, _, _, σ, Relation.ReflTransGen.single hiso, h₄, hT₁.symm,
    fun l => (hT₁e l).symm, hcol⟩

end BigonTriangle

end Skein
