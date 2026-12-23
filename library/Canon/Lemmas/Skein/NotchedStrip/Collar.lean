/-
The collar normal form of the stated tangles of the strip without points of its right edge.
-/
import Canon.Lemmas.Skein.BigonTriangleCollar
import Canon.Lemmas.Skein.NotchedStrip.CollarDefs
import Canon.Lemmas.Skein.NotchedStrip.EndLocus
import Canon.Lemmas.Skein.NotchedStrip.WallMove

/-!
# The collar normal form of the strip without points of its right edge

Let `N` be a closed set of real numbers.  Every stated tangle of the strip `[0, 1] × ℝ` without
the points `(1, y)`, `y ∈ N`, of its right edge is isotopic to a stated tangle which, read in
the strip, is collared for `N` (`Skein.NotchedStrip.IsCollaredParam`).

The tangle is read in the strip, with the end locus of the surface
(`Skein.NotchedStrip.endLocus`).  A shear brings its ends on different boundary edges to
different heights (`Skein.NotchedStrip.exists_isotopicB_separated`), so that it becomes a stated
tangle of the strip proper.  The collar of a germ of this tangle (`Skein.Bigon.exists_collarWidth`)
does not move the ends; it ends at a germ which is straight near the walls, and a wall move
brings the heights of the ends to the standard levels without moving the ends on the right edge
along this edge (`Skein.Bigon.IsStraightParam.exists_wallMove_levels`).  All these isotopies of
the strip run through tangles with the end locus of the surface, so they are isotopies of the
surface (`Skein.NotchedStrip.exists_isotopicB_of_mapEmbedding`).

## Main results

* `Skein.NotchedStrip.exists_isCollaredParam`: the collar normal form of the stated tangles of
  the surface.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace NotchedStrip

variable {N : TopologicalSpace.Closeds ℝ}

/-- **The collar normal form.**  Every stated tangle of the strip without the points `(1, y)`,
`y ∈ N`, of its right edge is isotopic to a stated tangle `T₁` which, read in the strip, is the
stated tangle of a parametrisation of a boundary tangle of the strip that is collared for
`N`. -/
theorem exists_isCollaredParam
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)) :
    ∃ (T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)) (δ : ℝ) (nL nR : ℕ)
      (Y : ℕ → ℝ) (n m : ℕ) (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ),
      Relation.ReflTransGen StatedTangle.IsotopicB T T₁ ∧
        IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a ∧
        incl N '' T₁.1.1 = bandSystemSet c a ∧ (∀ l, incl N '' T₁.1.2 l = bandEnds a σ l) ∧
        IsCollaredParam N δ nL nR Y c a := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the tangle read in the strip
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := (T.mapEmbedding (isMarkedEmbedding_endLocus N)).2
  have e₀ : T.mapEmbedding (isMarkedEmbedding_endLocus N) = StatedTangle.ofParam h σ :=
    Subtype.ext (Prod.ext hB he)
  -- the shear which separates the boundary edges
  obtain ⟨F, h₁E, iso₁, h₁, -⟩ := exists_isotopicB_separated h σ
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
  have hendE : ∀ (j : Fin m), ∀ t ∈ ({0, 1} : Set ℝ), (F (a j (t, 0))).1 ∈ endLocus N :=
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
  -- the wall move to the levels, which leaves the ends on the right edge over their points
  have hparE1 := hparE 1 h11
  simp only [Real.smoothTransition.one] at hparE1
  obtain ⟨nL, nR, Y, G, h₄, h₄E, iso₄, hY, hleft, hright, hvert⟩ :=
    hδ.exists_wallMove_levels endLocus_subset_boundary
      (fun z hz => (mem_endLocus_iff z).2 (Or.inl hz)) hpar1 hparE1 σ
  -- the isotopies of the strip are isotopies of the surface
  have iso : (T.mapEmbedding (isMarkedEmbedding_endLocus N)).IsotopicB
      (StatedTangle.ofParam h₄E σ) := by
    rw [e₀]
    refine ((iso₁.trans iso₂).trans ?_).trans iso₄
    rw [e₂]
    convert iso₃ using 2 <;> simp only [Real.smoothTransition.one]
  obtain ⟨T₁, hT₁, hT₁e, hiso⟩ := exists_isotopicB_of_mapEmbedding iso
  refine ⟨T₁, δ, nL, nR, Y, n, m, _, _, σ, Relation.ReflTransGen.single hiso, h₄, hT₁.symm,
    fun l => (hT₁e l).symm, ⟨hδ.pos, by linarith [hδ.le], hleft, hright, fun k hk => ?_, hvert⟩⟩
  -- the positions of the ends on the right edge are not removed
  obtain ⟨e, hx, hy⟩ := hY k hk
  rw [hy]
  rcases (mem_endLocus_iff _).1 (hparE1.2.1 e.1 _ (endParam_mem e.2) 0 h0).1 with hl | hr
  · rw [hx] at hl
    exact absurd hl one_ne_zero
  · exact hr.2

end NotchedStrip

end Skein
