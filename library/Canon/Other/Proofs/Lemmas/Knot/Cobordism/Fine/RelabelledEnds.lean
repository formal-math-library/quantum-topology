import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Assembly

/-!
# Planar isotopies with other drawings of their ends

An isotopy of the plane between two drawings is one between any matched drawings, with the
composite relabelling. A surface with a movie inside begins and ends with such isotopies.

## Main results

* `LinkCobordism.IsPlanarIsotopyPiece.redraw_left`,
  `LinkCobordism.IsPlanarIsotopyPiece.redraw_right`;
* `LinkCobordism.HasMovieInside.exists_planar_ends`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open LinkHomology

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' E : LinkDiagram}

/-- An isotopy of the plane may begin with a matched drawing. -/
theorem IsPlanarIsotopyPiece.redraw_left {V : D.Drawing L} {V' : D'.Drawing L'}
    {M : D.Relabelling D'} (h : T.IsPlanarIsotopyPiece a b V V' M) {W : E.Drawing L}
    {e : E.Relabelling D} (he : W.IsMatched V e.crossing e.circle) {P : E.Relabelling D'}
    (hc : ∀ c, P.crossing c = M.crossing (e.crossing c))
    (hk : ∀ k, P.circle k = M.circle (e.circle k)) : T.IsPlanarIsotopyPiece a b W V' P := by
  obtain ⟨γ, U, hU, hF⟩ := h
  refine ⟨γ, fun τ => (U τ).pullback e,
    fun c => ⟨(hU (e.crossing c)).1, (hU (e.crossing c)).2.1.trans ?_, ?_⟩,
    fun k => ⟨fun τ hτ => ?_, ?_⟩⟩
  · exact congrArg (fun q => L.shadow q.1 q.2) (he.1 c true)
  · rw [hc]
    exact (hU (e.crossing c)).2.2
  · rw [← he.2 k]
    exact (hF (e.circle k)).1 τ hτ
  · rw [hk, ← he.2 k]
    exact (hF (e.circle k)).2

/-- An isotopy of the plane may end with a matched drawing. -/
theorem IsPlanarIsotopyPiece.redraw_right {V : D.Drawing L} {V' : D'.Drawing L'}
    {M : D.Relabelling D'} (h : T.IsPlanarIsotopyPiece a b V V' M) {W : E.Drawing L'}
    {e : D'.Relabelling E} (he : V'.IsMatched W e.crossing e.circle) {P : D.Relabelling E}
    (hc : ∀ c, P.crossing c = e.crossing (M.crossing c))
    (hk : ∀ k, P.circle k = e.circle (M.circle k)) : T.IsPlanarIsotopyPiece a b V W P := by
  obtain ⟨γ, U, hU, hF⟩ := h
  refine ⟨γ, U, fun c => ⟨(hU c).1, (hU c).2.1, (hU c).2.2.trans ?_⟩,
    fun k => ⟨(hF k).1, ?_⟩⟩
  · rw [hc]
    exact (congrArg (fun q => L'.shadow q.1 q.2) (he.1 _ true)).symm
  · rw [hk, he.2]
    exact (hF k).2

/-- Near each time of general position stretches are planar isotopies between any drawings. -/
theorem exists_planarIsotopyPiece_near {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hgen : T.IsGenericOver t univ) :
    ∃ δ > 0, ∀ a b, a < b → Icc a b ⊆ Icc (t - δ) (t + δ) ∩ Icc 0 1 →
      (∀ τ ∈ Icc a b, T.IsGenericOver τ univ) →
      ∀ {D D' : LinkDiagram} {L L' : Link} (V : D.Drawing L) (V' : D'.Drawing L'),
        T.IsSliceAt a L → T.IsSliceAt b L' → ∃ M, T.IsPlanarIsotopyPiece a b V V' M := by
  obtain ⟨δ, hδ, hF⟩ := T.exists_isSliceFamily_of_regular ht
    fun p hp hpt => (hgen.1 p ⟨hp, hpt, mem_univ _⟩).1
  refine ⟨δ, hδ, fun a b hab hsub hg _ _ _ _ V V' hL hL' => ?_⟩
  obtain ⟨F, hF⟩ := hF a b hab hsub
  exact hF.exists_isPlanarIsotopyPiece (fun s hs => (hF.2 s hs).isGeneric
    (hg _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)) hL hL' V V'

/-- A surface with a movie inside has between any drawings of its ends a movie whose first and
last steps are isotopies of the plane. -/
theorem HasMovieInside.exists_planar_ends (h : T.HasMovieInside) (V : D.Drawing L₀)
    (V' : D'.Drawing L₁) :
    ∃ (a b : ℝ) (F F' : LinkDiagram) (K K' : Link) (W : F.Drawing K) (W' : F'.Drawing K')
      (M : D.Relabelling F) (N : F'.Relabelling D'),
      0 < a ∧ b < 1 ∧ T.IsSliceAt a K ∧ T.IsPlanarIsotopyPiece 0 a V W M ∧
        T.IsPlanarIsotopyPiece b 1 W' V' N ∧ Nonempty (Movie T a W b W') := by
  obtain ⟨a, b, ha, hab, hb, hm, hga, hgb⟩ := h
  obtain ⟨δ, hδ, hp⟩ := T.exists_planarIsotopyPiece_near (left_mem_Icc.2 zero_le_one)
    (hga 0 (left_mem_Icc.2 ha.le))
  obtain ⟨δ', hδ', hp'⟩ := T.exists_planarIsotopyPiece_near (right_mem_Icc.2 zero_le_one)
    (hgb 1 (right_mem_Icc.2 hb.le))
  obtain ⟨a', ha', ha'a, ha'δ⟩ : ∃ a', 0 < a' ∧ a' < a ∧ a' ≤ δ :=
    ⟨min (a / 2) δ, lt_min (half_pos ha) hδ, (min_le_left _ _).trans_lt (half_lt_self ha),
      min_le_right _ _⟩
  obtain ⟨b', hb', hbb', hb'δ⟩ : ∃ b', b' < 1 ∧ b < b' ∧ 1 - δ' ≤ b' :=
    ⟨max ((b + 1) / 2) (1 - δ'), max_lt (by linarith) (by linarith),
      lt_of_lt_of_le (by linarith) (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨F, K, hK, ⟨W⟩⟩ := T.exists_drawing_of_isGenericOver ⟨ha'.le, by linarith⟩
    (hga a' ⟨ha'.le, ha'a.le⟩)
  obtain ⟨F', K', hK', ⟨W'⟩⟩ := T.exists_drawing_of_isGenericOver ⟨by linarith, hb'.le⟩
    (hgb b' ⟨hbb'.le, hb'.le⟩)
  obtain ⟨E, L, hL, ⟨U⟩⟩ := T.exists_drawing_of_isGenericOver ⟨ha.le, by linarith⟩
    (hga a (right_mem_Icc.2 ha.le))
  obtain ⟨E', L', hL', ⟨U'⟩⟩ := T.exists_drawing_of_isGenericOver ⟨by linarith, hb.le⟩
    (hgb b (left_mem_Icc.2 hb.le))
  obtain ⟨M, hM⟩ := hp 0 a' ha' (fun τ hτ => ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
      hτ.1, by linarith [hτ.2]⟩) (fun τ hτ => hga τ ⟨hτ.1, hτ.2.trans ha'a.le⟩) V W
    T.slice_zero hK
  obtain ⟨N, hN⟩ := hp' b' 1 hb' (fun τ hτ => ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
      by linarith [hτ.1], hτ.2⟩) (fun τ hτ => hgb τ ⟨hbb'.le.trans hτ.1, hτ.2⟩) W' V'
    hK' T.slice_one
  exact ⟨a', b', F, F', K, K', W, W', M, N, ha', hb', hK, hM, hN,
    (((MovieBetween.of_isGenericOver ha'a (Icc_subset_Icc (by linarith) (by linarith))
      fun τ hτ => hga τ ⟨ha'.le.trans hτ.1, hτ.2⟩).trans hm U hL).trans
      (.of_isGenericOver hbb' (Icc_subset_Icc (by linarith) (by linarith))
        fun τ hτ => hgb τ ⟨hτ.1, hτ.2.trans hb'.le⟩) U' hL') _ _ W _ _ W' hK hK'⟩

end Canon.LinkCobordism

end
