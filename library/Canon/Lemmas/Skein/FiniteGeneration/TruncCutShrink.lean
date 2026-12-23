/-
Truncated cuts of smaller depths, and the truncated cuts of equivalent bordisms and of disjoint
unions.
-/
import Canon.Lemmas.Skein.FiniteGeneration.BlockUnion
import Canon.Lemmas.Skein.FiniteGeneration.CollarBand
import Canon.Lemmas.Skein.FiniteGeneration.TruncCutTransport

/-!
# Truncated cuts of smaller depths

A truncated cut of a two-dimensional bordism covers the bordism minus the open collars of some
depths of its two ends.  The depths can be made smaller without changing the feet: the part of
a collar between the new and the old depth is a product of an interval with the end circle, and
is cut into the products of the interval with the arcs of the circle, together with the new
circle of truncation.

With this, a truncated cut passes to every equivalent bordism (an equivalence respects the
collars near the boundary only) and two truncated cuts give one of the disjoint union (their
depths are first made equal).

## Main results

* `BordismB.exists_shrink_collar`: a piece which ends at the depth `D` of a collar is extended
  to a smaller depth `d`.
* `BordismB.TruncCut.exists_shrink`: a truncated cut gives truncated cuts of all smaller depths,
  with the same feet.
* `BordismB.Equiv.nonempty_truncCut`: equivalent bordisms have truncated cuts together.
* `BordismB.nonempty_truncCut_sum`: the disjoint union of two bordisms with truncated cuts has a
  truncated cut.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismB

open Skein

/-- **Extending a piece along a collar.**  Let `κ` be a collar of an end of a surface, cut into
arcs at the feet `Q`, and let a piece of a cut system cover no point of the collar of depth
less than `D`, cover the circle at the depth `D`, and have the points of this circle over the
feet as vertices.  Then for `0 < d < D` there is a piece which covers in addition the points of
the collar at the depths in `[d, D)`, of which the points of the circle at the depth `d` over
the feet are vertices; the vertices of the given piece outside the collar remain vertices. -/
theorem exists_shrink_collar {X L : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) L] {κ : EuclideanHalfSpace 1 × L → X}
    (hκ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ κ) (hi : Injective κ) {Q : Set L}
    (A : ArcSystem L Q) (P : CutPiece (𝓡∂ 2) X) {d D : ℝ} (hd : 0 < d) (hdD : d < D)
    (hP : Disjoint P.carrier (κ '' {p | p.1.1 0 < D}))
    (hD : κ '' {p | p.1.1 0 = D} ⊆ P.carrier)
    (hV : ∀ q ∈ Q, P.IsVertex (κ (halfLineMk D, q))) :
    ∃ P' : CutPiece (𝓡∂ 2) X, ((∀ a, P.ray a = false) → ∀ a, P'.ray a = false) ∧
      P'.carrier = P.carrier ∪ κ '' {p | d ≤ p.1.1 0 ∧ p.1.1 0 < D} ∧
      (∀ q ∈ Q, P'.IsVertex (κ (halfLineMk d, q))) ∧
      ∀ z, P.IsVertex z → z ∉ range κ → P'.IsVertex z := by
  have hc : IsBand (𝓡∂ 2) (collarBand κ) (Ioi 0) := isBand_collarBand hκ hi
  have hD0 : 0 < D := hd.trans hdD
  -- the depth of a point of the collar at a positive level
  have hdepth : ∀ {s : ℝ} (y : L), 0 < s → (halfLineMk s, y).1.1 0 = s := fun {s} y hs =>
    halfLineCoord_mk_of_nonneg hs.le
  -- the piece does not cover the collar below the depth `D`
  have hnot : ∀ {s : ℝ} (y : L), 0 < s → s < D → collarBand κ (s, y) ∉ P.carrier :=
    fun {s} y hs hsD hmem => disjoint_left.1 hP hmem
      ⟨(halfLineMk s, y), by change (halfLineMk s, y).1.1 0 < D; rw [hdepth y hs]; exact hsD, rfl⟩
  have hmemJ : ∀ {s : ℝ}, s ∈ Icc d D → s ∈ Ioi (0 : ℝ) := fun {s} hs => hd.trans_le hs.1
  obtain ⟨P₁, hray₁, hcar₁, hvert₁⟩ := hc.exists_union_halfBlock A P hdD (fun s hs => hmemJ hs)
    (by
      rintro z ⟨hzP, ⟨s, y⟩, ⟨hs, -⟩, rfl⟩
      rcases hs.2.eq_or_lt with rfl | hlt
      · exact ⟨(s, y), ⟨Or.inr rfl, mem_univ _⟩, rfl⟩
      · exact absurd hzP (hnot y (hmemJ hs) hlt))
    (fun q hq => ⟨CutPiece.isVertex_of_notMem_carrier (hnot q hd hdD), hV q hq⟩)
  obtain ⟨P₂, hray₂, hcar₂, hfeet₂, hvert₂⟩ := hc.exists_union_levelPiece A P₁
    (show d ∈ Ioi (0 : ℝ) from hd)
    (by
      rintro z ⟨hzP, ⟨s, y⟩, ⟨hs, -⟩, rfl⟩
      rw [mem_singleton_iff] at hs
      subst hs
      rw [hcar₁] at hzP
      rcases hzP with (hzP | ⟨⟨t, y'⟩, ⟨ht, -⟩, heq⟩) | ⟨⟨t, q⟩, ⟨ht, hq⟩, heq⟩
      · exact absurd hzP (hnot y hd hdD)
      · obtain ⟨h1, -⟩ := hc.eq_of_eq (show t ∈ Ioi (0 : ℝ) from hd.trans ht.1)
          (show s ∈ Ioi (0 : ℝ) from hd) heq
        exact absurd h1 ht.1.ne'
      · have htJ : t ∈ Ioi (0 : ℝ) := by
          rcases ht with rfl | rfl
          · exact hd
          · exact hD0
        obtain ⟨-, h2⟩ := hc.eq_of_eq htJ (show s ∈ Ioi (0 : ℝ) from hd) heq
        exact ⟨(s, y), ⟨rfl, h2 ▸ hq⟩, rfl⟩)
    (fun q hq => hvert₁ _ (CutPiece.isVertex_of_notMem_carrier (hnot q hd hdD)) (by
      rintro ⟨⟨t, y'⟩, ⟨ht, -⟩, heq⟩
      obtain ⟨h1, -⟩ := hc.eq_of_eq (show t ∈ Ioi (0 : ℝ) from hd.trans ht.1)
        (show d ∈ Ioi (0 : ℝ) from hd) heq
      exact absurd h1 ht.1.ne'))
  have hsub : ∀ S : Set (ℝ × L), collarBand κ '' S ⊆ range κ := by
    rintro S _ ⟨p, -, rfl⟩
    exact mem_range_self _
  refine ⟨P₂, fun h => hray₂ (hray₁ h), ?_, hfeet₂, fun z hz hnotz =>
    hvert₂ z (hvert₁ z hz fun h => hnotz (hsub _ h)) fun h => hnotz (hsub _ h)⟩
  rw [hcar₂, hcar₁]
  ext z
  constructor
  · rintro (((hz | ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩) | ⟨⟨t, q⟩, ⟨ht, -⟩, rfl⟩) | ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩)
    · exact Or.inl hz
    · refine Or.inr ⟨(halfLineMk t, y), ?_, rfl⟩
      change d ≤ (halfLineMk t, y).1.1 0 ∧ (halfLineMk t, y).1.1 0 < D
      rw [hdepth y (hd.trans ht.1)]
      exact ⟨ht.1.le, ht.2⟩
    · rcases ht with rfl | rfl
      · refine Or.inr ⟨(halfLineMk t, q), ?_, rfl⟩
        change t ≤ (halfLineMk t, q).1.1 0 ∧ (halfLineMk t, q).1.1 0 < D
        rw [hdepth q hd]
        exact ⟨le_rfl, hdD⟩
      · exact Or.inl (hD ⟨(halfLineMk t, q), hdepth q hD0, rfl⟩)
    · rw [mem_singleton_iff] at ht
      subst ht
      refine Or.inr ⟨(halfLineMk t, y), ?_, rfl⟩
      change t ≤ (halfLineMk t, y).1.1 0 ∧ (halfLineMk t, y).1.1 0 < D
      rw [hdepth y hd]
      exact ⟨le_rfl, hdD⟩
  · rintro (hz | ⟨p, ⟨hp1, hp2⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl hz))
    · have hp : collarBand κ (p.1.1 0, p.2) = κ p := by
        change κ (halfLineMk (halfLineCoord p.1), p.2) = κ p
        rw [halfLineMk_coord]
      rcases hp1.eq_or_lt with h | h
      · exact Or.inr ⟨(p.1.1 0, p.2), ⟨h.symm, mem_univ _⟩, hp⟩
      · exact Or.inl (Or.inl (Or.inr ⟨(p.1.1 0, p.2), ⟨⟨h, hp2⟩, mem_univ _⟩, hp⟩))

variable {M N M' N' : ClosedOrientedManifold 1}

/-- A truncated cut of the reversed bordism is a truncated cut of the bordism: the same cells
and edges, with the depths, the feet and the arcs of the two ends exchanged. -/
def TruncCut.ofReverse {W : BordismB M N} (T : TruncCut W.reverse) : TruncCut W where
  depthIn := T.depthOut
  depthOut := T.depthIn
  depthIn_pos := T.depthOut_pos
  depthOut_pos := T.depthIn_pos
  feetIn := T.feetOut
  feetOut := T.feetIn
  arcsIn := T.arcsOut
  arcsOut := T.arcsIn
  piece := T.piece
  ray_eq_false := T.ray_eq_false
  carrier_eq := by
    rw [union_comm]
    exact T.carrier_eq
  isVertex_inCollar := T.isVertex_outCollar
  isVertex_outCollar := T.isVertex_inCollar

/-- A truncated cut gives truncated cuts of all smaller depths of the incoming end, with the
same depth of the outgoing end and the same feet. -/
theorem TruncCut.exists_shrinkIn {W : BordismB M N} (T : TruncCut W) {d : ℝ} (hd : 0 < d)
    (h : d ≤ T.depthIn) :
    ∃ T' : TruncCut W, T'.depthIn = d ∧ T'.depthOut = T.depthOut ∧ T'.feetIn = T.feetIn ∧
      T'.feetOut = T.feetOut := by
  rcases h.eq_or_lt with rfl | hlt
  · exact ⟨T, rfl, rfl, rfl, rfl⟩
  have hP : Disjoint T.piece.carrier (W.inCollar '' {p | p.1.1 0 < T.depthIn}) := by
    rw [T.carrier_eq]
    exact disjoint_left.2 fun z hz hz' => hz (Or.inl hz')
  have hD : W.inCollar '' {p | p.1.1 0 = T.depthIn} ⊆ T.piece.carrier := by
    rintro _ ⟨p, hp, rfl⟩
    rw [T.carrier_eq]
    rintro (⟨p', hp', heq⟩ | ⟨p', -, heq⟩)
    · rw [W.injective_inCollar heq] at hp'
      exact absurd (hp : p.1.1 0 = T.depthIn) (ne_of_lt hp')
    · exact disjoint_left.1 W.disjoint_range (mem_range_self p) ⟨p', heq⟩
  obtain ⟨P', hray, hcar, hfeet, hvert⟩ := exists_shrink_collar W.isLocalDiffeomorph_inCollar
    W.injective_inCollar T.arcsIn T.piece hd hlt hP hD T.isVertex_inCollar
  refine ⟨{ depthIn := d
            depthOut := T.depthOut
            depthIn_pos := hd
            depthOut_pos := T.depthOut_pos
            feetIn := T.feetIn
            feetOut := T.feetOut
            arcsIn := T.arcsIn
            arcsOut := T.arcsOut
            piece := P'
            ray_eq_false := hray T.ray_eq_false
            carrier_eq := ?_
            isVertex_inCollar := hfeet
            isVertex_outCollar := fun q hq => hvert _ (T.isVertex_outCollar q hq) ?_ },
    rfl, rfl, rfl, rfl⟩
  · rw [hcar, T.carrier_eq]
    ext z
    constructor
    · rintro (hz | ⟨p, ⟨hp1, -⟩, rfl⟩)
      · rintro (⟨p, hp, rfl⟩ | hz')
        · exact hz (Or.inl ⟨p, lt_trans hp hlt, rfl⟩)
        · exact hz (Or.inr hz')
      · rintro (⟨p', hp', heq⟩ | ⟨p', -, heq⟩)
        · rw [W.injective_inCollar heq] at hp'
          exact absurd hp1 (not_le.2 hp')
        · exact disjoint_left.1 W.disjoint_range (mem_range_self p) ⟨p', heq⟩
    · intro hz
      by_cases h1 : z ∈ W.inCollar '' {p | p.1.1 0 < T.depthIn}
      · obtain ⟨p, hp, rfl⟩ := h1
        exact Or.inr ⟨p, ⟨le_of_not_gt fun hlt' => hz (Or.inl ⟨p, hlt', rfl⟩), hp⟩, rfl⟩
      · exact Or.inl fun h' => h'.elim h1 fun h2 => hz (Or.inr h2)
  · rintro ⟨p, hp⟩
    exact disjoint_left.1 W.disjoint_range (mem_range_self p) ⟨_, hp.symm⟩

/-- **Truncated cuts of smaller depths.**  A truncated cut gives truncated cuts of all smaller
depths, with the same feet. -/
theorem TruncCut.exists_shrink {W : BordismB M N} (T : TruncCut W) {d d' : ℝ} (hd : 0 < d)
    (hd' : 0 < d') (h : d ≤ T.depthIn) (h' : d' ≤ T.depthOut) :
    ∃ T' : TruncCut W, T'.depthIn = d ∧ T'.depthOut = d' ∧ T'.feetIn = T.feetIn ∧
      T'.feetOut = T.feetOut := by
  obtain ⟨T₁, h1, h2, h3, h4⟩ := T.exists_shrinkIn hd h
  obtain ⟨T₂, g1, g2, g3, g4⟩ := T₁.reverse.exists_shrinkIn (d := d') hd' (by
    change d' ≤ T₁.depthOut
    rw [h2]
    exact h')
  exact ⟨T₂.ofReverse, g2.trans h1, g1, g4.trans h3, g3.trans h4⟩

/-- **Equivalent bordisms have truncated cuts together.**  If a bordism has a truncated cut,
every equivalent bordism has one. -/
theorem Equiv.nonempty_truncCut {W W' : BordismB M N} (h : W.Equiv W') (T : TruncCut W) :
    Nonempty (TruncCut W') := by
  obtain ⟨ε, hε, hT⟩ := h.exists_truncCut
  obtain ⟨T₁, h1, h2, -, -⟩ := T.exists_shrink (d := min T.depthIn (ε / 2))
    (d' := min T.depthOut (ε / 2)) (lt_min T.depthIn_pos (half_pos hε))
    (lt_min T.depthOut_pos (half_pos hε)) (min_le_left _ _) (min_le_left _ _)
  obtain ⟨T', -⟩ := hT T₁
    (by rw [h1]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))
    (by rw [h2]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))
  exact ⟨T'⟩

/-- **The disjoint union of two bordisms with truncated cuts has a truncated cut.** -/
theorem nonempty_truncCut_sum {W : BordismB M N} {W' : BordismB M' N'} (T : TruncCut W)
    (T' : TruncCut W') : Nonempty (TruncCut (W.sum W')) := by
  obtain ⟨T₁, h1, h2, -, -⟩ := T.exists_shrink (d := min T.depthIn T'.depthIn)
    (d' := min T.depthOut T'.depthOut) (lt_min T.depthIn_pos T'.depthIn_pos)
    (lt_min T.depthOut_pos T'.depthOut_pos) (min_le_left _ _) (min_le_left _ _)
  obtain ⟨T₂, g1, g2, -, -⟩ := T'.exists_shrink (d := min T.depthIn T'.depthIn)
    (d' := min T.depthOut T'.depthOut) (lt_min T.depthIn_pos T'.depthIn_pos)
    (lt_min T.depthOut_pos T'.depthOut_pos) (min_le_right _ _) (min_le_right _ _)
  exact ⟨T₁.sum T₂ (g1.trans h1.symm) (g2.trans h2.symm)⟩

end BordismB
