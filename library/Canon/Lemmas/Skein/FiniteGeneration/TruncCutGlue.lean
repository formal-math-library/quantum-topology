/-
The gluing step for truncated cuts of two-dimensional bordisms.
-/
import Canon.Lemmas.Skein.FiniteGeneration.BlockUnion
import Canon.Lemmas.Skein.FiniteGeneration.ClosedBlock
import Canon.Lemmas.Skein.FiniteGeneration.SeamBand
import Canon.Lemmas.Skein.FiniteGeneration.TruncCutCells
import Canon.Lemmas.Skein.FiniteGeneration.TruncCutShrink

/-!
# Truncated cuts of a gluing

Let `X` be a gluing of the two-dimensional bordisms `W₁ : M → N` and `W₂ : N → P` along `N`.
Truncated cuts of `W₁` and `W₂` give a truncated cut of `X`: the two pieces are carried into `X`,
and the band around the seam between the two circles of truncation, a product of an interval
with `N`, is cut into the half block on the side of `W₁` (over the feet of `W₁`), the seam circle
(cut at the feet of both) and the half block on the side of `W₂` (over the feet of `W₂`).

## Main results

* `BordismB.IsGluing.nonempty_truncCut`: a gluing of two bordisms with truncated cuts has a
  truncated cut.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

variable {M N P : ClosedOrientedManifold 1}

/-- An interior point of a bordism does not lie on its outgoing boundary. -/
theorem notMem_outCollar_zero_of_isInteriorPoint (W : BordismB M N) {w : W.carrier}
    (hw : (𝓡∂ 2).IsInteriorPoint w) : w ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
  intro h
  have hb : w ∈ (𝓡∂ 2).boundary W.carrier := by
    rw [W.boundary_eq]
    exact Or.inr h
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw hb

/-- An interior point of a bordism does not lie on its incoming boundary. -/
theorem notMem_inCollar_zero_of_isInteriorPoint (W : BordismB M N) {w : W.carrier}
    (hw : (𝓡∂ 2).IsInteriorPoint w) : w ∉ W.inCollar '' {p | p.1.1 0 = 0} := by
  intro h
  have hb : w ∈ (𝓡∂ 2).boundary W.carrier := by
    rw [W.boundary_eq]
    exact Or.inl h
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw hb

/-- Two points of a collar agree only if their depths and their points of the end agree. -/
theorem eq_of_collar_eq {X L : Type*} {c : EuclideanHalfSpace 1 × L → X} (hc : Injective c)
    {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') {y y' : L}
    (h : c (halfLineMk s, y) = c (halfLineMk s', y')) : s = s' ∧ y = y' := by
  have h2 := hc h
  have h3 := congrArg halfLineCoord (Prod.mk.inj h2).1
  rw [halfLineCoord_mk_of_nonneg hs, halfLineCoord_mk_of_nonneg hs'] at h3
  exact ⟨h3, (Prod.mk.inj h2).2⟩

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

namespace IsGluing

variable (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- In a gluing, a point of `W₁` off the seam is carried to a point outside the image of
`W₂`. -/
theorem apply_left_notMem_range {w : W₁.carrier}
    (hw : ∀ y, w ≠ W₁.outCollar (halfLineMk 0, y)) : j₁ w ∉ range j₂ := by
  rintro ⟨w₂, hw₂⟩
  obtain ⟨y, hy, -⟩ := (h.eq_iff w w₂).1 hw₂.symm
  exact hw y hy

/-- In a gluing, a point of `W₂` off the seam is carried to a point outside the image of
`W₁`. -/
theorem apply_right_notMem_range {w : W₂.carrier}
    (hw : ∀ y, w ≠ W₂.inCollar (halfLineMk 0, y)) : j₂ w ∉ range j₁ := by
  rintro ⟨w₁, hw₁⟩
  obtain ⟨y, -, hy⟩ := (h.eq_iff w₁ w).1 hw₁
  exact hw y hy

/-- The points of the bicollar of a gluing at positive levels lie outside the image of `W₁`. -/
theorem bicollar_notMem_range_left {s : ℝ} (hs : 0 < s) (y : N.carrier) :
    bicollar W₁ W₂ j₁ j₂ (s, y) ∉ range j₁ := by
  rw [bicollar_of_pos hs]
  refine h.apply_right_notMem_range fun y' hy' => ?_
  exact hs.ne' (eq_of_collar_eq W₂.injective_inCollar hs.le le_rfl hy').1

/-- The points of the bicollar of a gluing at negative levels lie outside the image of `W₂`. -/
theorem bicollar_notMem_range_right {s : ℝ} (hs : s < 0) (y : N.carrier) :
    bicollar W₁ W₂ j₁ j₂ (s, y) ∉ range j₂ := by
  rw [bicollar_of_nonpos hs.le]
  refine h.apply_left_notMem_range fun y' hy' => ?_
  have h1 := (eq_of_collar_eq W₁.injective_outCollar (neg_nonneg.2 hs.le) le_rfl hy').1
  linarith

/-- The image of a point of the in-collar of `W₁` lies outside the bicollar of a gluing. -/
theorem apply_inCollar_notMem_range_bicollar (p : EuclideanHalfSpace 1 × M.carrier) :
    j₁ (W₁.inCollar p) ∉ range (bicollar W₁ W₂ j₁ j₂) := by
  rintro ⟨⟨s, y⟩, hsy⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [bicollar_of_nonpos hs] at hsy
    exact disjoint_left.1 W₁.disjoint_range (mem_range_self p)
      ⟨_, h.injective_left hsy⟩
  · exact h.bicollar_notMem_range_left hs y ⟨_, hsy.symm⟩

/-- The image of a point of the out-collar of `W₂` lies outside the bicollar of a gluing. -/
theorem apply_outCollar_notMem_range_bicollar (p : EuclideanHalfSpace 1 × P.carrier) :
    j₂ (W₂.outCollar p) ∉ range (bicollar W₁ W₂ j₁ j₂) := by
  rintro ⟨⟨s, y⟩, hsy⟩
  rcases le_or_gt 0 s with hs | hs
  · rw [h.bicollar_of_nonneg hs] at hsy
    exact disjoint_left.1 W₂.disjoint_range ⟨_, h.injective_right hsy⟩ (mem_range_self p)
  · exact h.bicollar_notMem_range_right hs y ⟨_, hsy.symm⟩

/-- The image of a point of the in-collar of `W₁` lies outside the image of `W₂`. -/
theorem apply_inCollar_notMem_range (p : EuclideanHalfSpace 1 × M.carrier) :
    j₁ (W₁.inCollar p) ∉ range j₂ :=
  h.apply_left_notMem_range fun _ hy =>
    disjoint_left.1 W₁.disjoint_range (mem_range_self p) ⟨_, hy.symm⟩

/-- The image of a point of the out-collar of `W₂` lies outside the image of `W₁`. -/
theorem apply_outCollar_notMem_range (p : EuclideanHalfSpace 1 × P.carrier) :
    j₂ (W₂.outCollar p) ∉ range j₁ :=
  h.apply_right_notMem_range fun _ hy =>
    disjoint_left.1 W₂.disjoint_range ⟨_, hy.symm⟩ (mem_range_self p)

/-- The gluing step, for truncated cuts whose outer depths lie where the collars of the gluing
are those of the two bordisms. -/
theorem nonempty_truncCut_of_le (T₁ : TruncCut W₁) (T₂ : TruncCut W₂)
    (hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 ≤ T₁.depthIn →
      j₁ (W₁.inCollar p) = X.inCollar p)
    (hout : ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 ≤ T₂.depthOut →
      j₂ (W₂.outCollar p) = X.outCollar p) : Nonempty (TruncCut X) := by
  have hβ : Skein.IsBand (𝓡∂ 2) (bicollar W₁ W₂ j₁ j₂) univ := h.isBand_bicollar
  have ha : 0 < T₁.depthOut := T₁.depthOut_pos
  have hb : 0 < T₂.depthIn := T₂.depthIn_pos
  have hlev : ∀ {S : Set ℝ} {T : Set N.carrier} {s : ℝ} {y : N.carrier},
      bicollar W₁ W₂ j₁ j₂ (s, y) ∈ bicollar W₁ W₂ j₁ j₂ '' (S ×ˢ T) → s ∈ S ∧ y ∈ T :=
    fun hz => (hβ.apply_mem_image_prod_iff (subset_univ _) (mem_univ _)).1 hz
  -- the pieces of the two bordisms, carried into the gluing
  have hcell₁ : ∀ i p, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j₁ (T₁.piece.cell i p) := fun i p =>
    h.isLocalDiffeomorphAt_left _ (W₁.notMem_outCollar_zero_of_isInteriorPoint
      ((T₁.piece.isPlaneChart_cell i).isInteriorPoint p))
  have hedge₁ : ∀ e p, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j₁ (T₁.piece.edge e p) := fun e p =>
    h.isLocalDiffeomorphAt_left _ (W₁.notMem_outCollar_zero_of_isInteriorPoint
      ((T₁.piece.isPlaneChart_edge e).isInteriorPoint p))
  have hcell₂ : ∀ i p, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j₂ (T₂.piece.cell i p) := fun i p =>
    h.isLocalDiffeomorphAt_right _ (W₂.notMem_inCollar_zero_of_isInteriorPoint
      ((T₂.piece.isPlaneChart_cell i).isInteriorPoint p))
  have hedge₂ : ∀ e p, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j₂ (T₂.piece.edge e p) := fun e p =>
    h.isLocalDiffeomorphAt_right _ (W₂.notMem_inCollar_zero_of_isInteriorPoint
      ((T₂.piece.isPlaneChart_edge e).isInteriorPoint p))
  have hmem₁ : ∀ w : W₁.carrier, w ∈ T₁.piece.carrier ↔
      w ∉ W₁.inCollar '' {p | p.1.1 0 < T₁.depthIn} ∧
        w ∉ W₁.outCollar '' {p | p.1.1 0 < T₁.depthOut} := by
    intro w
    rw [T₁.carrier_eq, mem_compl_iff, mem_union, not_or]
  have hmem₂ : ∀ w : W₂.carrier, w ∈ T₂.piece.carrier ↔
      w ∉ W₂.inCollar '' {p | p.1.1 0 < T₂.depthIn} ∧
        w ∉ W₂.outCollar '' {p | p.1.1 0 < T₂.depthOut} := by
    intro w
    rw [T₂.carrier_eq, mem_compl_iff, mem_union, not_or]
  obtain ⟨P₁, hP₁⟩ : ∃ P₁, P₁ = T₁.piece.map j₁ h.injective_left hcell₁ hedge₁ := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P₂, P₂ = T₂.piece.map j₂ h.injective_right hcell₂ hedge₂ := ⟨_, rfl⟩
  have hC₁ : P₁.carrier = j₁ '' T₁.piece.carrier := by
    rw [hP₁]
    exact Skein.CutPiece.carrier_map _ _ _ _ _
  have hC₂ : P₂.carrier = j₂ '' T₂.piece.carrier := by
    rw [hP₂]
    exact Skein.CutPiece.carrier_map _ _ _ _ _
  have hray₁ : ∀ e, P₁.ray e = false := by
    rw [hP₁]
    exact fun e => T₁.ray_eq_false e
  have hray₂ : ∀ e, P₂.ray e = false := by
    rw [hP₂]
    exact fun e => T₂.ray_eq_false e
  have hvmap₁ : ∀ w, T₁.piece.IsVertex w → P₁.IsVertex (j₁ w) := by
    rw [hP₁]
    exact fun w hw => (Skein.CutPiece.isVertex_map_iff _ _ _ _ _ _).2 hw
  have hvmap₂ : ∀ w, T₂.piece.IsVertex w → P₂.IsVertex (j₂ w) := by
    rw [hP₂]
    exact fun w hw => (Skein.CutPiece.isVertex_map_iff _ _ _ _ _ _).2 hw
  have hvnot₁ : ∀ z, z ∉ range j₁ → P₁.IsVertex z := by
    rw [hP₁]
    exact fun z hz => Skein.CutPiece.isVertex_map_of_notMem_range _ _ _ _ _ hz
  have hvnot₂ : ∀ z, z ∉ range j₂ → P₂.IsVertex z := by
    rw [hP₂]
    exact fun z hz => Skein.CutPiece.isVertex_map_of_notMem_range _ _ _ _ _ hz
  -- the seam band misses the two pieces strictly between the circles of truncation
  have nC₁ : ∀ s y, -T₁.depthOut < s → bicollar W₁ W₂ j₁ j₂ (s, y) ∉ P₁.carrier := by
    intro s y hs hz
    rw [hC₁] at hz
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [bicollar_of_nonpos hs0] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [h.injective_left hwz] at hw
      refine ((hmem₁ _).1 hw).2 ⟨(halfLineMk (-s), y), ?_, rfl⟩
      show halfLineCoord (halfLineMk (-s)) < T₁.depthOut
      rw [halfLineCoord_mk_of_nonneg (by linarith)]
      linarith
    · obtain ⟨w, -, hwz⟩ := hz
      exact h.bicollar_notMem_range_left hs0 y ⟨w, hwz⟩
  have nC₂ : ∀ s y, s < T₂.depthIn → bicollar W₁ W₂ j₁ j₂ (s, y) ∉ P₂.carrier := by
    intro s y hs hz
    rw [hC₂] at hz
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [h.bicollar_of_nonneg hs0] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [h.injective_right hwz] at hw
      refine ((hmem₂ _).1 hw).1 ⟨(halfLineMk s, y), ?_, rfl⟩
      show halfLineCoord (halfLineMk s) < T₂.depthIn
      rw [halfLineCoord_mk_of_nonneg hs0]
      exact hs
    · obtain ⟨w, -, hwz⟩ := hz
      exact h.bicollar_notMem_range_right hs0 y ⟨w, hwz⟩
  -- the two pieces do not meet
  have hfit : P₁.Fits P₂ := by
    rintro z ⟨hz₁, hz₂⟩
    exfalso
    rw [hC₁] at hz₁
    rw [hC₂] at hz₂
    obtain ⟨w₁, hw₁, rfl⟩ := hz₁
    obtain ⟨w₂, -, hw⟩ := hz₂
    obtain ⟨y, rfl, -⟩ := (h.eq_iff w₁ w₂).1 hw.symm
    refine ((hmem₁ _).1 hw₁).2 ⟨(halfLineMk 0, y), ?_, rfl⟩
    show halfLineCoord (halfLineMk 0) < T₁.depthOut
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact ha
  have hcar₀ : (P₁.union P₂ hfit).carrier = P₁.carrier ∪ P₂.carrier :=
    Skein.CutPiece.carrier_union hfit
  have hv₀ : ∀ z, P₁.IsVertex z → P₂.IsVertex z → (P₁.union P₂ hfit).IsVertex z :=
    fun z h1 h2 => (Skein.CutPiece.isVertex_union_iff hfit z).2 ⟨h1, h2⟩
  have hray₀ : ∀ e, (P₁.union P₂ hfit).ray e = false := by
    rintro (e | e)
    · exact hray₁ e
    · exact hray₂ e
  -- the half block on the side of `W₁`
  obtain ⟨P₃, hray₃, hcar₃, hvert₃⟩ := hβ.exists_union_halfBlock T₁.arcsOut (P₁.union P₂ hfit)
    (lo := -T₁.depthOut) (hi := 0) (neg_lt_zero.2 ha) (subset_univ _)
    (by
      rintro z ⟨hz, ⟨⟨s, y⟩, ⟨⟨hs1, hs2⟩, -⟩, rfl⟩⟩
      rw [hcar₀] at hz
      rcases hz with hz | hz
      · have hs : s = -T₁.depthOut := le_antisymm (not_lt.1 fun hlt => nC₁ s y hlt hz) hs1
        exact ⟨(s, y), ⟨Or.inl hs, mem_univ _⟩, rfl⟩
      · exact absurd hz (nC₂ s y (lt_of_le_of_lt hs2 hb)))
    (by
      intro q hq
      refine ⟨hv₀ _ ?_ (Skein.CutPiece.isVertex_of_notMem_carrier (nC₂ _ _ (by linarith))),
        hv₀ _ (Skein.CutPiece.isVertex_of_notMem_carrier (nC₁ _ _ (by linarith)))
          (Skein.CutPiece.isVertex_of_notMem_carrier (nC₂ _ _ hb))⟩
      rw [bicollar_of_nonpos (neg_nonpos.2 ha.le), neg_neg]
      exact hvmap₁ _ (T₁.isVertex_outCollar q hq))
  -- the seam circle, cut at the feet of both sides
  obtain ⟨A₀⟩ := T₁.arcsOut.exists_refine T₂.arcsIn.finite_feet
  obtain ⟨P₄, hray₄, hcar₄, hvQ₄, hvert₄⟩ := hβ.exists_union_levelPiece A₀ P₃ (m := 0)
    (mem_univ _)
    (by
      rintro z ⟨hz, ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩⟩
      obtain rfl : s = 0 := hs
      rw [hcar₃, hcar₀] at hz
      rcases hz with ((hz | hz) | hz) | hz
      · exact absurd hz (nC₁ 0 y (neg_lt_zero.2 ha))
      · exact absurd hz (nC₂ 0 y hb)
      · exact absurd (hlev hz).1.2 (lt_irrefl _)
      · exact ⟨(0, y), ⟨rfl, Or.inl (hlev hz).2⟩, rfl⟩)
    (by
      intro q _
      refine hvert₃ _ (hv₀ _ (Skein.CutPiece.isVertex_of_notMem_carrier
        (nC₁ _ _ (neg_lt_zero.2 ha))) (Skein.CutPiece.isVertex_of_notMem_carrier (nC₂ _ _ hb)))
        fun hz => ?_
      exact lt_irrefl _ (hlev hz).1.2)
  -- the half block on the side of `W₂`
  obtain ⟨P₅, hray₅, hcar₅, hvert₅⟩ := hβ.exists_union_halfBlock T₂.arcsIn P₄
    (lo := 0) (hi := T₂.depthIn) hb (subset_univ _)
    (by
      rintro z ⟨hz, ⟨⟨s, y⟩, ⟨⟨hs1, hs2⟩, -⟩, rfl⟩⟩
      rw [hcar₄, hcar₃, hcar₀] at hz
      rcases hz with (((hz | hz) | hz) | hz) | hz
      · exact absurd hz (nC₁ s y (by linarith))
      · have hs : s = T₂.depthIn := le_antisymm hs2 (not_lt.1 fun hlt => nC₂ s y hlt hz)
        exact ⟨(s, y), ⟨Or.inr hs, mem_univ _⟩, rfl⟩
      · have := (hlev hz).1.2
        linarith
      · rcases (hlev hz).1 with h' | h'
        · have h'' : s = -T₁.depthOut := h'
          linarith
        · exact ⟨(s, y), ⟨Or.inl h', mem_univ _⟩, rfl⟩
      · exact ⟨(s, y), ⟨Or.inl (hlev hz).1, mem_univ _⟩, rfl⟩)
    (by
      intro q hq
      refine ⟨hvQ₄ q (Or.inr hq), hvert₄ _ (hvert₃ _ (hv₀ _
        (Skein.CutPiece.isVertex_of_notMem_carrier (nC₁ _ _ (by linarith))) ?_) fun hz => ?_)
        fun hz => ?_⟩
      · rw [h.bicollar_of_nonneg hb.le]
        exact hvmap₂ _ (T₂.isVertex_inCollar q hq)
      · have := (hlev hz).1.2
        linarith
      · have h' : T₂.depthIn = 0 := (hlev hz).1
        linarith)
  -- what the piece covers
  have hsub₁ : P₁.carrier ⊆ P₅.carrier := by
    rw [hcar₅, hcar₄, hcar₃, hcar₀]
    exact fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz)))))
  have hsub₂ : P₂.carrier ⊆ P₅.carrier := by
    rw [hcar₅, hcar₄, hcar₃, hcar₀]
    exact fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))
  have hband : ∀ s y, -T₁.depthOut < s → s < T₂.depthIn →
      bicollar W₁ W₂ j₁ j₂ (s, y) ∈ P₅.carrier := by
    intro s y h1 h2
    rw [hcar₅, hcar₄, hcar₃]
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(s, y), ⟨⟨h1, hs⟩, mem_univ _⟩, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inr ⟨(0, y), ⟨rfl, mem_univ _⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨(s, y), ⟨⟨hs, h2⟩, mem_univ _⟩, rfl⟩)
  have hsup : P₅.carrier ⊆ P₁.carrier ∪ P₂.carrier ∪ range (bicollar W₁ W₂ j₁ j₂) := by
    rw [hcar₅, hcar₄, hcar₃, hcar₀]
    rintro z (((((hz | hz) | hz) | hz) | hz) | hz)
    · exact Or.inl hz
    · exact Or.inr (image_subset_range _ _ hz)
    · exact Or.inr (image_subset_range _ _ hz)
    · exact Or.inr (image_subset_range _ _ hz)
    · exact Or.inr (image_subset_range _ _ hz)
    · exact Or.inr (image_subset_range _ _ hz)
  refine ⟨{
    depthIn := T₁.depthIn
    depthOut := T₂.depthOut
    depthIn_pos := T₁.depthIn_pos
    depthOut_pos := T₂.depthOut_pos
    feetIn := T₁.feetIn
    feetOut := T₂.feetOut
    arcsIn := T₁.arcsIn
    arcsOut := T₂.arcsOut
    piece := P₅
    ray_eq_false := hray₅ (hray₄ (hray₃ hray₀))
    carrier_eq := ?_
    isVertex_inCollar := ?_
    isVertex_outCollar := ?_ }⟩
  · ext z
    rw [mem_compl_iff, mem_union, not_or]
    constructor
    · intro hz
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' : p.1.1 0 < T₁.depthIn := hp
        rw [← hin p hp'.le] at hz
        rcases hsup hz with (hz | hz) | hz
        · rw [hC₁] at hz
          obtain ⟨w, hw, hwz⟩ := hz
          rw [h.injective_left hwz] at hw
          exact ((hmem₁ _).1 hw).1 ⟨p, hp, rfl⟩
        · rw [hC₂] at hz
          exact h.apply_inCollar_notMem_range p (image_subset_range _ _ hz)
        · exact h.apply_inCollar_notMem_range_bicollar p hz
      · rintro ⟨p, hp, rfl⟩
        have hp' : p.1.1 0 < T₂.depthOut := hp
        rw [← hout p hp'.le] at hz
        rcases hsup hz with (hz | hz) | hz
        · rw [hC₁] at hz
          exact h.apply_outCollar_notMem_range p (image_subset_range _ _ hz)
        · rw [hC₂] at hz
          obtain ⟨w, hw, hwz⟩ := hz
          rw [h.injective_right hwz] at hw
          exact ((hmem₂ _).1 hw).2 ⟨p, hp, rfl⟩
        · exact h.apply_outCollar_notMem_range_bicollar p hz
    · rintro ⟨hzin, hzout⟩
      have hz : z ∈ range j₁ ∪ range j₂ := h.range_union ▸ mem_univ z
      rcases hz with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · by_cases hw : w ∈ T₁.piece.carrier
        · exact hsub₁ (hC₁ ▸ mem_image_of_mem j₁ hw)
        · rw [hmem₁, not_and_or, not_not, not_not] at hw
          rcases hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
          · have hp' : p.1.1 0 < T₁.depthIn := hp
            exact absurd ⟨p, hp, (hin p hp'.le).symm⟩ hzin
          · have ht : halfLineCoord p.1 < T₁.depthOut := hp
            have ht0 := halfLineCoord_nonneg p.1
            have e : j₁ (W₁.outCollar p) =
                bicollar W₁ W₂ j₁ j₂ (-halfLineCoord p.1, p.2) := by
              rw [bicollar_of_nonpos (neg_nonpos.2 ht0), neg_neg, halfLineMk_coord]
            rw [e]
            exact hband _ _ (by linarith) (by linarith)
      · by_cases hw : w ∈ T₂.piece.carrier
        · exact hsub₂ (hC₂ ▸ mem_image_of_mem j₂ hw)
        · rw [hmem₂, not_and_or, not_not, not_not] at hw
          rcases hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
          · have ht : halfLineCoord p.1 < T₂.depthIn := hp
            have ht0 := halfLineCoord_nonneg p.1
            have e : j₂ (W₂.inCollar p) =
                bicollar W₁ W₂ j₁ j₂ (halfLineCoord p.1, p.2) := by
              rw [h.bicollar_of_nonneg ht0, halfLineMk_coord]
            rw [e]
            exact hband _ _ (by linarith) ht
          · have hp' : p.1.1 0 < T₂.depthOut := hp
            exact absurd ⟨p, hp, (hout p hp'.le).symm⟩ hzout
  · intro q hq
    have e : X.inCollar (halfLineMk T₁.depthIn, q) =
        j₁ (W₁.inCollar (halfLineMk T₁.depthIn, q)) := by
      refine (hin _ ?_).symm
      show halfLineCoord (halfLineMk T₁.depthIn) ≤ T₁.depthIn
      rw [halfLineCoord_mk_of_nonneg T₁.depthIn_pos.le]
    rw [e]
    have hnot : ∀ S : Set (ℝ × N.carrier),
        j₁ (W₁.inCollar (halfLineMk T₁.depthIn, q)) ∉ bicollar W₁ W₂ j₁ j₂ '' S :=
      fun S hz => h.apply_inCollar_notMem_range_bicollar _ (image_subset_range _ _ hz)
    exact hvert₅ _ (hvert₄ _ (hvert₃ _ (hv₀ _ (hvmap₁ _ (T₁.isVertex_inCollar q hq))
      (hvnot₂ _ (h.apply_inCollar_notMem_range _))) (hnot _)) (hnot _)) (hnot _)
  · intro q hq
    have e : X.outCollar (halfLineMk T₂.depthOut, q) =
        j₂ (W₂.outCollar (halfLineMk T₂.depthOut, q)) := by
      refine (hout _ ?_).symm
      show halfLineCoord (halfLineMk T₂.depthOut) ≤ T₂.depthOut
      rw [halfLineCoord_mk_of_nonneg T₂.depthOut_pos.le]
    rw [e]
    have hnot : ∀ S : Set (ℝ × N.carrier),
        j₂ (W₂.outCollar (halfLineMk T₂.depthOut, q)) ∉ bicollar W₁ W₂ j₁ j₂ '' S :=
      fun S hz => h.apply_outCollar_notMem_range_bicollar _ (image_subset_range _ _ hz)
    exact hvert₅ _ (hvert₄ _ (hvert₃ _ (hv₀ _ (hvnot₁ _ (h.apply_outCollar_notMem_range _))
      (hvmap₂ _ (T₂.isVertex_outCollar q hq))) (hnot _)) (hnot _)) (hnot _)

/-- **The gluing step.**  A gluing of two two-dimensional bordisms which have truncated cuts has
a truncated cut. -/
theorem nonempty_truncCut (T₁ : TruncCut W₁) (T₂ : TruncCut W₂) : Nonempty (TruncCut X) := by
  obtain ⟨ε₁, hε₁, hin⟩ := h.exists_inCollar
  obtain ⟨ε₂, hε₂, hout⟩ := h.exists_outCollar
  obtain ⟨T₁', hd₁, -, -, -⟩ := T₁.exists_shrink (d := min T₁.depthIn (ε₁ / 2))
    (d' := T₁.depthOut) (lt_min T₁.depthIn_pos (half_pos hε₁)) T₁.depthOut_pos
    (min_le_left _ _) le_rfl
  obtain ⟨T₂', -, hd₂, -, -⟩ := T₂.exists_shrink (d := T₂.depthIn)
    (d' := min T₂.depthOut (ε₂ / 2)) T₂.depthIn_pos (lt_min T₂.depthOut_pos (half_pos hε₂))
    le_rfl (min_le_left _ _)
  refine h.nonempty_truncCut_of_le T₁' T₂' (fun p hp => hin p ?_) fun p hp => hout p ?_
  · rw [hd₁] at hp
    exact lt_of_le_of_lt (hp.trans (min_le_right _ _)) (half_lt_self hε₁)
  · rw [hd₂] at hp
    exact lt_of_le_of_lt (hp.trans (min_le_right _ _)) (half_lt_self hε₂)

end IsGluing

end BordismB
