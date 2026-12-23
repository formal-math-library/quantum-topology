/-
The points of a flat surface on the edges.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellPieces
import Canon.Lemmas.NormalSurfaces.Crushing.FlatFibres
import Canon.Lemmas.NormalSurfaces.Crushing.FlatCollar
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Deck

/-!
# The points of a flat surface on the edges

On an edge the levels of the corners count the intervals, so the flat surface meets the edge in
the points of whole level between the ends, one at the end of each flag there.  The level at the
point moves linearly along the edge, so the discs there are crossed.

## Main definitions and results

* `LowDimensionalTopology.Tower.edgeLevel`: the point of a level on an edge.
* `LowDimensionalTopology.Tower.flagEnd`: the point of a flag.
* `LowDimensionalTopology.Tower.edgeLevel_mem_surface`: the points of the surface on an edge.
* `LowDimensionalTopology.Tower.discLevel_flagAt`: the levels beside such a point.
* `LowDimensionalTopology.Tower.notMem_surface_of_cornerLevel_lt`: near the corners there is no surface.
-/

open Set NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Haken

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {t : τ}

/-- An edge has as many gaps from both ends. -/
theorem edgeGaps_swap (x : τ × Fin 10 → ℕ) (t : τ) (a b : Fin 4) :
    edgeGaps x t b a = edgeGaps x t a b := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [edgeGaps, edgeGaps, dif_neg h, dif_neg h.symm]
    exact congrArg (· + 1) (edgeCount_reverse x ⟨(t, a, b), h⟩)

/-- The gaps on an edge are one more than its points. -/
theorem edgeGaps_eq_succ (o : OrientedEdge τ) :
    edgeGaps x o.1.1 o.1.2.1 o.1.2.2 = edgeCount x o + 1 :=
  dif_neg o.2

/-- The point of level `r` from the corner `a` on the edge to `b`. -/
def edgeLevel (x : τ × Fin 10 → ℕ) (t : τ) (a b : Fin 4) (r : ℝ) : stdSimplex ℝ (Fin 4) :=
  edgeParam a b (r / edgeGaps x t a b)

variable {a b : Fin 4} {r : ℝ}

/-- The share of the second end. -/
theorem edgeLevel_share (hab : a ≠ b) (hr : r ∈ Icc (0 : ℝ) (edgeGaps x t a b)) :
    r / edgeGaps x t a b ∈ Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < edgeGaps x t a b := by
    simp only [edgeGaps, dif_neg hab]
    positivity
  exact ⟨div_nonneg hr.1 hpos.le, (div_le_one hpos).2 hr.2⟩

/-- Its coordinates off the edge vanish. -/
theorem edgeLevel_apply_of_ne (hab : a ≠ b) (hr : r ∈ Icc (0 : ℝ) (edgeGaps x t a b)) {c : Fin 4}
    (ha : c ≠ a) (hb : c ≠ b) : (edgeLevel x t a b r : Fin 4 → ℝ) c = 0 := by
  rw [edgeLevel, edgeParam_apply a b c (edgeLevel_share hab hr), if_neg ha, if_neg hb]
  ring

/-- A weighted sum at it. -/
theorem sum_edgeLevel (hab : a ≠ b) (hr : r ∈ Icc (0 : ℝ) (edgeGaps x t a b)) (w : Fin 4 → ℝ) :
    ∑ c, (edgeLevel x t a b r : Fin 4 → ℝ) c * w c =
      (1 - r / edgeGaps x t a b) * w a + r / edgeGaps x t a b * w b := by
  simp only [edgeLevel, edgeParam_apply a b _ (edgeLevel_share hab hr), mul_ite, mul_one,
    mul_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- Its levels at the ends. -/
theorem cornerLevel_edgeLevel (hab : a ≠ b) (hr : r ∈ Icc (0 : ℝ) (edgeGaps x t a b)) :
    cornerLevel x t a (edgeLevel x t a b r) = r ∧
      cornerLevel x t b (edgeLevel x t a b r) = edgeGaps x t a b - r := by
  have hne : (edgeGaps x t a b : ℝ) ≠ 0 := by
    simp only [edgeGaps, dif_neg hab]
    positivity
  simp only [cornerLevel, sum_edgeLevel hab hr, edgeGaps_self, edgeGaps_swap x t a b]
  push_cast
  constructor <;> field_simp <;> ring

/-- The edge read backwards. -/
theorem edgeLevel_swap (hab : a ≠ b) (hr : r ∈ Icc (0 : ℝ) (edgeGaps x t a b)) :
    edgeLevel x t b a (edgeGaps x t a b - r) = edgeLevel x t a b r := by
  have hr' : (edgeGaps x t a b : ℝ) - r ∈ Icc (0 : ℝ) (edgeGaps x t b a) := by
    rw [edgeGaps_swap x t a b]
    exact ⟨sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩
  have hne : (edgeGaps x t a b : ℝ) ≠ 0 := by
    simp only [edgeGaps, dif_neg hab]
    positivity
  ext c
  rw [edgeLevel, edgeLevel, edgeParam_apply b a c (edgeLevel_share hab.symm hr'),
    edgeParam_apply a b c (edgeLevel_share hab hr), edgeGaps_swap x t a b]
  field_simp
  ring

/-- Points on glued edges are glued. -/
theorem gluedPoint_edgeLevel (hx : IsFlatCoordinates g x) {c : Fin 4} (hca : a ≠ c) (hcb : b ≠ c)
    (hab : a ≠ b) (hr : r ∈ Icc (0 : ℝ) (edgeGaps x t a b)) :
    gluedPoint g (t, c) (edgeLevel x t a b r) = ⟨(g.partner (t, c)).1, edgeLevel x
      (g.partner (t, c)).1 (g.vertexMap (t, c) a) (g.vertexMap (t, c) b) r⟩ := by
  have hσ := (g.vertexMap (t, c)).injective.ne hab
  have hg := hx.edgeGaps_glued (t := t) (g := g) hca hcb
  refine Sigma.ext rfl (heq_of_eq (stdSimplex.ext (funext fun d => ?_)))
  obtain ⟨e, rfl⟩ := (g.vertexMap (t, c)).surjective d
  simp only [gluedPoint, relabelPoint_apply, edgeLevel, hg, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply]
  rw [edgeParam_apply _ _ _ (edgeLevel_share hab hr),
    edgeParam_apply _ _ _ (edgeLevel_share hab hr)]
  simp only [(g.vertexMap (t, c)).injective.eq_iff]

/-- The point of a flag. -/
def flagEnd (φ : CellFlag x) : stdSimplex ℝ (Fin 4) :=
  edgeLevel x φ.tetrahedron φ.corner φ.far (φ.index + 1)

/-- The level of a flag is on its edge. -/
theorem flagEnd_range (φ : CellFlag x) :
    ((φ.index : ℝ) + 1) ∈ Icc (0 : ℝ) (edgeGaps x φ.tetrahedron φ.corner φ.far) := by
  refine ⟨by positivity, ?_⟩
  have h : edgeGaps x φ.tetrahedron φ.corner φ.far = edgeCount x φ.edge + 1 :=
    edgeGaps_eq_succ φ.edge
  have hi := Nat.cast_le (α := ℝ) |>.2 φ.index_lt_edgeCount.le
  rw [h]
  push_cast
  linarith

/-- The point of a flag at a point of an edge. -/
theorem flagEnd_flagAt (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) (i : ℕ) (hi : i < edgeCount x o) :
    flagEnd (flagAt x o c hca hcb i hi) = edgeLevel x o.1.1 o.1.2.1 o.1.2.2 (i + 1) := by
  by_cases h : i < arcSum x (o.1.1, c) o.1.2.1
  · rw [flagAt_of_lt o c hca hcb i hi h]
    rfl
  · obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb i hi h
    have hi' : (i : ℝ) + 1 ≤ edgeCount x o := by exact_mod_cast Nat.succ_le_of_lt hi
    rw [e]
    show edgeLevel x o.1.1 o.1.2.2 o.1.2.1 _ = _
    rw [← edgeLevel_swap (x := x) (t := o.1.1) o.2 (r := (i : ℝ) + 1)
      ⟨by positivity, by rw [edgeGaps_eq_succ o]; push_cast; linarith⟩]
    congr 1
    simp only [edgeGaps_eq_succ o, oppositeIndex]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

/-- The two flags at a point have it. -/
theorem flagEnd_sideFlip (φ : CellFlag x) : flagEnd φ.sideFlip = flagEnd φ :=
  flagEnd_flagAt _ _ _ _ _ _

/-- Glued flags have glued points. -/
theorem flagEnd_sheetFlip (hx : IsFlatCoordinates g x) (φ : CellFlag x) :
    gluedPoint g (φ.tetrahedron, φ.face) (flagEnd φ) =
      ⟨(g.sheetFlip hx.matching φ).tetrahedron, flagEnd (g.sheetFlip hx.matching φ)⟩ :=
  gluedPoint_edgeLevel hx φ.face_ne_corner.symm φ.face_ne_far.symm φ.corner_ne_far
    (flagEnd_range φ)

/-- The point of a flag is in its face. -/
theorem flagEnd_face (φ : CellFlag x) : (flagEnd φ : Fin 4 → ℝ) φ.face = 0 :=
  edgeLevel_apply_of_ne φ.corner_ne_far (flagEnd_range φ) φ.face_ne_corner φ.face_ne_far

/-- Membership of the surface is read in any tetrahedron at a point. -/
theorem toSpace_mem_flatSurface_iff (hx : IsFlatCoordinates g x) {y : stdSimplex ℝ (Fin 4)} :
    toSpace g t y ∈ flatSurface x g ↔
      ∃ k : Fin 7, ∃ j, j < x (t, k.castLE (by norm_num)) ∧ discLevel x t k y = j + 1 := by
  refine Iff.trans (Set.ext_iff.1 (hx.tetrahedronPart_flatSurface t) y) ?_
  simp only [flatBand, mem_ofPred_eq, mem_singleton_iff, sub_eq_zero]

/-- **Beside the point of a flag the level of its disc is linear on the edge.** -/
theorem discLevel_flagAt (hx : IsFlatCoordinates g x) (o : OrientedEdge τ) (c : Fin 4)
    (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2) (i : ℕ) (hi : i < edgeCount x o) :
    ∃ (k : Fin 7) (j : ℕ) (e : ZMod 2), j < x (o.1.1, k.castLE (by norm_num)) ∧
      (flagAt x o c hca hcb i hi).pieceOf hx.compatible =
        (o.1.1, k.castLE (by norm_num), j) ∧
      ∀ r ∈ Icc (0 : ℝ) (edgeGaps x o.1.1 o.1.2.1 o.1.2.2),
        discLevel x o.1.1 k (edgeLevel x o.1.1 o.1.2.1 o.1.2.2 r) - (j + 1) =
          signedBy e (r - (i + 1)) := by
  set φ := flagAt x o c hca hcb i hi with hφ
  obtain ⟨h1, hp⟩ := φ.pieceOf_spec hx.compatible
  rcases hpe : φ.pieceOf hx.compatible with ⟨u, k₁, j⟩
  rw [hpe] at h1 hp
  obtain rfl : u = o.1.1 := h1.trans (by rw [hφ]; unfold flagAt; split_ifs <;> rfl)
  have hk : k₁.val < 7 := by
    by_contra h
    have := hx.octagon o.1.1 k₁ (not_lt.1 h)
    have := hp.1
    simp only at this
    omega
  obtain ⟨k, rfl⟩ : ∃ k : Fin 7, k.castLE (by norm_num) = k₁ := ⟨⟨k₁.val, hk⟩, Fin.ext rfl⟩
  have key : ∀ r ∈ Icc (0 : ℝ) (edgeGaps x o.1.1 o.1.2.1 o.1.2.2),
      discLevel x o.1.1 k (edgeLevel x o.1.1 o.1.2.1 o.1.2.2 r) - (j + 1) =
        signedBy (layerReversal (k.castLE (by norm_num)) φ.corner)
          (cornerLevel x o.1.1 φ.corner (edgeLevel x o.1.1 o.1.2.1 o.1.2.2 r) -
            (φ.index + 1)) := fun r hr =>
    hx.discLevel_face hp (edgeLevel_apply_of_ne o.2 hr
      (flagAt_face (x := x) o c hca hcb i hi ▸ hca) (flagAt_face (x := x) o c hca hcb i hi ▸ hcb))
  by_cases h : i < arcSum x (o.1.1, c) o.1.2.1
  · rw [hφ, flagAt_of_lt o c hca hcb i hi h] at key
    exact ⟨k, j, _, hp.1, rfl, fun r hr => by
      rw [key r hr, (cornerLevel_edgeLevel o.2 hr).1]⟩
  · obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb i hi h
    rw [hφ, e] at key
    refine ⟨k, j, 1 + layerReversal (k.castLE (by norm_num)) o.1.2.2, hp.1, rfl, fun r hr => ?_⟩
    rw [key r hr, (cornerLevel_edgeLevel o.2 hr).2, ← signedBy_signedBy, edgeGaps_eq_succ o]
    simp only [oppositeIndex]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    generalize hε : layerReversal (k.castLE (by norm_num)) o.1.2.2 = ε
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) ε with rfl | rfl <;>
      simp [signedBy] <;> ring

/-- The point of a flag is on its disc. -/
theorem discLevel_flagPoint (hx : IsFlatCoordinates g x) (φ : CellFlag x) :
    ∃ (k : Fin 7) (j : ℕ), j < x (φ.tetrahedron, k.castLE (by norm_num)) ∧
      φ.pieceOf hx.compatible = (φ.tetrahedron, k.castLE (by norm_num), j) ∧
      discLevel x φ.tetrahedron k (flagEnd φ) = j + 1 := by
  obtain ⟨k, j, e, hj, hp, hl⟩ :=
    discLevel_flagAt hx φ.edge φ.face φ.face_ne_corner φ.face_ne_far φ.index φ.index_lt_edgeCount
  rw [φ.flagAt_edge] at hp
  refine ⟨k, j, hj, hp, sub_eq_zero.1 ((hl _ (flagEnd_range φ)).trans ?_)⟩
  simp [signedBy]

/-- **The surface meets an edge in the points of whole level between the ends.** -/
theorem edgeLevel_mem_surface (hx : IsFlatCoordinates g x) (o : OrientedEdge τ)
    (hr : r ∈ Icc (0 : ℝ) (edgeGaps x o.1.1 o.1.2.1 o.1.2.2))
    (h : toSpace g o.1.1 (edgeLevel x o.1.1 o.1.2.1 o.1.2.2 r) ∈ flatSurface x g) :
    ∃ i < edgeCount x o, r = i + 1 := by
  obtain ⟨⟨t, a, b⟩, hab⟩ := o
  obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 4, c ≠ a ∧ c ≠ b :=
    (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
  have hn := edgeCount_eq x ⟨(t, a, b), hab⟩ hca hcb
  have hg := edgeGaps_eq_succ (x := x) ⟨(t, a, b), hab⟩
  simp only at hn hg hr h ⊢
  have hy := edgeLevel_apply_of_ne hab hr hca hcb
  rw [toSpace_mem_flatSurface_iff hx] at h
  obtain ⟨d, hdc, i, hi, hd⟩ := (hx.mem_flatBand_iff_face (R := {0}) (by simp) (by simp) hy).1
    (let ⟨k, j, hj, hl⟩ := h; ⟨k, j, hj, sub_eq_zero.2 hl⟩)
  rw [mem_singleton_iff, sub_eq_zero] at hd
  obtain ⟨hla, hlb⟩ := cornerLevel_edgeLevel hab hr
  rcases eq_or_ne d a with rfl | hda
  · exact ⟨i, by omega, hla.symm.trans hd⟩
  rcases eq_or_ne d b with rfl | hdb
  · refine ⟨arcSum x (t, c) a + arcSum x (t, c) d - 1 - i, by omega, ?_⟩
    rw [hlb, hg, hn] at hd
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast at hd ⊢
    linarith
  exfalso
  have hbig : ((arcSum x (t, c) d : ℝ) + 1) ≤
      cornerLevel x t d (edgeLevel x t a b r : stdSimplex ℝ (Fin 4)) := by
    rw [cornerLevel, sum_edgeLevel hab hr]
    have key : ∀ e, e ≠ d → c ≠ e → ((arcSum x (t, c) d : ℝ) + 1) ≤ edgeGaps x t d e :=
      fun e he hce => by
        rw [edgeGaps, dif_neg he.symm, edgeCount_eq x ⟨(t, d, e), he.symm⟩ hdc.symm hce]
        push_cast
        linarith [(Nat.cast_nonneg (arcSum x (t, c) e) : (0 : ℝ) ≤ _)]
    obtain ⟨hs0, hs1⟩ := edgeLevel_share hab hr
    nlinarith [key a hda.symm hca, key b hdb.symm hcb]
  have : (i : ℝ) + 1 ≤ arcSum x (t, c) d := by exact_mod_cast Nat.succ_le_of_lt hi
  linarith

/-- **Near a corner there is no surface.** -/
theorem notMem_surface_of_cornerLevel_lt (hx : IsFlatCoordinates g x) {y : stdSimplex ℝ (Fin 4)}
    (ha : cornerLevel x t a y < 1) : toSpace g t y ∉ flatSurface x g := by
  rw [toSpace_mem_flatSurface_iff hx]
  rintro ⟨k, j, hj, hl⟩
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ triangles x t a := Nat.cast_nonneg _
  by_cases hk : k.val < 4
  · simp only [discLevel, dif_pos hk] at hl
    rcases eq_or_ne (⟨k.val, hk⟩ : Fin 4) a with rfl | hne
    · linarith
    · have hjT : (j : ℝ) + 1 ≤ triangles x t ⟨k.val, hk⟩ := by
        exact_mod_cast Nat.succ_le_of_lt hj
      linarith [hx.cornerLevel_add_cornerLevel_ge (t := t) hne y]
  · simp only [discLevel, dif_neg hk] at hl
    have hjQ : (j : ℝ) + 1 ≤ squares x t ⟨k.val - 4, by omega⟩ := by
      have : x (t, k.castLE (by norm_num)) = squares x t ⟨k.val - 4, by omega⟩ :=
        congrArg x (Prod.ext rfl (Fin.ext (show k.val = k.val - 4 + 4 by omega)))
      exact_mod_cast this ▸ Nat.succ_le_of_lt hj
    by_cases hn : IsNearSide ⟨k.val - 4, by omega⟩ a
    · linarith [hx.squareLevel_le (t := t) hn y]
    · linarith [hx.le_squareLevel (t := t) hn y]

/-- Every disc is where all corner levels are one or more. -/
theorem one_le_cornerLevel_of_mem (hx : IsFlatCoordinates g x) {y : stdSimplex ℝ (Fin 4)}
    (h : toSpace g t y ∈ flatSurface x g) (a : Fin 4) : 1 ≤ cornerLevel x t a y :=
  le_of_not_gt fun ha => notMem_surface_of_cornerLevel_lt hx ha h

end LowDimensionalTopology.Tower

end
