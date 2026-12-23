/-
Colours of the complement of a flat surface.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Fibres
import Canon.Lemmas.NormalSurfaces.Crushing.FlatCollar
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Regluing

/-!
# Colours of the complement of a flat surface

Colours of the corners that differ along each edge by the number of its points extend to the
complement of the flat surface: in a tetrahedron the colour of a point counts, modulo two, the
discs that separate it from a corner.  The colour is locally constant off the surface and takes
both values near each of its points.

## Main results

* `LowDimensionalTopology.Tower.Carried.exists_complementColour`.
-/

open Set NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Haken Filter
open scoped Topology

noncomputable section

namespace LowDimensionalTopology.Tower.Carried

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {t : τ}

open Classical in
/-- The number of flat discs of a tetrahedron of larger level than a point, modulo two. -/
def sideCount (x : τ × Fin 10 → ℕ) (t : τ) (z : Fin 4 → ℝ) : ZMod 2 :=
  ∑ k : Fin 7, ∑ j ∈ Finset.range (x (t, k.castLE (by norm_num))),
    if discLevel x t k z < j + 1 then 1 else 0

open Classical in
/-- The number of arcs of a face of larger level than a point, modulo two. -/
def faceCount (x : τ × Fin 10 → ℕ) (t : τ) (a : Fin 4) (z : Fin 4 → ℝ) : ZMod 2 :=
  ∑ b, ∑ i ∈ Finset.range (arcSum x (t, a) b), if cornerLevel x t b z < i + 1 then 1 else 0

/-- A face has no arc at the corner across. -/
theorem arcSum_self_eq_zero (x : τ × Fin 10 → ℕ) (t : τ) (a : Fin 4) : arcSum x (t, a) a = 0 :=
  Finset.sum_eq_zero fun k _ => by
    rw [(by decide : ∀ (k : Fin 10) (a : Fin 4), arcNumber k a a = 0) k a, zero_mul]

/-- The seven kinds of discs are the triangles and the squares. -/
theorem sum_discKinds {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    ∑ k, f k = (∑ b : Fin 4, f (b.castLE (by norm_num))) +
      ∑ l : Fin 3, f ⟨l.val + 4, by omega⟩ := by
  simp [Fin.sum_univ_succ]
  abel

/-- At most one kind of square occurs. -/
theorem exists_squareKind (hx : IsFlatCoordinates g x) (t : τ) :
    ∃ l, ∀ m, m ≠ l → squares x t m = 0 := by
  by_cases h : ∃ l, squares x t l ≠ 0
  · obtain ⟨l, hl⟩ := h
    exact ⟨l, fun m hm => hx.squares_eq_zero hl hm⟩
  · push Not at h
    exact ⟨0, fun m _ => h m⟩

open Classical in
/-- The count in the kinds. -/
theorem sideCount_eq (x : τ × Fin 10 → ℕ) (t : τ) (z : Fin 4 → ℝ) :
    sideCount x t z =
      (∑ b, ∑ j ∈ Finset.range (triangles x t b),
        if cornerLevel x t b z < j + 1 then (1 : ZMod 2) else 0) +
      ∑ l, ∑ j ∈ Finset.range (squares x t l),
        if squareLevel x t l z < j + 1 then (1 : ZMod 2) else 0 := by
  rw [sideCount, sum_discKinds]
  simp [discLevel]

open Classical in
/-- **On a face the count is that of the arcs, up to a constant.** -/
theorem exists_sideCount_face (hx : IsFlatCoordinates g x) (t : τ) (a : Fin 4) :
    ∃ ε : ZMod 2, ∀ z : stdSimplex ℝ (Fin 4), (z : Fin 4 → ℝ) a = 0 → z ∉ flatBand x t {0} →
      sideCount x t z = ε + faceCount x t a z := by
  obtain ⟨l, hl⟩ := exists_squareKind hx t
  refine ⟨if IsNearSide l a then 0 else squares x t l, fun z hz hband => ?_⟩
  set m := squareMate l a with hm
  have hma : m ≠ a := squareMate_ne l a
  have harc : ∀ b, b ≠ a →
      arcSum x (t, a) b = triangles x t b + if b = m then squares x t l else 0 := fun b hb => by
    rw [hx.arcSum_eq hb.symm, Finset.sum_eq_single l (fun k _ hk => by simp [hl k hk]) (by simp)]
    by_cases h : b = m
    · rw [if_pos h, if_pos (h ▸ hm.symm ▸ rfl)]
    · rw [if_neg h, if_neg fun e => h (hm ▸ e.symm)]
  have hne : ∀ j, j < squares x t l → cornerLevel x t m z ≠ (triangles x t m + j : ℕ) + 1 :=
    fun j hj e => hband ((hx.mem_flatBand_iff_face (by simp) (by simp) hz).2
      ⟨m, hma, triangles x t m + j, by rw [harc m hma, if_pos rfl]; omega,
        by rw [e]; simp⟩)
  have hsquare : (∑ j ∈ Finset.range (squares x t l),
        if squareLevel x t l z < j + 1 then (1 : ZMod 2) else 0) =
      (if IsNearSide l a then 0 else (squares x t l : ZMod 2)) +
      ∑ j ∈ Finset.range (squares x t l),
        if cornerLevel x t m z < ((triangles x t m + j : ℕ) : ℝ) + 1 then (1 : ZMod 2) else 0 := by
    rw [hx.squareLevel_face hl hz (coord_sum z), ← hm]
    by_cases hn : IsNearSide l a
    · rw [if_pos hn, if_pos hn, zero_add]
      refine Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
      push_cast
      constructor <;> intro h <;> linarith
    · rw [if_neg hn, if_neg hn, ← Finset.sum_range_reflect,
        show ((squares x t l : ℕ) : ZMod 2) = ∑ _j ∈ Finset.range (squares x t l), (1 : ZMod 2) by
          simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < squares x t l := Finset.mem_range.1 hj
      have hcast : ((squares x t l - 1 - j : ℕ) : ℝ) = squares x t l - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp
      have := hne j hj'
      rcases lt_or_gt_of_ne this with h | h
      · rw [if_pos h, if_neg, CharTwo.add_self_eq_zero]
        rw [hcast]
        push_cast at h ⊢
        linarith
      · rw [if_neg h.not_gt, if_pos, add_zero]
        rw [hcast]
        push_cast at h ⊢
        linarith
  have hown : ∀ j, j < triangles x t a → ¬ cornerLevel x t a z < j + 1 := fun j hj h => by
    have h1 := hx.lt_cornerLevel_of_face (t := t) hz
    have h2 : (j : ℝ) + 1 ≤ triangles x t a := by exact_mod_cast Nat.succ_le_of_lt hj
    linarith
  have hface : faceCount x t a z =
      (∑ b, ∑ j ∈ Finset.range (triangles x t b),
        if cornerLevel x t b z < j + 1 then (1 : ZMod 2) else 0) +
      ∑ j ∈ Finset.range (squares x t l),
        if cornerLevel x t m z < ((triangles x t m + j : ℕ) : ℝ) + 1 then (1 : ZMod 2) else 0 := by
    rw [faceCount, ← Fintype.sum_ite_eq' m (fun b => ∑ j ∈ Finset.range (squares x t l),
        if cornerLevel x t b z < ((triangles x t b + j : ℕ) : ℝ) + 1 then (1 : ZMod 2) else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b = a
    · subst hb
      rw [arcSum_self_eq_zero, if_neg hma.symm, add_zero, Finset.range_zero, Finset.sum_empty,
        Finset.sum_eq_zero fun j hj => if_neg (hown j (Finset.mem_range.1 hj))]
    · rw [harc b hb, Finset.sum_range_add]
      by_cases h : b = m <;> simp [h]
  rw [sideCount_eq, hface, Finset.sum_eq_single l (fun k _ hk => by simp [hl k hk]) (by simp),
    hsquare]
  abel

/-- The level at a corner. -/
theorem cornerLevel_cornerPoint (x : τ × Fin 10 → ℕ) (t : τ) (b i : Fin 4) :
    cornerLevel x t b (cornerPoint i) = edgeGaps x t b i := by
  simp [cornerLevel, cornerPoint, Pi.single_apply]

open Classical in
/-- The square level at a corner. -/
theorem squareLevel_cornerPoint (x : τ × Fin 10 → ℕ) (t : τ) (l : Fin 3) (i : Fin 4) :
    squareLevel x t l (cornerPoint i) =
      if IsNearSide l i then -(triangles x t i : ℝ)
      else triangles x t i + squares x t l + 1 := by
  rw [squareLevel, Finset.sum_eq_single i (fun b _ hb => by simp [cornerPoint, hb]) (by simp)]
  simp [cornerPoint]

/-- The corners beside a disc: of lower level at one and of higher level at the others. -/
theorem cornerLevel_lt_iff (hx : IsFlatCoordinates g x) {b i : Fin 4} {j : ℕ}
    (hj : j < triangles x t b) :
    (cornerLevel x t b (cornerPoint i) < j + 1 ↔ b = i) ∧
      cornerLevel x t b (cornerPoint i) ≠ j + 1 := by
  rw [cornerLevel_cornerPoint]
  rcases eq_or_ne b i with rfl | hbi
  · rw [edgeGaps_self, Nat.cast_zero]
    exact ⟨iff_of_true (by positivity) rfl, (by positivity : (0 : ℝ) < j + 1).ne⟩
  · have h : (j : ℝ) + 1 < edgeGaps x t b i := by
      rw [hx.edgeGaps_eq hbi]
      exact_mod_cast (by omega)
    exact ⟨iff_of_false h.not_gt hbi, h.ne'⟩

/-- The corners beside a square. -/
theorem squareLevel_lt_iff {l : Fin 3} {i : Fin 4} {j : ℕ} (hj : j < squares x t l) :
    (squareLevel x t l (cornerPoint i) < j + 1 ↔ IsNearSide l i) ∧
      squareLevel x t l (cornerPoint i) ≠ j + 1 := by
  classical
  rw [squareLevel_cornerPoint]
  by_cases h : IsNearSide l i
  · rw [if_pos h]
    have h' : -(triangles x t i : ℝ) < j + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ triangles x t i),
        (Nat.cast_nonneg _ : (0 : ℝ) ≤ j)]
    exact ⟨iff_of_true h' h, h'.ne⟩
  · rw [if_neg h]
    have h' : (j : ℝ) + 1 < triangles x t i + squares x t l + 1 := by
      exact_mod_cast (by omega)
    exact ⟨iff_of_false h'.not_gt h, h'.ne'⟩

/-- A corner is no point of a disc. -/
theorem cornerPoint_notMem_flatBand (hx : IsFlatCoordinates g x) (t : τ) (i : Fin 4) :
    cornerPoint i ∉ flatBand x t {0} := by
  rintro ⟨⟨k, hk7⟩, j, hj, h⟩
  rw [mem_singleton_iff, sub_eq_zero] at h
  by_cases hk : k < 4
  · simp only [discLevel, dif_pos hk] at h
    exact (cornerLevel_lt_iff hx (b := ⟨k, hk⟩) (i := i) (j := j) hj).2 h
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    simp only [discLevel, dif_neg hk, Nat.add_sub_cancel] at h
    exact (squareLevel_lt_iff (l := l) (i := i) (j := j) hj).2 h

open Classical in
/-- The count at a corner. -/
theorem sideCount_cornerPoint (hx : IsFlatCoordinates g x) (t : τ) (i : Fin 4) :
    sideCount x t (cornerPoint i) =
      triangles x t i + ∑ l, if IsNearSide l i then (squares x t l : ZMod 2) else 0 := by
  rw [sideCount_eq]
  congr 1
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_congr rfl fun j hj =>
        if_pos ((cornerLevel_lt_iff hx (Finset.mem_range.1 hj)).1.2 rfl)]
      simp
    · exact fun b _ hb => Finset.sum_eq_zero fun j hj =>
        if_neg fun h => hb ((cornerLevel_lt_iff hx (Finset.mem_range.1 hj)).1.1 h)
    · simp
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_congr rfl fun j hj =>
      if_congr (squareLevel_lt_iff (Finset.mem_range.1 hj)).1 rfl rfl]
    split_ifs <;> simp

/-- The colour of a point of a tetrahedron. -/
def pointColour (x : τ × Fin 10 → ℕ) (u : τ → Fin 4 → ZMod 2)
    (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : ZMod 2 :=
  u p.1 0 + sideCount x p.1 (cornerPoint 0) + sideCount x p.1 p.2

variable {u : τ → Fin 4 → ZMod 2}

/-- At a corner it is the colour of the corner. -/
theorem pointColour_cornerPoint (hx : IsFlatCoordinates g x) (hu : IsVertexColour g x u)
    (t : τ) (i : Fin 4) : pointColour x u ⟨t, cornerPoint i⟩ = u t i := by
  classical
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [pointColour]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hedge := hu.edge ⟨(t, 0, i), hi.symm⟩
  have hgaps := hx.edgeGaps_eq (t := t) hi.symm
  rw [edgeGaps, dif_neg hi.symm] at hgaps
  have hcount : (edgeCount x (⟨(t, 0, i), hi.symm⟩ : OrientedEdge τ) : ZMod 2) =
      sideCount x t (cornerPoint 0) + sideCount x t (cornerPoint i) := by
    have h : edgeCount x (⟨(t, 0, i), hi.symm⟩ : OrientedEdge τ) = triangles x t 0 +
        triangles x t i + ∑ k : Fin 3,
          if IsNearSide k 0 ↔ IsNearSide k i then 0 else squares x t k := by omega
    rw [h, sideCount_cornerPoint hx, sideCount_cornerPoint hx, add_add_add_comm,
      ← Finset.sum_add_distrib]
    push_cast
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ => ?_)
    by_cases h0 : IsNearSide k 0 <;> by_cases h1 : IsNearSide k i <;>
      simp [h0, h1, CharTwo.add_self_eq_zero]
  simp only [pointColour]
  rw [add_assoc, ← hcount, ← hedge]
  simp only
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **Glued points off the surface have one colour.** -/
theorem pointColour_glued (hx : IsFlatCoordinates g x) (hu : IsVertexColour g x u) {a : Fin 4}
    {z : stdSimplex ℝ (Fin 4)} (hz : (z : Fin 4 → ℝ) a = 0) (hband : z ∉ flatBand x t {0}) :
    pointColour x u ⟨(g.partner (t, a)).1, permPoint (g.vertexMap (t, a)) z⟩ =
      pointColour x u ⟨t, z⟩ := by
  classical
  set σ := g.vertexMap (t, a) with hσ
  set t' := (g.partner (t, a)).1
  set a' := (g.partner (t, a)).2
  have hσa : σ a = a' := g.vertexMap_self (t, a)
  have hcount : ∀ w : stdSimplex ℝ (Fin 4), (w : Fin 4 → ℝ) a = 0 →
      faceCount x t' a' (permPoint σ w) = faceCount x t a w := fun w hw => by
    rw [faceCount, faceCount, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases eq_or_ne b a with rfl | hb
    · rw [hσa, arcSum_self_eq_zero, arcSum_self_eq_zero]
      simp
    · rw [show arcSum x (t', a') (σ b) = arcSum x (t, a) b from (hx.matching (t, a) b).symm,
        hx.cornerLevel_glued hb hw fun c => permPoint_apply σ w c]
  obtain ⟨ε, hε⟩ := exists_sideCount_face hx t a
  obtain ⟨ε', hε'⟩ := exists_sideCount_face hx t' a'
  obtain ⟨c, hca⟩ : ∃ c : Fin 4, c ≠ a := exists_ne a
  have hzero : ∀ w : stdSimplex ℝ (Fin 4), (w : Fin 4 → ℝ) a = 0 →
      (permPoint σ w : Fin 4 → ℝ) a' = 0 := fun w hw => by
    rw [← hσa, permPoint_apply, hw]
  have hc : (cornerPoint c : Fin 4 → ℝ) a = 0 := by simp [cornerPoint, hca.symm]
  have hperm : permPoint σ (cornerPoint c) = cornerPoint (σ c) := by
    apply Subtype.ext
    funext d
    show (cornerPoint c : Fin 4 → ℝ) (σ.symm d) = (cornerPoint (σ c) : Fin 4 → ℝ) d
    simp [cornerPoint, Pi.single_apply, Equiv.symm_apply_eq]
  have hoff : ∀ w : stdSimplex ℝ (Fin 4), (w : Fin 4 → ℝ) a = 0 → w ∉ flatBand x t {0} →
      permPoint σ w ∉ flatBand x t' {0} := fun w hw hwb h =>
    hwb ((hx.mem_flatBand_glued (by simp) (by simp) hw).1 h)
  have key : ∀ w : stdSimplex ℝ (Fin 4), (w : Fin 4 → ℝ) a = 0 → w ∉ flatBand x t {0} →
      pointColour x u ⟨t', permPoint σ w⟩ + pointColour x u ⟨t, w⟩ =
        u t' 0 + sideCount x t' (cornerPoint 0) + ε' +
          (u t 0 + sideCount x t (cornerPoint 0) + ε) :=
    fun w hw hwb => by
      simp only [pointColour]
      rw [hε w hw hwb, hε' _ (hzero w hw) (hoff w hw hwb), hcount w hw]
      linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero]))
  have h0 := (key z hz hband).trans (key _ hc (cornerPoint_notMem_flatBand hx t c)).symm
  rw [hperm, pointColour_cornerPoint hx hu, pointColour_cornerPoint hx hu,
    hu.glue (t, a) c hca, CharTwo.add_self_eq_zero] at h0
  exact CharTwo.add_eq_zero.1 h0

/-- In a tetrahedron the colour is locally constant off the discs. -/
theorem eventually_pointColour {z : stdSimplex ℝ (Fin 4)} (hband : z ∉ flatBand x t {0}) :
    ∀ᶠ z' in 𝓝 z, pointColour x u ⟨t, z'⟩ = pointColour x u ⟨t, z⟩ := by
  classical
  have h : ∀ p : Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num))),
      ∀ᶠ z' : stdSimplex ℝ (Fin 4) in 𝓝 z, (discLevel x t p.1 z' < (p.2 : ℕ) + 1 ↔
        discLevel x t p.1 z < (p.2 : ℕ) + 1) := fun p => by
    rcases lt_trichotomy (discLevel x t p.1 z) ((p.2 : ℕ) + 1) with h | h | h
    · filter_upwards [(continuous_discLevel x t p.1).continuousAt.eventually_lt
        continuousAt_const h] with z' hz' using iff_of_true hz' h
    · exact absurd ⟨p.1, p.2, p.2.2, sub_eq_zero.2 h⟩ hband
    · filter_upwards [continuousAt_const.eventually_lt
        (continuous_discLevel x t p.1).continuousAt h] with z' hz'
        using iff_of_false hz'.not_gt h.not_gt
  filter_upwards [eventually_all.2 h] with z' hz'
  refine congrArg (u t 0 + sideCount x t (cornerPoint 0) + ·)
    (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => ?_)
  exact if_congr (hz' ⟨k, j, Finset.mem_range.1 hj⟩) rfl rfl

/-- The levels are affine along segments. -/
theorem discLevel_segPoint (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7)
    (z : stdSimplex ℝ (Fin 4)) (v : Fin 4) (r : unitInterval) :
    discLevel x t k (segPoint z (cornerPoint v) r) =
      (1 - (r : ℝ)) * discLevel x t k z + r * discLevel x t k (cornerPoint v) := by
  have h : ∀ c : Fin 4 → ℝ, ∑ b, (segPoint z (cornerPoint v) r : Fin 4 → ℝ) b * c b =
      (1 - (r : ℝ)) * ∑ b, (z : Fin 4 → ℝ) b * c b +
        r * ∑ b, (cornerPoint v : Fin 4 → ℝ) b * c b := fun c => by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    show ((1 - (r : ℝ)) * (z : Fin 4 → ℝ) b + r * (cornerPoint v : Fin 4 → ℝ) b) * c b = _
    ring
  simp only [discLevel]
  split_ifs
  · exact h _
  · exact h _

/-- Every disc has a corner on each side. -/
theorem exists_cornerPoint_side (hx : IsFlatCoordinates g x) {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) :
    ∃ v w, discLevel x t k (cornerPoint v) < j + 1 ∧
      (j : ℝ) + 1 < discLevel x t k (cornerPoint w) := by
  obtain ⟨k, hk7⟩ := k
  by_cases hk : k < 4
  · simp only [discLevel, dif_pos hk]
    obtain ⟨w, hw⟩ : ∃ w : Fin 4, w ≠ ⟨k, hk⟩ := exists_ne _
    have h := cornerLevel_lt_iff hx (b := ⟨k, hk⟩) (i := w) (j := j) hj
    exact ⟨⟨k, hk⟩, w, (cornerLevel_lt_iff hx (b := ⟨k, hk⟩) (j := j) hj).1.2 rfl,
      lt_of_le_of_ne (not_lt.1 fun e => hw (h.1.1 e).symm) h.2.symm⟩
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    simp only [discLevel, dif_neg hk, Nat.add_sub_cancel]
    obtain ⟨v, hv, w, hw⟩ := (by decide : ∀ l : Fin 3, ∃ v, IsNearSide l v ∧
      ∃ w, ¬ IsNearSide l w) l
    have h := squareLevel_lt_iff (l := l) (i := w) (j := j) hj
    exact ⟨v, w, (squareLevel_lt_iff (l := l) (j := j) hj).1.2 hv,
      lt_of_le_of_ne (not_lt.1 fun e => hw (h.1.1 e)) h.2.symm⟩

open Classical in
/-- **Near a point of a disc both colours occur.** -/
theorem frequently_pointColour (hx : IsFlatCoordinates g x) {z : stdSimplex ℝ (Fin 4)}
    (hband : z ∈ flatBand x t {0}) (c : ZMod 2) :
    ∃ᶠ z' in 𝓝 z, z' ∉ flatBand x t {0} ∧ pointColour x u ⟨t, z'⟩ = c := by
  obtain ⟨k, j, hj, hkj⟩ := hband
  rw [mem_singleton_iff, sub_eq_zero] at hkj
  obtain ⟨v, w, hv, hw⟩ := exists_cornerPoint_side hx hj
  let d₀ : Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num))) := ⟨k, j, hj⟩
  let I : stdSimplex ℝ (Fin 4) → (Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))) → ZMod 2 :=
    fun z' p => if discLevel x t p.1 z' < (p.2 : ℕ) + 1 then 1 else 0
  have hsum : ∀ z' : stdSimplex ℝ (Fin 4), sideCount x t z' = ∑ p, I z' p := fun z' => by
    rw [sideCount, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun k _ =>
      (Fin.sum_univ_eq_sum_range (fun j => if discLevel x t k z' < (j : ℕ) + 1 then (1 : ZMod 2)
        else 0) _).symm
  have hother : ∀ᶠ z' : stdSimplex ℝ (Fin 4) in 𝓝 z, ∀ p, p ≠ d₀ →
      (discLevel x t p.1 z' ≠ (p.2 : ℕ) + 1 ∧ I z' p = I z p) := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : p = d₀
    · exact Eventually.of_forall fun _ h => absurd hp h
    have hne : discLevel x t p.1 z ≠ (p.2 : ℕ) + 1 := fun e => hp (by
      obtain ⟨k', j', hj'⟩ := p
      obtain ⟨rfl, h2⟩ := hx.eq_of_near hj' hj (y := z) (by simp [e]) (by simp [hkj])
      obtain rfl : j' = j := h2
      rfl)
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [(continuous_discLevel x t p.1).continuousAt.eventually_lt
        continuousAt_const h] with z' hz' _ using ⟨hz'.ne, by simp [I, hz', h]⟩
    · filter_upwards [continuousAt_const.eventually_lt
        (continuous_discLevel x t p.1).continuousAt h] with z' hz' _
        using ⟨hz'.ne', by simp [I, hz'.not_gt, h.not_gt]⟩
  -- the two corners give the two colours
  set rest := u t 0 + sideCount x t (cornerPoint 0) + ∑ p ∈ Finset.univ.erase d₀, I z p with hrest
  obtain ⟨e, he, hside⟩ : ∃ e, discLevel x t k (cornerPoint e) ≠ j + 1 ∧
      rest + (if discLevel x t k (cornerPoint e) < j + 1 then 1 else 0) = c := by
    by_cases h : rest = c
    · exact ⟨w, hw.ne', by rw [if_neg hw.not_gt, add_zero, h]⟩
    · refine ⟨v, hv.ne, ?_⟩
      rw [if_pos hv]
      exact (by decide : ∀ a b : ZMod 2, a ≠ b → a + 1 = b) _ _ h
  rw [Filter.frequently_iff]
  intro U hU
  have hcont : Tendsto (fun r => segPoint z (cornerPoint e) r) (𝓝[>] (0 : unitInterval))
      (𝓝 z) := by
    have h := ((continuous_segPoint.comp
        ((continuous_const (y := (z, cornerPoint e))).prodMk continuous_id) :
      Continuous fun r => segPoint z (cornerPoint e) r).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : unitInterval)))
    simpa [Function.comp_def, segPoint_zero] using h
  have : (𝓝[>] (0 : unitInterval)).NeBot :=
    nhdsGT_neBot_of_exists_gt ⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩
  obtain ⟨r, ⟨hrU, hro⟩, hr⟩ :=
    ((hcont.eventually (Filter.Eventually.and hU hother)).and self_mem_nhdsWithin).exists
  have hr0 : (0 : ℝ) < r := hr
  refine ⟨_, hrU, ?_, ?_⟩
  · rintro ⟨k', j', hj', h'⟩
    rw [mem_singleton_iff, sub_eq_zero] at h'
    by_cases hp : (⟨k', j', hj'⟩ : Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))) = d₀
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj hp
      obtain rfl : j' = j := congrArg Fin.val (eq_of_heq h2)
      rw [discLevel_segPoint, hkj] at h'
      exact he (mul_left_cancel₀ hr0.ne' (by linear_combination h'))
    · exact (hro _ hp).1 h'
  · show u t 0 + sideCount x t (cornerPoint 0) + sideCount x t (segPoint z (cornerPoint e) r) = c
    rw [hsum (segPoint z (cornerPoint e) r), ← Finset.add_sum_erase _ _ (Finset.mem_univ d₀),
      Finset.sum_congr rfl fun p hp => (hro p (Finset.ne_of_mem_erase hp)).2, ← hside, hrest,
      add_comm (I _ d₀), ← add_assoc]
    congr 1
    refine if_congr ?_ rfl rfl
    show discLevel x t k _ < (j : ℕ) + 1 ↔ _
    rw [discLevel_segPoint, hkj]
    constructor <;> intro h <;> nlinarith

/-- **The colour of the complement of a flat surface**: locally constant off the surface, equal
to the given colours at the corners, and of both values near each point of the surface. -/
theorem exists_complementColour (hx : IsFlatCoordinates g x) (hu : IsVertexColour g x u) :
    ∃ col : g.space → ZMod 2,
      (∀ c, IsOpen {q | q ∉ flatSurface x g ∧ col q = c}) ∧
      (∀ t i, toSpace g t (cornerPoint i) ∉ flatSurface x g ∧
        col (toSpace g t (cornerPoint i)) = u t i) ∧
      ∀ c, flatSurface x g ⊆ closure {q | q ∉ flatSurface x g ∧ col q = c} := by
  classical
  let raw : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → ZMod 2 := fun p =>
    if p.2 ∈ flatBand x p.1 {0} then 0 else pointColour x u p
  have hglue : ∀ p q, g.Glued p q → raw p = raw q := by
    rintro ⟨t, z⟩ ⟨t', z'⟩ h
    obtain ⟨a, ha, rfl, rfl⟩ := (g.glued_iff _ _).1 h
    have hiff := hx.mem_flatBand_glued (R := {0}) (by simp) (by simp) (t := t) ha
    by_cases hb : z ∈ flatBand x t {0}
    · simp only [raw, if_pos hb, if_pos (hiff.2 hb)]
    · simp only [raw, if_neg hb, if_neg fun h => hb (hiff.1 h),
        pointColour_glued hx hu ha hb]
  have hmem : ∀ t (z : stdSimplex ℝ (Fin 4)),
      toSpace g t z ∈ flatSurface x g ↔ z ∈ flatBand x t {0} := fun t z =>
    Set.ext_iff.1 (hx.tetrahedronPart_flatSurface t) z
  refine ⟨Quot.lift raw hglue, fun c => ?_, fun t i => ?_, fun c q hq => ?_⟩
  · rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
    intro t
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hzc⟩
    have hzb : z ∉ flatBand x t {0} := fun h => hz ((hmem t z).2 h)
    have hclosed : IsClosed (flatBand x t ({0} : Set ℝ)) := by
      rw [flatBand_singleton]
      refine isClosed_iUnion_of_finite fun k => (Set.finite_Iio _).isClosed_biUnion fun j _ => ?_
      have : flatPiece x t k j = {y : stdSimplex ℝ (Fin 4) | discLevel x t k y = j + 1} :=
        Set.ext fun y => mem_flatPiece_iff
      rw [this]
      exact isClosed_eq (continuous_discLevel x t k) continuous_const
    filter_upwards [eventually_pointColour (u := u) hzb, hclosed.isOpen_compl.mem_nhds hzb]
      with z' h1 h2
    refine ⟨fun h => h2 ((hmem t z').1 h), ?_⟩
    show raw ⟨t, z'⟩ = c
    rw [← hzc]
    show raw ⟨t, z'⟩ = raw ⟨t, z⟩
    simp only [raw, if_neg hzb, if_neg (show z' ∉ flatBand x t {0} from h2), h1]
  · refine ⟨fun h => cornerPoint_notMem_flatBand hx t i ((hmem t _).1 h), ?_⟩
    show raw ⟨t, cornerPoint i⟩ = _
    simp only [raw, if_neg (cornerPoint_notMem_flatBand hx t i), pointColour_cornerPoint hx hu]
  · induction q using Quot.ind with
    | mk p =>
      obtain ⟨t, z⟩ := p
      rw [mem_closure_iff_nhds]
      intro U hU
      have hcont : Continuous fun z' => toSpace g t z' :=
        continuous_quot_mk.comp continuous_sigmaMk
      obtain ⟨z', ⟨hb, hc⟩, hU'⟩ := ((frequently_pointColour (u := u) hx ((hmem t z).1 hq)
        c).and_eventually (hcont.continuousAt.eventually_mem hU)).exists
      refine ⟨toSpace g t z', hU', fun h => hb ((hmem t z').1 h), ?_⟩
      show raw ⟨t, z'⟩ = c
      simp only [raw, if_neg hb, hc]

end LowDimensionalTopology.Tower.Carried

end
