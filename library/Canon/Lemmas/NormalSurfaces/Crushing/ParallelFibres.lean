/-
The segments between parallel flat discs.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatFibres
import Canon.Lemmas.NormalSurfaces.Crushing.LevelPoint

/-!
# The segments between parallel discs

The room between two consecutive discs of one type, less their slabs, is fibred by the segments
across the level of the type.  On a face such a segment lies on a ray from the corner of an arc and
runs between two consecutive levels of arcs, so that it is known from the face alone.

## Main results

* `NormalSurfaces.ParallelCell`, `NormalSurfaces.parallelSet`, `NormalSurfaces.parallelBottom`,
  `NormalSurfaces.parallelTop`: the rooms and the two ends; `NormalSurfaces.stripSet`: their traces.
* `NormalSurfaces.IsFlatCoordinates.exists_strip_of_mem_parallelSet` and
  `NormalSurfaces.IsFlatCoordinates.exists_parallelCell_of_mem_stripSet`: the traces on the faces.
* `NormalSurfaces.IsFlatCoordinates.stripEnd_glued`: the traces agree on glued faces.
* `NormalSurfaces.exists_parallelCell`: what is not in a room is central.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {τ : Type}

/-- The values of the level of the arcs at `b` in the face `f` at the corners of this face. -/
def faceWeight (x : τ × Fin 10 → ℕ) (t : τ) (f b c : Fin 4) : ℝ :=
  if c = f then 0 else edgeGaps x t b c

/-- The rooms between consecutive discs of one type. -/
abbrev ParallelCell (x : τ × Fin 10 → ℕ) : Type :=
  Σ t : τ, Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)) - 1)

variable {x : τ × Fin 10 → ℕ} (η : ℝ)

/-- The room, less the slabs about its two discs. -/
def parallelSet (P : ParallelCell x) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | discLevel x P.1 P.2.1 (y : Fin 4 → ℝ) ∈
    Icc ((P.2.2 : ℕ) + 1 + η) ((P.2.2 : ℕ) + 2 - η)}

/-- The end of the segment at the first disc. -/
def parallelBottom (P : ParallelCell x) : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) :=
  discMove x P.1 P.2.1 ((P.2.2 : ℕ) + 1 + η)

/-- The end of the segment at the second disc. -/
def parallelTop (P : ParallelCell x) : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) :=
  discMove x P.1 P.2.1 ((P.2.2 : ℕ) + 2 - η)

variable (x)

/-- The room between the arcs number `i` and `i + 1` at the corner `b` of the face `f`. -/
def stripSet (t : τ) (f b : Fin 4) (i : ℕ) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | (y : Fin 4 → ℝ) f = 0 ∧
    cornerLevel x t b (y : Fin 4 → ℝ) ∈ Icc ((i : ℝ) + 1 + η) ((i : ℝ) + 2 - η)}

/-- The point of level `r` of the ray from `b` through a point of the face `f`. -/
def stripEnd (t : τ) (f b : Fin 4) (r : ℝ) : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) :=
  levelPoint {f, b} (faceWeight x t f b) r

/-- A point beyond the outermost triangles and outside the squares, by `η`. -/
def IsCentralPoint (t : τ) (y : stdSimplex ℝ (Fin 4)) : Prop :=
  (∀ a, (triangles x t a : ℝ) + η ≤ cornerLevel x t a (y : Fin 4 → ℝ)) ∧
    ∀ l, squares x t l ≠ 0 → squareLevel x t l (y : Fin 4 → ℝ) ≤ 1 - η ∨
      (squares x t l : ℝ) + η ≤ squareLevel x t l (y : Fin 4 → ℝ)

variable {x η} {g : TetrahedralGluing τ} {t : τ} {y : stdSimplex ℝ (Fin 4)}

/-- Membership in a room is a condition on the level. -/
theorem mem_parallelSet {P : ParallelCell x} :
    y ∈ parallelSet η P ↔ discLevel x P.1 P.2.1 (y : Fin 4 → ℝ) ∈
      Icc (((P.2.2 : ℕ) : ℝ) + 1 + η) ((P.2.2 : ℕ) + 2 - η) :=
  Iff.rfl

/-- A move across discs is a move to a level. -/
theorem discMove_eq_levelPoint (k : Fin 7) (c : ℝ) :
    discMove x t k c = levelPoint (separatedCorners k) (discWeight x t k) c :=
  rfl

/-- The near corner of a triangle. -/
theorem mem_separatedCorners_triangle : ∀ b c : Fin 4,
    c ∈ separatedCorners (b.castLE (by norm_num)) ↔ c = b := by
  decide

/-- The level of the arcs on their face. -/
theorem sum_faceWeight {f b : Fin 4} (hy : (y : Fin 4 → ℝ) f = 0) :
    ∑ c, (y : Fin 4 → ℝ) c * faceWeight x t f b c = cornerLevel x t b y := by
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases eq_or_ne c f with rfl | hc
  · simp [hy]
  · simp [faceWeight, hc]

/-- The levels of the arcs split the corners of a face. -/
theorem isLevelSplit_face {f b : Fin 4} (hb : b ≠ f) :
    IsLevelSplit {f, b} (faceWeight x t f b) ((arcSum x (t, f) b : ℝ) + 1) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, by positivity⟩
  · rcases Finset.mem_insert.1 hc with rfl | hc'
    · simp [faceWeight]
    · simp [faceWeight, Finset.mem_singleton.1 hc', hb, edgeGaps_self]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rw [faceWeight, if_neg hc.1, edgeGaps, dif_neg (Ne.symm hc.2),
      edgeCount_eq x ⟨(t, b, c), Ne.symm hc.2⟩ hb.symm (Ne.symm hc.1)]
    dsimp only
    push_cast
    linarith [(Nat.cast_nonneg (arcSum x (t, f) c) : (0 : ℝ) ≤ _)]

namespace IsFlatCoordinates

/-- **The levels of two types of disc are not both among those of their discs.** -/
theorem eq_of_discLevel (hx : IsFlatCoordinates g x) {k k' : Fin 7}
    (h0 : 1 / 2 < discLevel x t k y)
    (h1 : discLevel x t k y < x (t, k.castLE (by norm_num)) + 1 / 2)
    (h0' : 1 / 2 < discLevel x t k' y)
    (h1' : discLevel x t k' y < x (t, k'.castLE (by norm_num)) + 1 / 2) :
    k = k' := by
  have hnum : ∀ k : Fin 7, ∀ h : ¬k.val < 4,
      x (t, k.castLE (by norm_num)) = squares x t ⟨k.val - 4, by omega⟩ := fun k h =>
    congrArg x (Prod.ext rfl (Fin.ext (show k.val = k.val - 4 + 4 by omega)))
  wlog hle : k.val < 4 ∨ ¬k'.val < 4 generalizing k k'
  · push Not at hle
    exact (this h0' h1' h0 h1 (Or.inl hle.2)).symm
  by_cases hk : k.val < 4
  · simp only [discLevel, dif_pos hk] at h0 h1
    have e : x (t, k.castLE (by norm_num)) = triangles x t ⟨k.val, hk⟩ := rfl
    rw [e] at h1
    by_cases hk' : k'.val < 4
    · simp only [discLevel, dif_pos hk'] at h0' h1'
      by_contra hne
      have := hx.cornerLevel_add_cornerLevel_ge (t := t)
        (show (⟨k.val, hk⟩ : Fin 4) ≠ ⟨k'.val, hk'⟩ from
          fun e => hne (Fin.ext (Fin.mk.inj_iff.1 e))) y
      have e' : x (t, k'.castLE (by norm_num)) = triangles x t ⟨k'.val, hk'⟩ := rfl
      rw [e'] at h1'
      linarith
    · simp only [discLevel, dif_neg hk', hnum k' hk'] at h0' h1'
      by_cases hn : IsNearSide ⟨k'.val - 4, by omega⟩ ⟨k.val, hk⟩
      · linarith [hx.squareLevel_le (t := t) hn y]
      · linarith [hx.le_squareLevel (t := t) hn y]
  · have hk' := hle.resolve_left hk
    rw [hnum k hk] at h1
    rw [hnum k' hk'] at h1'
    by_contra hne
    have hk0 : squares x t ⟨k.val - 4, by omega⟩ ≠ 0 := fun e => by
      rw [e] at h1
      simp at h1
      linarith
    have := hx.squares_eq_zero hk0 (l := ⟨k'.val - 4, by omega⟩) fun e => hne (Fin.ext (by
      have := Fin.mk.inj_iff.1 e
      omega))
    rw [this] at h1'
    simp at h1'
    linarith

/-- The arcs at the corner paired with the face by squares. -/
theorem arcSum_squareMate (hx : IsFlatCoordinates g x) (l : Fin 3) (f : Fin 4) :
    arcSum x (t, f) (squareMate l f) = triangles x t (squareMate l f) + squares x t l := by
  rw [hx.arcSum_eq (squareMate_ne l f).symm]
  congr 1
  refine (Finset.sum_eq_single l (fun m _ hm => if_neg fun h => hm ?_) (by simp)).trans (if_pos rfl)
  exact (by decide : ∀ (f : Fin 4) (m l : Fin 3), squareMate m f = squareMate l f → m = l) f m l h

/-- On a face the segment of a triangle is a piece of the ray. -/
theorem discMove_triangle_face (hx : IsFlatCoordinates g x) {f b : Fin 4} (hb : b ≠ f)
    (hf : (y : Fin 4 → ℝ) f = 0) {r : ℝ} (h0 : 0 < r) (hr : r ≤ triangles x t b)
    (hy0 : 0 < cornerLevel x t b y) (hy1 : cornerLevel x t b y ≤ triangles x t b) :
    discMove x t (b.castLE (by norm_num)) r y = stripEnd x t f b r y := by
  set k : Fin 7 := b.castLE (by norm_num)
  have hw : ∀ z : stdSimplex ℝ (Fin 4),
      ∑ c, (z : Fin 4 → ℝ) c * discWeight x t k c = cornerLevel x t b z := fun z => by
    rw [← discLevel_eq_sum, discLevel, dif_pos (show k.val < 4 from b.isLt)]
    rfl
  have harc : ((triangles x t b : ℕ) : ℝ) ≤ arcSum x (t, f) b := by
    rw [hx.arcSum_eq hb.symm]
    exact Nat.cast_le.2 (Nat.le_add_right _ _)
  have htri : (x (t, k.castLE (by norm_num)) : ℝ) = triangles x t b := rfl
  have hy : ∑ c, (y : Fin 4 → ℝ) c * discWeight x t k c ∈
      Ioo 0 ((x (t, k.castLE (by norm_num)) : ℝ) + 1) := by
    rw [hw]
    exact ⟨hy0, by linarith⟩
  have hc : r ∈ Ioo 0 ((x (t, k.castLE (by norm_num)) : ℝ) + 1) := ⟨h0, by linarith⟩
  have he : ∀ z, relabelPoint 1 z = z := fun z => stdSimplex.ext (funext fun c => by simp)
  rw [discMove_eq_levelPoint, stripEnd]
  have h := (hx.isLevelSplit t k).relabelPoint_levelPoint (c' := r) 1 hy hc (isLevelSplit_face hb)
    (by rw [he, sum_faceWeight hf]; exact ⟨hy0, by linarith⟩) ⟨h0, by linarith⟩
    (fun i j hi hj hij => ?_) ?_
  · rwa [he, he] at h
  · simp only [Equiv.Perm.coe_one, id_eq] at hi hj ⊢
    have hif : i ≠ f := fun e => hi (e ▸ hf)
    have hjf : j ≠ f := fun e => hj (e ▸ hf)
    simpa [k, mem_separatedCorners_triangle, hif, hjf] using hij
  · rw [he, sum_faceWeight (((hx.isLevelSplit t k).levelPoint_eq_zero_iff hy hc f).2 hf), ← hw,
      (hx.isLevelSplit t k).sum_levelPoint hy hc]

/-- On a face the segment of a square is a piece of a ray, perhaps turned round. -/
theorem discMove_square_face (hx : IsFlatCoordinates g x) {l : Fin 3} {f b : Fin 4}
    (hl : squareMate l f = b) (hf : (y : Fin 4 → ℝ) f = 0) {r : ℝ}
    (h0 : (triangles x t b : ℝ) + 1 ≤ r) (hr : r ≤ triangles x t b + squares x t l)
    (hy0 : (triangles x t b : ℝ) + 1 ≤ cornerLevel x t b y)
    (hy1 : cornerLevel x t b y ≤ triangles x t b + squares x t l) :
    discMove x t ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩
      (if IsNearSide l f then r - triangles x t b else triangles x t b + squares x t l + 1 - r) y =
        stripEnd x t f b r y := by
  have hb : b ≠ f := hl ▸ squareMate_ne l f
  have hne : squares x t l ≠ 0 := fun e => by
    rw [e] at hr
    push_cast at hr
    linarith
  set k : Fin 7 := ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩
  have hk : ¬k.val < 4 := by simp [k]
  have hl' : (⟨k.val - 4, by omega⟩ : Fin 3) = l := Fin.ext (by simp [k])
  have hw : ∀ z : stdSimplex ℝ (Fin 4), (z : Fin 4 → ℝ) f = 0 →
      ∑ c, (z : Fin 4 → ℝ) c * discWeight x t k c =
        if IsNearSide l f then cornerLevel x t b z - triangles x t b
        else triangles x t b + squares x t l + 1 - cornerLevel x t b z := fun z hz => by
    rw [← discLevel_eq_sum, discLevel, dif_neg hk, hl',
      hx.squareLevel_face (fun m hm => hx.squares_eq_zero hne hm) hz (coord_sum z), hl]
  have hmem : ∀ s : ℝ, (triangles x t b : ℝ) + 1 ≤ s → s ≤ triangles x t b + squares x t l →
      (if IsNearSide l f then s - triangles x t b
        else triangles x t b + squares x t l + 1 - s) ∈
          Ioo 0 ((x (t, k.castLE (by norm_num)) : ℝ) + 1) := fun s hs hs' => by
    rw [show x (t, k.castLE (by norm_num)) = squares x t l from rfl]
    constructor <;> split_ifs <;> linarith
  have harc : (arcSum x (t, f) b : ℝ) = triangles x t b + squares x t l := by
    rw [← hl, hx.arcSum_squareMate]
    push_cast
    rfl
  have hy : ∑ c, (y : Fin 4 → ℝ) c * discWeight x t k c ∈
      Ioo 0 ((x (t, k.castLE (by norm_num)) : ℝ) + 1) := by
    rw [hw y hf]
    exact hmem _ hy0 hy1
  have hc := hmem r h0 hr
  have htb : (0 : ℝ) ≤ triangles x t b := Nat.cast_nonneg _
  have he : ∀ z, relabelPoint 1 z = z := fun z => stdSimplex.ext (funext fun c => by simp)
  rw [discMove_eq_levelPoint, stripEnd]
  have h := (hx.isLevelSplit t k).relabelPoint_levelPoint (c' := r) 1 hy hc (isLevelSplit_face hb)
    (by rw [he, sum_faceWeight hf, harc]; exact ⟨by linarith, by linarith⟩)
    (by rw [harc]; exact ⟨by linarith, by linarith⟩) (fun i j hi hj hij => ?_) ?_
  · rwa [he, he] at h
  · simp only [Equiv.Perm.coe_one, id_eq] at hi hj ⊢
    have hif : i ≠ f := fun e => hi (e ▸ hf)
    have hjf : j ≠ f := fun e => hj (e ▸ hf)
    simp only [Finset.mem_insert, Finset.mem_singleton, hif, hjf, false_or] at hij
    rw [show k = ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩ from rfl,
      mem_separatedCorners_square, mem_separatedCorners_square]
    exact (by decide : ∀ (l : Fin 3) (f c d : Fin 4), c ≠ f → d ≠ f →
      (c = squareMate l f ↔ d = squareMate l f) → (IsNearSide l c ↔ IsNearSide l d))
        l f i j hif hjf (hl.symm ▸ hij)
  · have hz := ((hx.isLevelSplit t k).levelPoint_eq_zero_iff hy hc f).2 hf
    have h2 := (hx.isLevelSplit t k).sum_levelPoint hy hc
    rw [hw _ hz] at h2
    rw [he, sum_faceWeight hz]
    split_ifs at h2 ⊢ <;> linarith

variable {P : ParallelCell x}

/-- The levels of a room are inside the range of its type. -/
theorem _root_.NormalSurfaces.levelRange_of_mem_Icc (hη : 0 < η) (P : ParallelCell x) {r : ℝ}
    (hr : r ∈ Icc (((P.2.2 : ℕ) : ℝ) + 1 + η) ((P.2.2 : ℕ) + 2 - η)) :
    r ∈ Ioo 0 ((x (P.1, P.2.1.castLE (by norm_num)) : ℝ) + 1) := by
  have : (((P.2.2 : ℕ) + 2 : ℕ) : ℝ) ≤ x (P.1, P.2.1.castLE (by norm_num)) :=
    Nat.cast_le.2 (by omega)
  push_cast at this
  exact ⟨by linarith [hr.1, (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((P.2.2 : ℕ) : ℝ))], by linarith [hr.2]⟩

/-- A point of a room is inside the range of its type. -/
theorem _root_.NormalSurfaces.levelRange_of_mem_parallelSet (hη : 0 < η)
    (hy : y ∈ parallelSet η P) :
    ∑ c, (y : Fin 4 → ℝ) c * discWeight x P.1 P.2.1 c ∈
      Ioo 0 ((x (P.1, P.2.1.castLE (by norm_num)) : ℝ) + 1) := by
  rw [← discLevel_eq_sum]
  exact levelRange_of_mem_Icc hη P hy

/-- A room is closed. -/
theorem _root_.NormalSurfaces.isClosed_parallelSet (P : ParallelCell x) :
    IsClosed (parallelSet η P) := by
  have hc : Continuous fun y : stdSimplex ℝ (Fin 4) =>
      ∑ c, (y : Fin 4 → ℝ) c * discWeight x P.1 P.2.1 c :=
    continuous_finsetSum _ fun c _ =>
      ((continuous_apply c).comp continuous_subtype_val).mul continuous_const
  simp only [← discLevel_eq_sum] at hc
  exact isClosed_Icc.preimage hc

/-- The ends are continuous on the room. -/
theorem continuousOn_parallelEnds (hx : IsFlatCoordinates g x) (hη : 0 < η) (hη' : η < 1 / 2)
    (P : ParallelCell x) : ContinuousOn (parallelBottom η P) (parallelSet η P) ∧
      ContinuousOn (parallelTop η P) (parallelSet η P) :=
  ⟨((hx.isLevelSplit _ _).continuousOn_levelPoint
      (levelRange_of_mem_Icc hη P ⟨le_rfl, by linarith⟩)).mono fun _ =>
          levelRange_of_mem_parallelSet hη,
    ((hx.isLevelSplit _ _).continuousOn_levelPoint
      (levelRange_of_mem_Icc hη P ⟨by linarith, le_rfl⟩)).mono fun _ =>
          levelRange_of_mem_parallelSet hη⟩

/-- The ends differ. -/
theorem parallelBottom_ne (hx : IsFlatCoordinates g x) (hη : 0 < η) (hη' : η < 1 / 2)
    (hy : y ∈ parallelSet η P) : parallelBottom η P y ≠ parallelTop η P y :=
  (hx.isLevelSplit _ _).levelPoint_ne (levelRange_of_mem_parallelSet hη hy)
    (levelRange_of_mem_Icc hη P ⟨le_rfl, by linarith⟩)
    (levelRange_of_mem_Icc hη P ⟨by linarith, le_rfl⟩) (by linarith)

/-- A point lies on its segment. -/
theorem exists_eq_segPoint_parallel (hx : IsFlatCoordinates g x) (hη : 0 < η) (hη' : η < 1 / 2)
    (hy : y ∈ parallelSet η P) :
    ∃ s, y = segPoint (parallelBottom η P y) (parallelTop η P y) s := by
  have hs := levelRange_of_mem_parallelSet hη hy
  have h2 : (0 : ℝ) < 1 - 2 * η := by linarith
  refine ⟨⟨(discLevel x P.1 P.2.1 y - ((P.2.2 : ℕ) + 1 + η)) / (1 - 2 * η),
    div_nonneg (by linarith [hy.1]) h2.le, by rw [div_le_one h2]; linarith [hy.2]⟩, ?_⟩
  rw [parallelBottom, parallelTop, discMove_eq_levelPoint, discMove_eq_levelPoint,
    (hx.isLevelSplit _ _).segPoint_levelPoint hs
    (levelRange_of_mem_Icc hη P ⟨le_rfl, by linarith⟩)
    (levelRange_of_mem_Icc hη P ⟨by linarith, le_rfl⟩)]
  conv_lhs => rw [← (hx.isLevelSplit _ _).levelPoint_self hs]
  congr 1
  rw [← discLevel_eq_sum]
  linear_combination -(div_mul_cancel₀ (discLevel x P.1 P.2.1 y - ((P.2.2 : ℕ) + 1 + η)) h2.ne')

/-- The segment lies in the room, all its points have the same ends and the same zeros. -/
theorem segPoint_parallel (hx : IsFlatCoordinates g x) (hη : 0 < η) (hη' : η < 1 / 2)
    (hy : y ∈ parallelSet η P) (s : unitInterval) :
    segPoint (parallelBottom η P y) (parallelTop η P y) s ∈ parallelSet η P ∧
      parallelBottom η P (segPoint (parallelBottom η P y) (parallelTop η P y) s) =
        parallelBottom η P y ∧
      parallelTop η P (segPoint (parallelBottom η P y) (parallelTop η P y) s) =
        parallelTop η P y ∧
      ∀ c, (segPoint (parallelBottom η P y) (parallelTop η P y) s : Fin 4 → ℝ) c = 0 ↔
        (y : Fin 4 → ℝ) c = 0 := by
  have hG := hx.isLevelSplit P.1 P.2.1
  have hs := levelRange_of_mem_parallelSet hη hy
  have h0 := levelRange_of_mem_Icc hη P ⟨le_rfl, by linarith⟩
  have h1 := levelRange_of_mem_Icc hη P ⟨by linarith, le_rfl⟩
  simp only [parallelBottom, parallelTop, discMove_eq_levelPoint]
  rw [hG.segPoint_levelPoint hs h0 h1]
  set r : ℝ := (1 - (s : ℝ)) * ((P.2.2 : ℕ) + 1 + η) + s * ((P.2.2 : ℕ) + 2 - η)
  have hr : r ∈ Icc (((P.2.2 : ℕ) : ℝ) + 1 + η) ((P.2.2 : ℕ) + 2 - η) := by
    constructor <;> nlinarith [s.2.1, s.2.2]
  have hsr := levelRange_of_mem_Icc hη P hr
  refine ⟨?_, hG.levelPoint_levelPoint hs h0 hsr, hG.levelPoint_levelPoint hs h1 hsr,
    hG.levelPoint_eq_zero_iff hs hsr⟩
  rw [mem_parallelSet]
  rwa [discLevel_eq_sum, hG.sum_levelPoint hs hsr]

/-- **The rooms are disjoint.** -/
theorem eq_of_mem_parallelSet (hx : IsFlatCoordinates g x) (hη : 0 < η) {P' : ParallelCell x}
    (ht : P.1 = P'.1) (hy : y ∈ parallelSet η P) (hy' : y ∈ parallelSet η P') : P = P' := by
  obtain ⟨t, k, j⟩ := P
  obtain ⟨t', k', j'⟩ := P'
  obtain rfl : t = t' := ht
  have hb : ∀ {k : Fin 7} (j : Fin (x (t, k.castLE (by norm_num)) - 1)),
      y ∈ parallelSet η (⟨t, k, j⟩ : ParallelCell x) →
        1 / 2 < discLevel x t k y ∧
          discLevel x t k y < x (t, k.castLE (by norm_num)) + 1 / 2 := by
    intro k j h
    have : (((j : ℕ) + 2 : ℕ) : ℝ) ≤ x (t, k.castLE (by norm_num)) := Nat.cast_le.2 (by omega)
    push_cast at this
    exact ⟨by linarith [h.1, (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((j : ℕ) : ℝ))], by linarith [h.2]⟩
  obtain rfl := hx.eq_of_discLevel (hb j hy).1 (hb j hy).2 (hb j' hy').1 (hb j' hy').2
  obtain rfl : j = j' := by
    refine Fin.ext ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    all_goals
      have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt h)
      push_cast at this
      linarith [hy.1, hy.2, hy'.1, hy'.2]
  rfl

/-- **The trace of a room on a face** is the room between two arcs, with the same segments. -/
theorem exists_strip_of_mem_parallelSet (hx : IsFlatCoordinates g x) (hη : 0 < η)
    (hη' : η < 1 / 2) (hy : y ∈ parallelSet η P) {f : Fin 4} (hf : (y : Fin 4 → ℝ) f = 0) :
    ∃ b i, b ≠ f ∧ i + 2 ≤ arcSum x (P.1, f) b ∧ i + 1 ≠ triangles x P.1 b ∧
      y ∈ stripSet x η P.1 f b i ∧
      ((parallelBottom η P y = stripEnd x P.1 f b (i + 1 + η) y ∧
          parallelTop η P y = stripEnd x P.1 f b (i + 2 - η) y) ∨
        (parallelBottom η P y = stripEnd x P.1 f b (i + 2 - η) y ∧
          parallelTop η P y = stripEnd x P.1 f b (i + 1 + η) y)) := by
  obtain ⟨t, ⟨k, hk7⟩, j, hj⟩ := P
  dsimp only at hj ⊢
  have h1 := hy.1
  have h2 := hy.2
  simp only at h1 h2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  by_cases hk : k < 4
  · obtain ⟨b, rfl⟩ : ∃ b : Fin 4, b.val = k := ⟨⟨k, hk⟩, rfl⟩
    simp only [discLevel, dif_pos hk, Fin.eta] at h1 h2
    have hjt : ((j + 2 : ℕ) : ℝ) ≤ triangles x t b := Nat.cast_le.2 (by
      have : j < triangles x t b - 1 := hj
      omega)
    push_cast at hjt
    have hb : b ≠ f := by
      rintro rfl
      linarith [hx.lt_cornerLevel_of_face (t := t) hf]
    refine ⟨b, j, hb, ?_, ?_, ⟨hf, h1, h2⟩, Or.inl ⟨?_, ?_⟩⟩
    · rw [hx.arcSum_eq hb.symm]
      have : j < triangles x t b - 1 := hj
      omega
    · have : j < triangles x t b - 1 := hj
      omega
    all_goals
      exact hx.discMove_triangle_face hb hf (by linarith) (by linarith) (by linarith)
        (by linarith)
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    simp only [discLevel, dif_neg hk, Nat.add_sub_cancel, Fin.eta] at h1 h2
    have hjl : j < squares x t l - 1 := hj
    have hjl' : ((j + 2 : ℕ) : ℝ) ≤ squares x t l := Nat.cast_le.2 (by omega)
    push_cast at hjl'
    have hne : squares x t l ≠ 0 := by omega
    have harc := hx.arcSum_squareMate (t := t) l f
    rw [hx.squareLevel_face (fun m hm => hx.squares_eq_zero hne hm) hf (coord_sum y)] at h1 h2
    obtain ⟨b, hl⟩ : ∃ b, squareMate l f = b := ⟨_, rfl⟩
    rw [hl] at h1 h2 harc
    by_cases hn : IsNearSide l f
    · rw [if_pos hn] at h1 h2
      refine ⟨b, triangles x t b + j, hl ▸ squareMate_ne l f, by omega, by omega,
        ⟨hf, by push_cast; linarith, by push_cast; linarith⟩, Or.inl ⟨?_, ?_⟩⟩
      all_goals
        rw [← hx.discMove_square_face hl hf (by push_cast; linarith) (by push_cast; linarith)
          (by linarith) (by linarith), if_pos hn]
        simp only [parallelBottom, parallelTop]
        congr 1
        push_cast
        ring
    · rw [if_neg hn] at h1 h2
      have hi : (((squares x t l - 2 - j : ℕ)) : ℝ) = squares x t l - 2 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp
      refine ⟨b, triangles x t b + (squares x t l - 2 - j), hl ▸ squareMate_ne l f, by omega,
        by omega, ⟨hf, by push_cast [hi]; linarith, by push_cast [hi]; linarith⟩,
        Or.inr ⟨?_, ?_⟩⟩
      all_goals
        rw [← hx.discMove_square_face hl hf (by push_cast [hi]; linarith)
          (by push_cast [hi]; linarith) (by linarith) (by linarith), if_neg hn]
        simp only [parallelBottom, parallelTop]
        congr 1
        push_cast [hi]
        ring

/-- **Every room between two arcs, save the one between triangles and squares, is such a
trace.** -/
theorem exists_parallelCell_of_mem_stripSet (hx : IsFlatCoordinates g x) (hη : 0 < η)
    (hη' : η < 1 / 2) {f b : Fin 4} {i : ℕ} (hb : b ≠ f) (hi : i + 2 ≤ arcSum x (t, f) b)
    (hit : i + 1 ≠ triangles x t b) (hy : y ∈ stripSet x η t f b i) :
    ∃ P : ParallelCell x, P.1 = t ∧ y ∈ parallelSet η P ∧
      ((parallelBottom η P y = stripEnd x t f b (i + 1 + η) y ∧
          parallelTop η P y = stripEnd x t f b (i + 2 - η) y) ∨
        (parallelBottom η P y = stripEnd x t f b (i + 2 - η) y ∧
          parallelTop η P y = stripEnd x t f b (i + 1 + η) y)) := by
  obtain ⟨hf, h1, h2⟩ := hy
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  by_cases hlt : i + 2 ≤ triangles x t b
  · have hlt' : ((i + 2 : ℕ) : ℝ) ≤ triangles x t b := Nat.cast_le.2 hlt
    push_cast at hlt'
    refine ⟨⟨t, b.castLE (by norm_num), ⟨i, show i < triangles x t b - 1 by omega⟩⟩, rfl, ?_,
      Or.inl ⟨?_, ?_⟩⟩
    · rw [mem_parallelSet, discLevel, dif_pos (show (b.castLE _ : Fin 7).val < 4 from b.isLt)]
      exact ⟨h1, h2⟩
    all_goals
      exact hx.discMove_triangle_face hb hf (by linarith) (by linarith) (by linarith)
        (by linarith)
  · obtain ⟨l, hl⟩ : ∃ l, squareMate l f = b :=
      (by decide : ∀ f b : Fin 4, b ≠ f → ∃ l, squareMate l f = b) f b hb
    have harc := hx.arcSum_squareMate (t := t) l f
    rw [hl] at harc
    obtain ⟨m, rfl⟩ : ∃ m, i = triangles x t b + m := ⟨i - triangles x t b, by omega⟩
    have hm : m + 2 ≤ squares x t l := by omega
    have hm' : ((m + 2 : ℕ) : ℝ) ≤ squares x t l := Nat.cast_le.2 hm
    push_cast at hm' h1 h2
    have hne : squares x t l ≠ 0 := by omega
    have hlev := hx.squareLevel_face (k := l) (fun n hn => hx.squares_eq_zero hne hn) hf
      (coord_sum y)
    rw [hl] at hlev
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    by_cases hn : IsNearSide l f
    · rw [if_pos hn] at hlev
      refine ⟨⟨t, ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩,
        ⟨m, show m < squares x t l - 1 by omega⟩⟩, rfl, ?_, Or.inl ⟨?_, ?_⟩⟩
      · simp only [mem_parallelSet, discLevel, show ¬l.val + 4 < 4 by omega, dif_neg, not_false_iff,
          Nat.add_sub_cancel, Fin.eta, hlev, mem_Icc]
        constructor <;> linarith
      all_goals
        rw [← hx.discMove_square_face hl hf (by push_cast; linarith) (by push_cast; linarith)
          (by linarith) (by linarith), if_pos hn]
        simp only [parallelBottom, parallelTop]
        congr 1
        push_cast
        ring
    · rw [if_neg hn] at hlev
      have hj : (((squares x t l - 2 - m : ℕ)) : ℝ) = squares x t l - 2 - m := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp
      refine ⟨⟨t, ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩,
        ⟨squares x t l - 2 - m, show squares x t l - 2 - m < squares x t l - 1 by omega⟩⟩,
        rfl, ?_, Or.inr ⟨?_, ?_⟩⟩
      · simp only [mem_parallelSet, discLevel, show ¬l.val + 4 < 4 by omega, dif_neg, not_false_iff,
          Nat.add_sub_cancel, Fin.eta, hlev, mem_Icc, hj]
        constructor <;> linarith
      all_goals
        rw [← hx.discMove_square_face hl hf (by push_cast; linarith) (by push_cast; linarith)
          (by linarith) (by linarith), if_neg hn]
        simp only [parallelBottom, parallelTop]
        congr 1
        push_cast [hj]
        ring

/-- **The traces agree on glued faces**, with their segments. -/
theorem stripEnd_glued (hx : IsFlatCoordinates g x) (hη : 0 < η) (hη' : η < 1 / 2) {f b : Fin 4}
    {i : ℕ} (hb : b ≠ f) (hi : i + 2 ≤ arcSum x (t, f) b) (hy : y ∈ stripSet x η t f b i)
    {r : ℝ} (hr : r ∈ Icc ((i : ℝ) + 1 + η) (i + 2 - η)) :
    i + 2 ≤ arcSum x (g.partner (t, f)) (g.vertexMap (t, f) b) ∧
      relabelPoint (g.vertexMap (t, f))⁻¹ y ∈
        stripSet x η (g.partner (t, f)).1 (g.partner (t, f)).2 (g.vertexMap (t, f) b) i ∧
      stripEnd x (g.partner (t, f)).1 (g.partner (t, f)).2 (g.vertexMap (t, f) b) r
          (relabelPoint (g.vertexMap (t, f))⁻¹ y) =
        relabelPoint (g.vertexMap (t, f))⁻¹ (stripEnd x t f b r y) := by
  obtain ⟨hf, hl⟩ := hy
  set σ := g.vertexMap (t, f)
  have hσ : σ f = (g.partner (t, f)).2 := g.vertexMap_self (t, f)
  have harc : arcSum x (g.partner (t, f)) (σ b) = arcSum x (t, f) b := (hx.matching (t, f) b).symm
  have hb' : σ b ≠ (g.partner (t, f)).2 := hσ ▸ σ.injective.ne hb
  have hw : ∀ c, faceWeight x (g.partner (t, f)).1 (g.partner (t, f)).2 (σ b) c =
      faceWeight x t f b (σ⁻¹ c) := fun c => by
    obtain ⟨c, rfl⟩ := σ.surjective c
    rw [show σ⁻¹ (σ c) = c from σ.symm_apply_apply c, faceWeight, faceWeight, ← hσ]
    rcases eq_or_ne c f with rfl | hc
    · simp
    · rw [if_neg (σ.injective.ne hc), if_neg hc, hx.edgeGaps_glued hb hc]
  have hlev : ∀ z : stdSimplex ℝ (Fin 4), ∑ c, (relabelPoint σ⁻¹ z : Fin 4 → ℝ) c *
      faceWeight x (g.partner (t, f)).1 (g.partner (t, f)).2 (σ b) c =
        ∑ c, (z : Fin 4 → ℝ) c * faceWeight x t f b c := fun z => by
    simp only [hw, relabelPoint_apply]
    exact Equiv.sum_comp σ⁻¹ fun c => (z : Fin 4 → ℝ) c * faceWeight x t f b c
  have hmem : ∀ s : ℝ, s ∈ Icc ((i : ℝ) + 1 + η) (i + 2 - η) →
      s ∈ Ioo 0 ((arcSum x (t, f) b : ℝ) + 1) := by
    intro s hs
    have : ((i + 2 : ℕ) : ℝ) ≤ arcSum x (t, f) b := Nat.cast_le.2 hi
    push_cast at this
    exact ⟨by linarith [hs.1, (Nat.cast_nonneg _ : (0 : ℝ) ≤ i)], by linarith [hs.2]⟩
  have hy : ∑ c, (y : Fin 4 → ℝ) c * faceWeight x t f b c ∈
      Ioo 0 ((arcSum x (t, f) b : ℝ) + 1) := by
    rw [sum_faceWeight hf]
    exact hmem _ hl
  have hf' : (relabelPoint σ⁻¹ y : Fin 4 → ℝ) (g.partner (t, f)).2 = 0 := by
    rw [relabelPoint_apply, ← hσ, show σ⁻¹ (σ f) = f from σ.symm_apply_apply f, hf]
  refine ⟨harc ▸ hi, ⟨hf', ?_⟩, ?_⟩
  · rw [← sum_faceWeight hf', hlev, sum_faceWeight hf]
    exact hl
  · refine ((isLevelSplit_face hb).relabelPoint_levelPoint σ⁻¹ hy (hmem r hr)
      (isLevelSplit_face hb') ?_ ?_ (fun c d _ _ h => ?_) ?_).symm
    · rw [hlev, harc]
      exact hy
    · rw [harc]
      exact hmem r hr
    · have hiff : ∀ c, c ∈ ({(g.partner (t, f)).2, σ b} : Finset (Fin 4)) ↔
          σ⁻¹ c ∈ ({f, b} : Finset (Fin 4)) := fun c => by
        obtain ⟨c, rfl⟩ := σ.surjective c
        simp [← hσ, σ.injective.eq_iff]
      rwa [hiff, hiff] at h
    · rw [hlev]
      exact (isLevelSplit_face hb).sum_levelPoint hy (hmem r hr)

/-- A level outside the slabs lies in a room or outside all. -/
theorem _root_.NormalSurfaces.exists_room (hη' : η < 1 / 2) {L : ℝ} (h0 : 1 - η < L) :
    ∀ N : ℕ, L < N + η → (∀ j < N, L - (j + 1) ∉ Ioo (-η) η) →
      ∃ j, j + 2 ≤ N ∧ L ∈ Icc ((j : ℝ) + 1 + η) (j + 2 - η)
  | 0, h, _ => by
    push_cast at h
    linarith
  | N + 1, h, hj => by
    by_cases hN : L < N + η
    · obtain ⟨j, hj', hL⟩ := exists_room hη' h0 N hN fun j hlt => hj j (by omega)
      exact ⟨j, by omega, hL⟩
    · have hNL := hj N (by omega)
      push_cast at h
      rw [mem_Ioo, not_and, not_lt] at hNL
      have hL : L ≤ N + 1 - η := by
        by_contra hn
        linarith [hNL (by linarith)]
      rcases N with _ | M
      · push_cast at hL
        linarith
      · refine ⟨M, le_rfl, ?_⟩
        push_cast at hL hN ⊢
        constructor <;> linarith

/-- **Outside the slabs every point is in a room or central.** -/
theorem _root_.NormalSurfaces.exists_parallelCell (hη' : η < 1 / 2)
    (hball : ∀ a, 1 - η < cornerLevel x t a y)
    (hband : y ∉ flatBand x t (Ioo (-η) η)) :
    (∃ P : ParallelCell x, P.1 = t ∧ y ∈ parallelSet η P) ∨ IsCentralPoint x η t y := by
  by_contra hn
  push Not at hn
  obtain ⟨hP, hC⟩ := hn
  rw [IsCentralPoint, not_and] at hC
  have key : ∀ k : Fin 7, 1 - η < discLevel x t k y →
      (x (t, k.castLE (by norm_num)) : ℝ) + η ≤ discLevel x t k y := by
    intro k h0
    by_contra hlt
    obtain ⟨j, hj, hL⟩ := exists_room hη' h0 _ (not_le.1 hlt)
      fun j hj h => hband ⟨k, j, hj, h⟩
    exact hP ⟨t, k, ⟨j, by omega⟩⟩ rfl hL
  have htri : ∀ a, (triangles x t a : ℝ) + η ≤ cornerLevel x t a y := fun a => by
    have := key (a.castLE (by norm_num))
    simp only [discLevel, show (a.castLE _ : Fin 7).val < 4 from a.isLt, dif_pos] at this
    exact this (hball a)
  have hC' := hC htri
  push Not at hC'
  obtain ⟨l, -, h1, h2⟩ := hC'
  have := key ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩
  simp only [discLevel, show ¬l.val + 4 < 4 by omega, dif_neg, not_false_iff, Nat.add_sub_cancel,
    Fin.eta] at this
  exact absurd (this h1) (not_le.2 h2)

end IsFlatCoordinates

end NormalSurfaces
