/-
Points that leave the centre line of the square and come back to it: values of their diagrams.
-/
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation
import Canon.Lemmas.RibbonGraph.MovingHomotopy
import Canon.Lemmas.RibbonGraph.MovingIso

/-!
# Lanes

A family of lanes consists of finitely many points that move in the square without collisions and
that rest on the centre line `x = 1 / 2` near the times `0` and `1`. Coloured by one object `c` of
a ribbon category, directed upwards and framed by the first coordinate direction, it sweeps out a
ribbon diagram between centred objects; its value is an endomorphism of the product of as many
copies of `c`.

Lanes are layered by a rank of the points if, whenever two of them have the same second
coordinate, the one of smaller rank is behind the other. Layered lanes are determined by their
ends: the depths can be made to depend on the ranks only, and then the second coordinates can be
moved straight.

## Main definitions and results

* `RibbonGraphB.Lanes`: families of lanes.
* `RibbonGraphB.Lanes.value`: the value of their diagram.
* `RibbonGraphB.Lanes.tracks`: lanes with colours and directions, with the laws
  `presentedVal_slide`, `presentedVal_concat`, `presentedVal_eq_of_same_ends` of their values.
* `RibbonGraphB.Lanes.presentedVal_eq`: it is the value of every diagram with their figure.
* `RibbonGraphB.Lanes.value_concat`: one family after another has the composite as value.
* `RibbonGraphB.Lanes.value_slide`: points that slide on the centre line keeping their order
  have the identity as value.
* `RibbonGraphB.Lanes.value_eq_of_layered`: layered lanes with ends in the same orders have the
  same value.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- Finitely many points that move smoothly in the square without collisions and rest on the
centre line near the times `0` and `1`. -/
structure Lanes (k : ℕ) where
  /-- The position of a point at a time. -/
  pos : Fin k → ℝ → ℝ × ℝ
  contDiff_pos : ∀ i, ContDiff ℝ ∞ (pos i)
  pos_mem : ∀ i t, pos i t ∈ openSquare
  pos_injective : ∀ i j t, pos i t = pos j t → i = j
  const_near : ∃ δ > 0, ∀ i t, (t ≤ δ → pos i t = pos i 0) ∧ (1 - δ ≤ t → pos i t = pos i 1)
  fst_zero : ∀ i, (pos i 0).1 = 1 / 2
  fst_one : ∀ i, (pos i 1).1 = 1 / 2

namespace Lanes

variable {k : ℕ}

/-- Lanes are layered by a rank if, of two points with the same second coordinate, the one of
smaller rank has the smaller first coordinate. -/
def Layered (L : Lanes k) (rank : Fin k → ℝ) : Prop :=
  ∀ t i j, (L.pos i t).2 = (L.pos j t).2 → rank i < rank j → (L.pos i t).1 < (L.pos j t).1

/-- Two points at an end have different second coordinates. -/
theorem snd_injective_of_fst {L : Lanes k} {t : ℝ} (h : ∀ i, (L.pos i t).1 = 1 / 2) :
    Function.Injective fun i => (L.pos i t).2 :=
  fun i j hij => L.pos_injective i j t (Prod.ext ((h i).trans (h j).symm) hij)

/-- The lanes indexed anew. -/
def reindex (L : Lanes k) (e : Equiv.Perm (Fin k)) : Lanes k where
  pos i := L.pos (e i)
  contDiff_pos i := L.contDiff_pos _
  pos_mem i := L.pos_mem _
  pos_injective i j t h := e.injective (L.pos_injective _ _ t h)
  const_near := by
    obtain ⟨δ, hδ, h⟩ := L.const_near
    exact ⟨δ, hδ, fun i => h _⟩
  fst_zero i := L.fst_zero _
  fst_one i := L.fst_one _

/-- The first family of lanes, run twice as fast, and then the second. -/
def concat (L M : Lanes k) (h : ∀ i, L.pos i 1 = M.pos i 0) : Lanes k where
  pos i t := L.pos i (2 * t) + M.pos i (2 * t - 1) - L.pos i 1
  contDiff_pos i := (((L.contDiff_pos i).comp (contDiff_const.mul contDiff_id)).add
    ((M.contDiff_pos i).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub
      contDiff_const
  pos_mem i t := by
    obtain ⟨δ, hδ, hL⟩ := L.const_near
    obtain ⟨δ', hδ', hM⟩ := M.const_near
    rcases le_total t (1 / 2) with ht | ht
    · rw [(hM i (2 * t - 1)).1 (by linarith), h i, add_sub_cancel_right]
      exact L.pos_mem _ _
    · rw [(hL i (2 * t)).2 (by linarith), add_sub_cancel_left]
      exact M.pos_mem _ _
  pos_injective i j t he := by
    obtain ⟨δ, hδ, hL⟩ := L.const_near
    obtain ⟨δ', hδ', hM⟩ := M.const_near
    rcases le_total t (1 / 2) with ht | ht
    · simp only [(hM _ (2 * t - 1)).1 (show 2 * t - 1 ≤ δ' by linarith), h,
        add_sub_cancel_right] at he
      exact L.pos_injective i j _ he
    · simp only [(hL _ (2 * t)).2 (show 1 - δ ≤ 2 * t by linarith), add_sub_cancel_left] at he
      exact M.pos_injective i j _ he
  const_near := by
    obtain ⟨δ, hδ, hL⟩ := L.const_near
    obtain ⟨δ', hδ', hM⟩ := M.const_near
    refine ⟨min (δ / 2) (min (δ' / 2) (1 / 2)), lt_min (by linarith) (lt_min (by linarith)
      (by norm_num)), fun i t => ?_⟩
    have h1 := min_le_left (δ / 2) (min (δ' / 2) (1 / 2 : ℝ))
    have h2 := (min_le_right (δ / 2) (min (δ' / 2) (1 / 2 : ℝ))).trans (min_le_left _ _)
    have h3 := (min_le_right (δ / 2) (min (δ' / 2) (1 / 2 : ℝ))).trans (min_le_right _ _)
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · rw [(hM i (2 * t - 1)).1 (by linarith), (hM i (2 * 0 - 1)).1 (by linarith),
        (hL i (2 * t)).1 (by linarith), mul_zero]
    · rw [(hL i (2 * t)).2 (by linarith), (hL i (2 * 1)).2 (by linarith),
        (hM i (2 * t - 1)).2 (by linarith)]
      norm_num
  fst_zero i := by
    obtain ⟨δ', hδ', hM⟩ := M.const_near
    rw [(hM i (2 * 0 - 1)).1 (by linarith), h i, add_sub_cancel_right, mul_zero]
    exact L.fst_zero i
  fst_one i := by
    obtain ⟨δ, hδ, hL⟩ := L.const_near
    rw [(hL i (2 * 1)).2 (by linarith), add_sub_cancel_left]
    norm_num [M.fst_one]

/-- Up to the time `1 / 2` a concatenation runs through the first family. -/
theorem concat_pos_of_le (L M : Lanes k) (h : ∀ i, L.pos i 1 = M.pos i 0) (i : Fin k) {t : ℝ}
    (ht : t ≤ 1 / 2) : (L.concat M h).pos i t = L.pos i (2 * t) := by
  obtain ⟨δ', hδ', hM⟩ := M.const_near
  show L.pos i (2 * t) + M.pos i (2 * t - 1) - L.pos i 1 = _
  rw [(hM i (2 * t - 1)).1 (by linarith), h i, add_sub_cancel_right]

/-- From the time `1 / 2` on a concatenation runs through the second family. -/
theorem concat_pos_of_ge (L M : Lanes k) (h : ∀ i, L.pos i 1 = M.pos i 0) (i : Fin k) {t : ℝ}
    (ht : 1 / 2 ≤ t) : (L.concat M h).pos i t = M.pos i (2 * t - 1) := by
  obtain ⟨δ, hδ, hL⟩ := L.const_near
  show L.pos i (2 * t) + M.pos i (2 * t - 1) - L.pos i 1 = _
  rw [(hL i (2 * t)).2 (by linarith), add_sub_cancel_left]

/-- A concatenation starts where the first family starts. -/
theorem concat_pos_zero (L M : Lanes k) (h : ∀ i, L.pos i 1 = M.pos i 0) (i : Fin k) :
    (L.concat M h).pos i 0 = L.pos i 0 := by
  rw [concat_pos_of_le L M h i (by norm_num), mul_zero]

/-- A concatenation ends where the second family ends. -/
theorem concat_pos_one (L M : Lanes k) (h : ∀ i, L.pos i 1 = M.pos i 0) (i : Fin k) :
    (L.concat M h).pos i 1 = M.pos i 1 := by
  rw [concat_pos_of_ge L M h i (by norm_num)]
  norm_num

/-- Concatenations of layered lanes are layered. -/
theorem Layered.concat {L M : Lanes k} {rank : Fin k → ℝ} (hL : L.Layered rank)
    (hM : M.Layered rank) (h : ∀ i, L.pos i 1 = M.pos i 0) : (L.concat M h).Layered rank := by
  intro t i j
  rcases le_total t (1 / 2) with ht | ht
  · simp only [concat_pos_of_le L M h _ ht]
    exact hL _ i j
  · simp only [concat_pos_of_ge L M h _ ht]
    exact hM _ i j

/-- Points that slide straight along the centre line from the second coordinates `a` to the
second coordinates `b`, which have the same order. -/
def slide (a b : Fin k → ℝ) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (hb : ∀ i, b i ∈ Ioo (0 : ℝ) 1)
    (hinj : Function.Injective a) (hab : ∀ i j, a i < a j → b i < b j) : Lanes k where
  pos i t := (1 / 2, (1 - smoothStep (1 / 3) (2 / 3) t) * a i + smoothStep (1 / 3) (2 / 3) t * b i)
  contDiff_pos i := by
    have h := contDiff_smoothStep (1 / 3) (2 / 3)
    exact contDiff_const.prodMk (((contDiff_const.sub h).mul contDiff_const).add
      (h.mul contDiff_const))
  pos_mem i t := ⟨⟨by norm_num, by norm_num⟩,
    MovingPoints.combo_mem_Ioo (ha i) (hb i) (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _)⟩
  pos_injective i j t he := by
    have he' := (Prod.mk.inj he).2
    have h0 := smoothStep_nonneg (1 / 3) (2 / 3) t
    have h1 := smoothStep_le_one (1 / 3) (2 / 3) t
    refine hinj ?_
    rcases lt_trichotomy (a i) (a j) with h | h | h
    · have := hab i j h
      nlinarith [mul_nonneg h0 (sub_nonneg.2 this.le),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h.le)]
    · exact h
    · have := hab j i h
      nlinarith [mul_nonneg h0 (sub_nonneg.2 this.le),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h.le)]
  const_near := ⟨1 / 3, by norm_num, fun i t => ⟨fun ht => by
      rw [smoothStep_of_le (by norm_num) ht, smoothStep_of_le (by norm_num) (by norm_num)],
    fun ht => by
      rw [smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num)
        (by norm_num)]⟩⟩
  fst_zero _ := rfl
  fst_one _ := rfl

/-- The start of a slide. -/
theorem slide_pos_zero {a b : Fin k → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective a)
    (hab : ∀ i j, a i < a j → b i < b j) (i : Fin k) :
    (slide a b ha hb hinj hab).pos i 0 = (1 / 2, a i) := by
  show ((1 / 2 : ℝ), _) = _
  rw [smoothStep_of_le (by norm_num) (by norm_num)]
  simp

/-- The end of a slide. -/
theorem slide_pos_one {a b : Fin k → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective a)
    (hab : ∀ i j, a i < a j → b i < b j) (i : Fin k) :
    (slide a b ha hb hinj hab).pos i 1 = (1 / 2, b i) := by
  show ((1 / 2 : ℝ), _) = _
  rw [smoothStep_of_ge (by norm_num) (by norm_num)]
  simp

/-- A slide is layered by every rank, as its points never have the same second coordinate. -/
theorem layered_slide {a b : Fin k → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective a)
    (hab : ∀ i j, a i < a j → b i < b j) (rank : Fin k → ℝ) :
    (slide a b ha hb hinj hab).Layered rank := by
  intro t i j h hr
  have hij := (slide a b ha hb hinj hab).pos_injective i j t (Prod.ext rfl h)
  exact absurd hr (by rw [hij]; exact lt_irrefl _)

/-! ### The moving points of lanes -/

variable {V : Type u}

/-- The moving points of lanes with colours and directions, framed by the first coordinate
direction. -/
def tracks (L : Lanes k) (col : Fin k → V) (dir : Fin k → Bool) : MovingPoints (Fin k) V where
  pos := L.pos
  frame _ _ := (1, 0)
  colour := col
  dir := dir
  pos_contDiff := L.contDiff_pos
  frame_contDiff _ := contDiff_const
  pos_mem := L.pos_mem
  frame_ne_zero _ _ := by simp
  pos_injective := L.pos_injective
  const_near := by
    obtain ⟨δ, hδ, h⟩ := L.const_near
    exact ⟨δ, hδ, fun i t => ⟨fun ht => ⟨(h i t).1 ht, rfl⟩, fun ht => ⟨(h i t).2 ht, rfl⟩⟩⟩

/-- The moving points of lanes of one colour, directed upwards. -/
abbrev points (L : Lanes k) (c : V) : MovingPoints (Fin k) V :=
  L.tracks (fun _ => c) fun _ => true

/-- The objects at the bottom of coloured lanes are centred. -/
theorem isCentred_tracks_zero (L : Lanes k) (col : Fin k → V) (dir : Fin k → Bool) :
    ((L.tracks col dir).boundary 0).IsCentred := by
  rintro _ ⟨i, rfl⟩
  exact ⟨L.fst_zero i, rfl⟩

/-- The objects at the top of coloured lanes are centred. -/
theorem isCentred_tracks_one (L : Lanes k) (col : Fin k → V) (dir : Fin k → Bool) :
    ((L.tracks col dir).boundary 1).IsCentred := by
  rintro _ ⟨i, rfl⟩
  exact ⟨L.fst_one i, rfl⟩

/-- The objects at the bottom of lanes are centred. -/
theorem isCentred_zero (L : Lanes k) (c : V) : ((L.points c).boundary 0).IsCentred :=
  L.isCentred_tracks_zero _ _

/-- The objects at the top of lanes are centred. -/
theorem isCentred_one (L : Lanes k) (c : V) : ((L.points c).boundary 1).IsCentred :=
  L.isCentred_tracks_one _ _

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The objects that the points of lanes contribute to the evaluation are copies of the
colour. -/
theorem map_ptObj_pointList (L : Lanes k) (c : V) (t : ℝ) :
    ((L.points c).boundary t).pointList.map Boundary.ptObj = List.replicate k c := by
  classical
  set A := (L.points c).boundary t
  have hnd : A.pointList.Nodup :=
    A.pairwise_pointList.imp fun {a b} h => fun e => Boundary.Before.irrefl b (e ▸ h)
  have hlen : A.pointList.length = k := by
    rw [← List.toFinset_card_of_nodup hnd,
      show A.pointList.toFinset =
        Finset.univ.image fun i => (L.pos i t, ((1 : ℝ), (0 : ℝ)), c, true) by
        ext a
        rw [List.mem_toFinset, Boundary.mem_pointList, Finset.mem_image]
        exact ⟨fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩,
      Finset.card_image_of_injective _ fun i j h => L.pos_injective i j t (Prod.mk.inj h).1,
      Finset.card_univ, Fintype.card_fin]
  refine List.eq_replicate_iff.2 ⟨by rw [List.length_map, hlen], fun X hX => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hX
  obtain ⟨i, rfl⟩ := A.mem_pointList.1 ha
  simp [Boundary.ptObj, tracks]

/-- The evaluation of the objects at the ends of lanes. -/
theorem evalObj_boundary (L : Lanes k) (c : V) (t : ℝ) :
    ((L.points c).boundary t).evalObj = tensorList (List.replicate k c) :=
  congrArg tensorList (L.map_ptObj_pointList c t)

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) (c : V)

/-- The value of the diagram of lanes, as an endomorphism of the product of copies of the
colour. -/
def value (L : Lanes k) : tensorList (List.replicate k c) ⟶ tensorList (List.replicate k c) :=
  eqToHom (L.evalObj_boundary c 0).symm ≫
    (L.points c).diagram.presentedVal hθ (L.isCentred_zero c) (L.isCentred_one c) ≫
      eqToHom (L.evalObj_boundary c 1)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The evaluation of an object with the points of lanes at a time. -/
theorem evalObj_eq {L : Lanes k} {t : ℝ} {X : Boundary V}
    (h : X.pts = ((L.points c).boundary t).pts) :
    X.evalObj = tensorList (List.replicate k c) := by
  rw [Boundary.eq_of_pts_eq h]
  exact L.evalObj_boundary c t

/-- **The value of every diagram with the figure of lanes.** -/
theorem presentedVal_eq (L : Lanes k) {X Y : Boundary V} (hX : X.IsCentred) (hY : Y.IsCentred)
    (hXp : X.pts = ((L.points c).boundary 0).pts) (hYp : Y.pts = ((L.points c).boundary 1).pts)
    {D : Diagram X Y} (hD : D.figure = (L.points c).figure) :
    D.presentedVal hθ hX hY =
      eqToHom (evalObj_eq c hXp) ≫ L.value hθ c ≫ eqToHom (evalObj_eq c hYp).symm := by
  obtain rfl : X = (L.points c).boundary 0 := Boundary.eq_of_pts_eq hXp
  obtain rfl : Y = (L.points c).boundary 1 := Boundary.eq_of_pts_eq hYp
  rw [Diagram.presentedVal_eq_of_figure_eq hθ hX hY
    (hD.trans (L.points c).figure_diagram.symm)]
  simp [value]

/-- The value does not see the numbering of the points. -/
theorem value_reindex (L : Lanes k) (e : Equiv.Perm (Fin k)) :
    (L.reindex e).value hθ c = L.value hθ c := by
  have h := L.presentedVal_eq hθ c ((L.reindex e).isCentred_zero c)
    ((L.reindex e).isCentred_one c) (MovingPoints.boundary_reindex (L.points c) e 0)
    (MovingPoints.boundary_reindex (L.points c) e 1) (D := ((L.reindex e).points c).diagram)
    (((L.reindex e).points c).figure_diagram.trans ((L.points c).figure_reindex e))
  rw [value, h]
  simp

variable (col : Fin k → V) (dir : Fin k → Bool)

/-- The coloured diagram of a slide has an identity as value. -/
theorem presentedVal_slide {a b : Fin k → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective a)
    (hab : ∀ i j, a i < a j → b i < b j)
    (hw : (((slide a b ha hb hinj hab).tracks col dir).boundary 0).pointList.map Boundary.ptObj =
      (((slide a b ha hb hinj hab).tracks col dir).boundary 1).pointList.map Boundary.ptObj) :
    ((slide a b ha hb hinj hab).tracks col dir).diagram.presentedVal hθ
        ((slide a b ha hb hinj hab).isCentred_tracks_zero col dir)
        ((slide a b ha hb hinj hab).isCentred_tracks_one col dir) =
      eqToHom (congrArg tensorList hw) := by
  set L := slide a b ha hb hinj hab
  have hev := isCentredEvaluation_presentedVal hθ
  refine hev.upright (L.isCentred_tracks_zero col dir) (L.isCentred_tracks_one col dir) _ _ hw
    (by rw [MovingPoints.figure_diagram]; rfl) ?_
  rw [MovingPoints.figure_diagram]
  rintro z ⟨i, s, -, x, hx, y, hy, w, rfl⟩
  have hd : (deriv ((L.tracks col dir).pos i) s).1 = 0 := by
    have h : HasDerivAt ((L.tracks col dir).pos i) (deriv ((L.tracks col dir).pos i) s) s :=
      ((L.contDiff_pos i).differentiable (by simp) s).hasDerivAt
    exact HasDerivAt.unique h.fst (hasDerivAt_const s _)
  refine ⟨rfl, ?_, ?_⟩
  · cases hi : dir i <;> simp [MovingPoints.velocity, tracks, outward, hi, hx.ne']
  · simp only [tracks] at hd
    simpa [MovingPoints.velocity, MovingPoints.normal, tracks, L, hd] using hy

/-- The diagram of a slide has the identity as value. -/
theorem value_slide {a b : Fin k → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective a)
    (hab : ∀ i j, a i < a j → b i < b j) :
    (slide a b ha hb hinj hab).value hθ c = 𝟙 _ := by
  rw [value, presentedVal_slide hθ (fun _ => c) (fun _ => true) ha hb hinj hab
    (by rw [map_ptObj_pointList, map_ptObj_pointList])]
  simp

omit [MonoidalCategory V] [RightRigidCategory V] [Preadditive V] [MonoidalPreadditive V]
  [BraidedCategory V] in
/-- **One family of coloured lanes after another**, as figures. -/
theorem figure_concat (L M : Lanes k) (h : ∀ i, L.pos i 1 = M.pos i 0) :
    ((L.concat M h).tracks col dir).figure = (L.tracks col dir).figure.map (squeeze false) ⊔
      (M.tracks col dir).figure.map (squeeze true) := by
  rw [MovingPoints.figure_eq_iSup_curveFigure, MovingPoints.figure_eq_iSup_curveFigure,
    MovingPoints.figure_eq_iSup_curveFigure, Figure.map_iSup, Figure.map_iSup, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  set N := L.concat M h
  have hd : ∀ P : Lanes k, Differentiable ℝ ((P.tracks col dir).curve i) := fun P =>
    ((P.tracks col dir).contDiff_curve i).differentiable (by simp)
  have e : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have e₁ : (fun s : ℝ => 1 / 2 * s + 0) '' Icc (0 : ℝ) 1 = Icc 0 (1 / 2) := by
    rw [Set.image_affine_Icc' (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have e₂ : (fun s : ℝ => 1 / 2 * s + 1 / 2) '' Icc (0 : ℝ) 1 = Icc (1 / 2) 1 := by
    rw [Set.image_affine_Icc' (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  conv_lhs => rw [curveFigure, e, curveFigureOn_union]
  congr 1
  · rw [← e₁, ← curveFigureOn_comp_affine_of_pos _ _ _ _ _ (by norm_num : (0 : ℝ) < 1 / 2),
      curveFigure, curveFigureOn_map_squeeze false (hd L)]
    refine curveFigureOn_congr (by norm_num) ?_ ?_ ?_ ?_ _ _
    · exact (hd N).comp (by fun_prop)
    · exact fun s => (hasDerivAt_squeeze_comp false (hd L s).hasDerivAt).differentiableAt
    · intro s hs
      simp only [Function.comp_apply, squeeze, MovingPoints.curve, tracks, N, level,
        concat_pos_of_le L M h i (show 1 / 2 * s + 0 ≤ 1 / 2 by linarith [hs.2])]
      norm_num
      refine ⟨?_, ?_, ?_⟩ <;> ring_nf
    · intro s _
      simp [MovingPoints.normal, tracks]
  · rw [← e₂, ← curveFigureOn_comp_affine_of_pos _ _ _ _ _ (by norm_num : (0 : ℝ) < 1 / 2),
      curveFigure, curveFigureOn_map_squeeze true (hd M)]
    refine curveFigureOn_congr (by norm_num) ?_ ?_ ?_ ?_ _ _
    · exact (hd N).comp (by fun_prop)
    · exact fun s => (hasDerivAt_squeeze_comp true (hd M s).hasDerivAt).differentiableAt
    · intro s hs
      simp only [Function.comp_apply, squeeze, MovingPoints.curve, tracks, N, level,
        concat_pos_of_ge L M h i (show 1 / 2 ≤ 1 / 2 * s + 1 / 2 by linarith [hs.1])]
      norm_num
      refine ⟨?_, ?_, ?_⟩ <;> ring_nf
    · intro s _
      simp [MovingPoints.normal, tracks]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [Category.{v} V]
  [MonoidalCategory V] [RightRigidCategory V] in
/-- The objects at the ends and in the middle of a concatenation of coloured lanes. -/
theorem boundary_concat (L M : Lanes k) (h : ∀ i, L.pos i 1 = M.pos i 0) :
    ((L.concat M h).tracks col dir).boundary 0 = (L.tracks col dir).boundary 0 ∧
      (L.tracks col dir).boundary 1 = (M.tracks col dir).boundary 0 ∧
      (M.tracks col dir).boundary 1 = ((L.concat M h).tracks col dir).boundary 1 := by
  refine ⟨Boundary.eq_of_pts_eq ?_, Boundary.eq_of_pts_eq ?_, Boundary.eq_of_pts_eq ?_⟩ <;>
    simp [MovingPoints.boundary, tracks, h, concat_pos_zero, concat_pos_one]

/-- **One family of coloured lanes after another** has the composite of the values as value. -/
theorem presentedVal_concat (L M : Lanes k) (h : ∀ i, L.pos i 1 = M.pos i 0) :
    ((L.concat M h).tracks col dir).diagram.presentedVal hθ
        ((L.concat M h).isCentred_tracks_zero col dir)
        ((L.concat M h).isCentred_tracks_one col dir) =
      eqToHom (congrArg Boundary.evalObj (boundary_concat col dir L M h).1) ≫
        (L.tracks col dir).diagram.presentedVal hθ (L.isCentred_tracks_zero col dir)
          (L.isCentred_tracks_one col dir) ≫
        eqToHom (congrArg Boundary.evalObj (boundary_concat col dir L M h).2.1) ≫
          (M.tracks col dir).diagram.presentedVal hθ (M.isCentred_tracks_zero col dir)
            (M.isCentred_tracks_one col dir) ≫
          eqToHom (congrArg Boundary.evalObj (boundary_concat col dir L M h).2.2) := by
  obtain ⟨h0, h1, h2⟩ := boundary_concat col dir L M h
  have key : ∀ {X Y Z X' Y' Z' : Boundary V} (hX : X.IsCentred) (hY : Y.IsCentred)
      (hZ : Z.IsCentred) (hX' : X'.IsCentred) (hY' : Y'.IsCentred) (hZ' : Z'.IsCentred)
      (eX : X' = X) (eY : Y = Y') (eZ : Z = Z') (F : Diagram X Y) (G : Diagram Y' Z)
      (H : Diagram X' Z'), H.figure = F.figure.map (squeeze false) ⊔ G.figure.map (squeeze true) →
      H.presentedVal hθ hX' hZ' = eqToHom (congrArg Boundary.evalObj eX) ≫
        F.presentedVal hθ hX hY ≫ eqToHom (congrArg Boundary.evalObj eY) ≫
          G.presentedVal hθ hY' hZ ≫ eqToHom (congrArg Boundary.evalObj eZ) := by
    intro X Y Z X' Y' Z' hX hY hZ hX' hY' hZ' eX eY eZ F G H hfig
    subst eX eY eZ
    have hS : F.IsStack G H := ⟨congrArg Prod.fst hfig, congrArg Prod.snd hfig⟩
    simpa using hS.presentedVal_eq hθ hX hY hZ
  exact key _ _ _ _ _ _ h0 h1 h2 _ _ _ (by
    rw [MovingPoints.figure_diagram, MovingPoints.figure_diagram, MovingPoints.figure_diagram,
      figure_concat])

/-- **One family of lanes after another** has the composite of the values as value. -/
theorem value_concat (L M : Lanes k) (h : ∀ i, L.pos i 1 = M.pos i 0) :
    (L.concat M h).value hθ c = L.value hθ c ≫ M.value hθ c := by
  simp [value, presentedVal_concat]

/-! ### Layered lanes -/

/-- Coloured lanes with the same ends that are joined by a homotopy of lanes have the same
value. -/
theorem presentedVal_eq_of_homotopy (L M : Lanes k) (p : Fin k → ℝ × ℝ → ℝ × ℝ)
    (hp : ∀ i, ContDiff ℝ ∞ (p i))
    (hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, p i (u, t) ∈ openSquare)
    (hinj : ∀ i j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, p i (u, t) = p j (u, t) → i = j)
    (hrest : ∃ δ > 0, ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      (t ≤ δ → p i (u, t) = p i (0, 0)) ∧ (1 - δ ≤ t → p i (u, t) = p i (0, 1)))
    (hL : ∀ i t, L.pos i t = p i (0, t)) (hM : ∀ i t, M.pos i t = p i (1, t))
    {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hAp : A.pts = ((L.tracks col dir).boundary 0).pts)
    (hBp : B.pts = ((L.tracks col dir).boundary 1).pts) {D D' : Diagram A B}
    (hD : D.figure = (L.tracks col dir).figure) (hD' : D'.figure = (M.tracks col dir).figure) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  obtain ⟨δ, hδ, hrest⟩ := hrest
  exact MovingPoints.presentedVal_eq_of_homotopy hθ p (fun _ _ => ((1 : ℝ), (0 : ℝ))) hp
    (fun _ => contDiff_const) hmem (fun _ _ _ _ => by simp) hinj
    ⟨δ, hδ, fun i u hu t => ⟨fun ht => ⟨(hrest i u hu t).1 ht, rfl⟩,
      fun ht => ⟨(hrest i u hu t).2 ht, rfl⟩⟩⟩
    (L.tracks col dir) (M.tracks col dir) rfl rfl (fun i t => ⟨hL i t, rfl⟩)
    (fun i t => ⟨hM i t, rfl⟩) hA hB hAp hBp hD hD'

/-- A bump that is positive exactly between `δ` and `1 - δ`. -/
def midBump (δ t : ℝ) : ℝ :=
  Real.smoothTransition (t - δ) * Real.smoothTransition (1 - δ - t)

/-- The depth of a rank in layered lanes. -/
def rankDepth (r : ℝ) : ℝ :=
  Real.arctan r / 8

/-- The depths of the ranks stay in the square. -/
theorem abs_rankDepth_lt (r : ℝ) : |rankDepth r| < 1 / 4 := by
  have h1 := Real.arctan_lt_pi_div_two r
  have h2 := Real.neg_pi_div_two_lt_arctan r
  have h3 := Real.pi_le_four
  rw [rankDepth, abs_lt]
  constructor <;> linarith

/-- The lanes `L` with depths given by the ranks: they have the second coordinates of `L`, and
are at the depths of their ranks between the times `δ` and `1 - δ`. -/
def flatten (L : Lanes k) (rank : Fin k → ℝ) (hrank : Function.Injective rank) (δ : ℝ)
    (hδ : 0 < δ) (h : ∀ i t, (t ≤ δ → L.pos i t = L.pos i 0) ∧
      (1 - δ ≤ t → L.pos i t = L.pos i 1)) : Lanes k where
  pos i t := (1 / 2 + midBump δ t * rankDepth (rank i), (L.pos i t).2)
  contDiff_pos i := (contDiff_const.add (((Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id))).mul contDiff_const)).prodMk (L.contDiff_pos i).snd
  pos_mem i t := by
    refine ⟨?_, (L.pos_mem i t).2⟩
    have h1 := Real.smoothTransition.nonneg (t - δ)
    have h2 := Real.smoothTransition.le_one (t - δ)
    have h3 := Real.smoothTransition.nonneg (1 - δ - t)
    have h4 := Real.smoothTransition.le_one (1 - δ - t)
    obtain ⟨h5, h6⟩ := abs_lt.1 (abs_rankDepth_lt (rank i))
    have h7 : 0 ≤ midBump δ t := mul_nonneg h1 h3
    have h8 : midBump δ t ≤ 1 := mul_le_one₀ h2 h3 h4
    constructor <;> nlinarith
  pos_injective i j t he := by
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    by_cases hb : midBump δ t = 0
    · rcases mul_eq_zero.1 hb with h0 | h0
      · have ht : t ≤ δ := sub_nonpos.1 (Real.smoothTransition.zero_iff_nonpos.1 h0)
        rw [(h i t).1 ht, (h j t).1 ht] at he2
        exact snd_injective_of_fst L.fst_zero he2
      · have ht : 1 - δ ≤ t := sub_nonpos.1 (Real.smoothTransition.zero_iff_nonpos.1 h0)
        rw [(h i t).2 ht, (h j t).2 ht] at he2
        exact snd_injective_of_fst L.fst_one he2
    · have he3 := mul_left_cancel₀ hb (add_left_cancel he1)
      rw [rankDepth, rankDepth, div_left_inj' (by norm_num)] at he3
      exact hrank (Real.arctan_injective he3)
  const_near := by
    refine ⟨δ, hδ, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · rw [(h i t).1 ht]
      simp [midBump, Real.smoothTransition.zero_of_nonpos, sub_nonpos.2 ht, hδ.le]
    · rw [(h i t).2 ht]
      simp [midBump, Real.smoothTransition.zero_of_nonpos, sub_nonpos.2 ht, hδ.le]
  fst_zero i := by simp [midBump, Real.smoothTransition.zero_of_nonpos, hδ.le]
  fst_one i := by simp [midBump, Real.smoothTransition.zero_of_nonpos, hδ.le]

/-- Layered coloured lanes have the value of the lanes flattened by their rank. -/
theorem presentedVal_flatten (L : Lanes k) {rank : Fin k → ℝ} (hrank : Function.Injective rank)
    (hlay : L.Layered rank) {δ : ℝ} (hδ : 0 < δ) (h : ∀ i t,
      (t ≤ δ → L.pos i t = L.pos i 0) ∧ (1 - δ ≤ t → L.pos i t = L.pos i 1))
    {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hAp : A.pts = ((L.tracks col dir).boundary 0).pts)
    (hBp : B.pts = ((L.tracks col dir).boundary 1).pts) {D D' : Diagram A B}
    (hD : D.figure = (L.tracks col dir).figure)
    (hD' : D'.figure = ((L.flatten rank hrank δ hδ h).tracks col dir).figure) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  set M := L.flatten rank hrank δ hδ h
  refine presentedVal_eq_of_homotopy hθ col dir L M
    (fun i z => ((1 - z.1) * (L.pos i z.2).1 + z.1 * (M.pos i z.2).1, (L.pos i z.2).2))
    (fun i => ?_) (fun i u hu t => ?_) (fun i j u hu t he => ?_) ?_ (fun i t => by simp)
    (fun i t => by simp [M, flatten]) hA hB hAp hBp hD hD'
  · exact (((contDiff_const.sub contDiff_fst).mul ((L.contDiff_pos i).fst.comp contDiff_snd)).add
      (contDiff_fst.mul ((M.contDiff_pos i).fst.comp contDiff_snd))).prodMk
        ((L.contDiff_pos i).snd.comp contDiff_snd)
  · exact ⟨MovingPoints.combo_mem_Ioo (L.pos_mem i t).1 (M.pos_mem i t).1 hu.1 hu.2,
      (L.pos_mem i t).2⟩
  · obtain ⟨he1, he2⟩ := Prod.mk.inj he
    wlog hij : rank i < rank j generalizing i j
    · rcases (not_lt.1 hij).lt_or_eq with hji | hji
      · exact (this j i (by rw [he]) he1.symm he2.symm hji).symm
      · exact hrank hji.symm
    exfalso
    have h1 := hlay t i j he2 hij
    have h2 : (M.pos i t).1 ≤ (M.pos j t).1 := by
      have hb : 0 ≤ midBump δ t :=
        mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
      have hd : rankDepth (rank i) ≤ rankDepth (rank j) := by
        unfold rankDepth
        linarith [Real.arctan_strictMono hij]
      exact (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left hd hb)
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · have hij' := M.pos_injective i j t (Prod.ext (by simpa using he1) he2)
      exact hij.ne (congrArg rank hij')
    · nlinarith [mul_pos (sub_pos.2 hu1) (sub_pos.2 h1), mul_nonneg hu.1 (sub_nonneg.2 h2)]
  · refine ⟨δ, hδ, fun i u _ t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · simp only [(h i t).1 ht, L.fst_zero i,
        show (M.pos i t).1 = 1 / 2 by
          simp [M, flatten, midBump, Real.smoothTransition.zero_of_nonpos, sub_nonpos.2 ht]]
      refine Prod.ext ?_ rfl
      simp
      ring
    · simp only [(h i t).2 ht, L.fst_one i,
        show (M.pos i t).1 = 1 / 2 by
          simp [M, flatten, midBump, Real.smoothTransition.zero_of_nonpos, sub_nonpos.2 ht]]
      refine Prod.ext ?_ rfl
      simp
      ring

/-- Layered coloured lanes with the same rank and the same ends have the same value. -/
theorem presentedVal_eq_of_same_ends (L M : Lanes k) {rank : Fin k → ℝ}
    (hrank : Function.Injective rank) (hL : L.Layered rank) (hM : M.Layered rank)
    (h0 : ∀ i, L.pos i 0 = M.pos i 0) (h1 : ∀ i, L.pos i 1 = M.pos i 1)
    {X Y : Boundary V} (hX : X.IsCentred) (hY : Y.IsCentred)
    (hXp : X.pts = ((L.tracks col dir).boundary 0).pts)
    (hYp : Y.pts = ((L.tracks col dir).boundary 1).pts) {D D' : Diagram X Y}
    (hD : D.figure = (L.tracks col dir).figure) (hD' : D'.figure = (M.tracks col dir).figure) :
    D.presentedVal hθ hX hY = D'.presentedVal hθ hX hY := by
  obtain ⟨δ₁, hδ₁, hL'⟩ := L.const_near
  obtain ⟨δ₂, hδ₂, hM'⟩ := M.const_near
  have hl := min_le_left δ₁ δ₂
  have hr := min_le_right δ₁ δ₂
  have hLδ : ∀ i t, (t ≤ min δ₁ δ₂ → L.pos i t = L.pos i 0) ∧
      (1 - min δ₁ δ₂ ≤ t → L.pos i t = L.pos i 1) := fun i t =>
    ⟨fun ht => (hL' i t).1 (ht.trans hl), fun ht => (hL' i t).2 (by linarith)⟩
  have hMδ : ∀ i t, (t ≤ min δ₁ δ₂ → M.pos i t = M.pos i 0) ∧
      (1 - min δ₁ δ₂ ≤ t → M.pos i t = M.pos i 1) := fun i t =>
    ⟨fun ht => (hM' i t).1 (ht.trans hr), fun ht => (hM' i t).2 (by linarith)⟩
  have hMp : X.pts = ((M.tracks col dir).boundary 0).pts ∧
      Y.pts = ((M.tracks col dir).boundary 1).pts := by
    simp [hXp, hYp, MovingPoints.boundary, tracks, h0, h1]
  set A := L.flatten rank hrank _ (lt_min hδ₁ hδ₂) hLδ
  set B := M.flatten rank hrank _ (lt_min hδ₁ hδ₂) hMδ
  have hends : ∀ (N : Lanes k) {δ : ℝ} (hδ : 0 < δ) (h) (l : Fin k),
      (N.flatten rank hrank δ hδ h).pos l 0 = N.pos l 0 ∧
        (N.flatten rank hrank δ hδ h).pos l 1 = N.pos l 1 := fun N δ hδ h l => by
    constructor <;> refine Prod.ext ?_ rfl <;>
      simp [flatten, midBump, Real.smoothTransition.zero_of_nonpos, hδ.le, N.fst_zero, N.fst_one]
  have hAp : X.pts = ((A.tracks col dir).boundary 0).pts ∧
      Y.pts = ((A.tracks col dir).boundary 1).pts := by
    simp [hXp, hYp, MovingPoints.boundary, tracks, A, hends]
  have hBp : X.pts = ((B.tracks col dir).boundary 0).pts ∧
      Y.pts = ((B.tracks col dir).boundary 1).pts := by
    simp [hMp, MovingPoints.boundary, tracks, B, hends]
  obtain ⟨DA, hDA⟩ := (A.tracks col dir).exists_diagram X Y hAp.1 hAp.2
  obtain ⟨DB, hDB⟩ := (B.tracks col dir).exists_diagram X Y hBp.1 hBp.2
  rw [presentedVal_flatten hθ col dir L hrank hL (lt_min hδ₁ hδ₂) hLδ hX hY hXp hYp hD hDA,
    presentedVal_flatten hθ col dir M hrank hM (lt_min hδ₁ hδ₂) hMδ hX hY hMp.1 hMp.2 hD' hDB]
  refine presentedVal_eq_of_homotopy hθ col dir A B
    (fun i z => ((A.pos i z.2).1, (1 - z.1) * (A.pos i z.2).2 + z.1 * (B.pos i z.2).2))
    (fun i => ?_) (fun i u hu t => ?_) (fun i j u hu t he => ?_) ?_ (fun i t => by simp)
    (fun i t => by simp [A, B, flatten]) hX hY hAp.1 hAp.2 hDA hDB
  · exact ((A.contDiff_pos i).fst.comp contDiff_snd).prodMk
      (((contDiff_const.sub contDiff_fst).mul ((A.contDiff_pos i).snd.comp contDiff_snd)).add
      (contDiff_fst.mul ((B.contDiff_pos i).snd.comp contDiff_snd)))
  · exact ⟨(A.pos_mem i t).1,
      MovingPoints.combo_mem_Ioo (A.pos_mem i t).2 (B.pos_mem i t).2 hu.1 hu.2⟩
  · obtain ⟨he1, he2⟩ := Prod.mk.inj he
    have hs : ∀ l, (A.pos l t).2 = (L.pos l t).2 ∧ (B.pos l t).2 = (M.pos l t).2 :=
      fun l => ⟨rfl, rfl⟩
    by_cases hb : midBump (min δ₁ δ₂) t = 0
    · have hend : ∀ l, (A.pos l t).2 = (B.pos l t).2 := fun l => by
        rcases mul_eq_zero.1 hb with h | h
        · have ht := sub_nonpos.1 (Real.smoothTransition.zero_iff_nonpos.1 h)
          rw [(hs l).1, (hs l).2, (hLδ l t).1 ht, (hMδ l t).1 ht, h0]
        · have ht : 1 - min δ₁ δ₂ ≤ t := sub_nonpos.1 (Real.smoothTransition.zero_iff_nonpos.1 h)
          rw [(hs l).1, (hs l).2, (hLδ l t).2 ht, (hMδ l t).2 ht, h1]
      rw [hend i, hend j, ← add_mul, ← add_mul, sub_add_cancel, one_mul, one_mul] at he2
      exact B.pos_injective i j t (Prod.ext he1 he2)
    · have he3 := mul_left_cancel₀ hb (add_left_cancel he1)
      rw [rankDepth, rankDepth, div_left_inj' (by norm_num)] at he3
      exact hrank (Real.arctan_injective he3)
  · refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun i u _ t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · simp [A, B, flatten, midBump, Real.smoothTransition.zero_of_nonpos, sub_nonpos.2 ht,
        (hLδ i t).1 ht, (hMδ i t).1 ht, h0, (lt_min hδ₁ hδ₂).le]
      ring
    · simp [A, B, flatten, midBump, Real.smoothTransition.zero_of_nonpos, sub_nonpos.2 ht,
        (hLδ i t).2 ht, (hMδ i t).2 ht, h1, (lt_min hδ₁ hδ₂).le]
      ring

/-- Layered lanes with the same rank and the same ends have the same value. -/
theorem value_eq_of_same_ends (L M : Lanes k) {rank : Fin k → ℝ}
    (hrank : Function.Injective rank) (hL : L.Layered rank) (hM : M.Layered rank)
    (h0 : ∀ i, L.pos i 0 = M.pos i 0) (h1 : ∀ i, L.pos i 1 = M.pos i 1) :
    L.value hθ c = M.value hθ c := by
  have e0 : ((L.points c).boundary 0).pts = ((M.points c).boundary 0).pts := by
    simp [MovingPoints.boundary, tracks, h0]
  have e1 : ((L.points c).boundary 1).pts = ((M.points c).boundary 1).pts := by
    simp [MovingPoints.boundary, tracks, h1]
  obtain ⟨D, hD⟩ := (M.points c).exists_diagram _ _ e0 e1
  rw [value, presentedVal_eq_of_same_ends hθ (fun _ => c) (fun _ => true) L M hrank hL hM h0 h1
    (L.isCentred_zero c) (L.isCentred_one c) rfl rfl (L.points c).figure_diagram hD,
    M.presentedVal_eq hθ c _ _ e0 e1 hD]
  simp

/-- **Layered lanes are determined by the orders of their ends**: two families layered by the
same rank whose points are in the same orders at the bottom and at the top have the same
value. -/
theorem value_eq_of_layered (L M : Lanes k) {rank : Fin k → ℝ}
    (hrank : Function.Injective rank) (hL : L.Layered rank) (hM : M.Layered rank)
    (h0 : ∀ i j, (M.pos i 0).2 < (M.pos j 0).2 → (L.pos i 0).2 < (L.pos j 0).2)
    (h1 : ∀ i j, (L.pos i 1).2 < (L.pos j 1).2 → (M.pos i 1).2 < (M.pos j 1).2) :
    L.value hθ c = M.value hθ c := by
  let S := slide (fun i => (M.pos i 0).2) (fun i => (L.pos i 0).2) (fun i => (M.pos_mem i 0).2)
    (fun i => (L.pos_mem i 0).2) (snd_injective_of_fst M.fst_zero) h0
  let T := slide (fun i => (L.pos i 1).2) (fun i => (M.pos i 1).2) (fun i => (L.pos_mem i 1).2)
    (fun i => (M.pos_mem i 1).2) (snd_injective_of_fst L.fst_one) h1
  have hS : ∀ i, S.pos i 1 = L.pos i 0 := fun i =>
    (slide_pos_one ..).trans (Prod.ext (L.fst_zero i).symm rfl)
  have hT : ∀ i, (S.concat L hS).pos i 1 = T.pos i 0 := fun i =>
    (concat_pos_one ..).trans
      ((Prod.ext (L.fst_one i) rfl : L.pos i 1 = (1 / 2, (L.pos i 1).2)).trans
        (slide_pos_zero (fun i => (L.pos_mem i 1).2) (fun i => (M.pos_mem i 1).2)
          (snd_injective_of_fst L.fst_one) h1 i).symm)
  have h := value_eq_of_same_ends hθ c ((S.concat L hS).concat T hT) M hrank
    (Layered.concat (Layered.concat (layered_slide _ _ _ _ rank) hL hS) (layered_slide _ _ _ _ rank)
      hT) hM
    (fun i => by
      rw [concat_pos_zero, concat_pos_zero, slide_pos_zero]
      exact Prod.ext (M.fst_zero i).symm rfl)
    (fun i => by
      rw [concat_pos_one, slide_pos_one]
      exact Prod.ext (M.fst_one i).symm rfl)
  rw [← h, value_concat, value_concat, value_slide, value_slide, Category.id_comp,
    Category.comp_id]

end Lanes

end RibbonGraphB

end
