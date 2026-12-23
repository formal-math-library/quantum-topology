/-
Straight and swept pictures as figures of parts of a cube.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftSwept
import Canon.Lemmas.Skein.SLnCounit.ValuesRotation
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# The parts of a cube given by pictures

In the cube the vertex of a picture is at the second coordinate `5/8` and the height `7/10`.  The
legs of the straight picture of a row up to the time `17/10`, where they reach the bottom face,
with its coupon, form the figure of the coupon over the straight legs, and those of the swept
picture form the figure with the first leg swept over the top of the coupon.

## Main definitions

* `Skein.SLnCounit.cubePoint`: a point of a picture in the cube.
* `Skein.SLnCounit.planeRibbon`: a ribbon in the plane of the centres.
* `Skein.SLnCounit.pictureFigure`: the figure of a picture in the cube.

## Main results

* `Skein.SLnCounit.figure_straightFirst`: the figure of the straight picture.
* `Skein.SLnCounit.sweptFirstFigure_eq`: the figure of the swept picture.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- A point of a picture in the cube. -/
def cubePoint (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, p + (5 / 8, 7 / 10))

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ)

/-- The ribbon along a curve of the second coordinate and the height in the plane of the centres,
framed by the first coordinate direction. -/
def planeRibbon (I : Set ℝ) (g : ℝ → ℝ × ℝ) (σ : ℝ) : Figure (VectorCat R n v) :=
  curveFigureOn I (fun s => ((1 / 2 : ℝ), g s)) (fun _ => (1, 0, 0)) σ (colour v)

/-- The colour of the coupon of a vertex of kind `k`. -/
def vertexArrow [NeZero n] (k : Bool) : Arrow (VectorCat R n v) :=
  Arrow.mk ((listPowIso n v (!k) n).hom ≫ vertexColour v (!k))

/-- The legs of a picture up to the time `17/10` and its coupon, in the cube. -/
def pictureFigure [NeZero n] (P : LegPicture n) (k : Bool) : Figure (VectorCat R n v) :=
  (⨆ j, planeRibbon v (Icc (P.start j) (17 / 10)) (fun s => P.curve j s + (5 / 8, 7 / 10))
      (-outward k)) ⊔
    (∅, {(unitSquare.domRestrict fun q => cubePoint (P.box q), vertexArrow v k)})

variable {v} {g h : ℝ → ℝ × ℝ} {σ : ℝ}

/-- A union of figures is mapped to the union of the images. -/
theorem map_sup_figure {C : Type*} [Category C] (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (T T' : Figure C) : (T ⊔ T').map Φ = T.map Φ ⊔ T'.map Φ :=
  Prod.ext (image_union ..) (image_union ..)

/-- A plane ribbon retracted to a half of the heights. -/
theorem planeRibbon_map_squeeze (top : Bool) (hg : Differentiable ℝ g) (I : Set ℝ) :
    (planeRibbon v I g σ : Figure (VectorCat R n v)).map (squeeze top) =
      planeRibbon v I (fun s => ((g s).1, (level top + (g s).2) / 2)) σ := by
  rw [planeRibbon, curveFigureOn_map_squeeze top ((differentiable_const _).prodMk hg)]
  simp [planeRibbon, squeeze, Function.comp_def]

/-- A plane ribbon retracted to the left half. -/
theorem planeRibbon_map_lHalf (hg : Differentiable ℝ g) (I : Set ℝ) :
    (planeRibbon v I g σ : Figure (VectorCat R n v)).map (Block.tube fun _ => Block.lHalf) =
      planeRibbon v I (fun s => ((g s).1 / 2, (g s).2)) σ := by
  rw [planeRibbon, curveFigureOn_map_tube_const _ ((differentiable_const _).prodMk hg)]
  simp [planeRibbon, Block.tube, Block.app, Block.lin, Block.lHalf, Block.rect, Function.comp_def,
    div_eq_mul_inv]

/-- A plane ribbon retracted to the right half. -/
theorem planeRibbon_map_rHalf (hg : Differentiable ℝ g) (I : Set ℝ) :
    (planeRibbon v I g σ : Figure (VectorCat R n v)).map (Block.tube fun _ => Block.rHalf) =
      planeRibbon v I (fun s => ((1 + (g s).1) / 2, (g s).2)) σ := by
  rw [planeRibbon, curveFigureOn_map_tube_const _ ((differentiable_const _).prodMk hg)]
  simp [planeRibbon, Block.tube, Block.app, Block.lin, Block.rHalf, Block.rect, Function.comp_def,
    div_eq_mul_inv, add_mul]

/-- A plane ribbon over the unit interval as a part of another one. -/
theorem planeRibbon_forward {a b : ℝ} (hab : a < b) (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) (e : ∀ s ∈ Icc (0 : ℝ) 1, g s = h (a + (b - a) * s)) :
    (planeRibbon v (Icc 0 1) g σ : Figure (VectorCat R n v)) = planeRibbon v (Icc a b) h σ := by
  rw [planeRibbon, planeRibbon, ← curveFigure_comp_affine hab, curveFigure]
  exact curveFigureOn_congr zero_lt_one ((differentiable_const _).prodMk hg)
    ((differentiable_const _).prodMk (hh.comp (by fun_prop)))
    (fun s hs => by simp [e s hs]) (fun _ _ => rfl) _ _

/-- A plane ribbon over the unit interval as a part of another one run backwards. -/
theorem planeRibbon_backward {a b : ℝ} (hab : a < b) (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) (e : ∀ s ∈ Icc (0 : ℝ) 1, g s = h (b - (b - a) * s)) :
    (planeRibbon v (Icc 0 1) g σ : Figure (VectorCat R n v)) = planeRibbon v (Icc a b) h (-σ) := by
  rw [planeRibbon, planeRibbon, ← curveFigure_comp_affine_rev hab, curveFigure]
  exact curveFigureOn_congr zero_lt_one ((differentiable_const _).prodMk hg)
    ((differentiable_const _).prodMk (hh.comp (by fun_prop)))
    (fun s hs => by simp [e s hs]) (fun _ _ => rfl) _ _

/-- Two adjacent parts of a plane ribbon. -/
theorem planeRibbon_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (planeRibbon v (Icc a b) g σ ⊔ planeRibbon v (Icc b c) g σ : Figure (VectorCat R n v)) =
      planeRibbon v (Icc a c) g σ := by
  rw [planeRibbon, planeRibbon, planeRibbon, ← curveFigureOn_union, Icc_union_Icc_eq_Icc hab hbc]

variable (v)

/-- A ribbon that slides from one place to another. -/
theorem tubeFigure_slide_eq_planeRibbon (b w b' w' : ℝ) (d : Bool) :
    (RibbonDiagramB.point ((colour v, d) : VectorCat R n v × Bool)).tubeFigure
        (Block.slide (Block.rect 0 1 b w) (Block.rect 0 1 b' w')) =
      planeRibbon v (Icc 0 1) (fun t => ((b + w / 2) + smoothStep (1 / 3) (2 / 3) t *
        (b' + w' / 2 - (b + w / 2)), t)) (outward d) := by
  have hP : ContDiff ℝ ∞ (Block.slide (Block.rect 0 1 b w) (Block.rect 0 1 b' w')) := by
    unfold Block.slide
    exact ((contDiff_const.sub (contDiff_smoothStep _ _)).smul contDiff_const).add
      ((contDiff_smoothStep _ _).smul contDiff_const)
  rw [Boundary.tubeFigure_eq_iSup_curveFigure _ hP]
  simp only [RibbonDiagramB.point, mem_singleton_iff, iSup_iSup_eq_left, curveFigure, planeRibbon]
  congr 1 <;> funext t <;> simp [Block.slide, Block.app, Block.lin, Block.rect]
  ring

/-- A leg below a coupon. -/
theorem legFigure_eq_planeRibbon (b w : ℝ) (d : Bool) :
    legFigure false (Block.rect 0 1 b w) ((colour v, d) : VectorCat R n v × Bool) =
      planeRibbon v (Icc 0 1) (fun s => ((b + w / 2) + smoothStep (1 / 3) (2 / 3) s *
        (1 / 4 - (b + w / 2) / 2), s / 3)) (outward d) := by
  have e : ((Block.rect 0 1 b w).app (1 / 2, 1 / 2)).2 = b + w / 2 := by
    simp [Block.app, Block.rect]; ring
  have e' : ∀ y, leg false y =
      fun s => ((1 / 2 : ℝ), y + smoothStep (1 / 3) (2 / 3) s * (1 / 4 - y / 2), s / 3) := fun y =>
    funext fun s => by simp [leg]
  simp only [legFigure, planeRibbon, curveFigureOn, e, e']

/-- An arc of a turn. -/
theorem turnFigure_eq_planeRibbon (top k : Bool) :
    turnFigure (R := R) (n := n) v top k = planeRibbon v (Icc 0 1)
      (fun s => (1 / 4 + smoothStep (1 / 3) (2 / 3) s / 2, level top - outward top * arcHeight s))
      (-outward (if top then k else !k)) := by
  simp only [turnFigure, Boundary.arcsFigure, RibbonDiagramB.point, mem_singleton_iff,
    iSup_iSup_eq_left, arcFigure_eq_curveFigure, curveFigure, planeRibbon]
  congr 1
  · funext s
    simp [arc]
    ring
  · funext s
    simp [arcFraming]

/-- The places of a row. -/
theorem places_rowW (k : Bool) : ∀ m,
    places (rowW (R := R) (n := n) v k m) = List.ofFn fun j : Fin m =>
      Block.rect 0 1 (1 - (1 / 2) ^ (j : ℕ)) ((1 / 2) ^ ((j : ℕ) + 1))
  | 0 => rfl
  | m + 1 => by
    rw [rowW, places, letterW, places, places_rowW k m, List.ofFn_succ, List.map_ofFn]
    simp [Block.comp, Block.one, Block.app, Block.lin, Block.lHalf, Block.rHalf, Block.rect,
      Function.comp_def, pow_succ]
    funext j
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    ring

/-- The signed colours of a row. -/
theorem ends_rowW (k : Bool) : ∀ m,
    ends (rowW (R := R) (n := n) v k m) = List.ofFn fun _ : Fin m => (colour v, k)
  | 0 => rfl
  | m + 1 => by
    rw [rowW, ends, letterW, ends, ends_rowW k m, List.ofFn_succ]
    rfl

/-- The left half of a block of the centre line. -/
theorem lHalf_comp_rect (b w : ℝ) :
    Block.lHalf.comp (Block.rect 0 1 b w) = Block.rect 0 1 (b / 2) (w / 2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Block.comp, Block.app, Block.lin, Block.lHalf, Block.rect] <;> ring

/-- The right half of a block of the centre line. -/
theorem rHalf_comp_rect (b w : ℝ) :
    Block.rHalf.comp (Block.rect 0 1 b w) = Block.rect 0 1 ((1 + b) / 2) (w / 2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Block.comp, Block.app, Block.lin, Block.rHalf, Block.rect] <;> ring

/-- A supremum over a list given by a function. -/
theorem iSup_mem_ofFn {α β : Type*} [CompleteLattice β] {m : ℕ} (f : Fin m → α) (F : α → β) :
    ⨆ z ∈ List.ofFn f, F z = ⨆ j, F (f j) := by
  simp [List.mem_ofFn, iSup_exists, iSup_comm]

/-- Two lists given by functions, zipped. -/
theorem zip_ofFn {α β : Type*} {m : ℕ} (f : Fin m → α) (g : Fin m → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun j => (f j, g j) :=
  List.ext_getElem (by simp) fun i _ _ => by simp

/-- A supremum over a concatenation. -/
theorem iSup_mem_append {α β : Type*} [CompleteLattice β] (l l' : List α) (F : α → β) :
    ⨆ z ∈ l ++ l', F z = (⨆ z ∈ l, F z) ⊔ ⨆ z ∈ l', F z := by
  simp [iSup_or, iSup_sup_eq]

/-- A supremum over the first index and the others. -/
theorem iSup_fin_succ {β : Type*} [CompleteLattice β] {m : ℕ} (f : Fin (m + 1) → β) :
    ⨆ j, f j = f 0 ⊔ ⨆ j : Fin m, f j.succ :=
  le_antisymm (iSup_le fun j => Fin.cases le_sup_left (fun i => le_sup_of_le_right
    (le_iSup (fun i => f i.succ) i)) j) (sup_le (le_iSup f 0) (iSup_le fun i => le_iSup f i.succ))

/-- A supremum over the last index and the others. -/
theorem iSup_fin_castSucc {β : Type*} [CompleteLattice β] {m : ℕ} (f : Fin (m + 1) → β) :
    ⨆ j, f j = (⨆ j : Fin m, f j.castSucc) ⊔ f (Fin.last m) :=
  le_antisymm (iSup_le fun j => Fin.lastCases le_sup_right (fun i => le_sup_of_le_left
    (le_iSup (fun i => f i.castSucc) i)) j)
    (sup_le (iSup_le fun i => le_iSup f i.castSucc) (le_iSup f _))

/-- The colour of a coupon over a row of the kind `k`. -/
theorem arrow_rowHom [NeZero n] {k : Bool} {X : FreeMonoidalCategory (VectorCat R n v × Bool)}
    (e : obj X ≅ ⟨genPow (!k) n⟩) (he : Preserves e.hom)
    (hX : ends X = List.replicate n (colour v, k)) :
    Arrow.mk ((rowIso X).hom ≫ rowHom v e ≫ (rowIso FreeMonoidalCategory.unit).inv) =
      vertexArrow v k := by
  have h : tensorList (endObjs X) =
      tensorList (List.replicate n (⟨.gen (!k)⟩ : VectorCat R n v)) := by
    rw [endObjs_eq_map, hX, List.map_replicate]
    cases k <;> rfl
  rw [← eqToHom_listPowIso_comp_vertexColour v he h]
  exact arrow_mk_eqToHom_comp h _

/-- The identity block as a rectangle. -/
theorem one_eq_rect : Block.one = Block.rect 0 1 0 1 :=
  rfl

/-- The image of a coloured square. -/
theorem map_coupon_figure {C : Type*} [Category C] (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (f : unitSquare → ℝ × ℝ × ℝ) (a : Arrow C) :
    Figure.map Φ ((∅, {(f, a)}) : Figure C) = (∅, {(Φ ∘ f, a)}) :=
  Prod.ext (image_empty _) image_singleton

/-- The vertical ribbons over one letter. -/
theorem cylinder_letterW (d : Bool) :
    (boundary (letterW (R := R) (n := n) v d)).cylinder =
      planeRibbon v (Icc 0 1) (fun t => ((1 / 2 : ℝ), t)) (outward d) := by
  rw [Boundary.cylinder_eq_iSup_curveFigure]
  simp only [letterW, boundary, RibbonDiagramB.point, mem_singleton_iff, iSup_iSup_eq_left]
  rfl

/-- The vertical ribbons over a row. -/
theorem cylinder_rowW (k : Bool) (m : ℕ) :
    (boundary (rowW (R := R) (n := n) v k m)).cylinder =
      ⨆ j : Fin m, planeRibbon v (Icc 0 1)
        (fun t => (1 - 3 / 4 * (1 / 2) ^ (j : ℕ), t)) (outward k) := by
  have e : (boundary (rowW (R := R) (n := n) v k m)).pts = range fun j : Fin m =>
      ((((1 / 2 : ℝ), 1 - 3 / 4 * (1 / 2) ^ (j : ℕ)) : ℝ × ℝ), ((1 : ℝ), (0 : ℝ)),
        (colour v : VectorCat R n v), k) := by
    rw [boundary_pts_eq, places_rowW, ends_rowW, zip_ofFn]
    ext a
    simp only [mem_iUnion, List.mem_ofFn, exists_prop, mem_range]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, b, rfl, rfl⟩
      refine ⟨j, ?_⟩
      simp [Boundary.movePt, Block.app, Block.lin, Block.rect, pow_succ]
      ring
    · rintro ⟨j, rfl⟩
      refine ⟨_, ⟨j, rfl⟩, _, rfl, ?_⟩
      simp [Boundary.movePt, Block.app, Block.lin, Block.rect, pow_succ]
      ring
  rw [Boundary.cylinder_eq_iSup_curveFigure, e, iSup_range]
  rfl

variable {m : ℕ} (k : Bool)

/-- The places and colours of the straight row. -/
theorem legs_firstRow :
    (⨆ z ∈ (places (firstRow (R := R) (m := m) v k)).zip (ends (firstRow (R := R) (m := m) v k)),
        legFigure false z.1 z.2) =
      ⨆ j : Fin (m + 1), planeRibbon (R := R) (n := m + 1) v (Icc 0 1) (fun s => (rowPlace j +
        smoothStep (1 / 3) (2 / 3) s * (1 / 4 - rowPlace j / 2), s / 3)) (outward k) := by
  simp only [firstRow, places, ends, places_rowW, ends_rowW, List.map_nil, List.append_nil,
    List.map_ofFn]
  rw [zip_ofFn, iSup_mem_ofFn]
  refine iSup_congr fun j => ?_
  simp only [Function.comp_apply, lHalf_comp_rect, legFigure_eq_planeRibbon]
  have : rowPlace j = (1 - (1 / 2 : ℝ) ^ (j : ℕ)) / 2 + (1 / 2) ^ ((j : ℕ) + 1) / 2 / 2 := by
    simp [rowPlace, pow_succ]; ring
  rw [this]

/-- **The figure of the coupon over the straight legs.** -/
theorem figure_straightFirst {θ : Fin (m + 1) → ℝ}
    (hP : (straightPicture θ (fun j : Fin (m + 1) => rowPlace j) 1).IsGood θ) :
    (straightFirst (R := R) (m := m) v k).figure =
      pictureFigure v (straightPicture θ (fun j : Fin (m + 1) => rowPlace j) 1) k := by
  set y : Fin (m + 1) → ℝ := fun j => rowPlace j
  have hy : IsRow y := isRow_rowPlace (m + 1)
  set P := straightPicture θ y 1
  have hcv : ∀ j, Differentiable ℝ fun s => P.curve j s + ((5 / 8, 7 / 10) : ℝ × ℝ) := fun j =>
    ((hP.curve_contDiff j).differentiable (by simp)).add_const _
  simp only [straightFirst, RibbonDiagramB.figure]
  rw [legs_firstRow, pictureFigure]
  simp only [places, ends, List.zip_nil_right, List.not_mem_nil, iSup_false, iSup_bot, sup_bot_eq]
  congr 1
  · refine iSup_congr fun j => ?_
    have hS : Differentiable ℝ (smoothStep (1 / 3) (2 / 3)) :=
      (contDiff_smoothStep _ _).differentiable (by simp)
    rw [planeRibbon_backward (show (41 / 30 : ℝ) < 17 / 10 by norm_num) (by fun_prop) (hcv j)
      fun s hs => ?_]
    · rfl
    · show _ = P.curve j _ + _
      simp only [P, straightPicture, one_mul]
      rw [hy.linesPicture_curve θ j (by linarith [hs.2]) (by linarith [hs.1]), lineSlide]
      simp only [Prod.mk_add_mk, rowCoord, add_zero]
      rw [show 51 / 10 - 3 * (17 / 10 - (17 / 10 - 41 / 30) * s) = s by ring]
      exact Prod.ext (by simp [y]; ring) (by simp; ring)
  · refine congrArg (fun w => ((∅, {w}) : Figure (VectorCat R (m + 1) v))) (Prod.ext ?_
      (arrow_rowHom v (X := firstRow v k) ((ρ_ (obj (rowW v k (m + 1)))) ≪≫ rowGenIso v k (m + 1))
        ((Preserves.rightUnitor _).comp (Preserves.rowGenIso v k (m + 1))) ?_))
    · funext q
      simp [RibbonDiagramB.square, cubePoint, P, straightPicture, LegPicture.box]
      constructor <;> ring
    · rw [firstRow, ends, ends, List.append_nil, ends_rowW, List.ofFn_const]

/-- A smooth step as the middle third of the unit interval. -/
theorem smoothStep_eq_third {a b x t : ℝ} (h : (x - a) / (b - a) = 3 * t - 1) :
    smoothStep a b x = smoothStep (1 / 3) (2 / 3) t := by
  rw [smoothStep, smoothStep, h]
  congr 1
  ring

/-- A smooth step as the middle third of the unit interval, backwards. -/
theorem smoothStep_eq_third_rev {a b x t : ℝ} (h : (x - a) / (b - a) = 2 - 3 * t) :
    smoothStep a b x = 1 - smoothStep (1 / 3) (2 / 3) t := by
  rw [← smoothStep_third_one_sub]
  exact smoothStep_eq_third (by rw [h]; ring)

/-- **The figure with the first leg swept is the swept picture in the cube.** -/
theorem sweptFirstFigure_eq {θ : Fin (m + 1) → ℝ}
    (hP : (sweptPicture θ (fun j : Fin m => rowPlace (j + 1)) (fun j : Fin m => layerPlace j)
      1).IsGood θ) :
    sweptFirstFigure (R := R) (m := m) v k =
      pictureFigure v (sweptPicture θ (fun j : Fin m => rowPlace (j + 1))
        (fun j : Fin m => layerPlace j) 1) k := by
  set y : Fin m → ℝ := fun j => rowPlace (j + 1)
  set g : Fin m → ℝ := fun j => layerPlace j
  have hy : IsSweptRow y g := isSweptRow_rowPlace m
  set P := sweptPicture θ y g 1
  set H : Fin (m + 1) → ℝ → ℝ × ℝ := fun j s => P.curve j s + (5 / 8, 7 / 10)
  have hH : ∀ j, Differentiable ℝ (H j) := fun j =>
    ((hP.curve_contDiff j).differentiable (by simp)).add_const _
  have hloop : ∀ s ∈ Icc (-2 / 15 : ℝ) 2, H (Fin.last m) s =
      (loopTrack (s + 2 / 15) + 5 / 8, (loopPoint (s + 2 / 15)).2 + 7 / 10) := fun s hs => by
    simp only [H, P, sweptPicture, Fin.snoc_last, IsSweptRow.loopPicture_curve_last θ y hs,
      loopShift, one_mul]
    exact Prod.ext (by simp) (by simp)
  have hline : ∀ (j : Fin m) s, 21 / 20 ≤ s → s ≤ 2 →
      H j.castSucc s = (y j + sweepSlide (y j) (g j) s, 17 / 10 - s) := fun j s h1 h2 => by
    simp only [H, P, sweptPicture, Fin.snoc_castSucc, hy.loopPicture_curve_castSucc θ j h1 h2,
      rowCoord, one_mul]
    exact Prod.ext (by simp; ring) (by simp; ring)
  -- the parts of the two kinds of legs
  set Q : ℝ → ℝ → Figure (VectorCat R (m + 1) v) := fun a b =>
    planeRibbon v (Icc (a / 144 - 2 / 15) (b / 144 - 2 / 15)) (H (Fin.last m)) (-outward k)
  set W : Fin m → ℝ → ℝ → Figure (VectorCat R (m + 1) v) := fun j a b =>
    planeRibbon v (Icc (17 / 10 - b / 144) (17 / 10 - a / 144)) (H j.castSucc) (-outward k)
  set K : Figure (VectorCat R (m + 1) v) :=
    (∅, {(unitSquare.domRestrict fun q => cubePoint (P.box q), vertexArrow v k)})
  have hR : pictureFigure v P k =
      (⨆ j, (W j 81 84 ⊔ W j 72 81 ⊔ W j 0 72)) ⊔
        (Q 0 3 ⊔ Q 3 12 ⊔ Q 12 84 ⊔ Q 84 93 ⊔ Q 93 102 ⊔ Q 102 120 ⊔ Q 120 156 ⊔ Q 156 174 ⊔
          Q 174 183 ⊔ Q 183 192 ⊔ Q 192 264) ⊔ K := by
    rw [pictureFigure, iSup_fin_castSucc]
    refine congrArg (· ⊔ K) (congrArg₂ (· ⊔ ·) (iSup_congr fun j => ?_) ?_)
    · simp only [W]
      rw [planeRibbon_union (by norm_num) (by norm_num), planeRibbon_union (by norm_num)
        (by norm_num)]
      norm_num [P, sweptPicture, H]
    · simp only [Q]
      repeat rw [planeRibbon_union (by norm_num) (by norm_num)]
      norm_num [P, sweptPicture, H]
  rw [hR]
  have hS : ∀ a b, Differentiable ℝ (smoothStep a b) := fun a b =>
    (contDiff_smoothStep a b).differentiable (by simp)
  have hA : Differentiable ℝ arcHeight := by
    show Differentiable ℝ fun s => s - (2 * s - 1) * smoothStep (1 / 3) (2 / 3) s
    fun_prop
  simp only [sweptFirstFigure, sweptFirstMiddle, RibbonDiagramB.figure, cylinder_rowW,
    cylinder_letterW, turnFigure_eq_planeRibbon, iSup_fin_succ (β := Figure _)]
  simp only [rowW, turnRow, places, ends, letterW,
    places_rowW, ends_rowW, List.map_cons, List.map_nil, List.map_append, List.map_ofFn,
    List.cons_append, List.nil_append, List.append_assoc, Function.comp_def,
    one_eq_rect, lHalf_comp_rect, rHalf_comp_rect]
  simp (disch := simp) only [List.zip_cons_cons, List.zip_append,
    List.zip_nil_right, zip_ofFn, iSup_mem_append, iSup_mem_ofFn, List.mem_cons,
    List.not_mem_nil, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, iSup_false, iSup_bot,
    sup_bot_eq, tubeFigure_slide_eq_planeRibbon, legFigure_eq_planeRibbon]
  simp (disch := fun_prop) only [map_sup_figure, Figure.map_iSup, map_coupon_figure,
    planeRibbon_map_squeeze, planeRibbon_map_lHalf, planeRibbon_map_rHalf]
  simp only [level, outward, if_true, Bool.false_eq_true, if_false]
  refine Eq.trans (b := (Q 192 264 ⊔ ⨆ j, W j 0 72) ⊔ Q 12 84 ⊔
    ((Q 183 192 ⊔ ((⨆ j, W j 72 81) ⊔ (Q 3 12 ⊔ Q 84 93))) ⊔
      (Q 174 183 ⊔ (((⨆ j, W j 81 84) ⊔ Q 0 3) ⊔ K ⊔ Q 93 102)) ⊔
      (Q 156 174 ⊔ Q 102 120) ⊔ Q 120 156)) ?_ (by ac_rfl)
  have hpos : ∀ {a b : ℝ}, a < b → ∀ s ∈ Icc (0 : ℝ) 1,
      a ≤ a + (b - a) * s ∧ a + (b - a) * s ≤ b ∧ a ≤ b - (b - a) * s ∧ b - (b - a) * s ≤ b :=
    fun hab s hs => by
      have h0 := mul_nonneg (sub_pos.2 hab).le hs.1
      have h1 := mul_nonneg (sub_pos.2 hab).le (sub_nonneg.2 hs.2)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hQ : ∀ {f : ℝ → ℝ × ℝ} {a b σ : ℝ}, 0 ≤ a → a < b → b ≤ 264 → Differentiable ℝ f →
      (σ = -outward k ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, u = (a + (b - a) * s) / 144 →
          a / 144 ≤ u → u ≤ b / 144 → f s = (loopTrack u + 5 / 8, (loopPoint u).2 + 7 / 10)) ∨
        (σ = outward k ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, u = (b - (b - a) * s) / 144 →
          a / 144 ≤ u → u ≤ b / 144 → f s = (loopTrack u + 5 / 8, (loopPoint u).2 + 7 / 10)) →
      planeRibbon v (Icc 0 1) f σ = Q a b := by
    intro f a b σ ha hab hb hf h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine planeRibbon_forward (by linarith) hf (hH _) fun s hs => ?_
      obtain ⟨h1, h2, -, -⟩ := hpos hab s hs
      rw [hloop _ ⟨by linarith, by linarith⟩, h s hs _ rfl (by linarith) (by linarith)]
      ring_nf
    · refine planeRibbon_backward (by linarith) hf (hH _) fun s hs => ?_
      obtain ⟨-, -, h1, h2⟩ := hpos hab s hs
      rw [hloop _ ⟨by linarith, by linarith⟩, h s hs _ rfl (by linarith) (by linarith)]
      ring_nf
  have hW : ∀ (j : Fin m) {f : ℝ → ℝ × ℝ} {a b σ : ℝ}, 0 ≤ a → a < b → b ≤ 84 →
      Differentiable ℝ f → σ = outward k →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ w, w = (a + (b - a) * s) / 144 → a / 144 ≤ w → w ≤ b / 144 →
        f s = (y j + ((g j - y j) * smoothStep (25 / 48) (26 / 48) w +
          (couponPlace (g j) - g j) * smoothStep (82 / 144) (83 / 144) w), w)) →
      planeRibbon v (Icc 0 1) f σ = W j a b := by
    intro j f a b σ ha hab hb hf hσ h
    subst hσ
    refine planeRibbon_backward (by linarith) hf (hH _) fun s hs => ?_
    obtain ⟨h1, h2, -, -⟩ := hpos hab s hs
    rw [hline j _ (by linarith) (by linarith), h s hs _ rfl (by linarith) (by linarith),
      sweepSlide]
    ring_nf
  repeat' refine congrArg₂ (fun a b => a ⊔ b) ?_ ?_
  · refine hQ (by norm_num) (by norm_num) le_rfl (by fun_prop)
      (.inr ⟨rfl, fun s hs u hu hl hr => ?_⟩)
    rw [loopTrack_of_ge (by linarith), loopPoint_of_ge (by linarith), capStep]
    rw [smoothStep_of_ge (show (3 / 4 : ℝ) < 19 / 24 by norm_num) (by linarith),
      smoothStep_of_ge (show (11 / 12 : ℝ) < 1 by norm_num) (by linarith),
      smoothStep_of_ge (show (62 / 48 : ℝ) < 63 / 48 by norm_num) (by linarith)]
    subst hu
    ext <;> norm_num
    ring
  · refine iSup_congr fun i => hW i le_rfl (by norm_num) (by norm_num) (by fun_prop) rfl
      fun s hs w hw hl hr => ?_
    rw [smoothStep_of_le (show (25 / 48 : ℝ) < 26 / 48 by norm_num) (by linarith),
      smoothStep_of_le (show (82 / 144 : ℝ) < 83 / 144 by norm_num) (by linarith)]
    subst hw
    ext <;> simp [y, rowPlace, pow_succ] <;> ring
  · refine hQ (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (.inl ⟨rfl, fun s hs u hu hl hr => ?_⟩)
    rw [loopTrack_of_le (by linarith), loopPoint, capStep, cupStep,
      smoothStep_eq_third (a := 1 / 4) (b := 5 / 12) (x := u) (t := s) (by subst hu; ring)]
    rw [smoothStep_of_ge (show (1 / 144 : ℝ) < 2 / 144 by norm_num) (by linarith),
      smoothStep_of_ge (show (2 / 48 : ℝ) < 3 / 48 by norm_num) (by linarith),
      smoothStep_of_le (show (11 / 12 : ℝ) < 1 by norm_num) (by linarith)]
    subst hu
    ext <;> simp [arcHeight] <;> ring
  · refine hQ (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (.inr ⟨rfl, fun s hs u hu hl hr => ?_⟩)
    rw [loopTrack_of_ge (by linarith), loopPoint_of_ge (by linarith), capStep,
      smoothStep_eq_third_rev (a := 62 / 48) (b := 63 / 48) (x := u) (t := s) (by subst hu; ring)]
    rw [smoothStep_of_ge (show (3 / 4 : ℝ) < 19 / 24 by norm_num) (by linarith),
      smoothStep_of_ge (show (11 / 12 : ℝ) < 1 by norm_num) (by linarith)]
    subst hu
    ext <;> norm_num <;> ring
  · refine iSup_congr fun i => hW i (by norm_num) (by norm_num) (by norm_num) (by fun_prop) rfl
      fun s hs w hw hl hr => ?_
    rw [smoothStep_eq_third (a := 25 / 48) (b := 26 / 48) (x := w) (t := s) (by subst hw; ring)]
    rw [smoothStep_of_le (show (82 / 144 : ℝ) < 83 / 144 by norm_num) (by linarith)]
    subst hw
    ext <;> simp [y, g, rowPlace, layerPlace, pow_succ] <;> ring
  · refine hQ (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (.inr ⟨rfl, fun s hs u hu hl hr => ?_⟩)
    rw [loopTrack_of_le (by linarith), loopPoint_of_le (by linarith), cupStep,
      smoothStep_eq_third_rev (a := 2 / 48) (b := 3 / 48) (x := u) (t := s) (by subst hu; ring)]
    rw [smoothStep_of_ge (show (1 / 144 : ℝ) < 2 / 144 by norm_num) (by linarith),
      smoothStep_of_le (show (1 / 4 : ℝ) < 5 / 12 by norm_num) (by linarith)]
    subst hu
    ext <;> norm_num <;> ring
  · refine hQ (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (.inl ⟨by cases k <;> simp [outward], fun s hs u hu hl hr => ?_⟩)
    rw [loopTrack_of_ge (by linarith), loopPoint_of_mem (by linarith) (by linarith), capStep]
    rw [smoothStep_of_le (show (3 / 4 : ℝ) < 19 / 24 by norm_num) (by linarith),
      smoothStep_of_le (show (11 / 12 : ℝ) < 1 by norm_num) (by linarith),
      smoothStep_of_le (show (62 / 48 : ℝ) < 63 / 48 by norm_num) (by linarith)]
    subst hu
    ext <;> norm_num
    ring
  · refine hQ (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (.inr ⟨rfl, fun s hs u hu hl hr => ?_⟩)
    rw [loopTrack_of_ge (by linarith), loopPoint_of_ge (by linarith), capStep]
    rw [smoothStep_of_ge (show (3 / 4 : ℝ) < 19 / 24 by norm_num) (by linarith),
      smoothStep_of_ge (show (11 / 12 : ℝ) < 1 by norm_num) (by linarith),
      smoothStep_of_le (show (62 / 48 : ℝ) < 63 / 48 by norm_num) (by linarith)]
    subst hu
    ext <;> norm_num
    ring
  · refine iSup_congr fun i => hW i (by norm_num) (by norm_num) le_rfl (by fun_prop) rfl
      fun s hs w hw hl hr => ?_
    rw [smoothStep_eq_third (a := 82 / 144) (b := 83 / 144) (x := w) (t := s) (by subst hw; ring)]
    rw [smoothStep_of_ge (show (25 / 48 : ℝ) < 26 / 48 by norm_num) (by linarith)]
    subst hw
    ext <;> simp [y, g, rowPlace, layerPlace, couponPlace, pow_succ] <;> ring
  · refine hQ le_rfl (by norm_num) (by norm_num) (by fun_prop)
      (.inr ⟨rfl, fun s hs u hu hl hr => ?_⟩)
    rw [loopTrack_of_le (by linarith), loopPoint_of_le (by linarith), cupStep,
      smoothStep_eq_third_rev (a := 1 / 144) (b := 2 / 144) (x := u) (t := s) (by subst hu; ring)]
    rw [smoothStep_of_le (show (2 / 48 : ℝ) < 3 / 48 by norm_num) (by linarith),
      smoothStep_of_le (show (1 / 4 : ℝ) < 5 / 12 by norm_num) (by linarith)]
    subst hu
    ext <;> norm_num <;> ring
  · refine congrArg (fun w => ((∅, {w}) : Figure (VectorCat R (m + 1) v))) (Prod.ext ?_
      (arrow_rowHom v (X := (rowW v k m).tensor (letterW v k)) (snocGenIso v k m)
        (Preserves.snocGenIso v k m) ?_))
    · funext q
      simp [RibbonDiagramB.square, cubePoint, P, sweptPicture, LegPicture.box, squeeze,
        Block.tube, Block.app, Block.lHalf, Block.rHalf, Block.rect, level]
      constructor <;> ring
    · rw [letterW, ends, ends_rowW, ends, List.ofFn_const, ← List.replicate_succ']
  · refine hQ (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (.inl ⟨by cases k <;> simp [outward], fun s hs u hu hl hr => ?_⟩)
    rw [loopTrack_of_ge (by linarith), loopPoint_of_mem (by linarith) (by linarith), capStep]
    rw [smoothStep_of_le (show (3 / 4 : ℝ) < 19 / 24 by norm_num) (by linarith),
      smoothStep_of_le (show (11 / 12 : ℝ) < 1 by norm_num) (by linarith),
      smoothStep_of_le (show (62 / 48 : ℝ) < 63 / 48 by norm_num) (by linarith)]
    subst hu
    ext <;> norm_num
    ring
  · refine hQ (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (.inr ⟨rfl, fun s hs u hu hl hr => ?_⟩)
    rw [loopTrack_of_ge (by linarith), loopPoint_of_ge (by linarith), capStep]
    rw [smoothStep_of_ge (show (3 / 4 : ℝ) < 19 / 24 by norm_num) (by linarith),
      smoothStep_of_ge (show (11 / 12 : ℝ) < 1 by norm_num) (by linarith),
      smoothStep_of_le (show (62 / 48 : ℝ) < 63 / 48 by norm_num) (by linarith)]
    subst hu
    ext <;> norm_num
    ring
  · refine hQ (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (.inl ⟨by cases k <;> simp [outward], fun s hs u hu hl hr => ?_⟩)
    rw [loopTrack_of_ge (by linarith), loopPoint_of_mem (by linarith) (by linarith), capStep,
      smoothStep_eq_third (a := 3 / 4) (b := 19 / 24) (x := u) (t := s) (by subst hu; ring)]
    rw [smoothStep_of_le (show (11 / 12 : ℝ) < 1 by norm_num) (by linarith),
      smoothStep_of_le (show (62 / 48 : ℝ) < 63 / 48 by norm_num) (by linarith)]
    subst hu
    ext <;> norm_num <;> ring
  · refine hQ (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (.inr ⟨by cases k <;> simp [outward], fun s hs u hu hl hr => ?_⟩)
    rw [loopTrack_of_ge (by linarith), loopPoint, cupStep, capStep,
      smoothStep_eq_third_rev (a := 11 / 12) (b := 1) (x := u) (t := s) (by subst hu; ring)]
    rw [smoothStep_of_ge (show (3 / 4 : ℝ) < 19 / 24 by norm_num) (by linarith),
      smoothStep_of_ge (show (1 / 4 : ℝ) < 5 / 12 by norm_num) (by linarith),
      smoothStep_of_le (show (62 / 48 : ℝ) < 63 / 48 by norm_num) (by linarith)]
    subst hu
    ext <;> simp [arcHeight] <;> ring

end Skein.SLnCounit

end
