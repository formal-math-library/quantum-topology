/-
Crossing points give the braiding and a turning point gives the twist.
-/
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.CrossTracks
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.ForkLaws
import Canon.Lemmas.RibbonGraph.TubePoints

/-!
# Turns

The two points at the planes of a pair, exchanged with the first in front, and fused, are fused
and then braided. A point whose framing makes one full turn, from the first coordinate direction
towards the second, is the twist.

## Main definitions

* `RibbonGraphB.SkeinCat.pairFrame`: the framed points at the planes of a pair.

## Main statements

* `RibbonGraphB.SkeinCat.pts_pairJuxtapose_points`: their boundary.
* `RibbonGraphB.SkeinCat.fork_braiding`, `pointCoupon_map_twist`.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold Real

universe w v u

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

/-- The framed centre of a plane of a pair. -/
def pairFrame (i : Fin 2) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (pairMap i 0 (1 / 2, 1 / 2), fderiv ℝ (pairMap i 0) (1 / 2, 1 / 2) (1, 0))

/-- The framed points of a row of two entries. -/
def pairEnd (i : Fin 2) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((1 / 2, 1 / 2 + pairSign i / 4), (1, 0))

theorem pairFrame_row (i : Fin 2) :
    (pairFrame i).1.1 = 1 / 2 ∧ (pairFrame i).2.2 = 0 ∧ 0 < (pairFrame i).2.1 := by
  obtain ⟨h, c, hc, he⟩ := pairMap_line i 0 (p := (1 / 2, 1 / 2)) rfl
  have e : (pairFrame i).2 = (c, 0) := he
  exact ⟨h, by rw [e], by rw [e]; exact hc⟩

theorem strictMono_pairFrame : StrictMono fun i => (pairFrame i).1.2 := by
  have h0 : 0 < pairSign 0 * ((pairFrame 0).1.2 - 1 / 2) :=
    range_pairPlane_le 0 ((pairPlane 0).mem_range _)
  have h1 : 0 < pairSign 1 * ((pairFrame 1).1.2 - 1 / 2) :=
    range_pairPlane_le 1 ((pairPlane 1).mem_range _)
  simp [pairSign] at h0 h1
  intro i j hij
  match i, j with
  | 0, 1 => show (pairFrame 0).1.2 < (pairFrame 1).1.2; linarith
  | 0, 0 | 1, 0 | 1, 1 => exact absurd hij (by decide)

/-- The motion from the centres of the planes to the row of two. -/
def pairPath (i : Fin 2) (t : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (1 - smoothStep (1 / 3) (2 / 3) t) • pairFrame i + smoothStep (1 / 3) (2 / 3) t • pairEnd i

theorem pairPath_zero (i : Fin 2) : pairPath i 0 = pairFrame i := by
  rw [pairPath, smoothStep_of_le (by norm_num) (by norm_num)]
  simp

theorem pairPath_one (i : Fin 2) : pairPath i 1 = pairEnd i := by
  rw [pairPath, smoothStep_of_ge (by norm_num) (by norm_num)]
  simp

theorem isRowPath_pairPath : IsRowPath pairPath := by
  refine IsRowPath.mk' (fun i => ((contDiff_const.sub (contDiff_smoothStep _ _)).smul
    contDiff_const).add ((contDiff_smoothStep _ _).smul contDiff_const)) (fun i => ?_) (fun i => ?_)
    (fun t _ i => ?_) (fun t _ i => ?_) fun t _ => ?_
  · filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
    rw [pairPath_zero]
    rw [pairPath, smoothStep_of_le (by norm_num) ht]
    simp
  · filter_upwards [eventually_ge_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with t ht
    rw [pairPath_one]
    rw [pairPath, smoothStep_of_ge (by norm_num) ht]
    simp
  · simp [pairPath, pairEnd, (pairFrame_row i).1]
    ring
  · refine ⟨by simp [pairPath, pairEnd, (pairFrame_row i).2.1], ?_⟩
    exact convex_Ioi (0 : ℝ) (pairFrame_row i).2.2 (show (0 : ℝ) < 1 from one_pos)
      (sub_nonneg.2 (smoothStep_le_one _ _ t)) (smoothStep_nonneg _ _ t) (sub_add_cancel _ _)
  · intro i j hij
    match i, j with
    | 0, 1 =>
      have h := strictMono_pairFrame (show (0 : Fin 2) < 1 by decide)
      have h' : (pairEnd 0).1.2 < (pairEnd 1).1.2 := by simp [pairEnd, pairSign]; norm_num
      have h'' := convex_Ioi (0 : ℝ) (sub_pos.2 h) (sub_pos.2 h')
        (sub_nonneg.2 (smoothStep_le_one (1 / 3) (2 / 3) t)) (smoothStep_nonneg _ _ t)
        (sub_add_cancel _ _)
      simp [pairPath] at h'' ⊢
      linarith
    | 0, 0 | 1, 0 | 1, 1 => exact absurd hij (by decide)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
theorem pts_rowBoundary_pointRow (a : C) : (rowBoundary (pointRow a)).pts =
    {((⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a, true)} :=
  image_singleton (a := (((1 / 2, 1 / 2) : ℝ × ℝ), ((1, 0) : ℝ × ℝ), a, true))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
theorem pts_rowBoundary_pair (a b : C) :
    (rowBoundary ((pointRow a).tensor (pointRow b))).pts = framedPoints pairEnd ![a, b] := by
  show _ '' (Boundary.movePt Block.lHalf '' {((1 / 2, 1 / 2), (1, 0), a, true)} ∪
    Boundary.movePt Block.rHalf '' {((1 / 2, 1 / 2), (1, 0), b, true)}) = _
  rw [image_singleton, image_singleton, image_union, image_singleton, image_singleton]
  ext z
  have hl : Block.lHalf.app (1 / 2, 1 / 2) = (1 / 2, 1 / 2 + -1 / 4) := by
    simp [Block.lHalf, Block.rect, Block.app, Prod.ext_iff]
    norm_num
  have hr : Block.rHalf.app (1 / 2, 1 / 2) = (1 / 2, 1 / 2 + 1 / 4) := by
    simp [Block.rHalf, Block.rect, Block.app, Prod.ext_iff]
    norm_num
  have hv : Block.lHalf.lin (1, 0) = (1, 0) ∧ Block.rHalf.lin (1, 0) = (1, 0) := by
    simp [Block.lHalf, Block.rHalf, Block.lin, Block.rect]
  simp only [Boundary.movePt]
  rw [hl, hr, hv.1, hv.2]
  simp [framedPoints, Fin.exists_fin_two, pairEnd, pairSign, eq_comm]
  exact or_comm

/-- The boundary of two points at the planes of a pair. -/
theorem pts_pairJuxtapose_points (a b : C) :
    (boundary k θ ((pairJuxtapose k θ).obj ![rowObj k θ (pointRow a), rowObj k θ (pointRow
        b)])).pts =
      framedPoints pairFrame ![a, b] := by
  let X : Fin 2 → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C :=
    ![rowBoundary (pointRow a), rowBoundary (pointRow b)]
  have e : (![rowObj k θ (pointRow a), rowObj k θ (pointRow b)] :
      Fin 2 → SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) = fun i => obj k θ (X i) :=
    funext fun i => match i with | 0 => rfl | 1 => rfl
  have e' : (fun i => (planeInduced k θ (pairPlane i)).obj (obj k θ (X i))) =
      fun i => obj k θ ((X i).map (pairPlane i).toFun (pairPlane i).range
        (fun p _ => (pairPlane i).mem_range p) (pairPlane i).injective.injOn
        fun p _ => injective_of_det_pos ((pairPlane i).det_pos p)) :=
    funext fun i => induced_obj k θ _ (pairPlane i).contMDiff (pairPlane i).injective
      (pairPlane i).det_pos _ _
  rw [e]
  show (boundary k θ ((juxtaposeFamily k θ _ pairwiseDisjoint_pairPlane).obj
    fun i => (planeInduced k θ (pairPlane i)).obj (obj k θ (X i)))).pts = _
  rw [e', juxtaposeFamily_obj, boundary_obj]
  show (⋃ i, (fun e => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (pairPlane i).toFun e.1, e.2)) ''
    (X i).pts) = _
  have key : ∀ (i : Fin 2) (c : C),
      (fun e => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (pairPlane i).toFun e.1, e.2)) ''
        (rowBoundary (pointRow c)).pts =
      {((⟨(pairFrame i).1, (pairFrame i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), c, true)} := by
    intro i c
    rw [pts_rowBoundary_pointRow, image_singleton]
    refine singleton_eq_singleton_iff.2 (Prod.ext (TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0)) mfderiv_eq_fderiv
  ext z
  simp only [mem_iUnion, Fin.exists_fin_two, framedPoints, mem_range]
  show z ∈ _ '' (rowBoundary (pointRow a)).pts ∨ z ∈ _ '' (rowBoundary (pointRow b)).pts ↔ _
  rw [key 0 a, key 1 b]
  simp [eq_comm]

/-- The two points exchanged. -/
theorem pts_pairJuxtapose_points_swap (a b : C) :
    (boundary k θ ((pairJuxtapose k θ).obj ![rowObj k θ (pointRow b), rowObj k θ (pointRow
        a)])).pts =
      framedPoints (fun i => pairFrame (Equiv.swap (0 : Fin 2) 1 i)) ![a, b] := by
  rw [pts_pairJuxtapose_points, ← framedPoints_comp_equiv (Equiv.swap (0 : Fin 2) 1) pairFrame
      ![b, a]]
  exact congrArg (framedPoints _) (funext fun i => match i with | 0 => rfl | 1 => rfl)

/-- Two points at the planes and their row trace the straight motion. -/
theorem pairRows₂_hom_eq_frameTrack (a b : C)
    (hA : (boundary k θ ((pairJuxtapose k θ).obj
      ![rowObj k θ (pointRow a), rowObj k θ (pointRow b)])).pts = framedPoints (pairPath · 0) ![a,
          b])
    (hB : (rowBoundary ((pointRow a).tensor (pointRow b))).pts =
      framedPoints (pairPath · 1) ![a, b]) :
    (pairRows₂ k θ (pointRow a) (pointRow b)).hom =
      frameTrack k θ isRowPath_pairPath.isFramePath hA hB :=
  (isRowTrack_pairRows₂ k θ (isOutgoing_pointRow a) (isOutgoing_pointRow b)).unique
    ⟨2, pairPath, ![a, b], isRowPath_pairPath, hA, hB, rfl⟩

/-- The strands of a crossing of two points. -/
def crossPath (i : Fin 2) (t : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let m : Fin 2 → Block := ![Block.cross Block.front Block.lHalf Block.rHalf t,
    Block.cross Block.back Block.rHalf Block.lHalf t]
  ((m i).app (1 / 2, 1 / 2), (m i).lin (1, 0))

theorem isCrossPath_crossPath : IsCrossPath crossPath := by
  let S : ℝ → ℝ → ℝ → ℝ := fun a b t => smoothStep a b t
  have hS : ∀ a b t, 0 ≤ S a b t ∧ S a b t ≤ 1 := fun a b t =>
    ⟨smoothStep_nonneg a b t, smoothStep_le_one a b t⟩
  have hle : ∀ t, S (7 / 9) (8 / 9) t ≤ S (1 / 9) (2 / 9) t := fun t => by
    rcases le_or_gt t (7 / 9) with h | h
    · simp only [S, smoothStep_of_le (show (7 / 9 : ℝ) < 8 / 9 by norm_num) h]
      exact smoothStep_nonneg _ _ _
    · simp only [S, smoothStep_of_ge (show (1 / 9 : ℝ) < 2 / 9 by norm_num)
        (show (2 / 9 : ℝ) ≤ t by linarith)]
      exact smoothStep_le_one _ _ _
  have h0 : ∀ t, crossPath 0 t = ((1 / 2 + (S (1 / 9) (2 / 9) t - S (7 / 9) (8 / 9) t) / 4,
      1 / 4 + S (4 / 9) (5 / 9) t / 2),
      (1 - (S (1 / 9) (2 / 9) t - S (7 / 9) (8 / 9) t) / 2, 0)) := fun t => by
    simp [crossPath, Block.cross, Block.slide3, Block.comp, Block.front, Block.lHalf, Block.rHalf,
      Block.rect, Block.app, Block.lin, S, Prod.ext_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring
  have h1 : ∀ t, crossPath 1 t = ((1 / 2 - (S (1 / 9) (2 / 9) t - S (7 / 9) (8 / 9) t) / 4,
      3 / 4 - S (4 / 9) (5 / 9) t / 2),
      (1 - (S (1 / 9) (2 / 9) t - S (7 / 9) (8 / 9) t) / 2, 0)) := fun t => by
    simp [crossPath, Block.cross, Block.slide3, Block.comp, Block.back, Block.lHalf, Block.rHalf,
      Block.rect, Block.app, Block.lin, S, Prod.ext_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring
  have hconst : ∀ (i : Fin 2) {t : ℝ}, t ≤ 1 / 9 → crossPath i t = crossPath i 0 := fun i t ht => by
    have h : ∀ a b, 1 / 9 ≤ a → a < b → S a b t = S a b 0 := fun a b ha hab =>
      (smoothStep_of_le hab (ht.trans ha)).trans (smoothStep_of_le hab (by linarith)).symm
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1,
      h (1 / 9) (2 / 9) le_rfl (by norm_num), h (4 / 9) (5 / 9) (by norm_num) (by norm_num),
      h (7 / 9) (8 / 9) (by norm_num) (by norm_num)]
  have hconst' : ∀ (i : Fin 2) {t : ℝ}, 8 / 9 ≤ t → crossPath i t = crossPath i 1 := fun i t ht =>
      by
    have h : ∀ a b, b ≤ 8 / 9 → a < b → S a b t = S a b 1 := fun a b hb hab =>
      (smoothStep_of_ge hab (hb.trans ht)).trans (smoothStep_of_ge hab (by linarith)).symm
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1,
      h (1 / 9) (2 / 9) (by norm_num) (by norm_num), h (4 / 9) (5 / 9) (by norm_num) (by norm_num),
      h (7 / 9) (8 / 9) le_rfl (by norm_num)]
  have hpos : ∀ t i, 0 < (crossPath i t).2.1 := fun t i => by
    have := hS (1 / 9) (2 / 9) t
    have := hS (7 / 9) (8 / 9) t
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1] <;> linarith
  have hc : ∀ a b, ContDiff ℝ ∞ (S a b) := fun a b => contDiff_smoothStep a b
  refine ⟨⟨fun i => ?_, fun t _ i h => (hpos t i).ne' (congrArg Prod.fst h), fun t _ => ?_,
    fun i => (eventually_le_nhds (show (0 : ℝ) < 1 / 9 by norm_num)).mono fun t h => hconst i h,
    fun i => (eventually_ge_nhds (show (8 / 9 : ℝ) < 1 by norm_num)).mono fun t h => hconst' i h⟩,
    fun t _ i => hpos t i, fun t _ => by rw [h0, h1]; linarith [hle t]⟩
  · match i with
    | 0 => rw [show crossPath 0 = _ from funext h0]; fun_prop
    | 1 => rw [show crossPath 1 = _ from funext h1]; fun_prop
  · have key : (crossPath 0 t).1 ≠ (crossPath 1 t).1 := fun h => by
      rw [h0, h1] at h
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      simp only [S] at hx hy
      rcases le_or_gt t (1 / 3) with h' | h'
      · rw [smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num) (by linarith)] at hy
        norm_num at hy
      rcases le_or_gt (2 / 3) t with h'' | h''
      · rw [smoothStep_of_ge (show (4 / 9 : ℝ) < 5 / 9 by norm_num) (by linarith)] at hy
        norm_num at hy
      · rw [smoothStep_of_ge (show (1 / 9 : ℝ) < 2 / 9 by norm_num) (by linarith),
          smoothStep_of_le (show (7 / 9 : ℝ) < 8 / 9 by norm_num) (by linarith)] at hx
        norm_num at hx
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact (key hij).elim | exact (key hij.symm).elim

theorem crossPath_zero (i : Fin 2) : crossPath i 0 = pairEnd i := by
  fin_cases i <;>
    simp [crossPath, Block.cross_zero, pairEnd, pairSign, Block.lHalf, Block.rHalf, Block.app_rect,
      Block.lin_rect] <;> norm_num

theorem crossPath_one (i : Fin 2) : crossPath i 1 = pairEnd (Equiv.swap (0 : Fin 2) 1 i) := by
  fin_cases i <;>
    simp [crossPath, Block.cross_one, pairEnd, pairSign, Block.lHalf, Block.rHalf, Block.app_rect,
      Block.lin_rect] <;> norm_num

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
theorem figure_crossing_toSurface (a b : C) :
    (RibbonDiagramB.figure (RibbonDiagramB.crossing (pointRow a) (pointRow b))).toSurface =
      ⨆ i, frameStrand (crossPath i) (![a, b] i) := by
  show ((RibbonDiagramB.point (a, true)).tubeFigure (Block.cross Block.front Block.lHalf
      Block.rHalf)
    ⊔ (RibbonDiagramB.point (b, true)).tubeFigure
      (Block.cross Block.back Block.rHalf Block.lHalf)).toSurface = _
  rw [Figure.toSurface_sup, toSurface_tubeFigure_point (Block.contDiff_cross _ _ _),
    toSurface_tubeFigure_point (Block.contDiff_cross _ _ _), iSup_fin_succ, iSup_unique (ι := Fin
        1)]
  rfl

variable (hθ : TensorCat.IsRibbon θ)

/-- **Two exchanged points fuse to the braiding.** -/
theorem fork_braiding (a b : C) {x : Fin 2 → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsCrossPath x)
    (h0 : ∀ i, x i 0 = pairFrame i) (h1 : ∀ i, x i 1 = pairFrame (Equiv.swap (0 : Fin 2) 1 i))
    (hA : (boundary k θ ((pairJuxtapose k θ).obj
      ![rowObj k θ (pointRow a), rowObj k θ (pointRow b)])).pts = framedPoints (x · 0) ![a, b])
    (hB : (boundary k θ ((pairJuxtapose k θ).obj
      ![rowObj k θ (pointRow b), rowObj k θ (pointRow a)])).pts = framedPoints (x · 1) ![a, b]) :
    (fork k θ hθ a b).hom ≫ (pointCoupon k θ hθ).map (β_ a b).hom =
      frameTrack k θ hx.isFramePath hA hB ≫ (fork k θ hθ b a).hom := by
  have hz : ∀ c d : C, (boundary k θ ((pairJuxtapose k θ).obj
      ![rowObj k θ (pointRow c), rowObj k θ (pointRow d)])).pts =
        framedPoints (pairPath · 0) ![c, d] ∧
      (rowBoundary ((pointRow c).tensor (pointRow d))).pts = framedPoints (pairPath · 1) ![c, d] :=
    fun c d => ⟨by simpa only [pairPath_zero] using pts_pairJuxtapose_points k θ c d,
      by simpa only [pairPath_one] using pts_rowBoundary_pair c d⟩
  have hsw : ∀ (p : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ)),
      framedPoints (fun i => p (Equiv.swap (0 : Fin 2) 1 i)) ![a, b] = framedPoints p ![b, a] :=
          fun p =>
    (congrArg (framedPoints (p ∘ Equiv.swap (0 : Fin 2) 1)) (show ![a, b] = ![b, a] ∘
      Equiv.swap (0 : Fin 2) 1 from funext fun i => match i with | 0 => rfl | 1 => rfl)).trans
      (framedPoints_comp_equiv (Equiv.swap (0 : Fin 2) 1) p ![b, a])
  have hc0 : (rowBoundary ((pointRow a).tensor (pointRow b))).pts =
      framedPoints (crossPath · 0) ![a, b] := by
    simpa only [crossPath_zero] using pts_rowBoundary_pair a b
  have hc1 : (rowBoundary ((pointRow b).tensor (pointRow a))).pts =
      framedPoints (crossPath · 1) ![a, b] := by
    simp only [crossPath_one, hsw]
    exact pts_rowBoundary_pair b a
  have hy := isRowPath_pairPath.isCrossPath (Equiv.swap (0 : Fin 2) 1)
  have hy0 := (hz b a).1.trans (hsw (pairPath · 0)).symm
  have hy1 := (hz b a).2.trans (hsw (pairPath · 1)).symm
  have hzc : ∀ i, pairPath i 1 = crossPath i 0 := fun i => by rw [pairPath_one, crossPath_zero]
  have hxy : ∀ i, x i 1 = pairPath (Equiv.swap (0 : Fin 2) 1 i) 0 := fun i => by rw [h1,
      pairPath_zero]
  have hbr : drawn k θ (RibbonDiagramB.crossing (pointRow a) (pointRow b)) =
      frameTrack k θ isCrossPath_crossPath.isFramePath hc0 hc1 :=
    drawn_eq_frameTrack k θ _ hc0 hc1 (figure_crossing_toSurface a b)
  show _ ≫ drawn k θ (.coupon (pointRow (a ⊗ b)) (pointRow (b ⊗ a)) (β_ a b).hom) = _
  rw [fork_hom, fork_hom, Category.assoc, drawn_comp,
    drawn_congr k θ hθ (D := (joinCoupon a b).comp (.coupon (pointRow (a ⊗ b)) (pointRow (b ⊗ a))
      (β_ a b).hom)) (D' := (RibbonDiagramB.crossing (pointRow a) (pointRow b)).comp
      (joinCoupon b a)) (by
        show 𝟙 (a ⊗ b) ≫ (β_ a b).hom = (β_ a b).hom ≫ 𝟙 (b ⊗ a)
        simp),
    ← drawn_comp, hbr, pairRows₂_hom_eq_frameTrack k θ a b (hz a b).1 (hz a b).2,
    pairRows₂_hom_eq_frameTrack k θ b a (hz b a).1 (hz b a).2,
    frameTrack_reindex k θ (Equiv.swap (0 : Fin 2) 1) isRowPath_pairPath.isFramePath (hz b a).1
        (hz b a).2
      hy.isFramePath (b := ![a, b]) hy0 hy1
      fun i => ⟨rfl, match i with | 0 => rfl | 1 => rfl⟩]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ drawn k θ (joinCoupon b a)) ?_)).trans
    (Category.assoc _ _ _)
  refine ((frameTrack_trans isRowPath_pairPath.isFramePath isCrossPath_crossPath.isFramePath hzc
      (hz a b).1 (hz a b).2 hc0 hc1 (by simpa only [framePathTrans_zero] using (hz a b).1)
      (by simpa only [framePathTrans_one] using hc1)).trans
    (frameTrack_eq_of_isCrossPath k θ
      ((isRowPath_pairPath.isCrossPath (Equiv.refl _)).trans isCrossPath_crossPath hzc)
      (hx.trans hy hxy) _ _ (by simpa only [framePathTrans_zero] using hA)
      (by simpa only [framePathTrans_one] using hy1) (fun i => ?_) fun i => ?_)).trans
    (frameTrack_trans hx.isFramePath hy.isFramePath hxy hA hB hy0 hy1 _ _).symm
  · rw [framePathTrans_zero, framePathTrans_zero, pairPath_zero, h0]
    rfl
  · rw [framePathTrans_one, framePathTrans_one, crossPath_one, pairPath_one]

/-- **A point that makes a full turn is the twist.** -/
theorem pointCoupon_map_twist (a : C) {p : ℝ → ℝ × ℝ} {r φ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hr : ContDiff ℝ ∞ r) (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < r t)
    (hbot : ∀ᶠ t in 𝓝 0, p t = (1 / 2, 1 / 2) ∧ r t = 1 ∧ φ t = 0)
    (htop : ∀ᶠ t in 𝓝 1, p t = (1 / 2, 1 / 2) ∧ r t = 1 ∧ φ t = 2 * π)
    (hx : IsFramePath fun (_ : Fin 1) t => (p t, (r t * Real.cos (φ t), r t * Real.sin (φ t))))
    (hA : (rowBoundary (pointRow a)).pts =
      framedPoints (fun _ : Fin 1 => (p 0, (r 0 * Real.cos (φ 0), r 0 * Real.sin (φ 0))))
        (fun _ => a))
    (hB : (rowBoundary (pointRow a)).pts =
      framedPoints (fun _ : Fin 1 => (p 1, (r 1 * Real.cos (φ 1), r 1 * Real.sin (φ 1))))
        (fun _ => a)) :
    (pointCoupon k θ hθ).map (θ.hom.app a) = frameTrack k θ hx hA hB := by
  let R : ℝ → ℝ := fun t => 1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2
  let Φ : ℝ → ℝ := fun t => 2 * π * smoothStep (4 / 9) (5 / 9) t
  let P : ℝ → ℝ → ℝ × ℝ := fun σ t => σ • p t + (1 - σ) • ((1 / 2, 1 / 2) : ℝ × ℝ)
  let w : ℝ → Fin 1 → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun σ _ t => (P σ t,
    ((σ * r t + (1 - σ) * R t) * Real.cos (σ * φ t + (1 - σ) * Φ t),
      (σ * r t + (1 - σ) * R t) * Real.sin (σ * φ t + (1 - σ) * Φ t)))
  have hR : ∀ t, 0 < R t := fun t => by
    simp only [R]
    linarith [smoothStep_le_one (1 / 9) (2 / 9) t, smoothStep_nonneg (7 / 9) (8 / 9) t]
  have hlow : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ σ, w σ 0 t = ((1 / 2, 1 / 2), (1, 0)) := by
    filter_upwards [hbot, eventually_le_nhds (show (0 : ℝ) < 1 / 9 by norm_num)] with t ⟨e1, e2,
        e3⟩ ht σ
    have : R t = 1 := by
      simp only [R]
      rw [smoothStep_of_le (by norm_num) ht, smoothStep_of_le (by norm_num) (by linarith)]
      norm_num
    have hΦ : Φ t = 0 := by
      simp only [Φ]
      rw [smoothStep_of_le (by norm_num) (by linarith), mul_zero]
    simp only [w, P, e1, e2, e3, this, hΦ, ← add_smul, add_sub_cancel, one_smul, mul_one, mul_zero,
      add_zero, Real.cos_zero, Real.sin_zero]
  have hhigh : ∀ᶠ t in 𝓝 (1 : ℝ), ∀ σ, w σ 0 t = ((1 / 2, 1 / 2), (1, 0)) := by
    filter_upwards [htop, eventually_ge_nhds (show (8 / 9 : ℝ) < 1 by norm_num)] with t ⟨e1, e2,
        e3⟩ ht σ
    have : R t = 1 := by
      simp only [R]
      rw [smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) ht]
      norm_num
    have hΦ : Φ t = 2 * π := by
      simp only [Φ]
      rw [smoothStep_of_ge (by norm_num) (by linarith), mul_one]
    simp only [w, P, e1, e2, e3, this, hΦ, ← add_smul, add_sub_cancel, one_smul, mul_one,
      ← add_mul, one_mul, Real.cos_two_pi, Real.sin_two_pi, mul_zero]
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => w q.1 i q.2 := fun i => by
    have hs : ∀ a b, ContDiff ℝ ∞ (smoothStep a b) := contDiff_smoothStep
    simp only [w, P, R, Φ]
    fun_prop
  have hwp : ∀ σ ∈ Icc (0 : ℝ) 1, IsFramePath (w σ) := fun σ hσ =>
    { contDiff := fun i => (hc i).comp ((contDiff_const (c := σ)).prodMk contDiff_id)
      snd_ne_zero := fun t ht i h => by
        have hm : 0 < σ * r t + (1 - σ) * R t :=
          convex_Ioi (0 : ℝ) (hpos t ht) (hR t) hσ.1 (sub_nonneg.2 hσ.2) (add_sub_cancel _ _)
        have hcs := Real.sin_sq_add_cos_sq (σ * φ t + (1 - σ) * Φ t)
        have hx' := (mul_eq_zero.1 (congrArg Prod.fst h :)).resolve_left hm.ne'
        have hy' := (mul_eq_zero.1 (congrArg Prod.snd h :)).resolve_left hm.ne'
        simp [hx', hy'] at hcs
      injective := fun t _ => Function.injective_of_subsingleton _
      bottom := fun i => hlow.mono fun t h => by
        obtain rfl := Subsingleton.elim i 0
        rw [h σ, hlow.self_of_nhds σ]
      top := fun i => hhigh.mono fun t h => by
        obtain rfl := Subsingleton.elim i 0
        rw [h σ, hhigh.self_of_nhds σ] }
  have hpts : ∀ σ, ∀ t, (∀ σ', w σ' 0 t = ((1 / 2, 1 / 2), (1, 0))) →
      (rowBoundary (pointRow a)).pts = framedPoints (fun i => w σ i t) (fun _ => a) := fun σ t h
          => by
    rw [pts_rowBoundary_pointRow, framedPoints, range_unique]
    show _ = {_}
    rw [show w σ default t = _ from h σ]
  have hA₀ := fun σ => hpts σ 0 hlow.self_of_nhds
  have hB₀ := fun σ => hpts σ 1 hhigh.self_of_nhds
  have hw1 : w 1 = fun _ t => (p t, (r t * Real.cos (φ t), r t * Real.sin (φ t))) := by
    funext i t
    simp [w, P]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  show drawn k θ (.coupon (pointRow a) (pointRow a) (θ.hom.app a)) = _
  rw [drawn_congr k θ hθ (D := .coupon (pointRow a) (pointRow a) (θ.hom.app a))
      (D' := RibbonDiagramB.twist (pointRow a)) rfl,
    drawn_eq_frameTrack k θ (hwp 0 h01) (hA₀ 0) (hB₀ 0) ?_]
  · refine (frameTrack_eq_of_homotopy k θ w hc hwp
      (fun i => hlow.mono fun t h σ _ => by
        obtain rfl := Subsingleton.elim i 0
        rw [h σ, h 0])
      (fun i => hhigh.mono fun t h σ _ => by
        obtain rfl := Subsingleton.elim i 0
        rw [h σ, h 0]) (hA₀ 0) (hB₀ 0) (hA₀ 1) (hB₀ 1)).trans
      (frameTrack_congr k θ _ _ _ hx hA hB fun i t _ => by rw [hw1])
  · show ((RibbonDiagramB.point (a, true)).tubeFigure Block.fullTurn).toSurface = _
    rw [toSurface_tubeFigure_point Block.contDiff_fullTurn, iSup_unique]
    congr 1
    funext t
    simp [w, P, R, Φ, Block.fullTurn, Block.spin, Block.app, Block.lin, Prod.ext_iff]
    refine ⟨?_, ?_⟩ <;> ring

end SkeinCat

end RibbonGraphB

end
