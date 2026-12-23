/-
Zigzags in which the cup or the cap is replaced by a coupon.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Recolour
import Canon.Lemmas.RibbonDiagram.CouponDiagram

/-!
# Splices

A ribbon that leaves the top bases of two coupons is made to enter a bottom base by a zigzag
whose cap is replaced by a coupon with two legs below; a ribbon between two bottom bases by a
zigzag whose cup is replaced by a coupon with two legs above. The two halves of the ribbon may
have different colours.

## Main definitions

* `StandardForms.SkeinBaseChange.capSplice`, `cupSplice`: the two zigzags.
* `StandardForms.SkeinBaseChange.PointsIn`: the colours of a figure and where it is horizontal.

## Main results

* `StandardForms.SkeinBaseChange.eval_capSplice`, `eval_cupSplice`: their values.
* `StandardForms.SkeinBaseChange.figure_capSplice_point`, `figure_cupSplice_point`: their points.
* `StandardForms.SkeinBaseChange.mapSpaceFigure_capSplice`, `mapSpaceFigure_cupSplice`: their
  figures in the colours of a functor.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein
open scoped ContDiff

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The zigzag from `A` to `B` whose cap is the coupon `f`. -/
def capSplice (A B : C) (f : Bᘁ ⊗ A ⟶ 𝟙_ C) :
    RibbonDiagramB C (.of (A, true)) (.of (B, true)) :=
  ((RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (A, true))).inv).comp
      ((RibbonDiagramB.cup B).tensor (RibbonDiagramB.id (.of (A, true))))).comp
    ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (B, true))
        (FreeMonoidalCategory.of (B, false)) (FreeMonoidalCategory.of (A, true))).hom).comp
      (((RibbonDiagramB.id (.of (B, true))).tensor (RibbonDiagramB.coupon
          ((FreeMonoidalCategory.of (B, false)).tensor (.of (A, true))) .unit f)).comp
        (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of (B, true))).hom)))

/-- The zigzag from `A` to `B` whose cup is the coupon `f`. -/
def cupSplice (A B : C) (f : 𝟙_ C ⟶ B ⊗ Aᘁ) :
    RibbonDiagramB C (.of (A, true)) (.of (B, true)) :=
  ((RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (A, true))).inv).comp
      ((RibbonDiagramB.coupon .unit ((FreeMonoidalCategory.of (B, true)).tensor (.of (A, false)))
        f).tensor (RibbonDiagramB.id (.of (A, true))))).comp
    ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (B, true))
        (FreeMonoidalCategory.of (A, false)) (FreeMonoidalCategory.of (A, true))).hom).comp
      (((RibbonDiagramB.id (.of (B, true))).tensor (RibbonDiagramB.cap A)).comp
        (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of (B, true))).hom)))

/-- The value of a zigzag whose cap is the evaluation is the identity. -/
theorem eval_capSplice [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (A : C) :
    eval θ (capSplice A A (ε_ A Aᘁ)) = 𝟙 A := by
  change ((λ_ A).inv ≫ (η_ A Aᘁ ⊗ₘ 𝟙 A)) ≫ (α_ A Aᘁ A).hom ≫ (𝟙 A ⊗ₘ ε_ A Aᘁ) ≫ (ρ_ A).hom =
    𝟙 A
  rw [tensorHom_id, id_tensorHom, Category.assoc, ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- The value of a zigzag whose cup is the coevaluation is the identity. -/
theorem eval_cupSplice [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (A : C) :
    eval θ (cupSplice A A (η_ A Aᘁ)) = 𝟙 A :=
  eval_capSplice θ A

/-! ### The arrows of the coupons -/

/-- The rebracketing of a row of two entries is the identity. -/
theorem rowIso_pair (a b : C × Bool) :
    rowIso ((FreeMonoidalCategory.of a).tensor (.of b)) = Iso.refl _ := by
  refine Iso.ext ?_
  change 𝟙 (signedObj a ⊗ signedObj b) ≫ (𝟙 (signedObj a) ⊗ₘ 𝟙 (signedObj b)) =
    𝟙 (signedObj a ⊗ signedObj b)
  rw [id_tensorHom_id, Category.comp_id]

/-- The colour of a coupon with two legs below. -/
theorem arrow_pairBelow {a b : C × Bool} (f : signedObj a ⊗ signedObj b ⟶ 𝟙_ C) :
    Arrow.mk ((rowIso ((FreeMonoidalCategory.of a).tensor (.of b))).hom ≫ f ≫
      (rowIso (.unit : FreeMonoidalCategory (C × Bool))).inv) = Arrow.mk f := by
  rw [rowIso_pair]
  exact congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id f))

/-- The colour of a coupon with two legs above. -/
theorem arrow_pairAbove {a b : C × Bool} (f : 𝟙_ C ⟶ signedObj a ⊗ signedObj b) :
    Arrow.mk ((rowIso (.unit : FreeMonoidalCategory (C × Bool))).hom ≫ f ≫
      (rowIso ((FreeMonoidalCategory.of a).tensor (.of b))).inv) = Arrow.mk f := by
  rw [rowIso_pair]
  exact congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id f))

/-- The squares of a zigzag with a cap coupon: one, coloured by the coupon. -/
theorem figure_capSplice_snd (A B : C) (f : Bᘁ ⊗ A ⟶ 𝟙_ C) :
    ∃ κ, (capSplice A B f).figure.2 = {(κ, Arrow.mk f)} := by
  simp only [capSplice, RibbonDiagramB.figure, Figure.map, Prod.snd_sup,
    sup_eq_union, Boundary.arcsFigure, Prod.snd_iSup, Boundary.tubeFigure_snd, Boundary.cylinder,
    arcFigure]
  simp only [iSup_eq_iUnion, legFigure_snd, iUnion_empty, image_empty, empty_union, union_empty,
    image_singleton]
  erw [arrow_pairBelow]
  exact ⟨_, rfl⟩

/-- The squares of a zigzag with a cup coupon: one, coloured by the coupon. -/
theorem figure_cupSplice_snd (A B : C) (f : 𝟙_ C ⟶ B ⊗ Aᘁ) :
    ∃ κ, (cupSplice A B f).figure.2 = {(κ, Arrow.mk f)} := by
  simp only [cupSplice, RibbonDiagramB.figure, Figure.map, Prod.snd_sup,
    sup_eq_union, Boundary.arcsFigure, Prod.snd_iSup, Boundary.tubeFigure_snd, Boundary.cylinder,
    arcFigure]
  simp only [iSup_eq_iUnion, legFigure_snd, iUnion_empty, image_empty, empty_union, union_empty,
    image_singleton]
  erw [arrow_pairAbove]
  exact ⟨_, rfl⟩

/-! ### The points -/

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The coloured points of a vertical or sliding ribbon go up or down. -/
theorem tubeFigure_point {A : Boundary C} {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (A.tubeFigure P).1) :
    (∃ a ∈ A.pts, z.2.2.2 = a.2.2.1) ∧ z.2.1.2.2 ≠ 0 := by
  rw [A.tubeFigure_eq_iSup_curveFigure hP] at hz
  simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
  obtain ⟨a, ha, s, -, x, hx, y, -, w, rfl⟩ := hz
  refine ⟨⟨a, ha, rfl⟩, ?_⟩
  have h1 : ContDiff ℝ ∞ fun τ => (P τ).app a.1 := by
    unfold Block.app
    fun_prop
  have h : HasDerivAt (fun τ => (((P τ).app a.1).1, ((P τ).app a.1).2, τ))
      ((deriv (fun τ => ((P τ).app a.1).1) s), (deriv (fun τ => ((P τ).app a.1).2) s), 1) s :=
    (h1.fst.differentiable (by simp) s).hasDerivAt.prodMk
      ((h1.snd.differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_id s))
  simp only [h.deriv, Prod.smul_mk, smul_eq_mul, mul_one]
  exact mul_ne_zero hx.ne' (by cases a.2.2.2 <;> simp [outward])

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The coloured points of a leg of a coupon go up or down. -/
theorem legs_point {top : Bool} {X : FreeMonoidalCategory (C × Bool)}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (⨆ w ∈ (places X).zip (ends X), legFigure top w.1 w.2).1) :
    (∃ a ∈ ends X, z.2.2.2 = a.1) ∧ z.2.1.2.2 ≠ 0 := by
  obtain ⟨j, s, -, x, hx, y, -, w, rfl⟩ := (mem_iSup_legFigure_iff top X).1 hz
  refine ⟨⟨_, List.getElem_mem j.2, rfl⟩, ?_⟩
  simp only [deriv_leg, Prod.smul_mk, smul_eq_mul]
  exact mul_ne_zero (mul_ne_zero hx.ne' (by cases (rowEnd X j).2 <;> simp [outward])) (by norm_num)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The coloured points of an arc over the centre are horizontal in its middle alone. -/
theorem arcs_point {top : Bool} {V : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (Boundary.arcsFigure top 0 (point (V, true))).1) :
    z.2.2.2 = V ∧ (z.2.1.2.2 = 0 → z.1 = arc top 0 (1 / 2, 1 / 2) (1 / 2)) := by
  simp only [Boundary.arcsFigure, point, Prod.fst_iSup, iSup_eq_iUnion, mem_singleton_iff,
    iUnion_iUnion_eq_left] at hz
  obtain ⟨s, -, x, hx, y, -, w, rfl⟩ := hz
  refine ⟨rfl, fun h => ?_⟩
  have hs : s = 1 / 2 := by
    by_contra hne
    have hd : deriv arcHeight s ≠ 0 := by
      rcases lt_or_gt_of_ne hne with h' | h'
      exacts [(deriv_arcHeight_pos h').ne', (deriv_arcHeight_neg h').ne]
    simp only [(hasDerivAt_arc top 0 (1 / 2, 1 / 2) s).deriv, Prod.smul_mk, smul_eq_mul] at h
    exact mul_ne_zero (mul_ne_zero hx.ne' (by simp [outward]))
      (neg_ne_zero.2 (mul_ne_zero (by cases top <;> simp [outward]) hd)) h
  rw [hs]

/-- The coloured points of a figure have colours in `K` and are horizontal only at points of
`Z`. -/
def PointsIn (T : Figure C) (K : Set C) (Z : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ z ∈ T.1, z.2.2.2 ∈ K ∧ (z.2.1.2.2 = 0 → z.1 ∈ Z)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a figure retracted into a half of the height. -/
theorem PointsIn.map_squeeze {T : Figure C} {K : Set C} {Z : Set (ℝ × ℝ × ℝ)}
    (h : PointsIn T K Z) (top : Bool) : PointsIn (T.map (squeeze top)) K (squeeze top '' Z) := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨(h w hw).1, fun hf => mem_image_of_mem _ ((h w hw).2 ?_)⟩
  simp only [fderiv_squeeze, squeezeL_apply] at hf
  linarith

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a figure retracted by one block. -/
theorem PointsIn.map_tube {T : Figure C} {K : Set C} {Z : Set (ℝ × ℝ × ℝ)}
    (h : PointsIn T K Z) (m : Block) :
    PointsIn (T.map (Block.tube fun _ => m)) K (Block.tube (fun _ => m) '' Z) := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨(h w hw).1, fun hf => mem_image_of_mem _ ((h w hw).2 ?_)⟩
  simpa only [Block.fderiv_tube_const, Block.linTube_apply] using hf

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a union of two figures. -/
theorem PointsIn.sup {T U : Figure C} {K : Set C} {Z Z' W : Set (ℝ × ℝ × ℝ)}
    (h : PointsIn T K Z) (h' : PointsIn U K Z') (hZ : Z ⊆ W) (hZ' : Z' ⊆ W) :
    PointsIn (T ⊔ U) K W := by
  rintro z (hz | hz)
  exacts [⟨(h z hz).1, fun hf => hZ ((h z hz).2 hf)⟩, ⟨(h' z hz).1, fun hf => hZ' ((h' z hz).2 hf)⟩]

/-- The points of the legs of a coupon. -/
theorem pointsIn_coupon {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) {K : Set C}
    (hK : ∀ a ∈ ends X ++ ends Y, a.1 ∈ K) : PointsIn (RibbonDiagramB.coupon X Y f).figure K ∅ := by
  rintro z ((hz | hz) | hz)
  · obtain ⟨⟨a, ha, hc⟩, hne⟩ := legs_point hz
    exact ⟨hc ▸ hK a (List.mem_append_left _ ha), fun h => absurd h hne⟩
  · obtain ⟨⟨a, ha, hc⟩, hne⟩ := legs_point hz
    exact ⟨hc ▸ hK a (List.mem_append_right _ ha), fun h => absurd h hne⟩
  · exact hz.elim

/-- The points of a sliding rebracketing. -/
theorem pointsIn_struct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) {K : Set C}
    (hK : ∀ a ∈ ends X, a.1 ∈ K) :
    PointsIn (RibbonDiagramB.struct s : RibbonDiagramB C X Y).figure K ∅ := by
  intro z hz
  simp only [RibbonDiagramB.figure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
  obtain ⟨w, hw, hz⟩ := hz
  obtain ⟨⟨a, ha, hc⟩, hne⟩ := tubeFigure_point (Block.contDiff_slide _ _) hz
  simp only [point, mem_singleton_iff] at ha
  subst ha
  exact ⟨hc ▸ hK w.2 (List.of_mem_zip hw).2, fun h => absurd h hne⟩

/-- The points of vertical ribbons over a single entry. -/
theorem pointsIn_id {a : C × Bool} {K : Set C} (ha : a.1 ∈ K) :
    PointsIn (RibbonDiagramB.id (.of a) : RibbonDiagramB C (.of a) (.of a)).figure K ∅ := by
  intro z hz
  obtain ⟨-, b, hb, x, hx, y, -, -, -, -, -, e5, -, -, e8⟩ := (Boundary.mem_cylinder_iff _ z).1 hz
  simp only [RibbonDiagramB.boundary, point, mem_singleton_iff] at hb
  rw [hb] at e5 e8
  refine ⟨e8 ▸ ha, fun h => ?_⟩
  rw [e5] at h
  exact absurd h (mul_ne_zero hx.ne' (by cases a.2 <;> simp [outward]))

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a cup or of a cap. -/
theorem pointsIn_arcs (top : Bool) {V : C} {K : Set C} (hV : V ∈ K) :
    PointsIn (Boundary.arcsFigure top 0 (point (V, true))) K
      {arc top 0 (1 / 2, 1 / 2) (1 / 2)} :=
  fun _ hz => ⟨(arcs_point hz).1 ▸ hV, (arcs_point hz).2⟩

/-- The points of a zigzag with a cap coupon have the two colours and are horizontal at one
place alone. -/
theorem figure_capSplice_point (A B : C) (f : Bᘁ ⊗ A ⟶ 𝟙_ C) :
    ∃ p₀, PointsIn (capSplice A B f).figure {A, B} {p₀} := by
  refine ⟨squeeze false (squeeze true (Block.tube (fun _ => Block.lHalf)
    (arc true 0 (1 / 2, 1 / 2) (1 / 2)))), ?_⟩
  refine PointsIn.sup (PointsIn.map_squeeze (Z := {squeeze true (Block.tube (fun _ => Block.lHalf)
    (arc true 0 (1 / 2, 1 / 2) (1 / 2)))}) ?_ false) (PointsIn.map_squeeze (Z := ∅) ?_ true)
    (by simp) (by simp)
  · refine PointsIn.sup ((pointsIn_struct _ (by simp [ends])).map_squeeze false)
      (PointsIn.map_squeeze (Z := {Block.tube (fun _ => Block.lHalf)
        (arc true 0 (1 / 2, 1 / 2) (1 / 2))}) (PointsIn.sup
          ((pointsIn_arcs true (by simp)).map_tube _) ((pointsIn_id (by simp)).map_tube _)
          (by simp) (by simp)) true) (by simp) (by simp)
  · refine PointsIn.sup ((pointsIn_struct _ (by simp [ends])).map_squeeze false)
      (PointsIn.map_squeeze (Z := ∅) (PointsIn.sup (PointsIn.map_squeeze (Z := ∅) (PointsIn.sup
        ((pointsIn_id (by simp)).map_tube _) ((pointsIn_coupon _ (by simp [ends])).map_tube _)
        (by simp) (by simp)) false) ((pointsIn_struct _ (by simp [ends])).map_squeeze true)
        (by simp) (by simp)) true) (by simp) (by simp)

/-- The points of a zigzag with a cup coupon have the two colours and are horizontal at one
place alone. -/
theorem figure_cupSplice_point (A B : C) (f : 𝟙_ C ⟶ B ⊗ Aᘁ) :
    ∃ p₀, PointsIn (cupSplice A B f).figure {A, B} {p₀} := by
  refine ⟨squeeze true (squeeze true (squeeze false (Block.tube (fun _ => Block.rHalf)
    (arc false 0 (1 / 2, 1 / 2) (1 / 2))))), ?_⟩
  refine PointsIn.sup (PointsIn.map_squeeze (Z := ∅) ?_ false) (PointsIn.map_squeeze (Z :=
    {squeeze true (squeeze false (Block.tube (fun _ => Block.rHalf)
      (arc false 0 (1 / 2, 1 / 2) (1 / 2))))}) ?_ true) (by simp) (by simp)
  · refine PointsIn.sup ((pointsIn_struct _ (by simp [ends])).map_squeeze false)
      (PointsIn.map_squeeze (Z := ∅) (PointsIn.sup
        ((pointsIn_coupon _ (by simp [ends])).map_tube _) ((pointsIn_id (by simp)).map_tube _)
        (by simp) (by simp)) true) (by simp) (by simp)
  · refine PointsIn.sup ((pointsIn_struct _ (by simp [ends])).map_squeeze false)
      (PointsIn.map_squeeze (Z := {squeeze false (Block.tube (fun _ => Block.rHalf)
        (arc false 0 (1 / 2, 1 / 2) (1 / 2)))}) (PointsIn.sup (PointsIn.map_squeeze
          (Z := {Block.tube (fun _ => Block.rHalf) (arc false 0 (1 / 2, 1 / 2) (1 / 2))})
          (PointsIn.sup ((pointsIn_id (by simp)).map_tube _)
            ((pointsIn_arcs false (by simp)).map_tube _) (by simp) (by simp)) false)
          ((pointsIn_struct _ (by simp [ends])).map_squeeze true) (by simp) (by simp)) true)
      (by simp) (by simp)

/-! ### The colours of a functor -/

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V] (F : C ⥤ V)

/-- A coupon carried along a functor. -/
theorem mapSpaceFigure_coupon {X Y : FreeMonoidalCategory (C × Bool)}
    {f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y}
    {f' : RibbonDiagramB.obj ((mapRow F).obj X) ⟶ RibbonDiagramB.obj ((mapRow F).obj Y)}
    (h : F.mapArrow.obj (Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) =
      Arrow.mk ((rowIso ((mapRow F).obj X)).hom ≫ f' ≫ (rowIso ((mapRow F).obj Y)).inv)) :
    (RibbonDiagramB.coupon _ _ f').figure =
      mapSpaceFigure F (RibbonDiagramB.coupon X Y f).figure := by
  simp only [RibbonDiagramB.figure, mapSpaceFigure_sup, legs_mapRow]
  refine congrArg _ (Prod.ext (image_empty _).symm ?_)
  simp only [mapSpaceFigure, image_singleton, h]

/-- A sliding rebracketing carried along a functor. -/
theorem mapSpaceFigure_struct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y)
    (s' : (mapRow F).obj X ⟶ (mapRow F).obj Y) :
    (RibbonDiagramB.struct s' : RibbonDiagramB V _ _).figure =
      mapSpaceFigure F (RibbonDiagramB.struct s : RibbonDiagramB C X Y).figure := by
  simp only [RibbonDiagramB.figure]
  rw [places_mapRow, places_mapRow, ends_mapRow, List.zip_map_right, iSup_mem_map]
  simp only [mapSpaceFigure_iSup]
  exact iSup_congr fun z => iSup_congr fun _ =>
    tubeFigure_of_pts F (pts_boundary_mapRow F (.of z.2)) _

/-- Vertical ribbons carried along a functor. -/
theorem mapSpaceFigure_id (X : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.id ((mapRow F).obj X) : RibbonDiagramB V _ _).figure =
      mapSpaceFigure F (RibbonDiagramB.id X : RibbonDiagramB C X X).figure :=
  cylinder_of_pts F (pts_boundary_mapRow F X)

/-- A composite carried along a functor. -/
theorem mapSpaceFigure_comp {X Y Z : FreeMonoidalCategory (C × Bool)}
    {X' Y' Z' : FreeMonoidalCategory (V × Bool)} {D : RibbonDiagramB C X Y}
    {E : RibbonDiagramB C Y Z} {D' : RibbonDiagramB V X' Y'} {E' : RibbonDiagramB V Y' Z'}
    (hD : D'.figure = mapSpaceFigure F D.figure) (hE : E'.figure = mapSpaceFigure F E.figure) :
    (D'.comp E').figure = mapSpaceFigure F (D.comp E).figure := by
  simp only [RibbonDiagramB.figure, mapSpaceFigure_sup, mapSpaceFigure_map, hD, hE]

/-- Two diagrams side by side carried along a functor. -/
theorem mapSpaceFigure_tensor {X Y X₁ Y₁ : FreeMonoidalCategory (C × Bool)}
    {X' Y' X₁' Y₁' : FreeMonoidalCategory (V × Bool)} {D : RibbonDiagramB C X Y}
    {E : RibbonDiagramB C X₁ Y₁} {D' : RibbonDiagramB V X' Y'} {E' : RibbonDiagramB V X₁' Y₁'}
    (hD : D'.figure = mapSpaceFigure F D.figure) (hE : E'.figure = mapSpaceFigure F E.figure) :
    (D'.tensor E').figure = mapSpaceFigure F (D.tensor E).figure := by
  simp only [RibbonDiagramB.figure, mapSpaceFigure_sup, mapSpaceFigure_map, hD, hE]

/-- A cup carried along a functor. -/
theorem mapSpaceFigure_cup (A : C) :
    (RibbonDiagramB.cup (F.obj A)).figure =
      mapSpaceFigure F (RibbonDiagramB.cup A : RibbonDiagramB C _ _).figure := by
  simp only [RibbonDiagramB.figure]
  exact arcsFigure_of_pts F (pts_boundary_mapRow F (.of (A, true))) true 0

/-- A cap carried along a functor. -/
theorem mapSpaceFigure_cap (A : C) :
    (RibbonDiagramB.cap (F.obj A)).figure =
      mapSpaceFigure F (RibbonDiagramB.cap A : RibbonDiagramB C _ _).figure := by
  simp only [RibbonDiagramB.figure]
  exact arcsFigure_of_pts F (pts_boundary_mapRow F (.of (A, true))) false 0

/-- The figure of a zigzag with a cap coupon in the colours of a functor. -/
theorem mapSpaceFigure_capSplice {A B : C} {f : Bᘁ ⊗ A ⟶ 𝟙_ C}
    {f' : (F.obj B)ᘁ ⊗ F.obj A ⟶ 𝟙_ V} (h : F.mapArrow.obj (Arrow.mk f) = Arrow.mk f') :
    (capSplice (F.obj A) (F.obj B) f').figure =
      mapSpaceFigure F (capSplice A B f).figure :=
  mapSpaceFigure_comp F
    (mapSpaceFigure_comp F
      (mapSpaceFigure_struct F (X := .of (A, true)) (λ_ _).inv _)
      (mapSpaceFigure_tensor F (mapSpaceFigure_cup F B) (mapSpaceFigure_id F (.of (A, true)))))
    (mapSpaceFigure_comp F
      (mapSpaceFigure_struct F
        (X := ((FreeMonoidalCategory.of (B, true)).tensor (.of (B, false))).tensor (.of (A, true)))
        (α_ _ _ _).hom _)
      (mapSpaceFigure_comp F
        (mapSpaceFigure_tensor F (mapSpaceFigure_id F (.of (B, true)))
          (mapSpaceFigure_coupon F
            (X := (FreeMonoidalCategory.of (B, false)).tensor (.of (A, true))) (Y := .unit)
            (f := f) (f' := f') ((congrArg F.mapArrow.obj (arrow_pairBelow _)).trans
              (h.trans (arrow_pairBelow (a := (F.obj B, false)) (b := (F.obj A, true)) f').symm))))
        (mapSpaceFigure_struct F
          (X := (FreeMonoidalCategory.of (B, true)).tensor .unit) (ρ_ _).hom _)))

/-- The figure of a zigzag with a cup coupon in the colours of a functor. -/
theorem mapSpaceFigure_cupSplice {A B : C} {f : 𝟙_ C ⟶ B ⊗ Aᘁ}
    {f' : 𝟙_ V ⟶ F.obj B ⊗ (F.obj A)ᘁ} (h : F.mapArrow.obj (Arrow.mk f) = Arrow.mk f') :
    (cupSplice (F.obj A) (F.obj B) f').figure =
      mapSpaceFigure F (cupSplice A B f).figure :=
  mapSpaceFigure_comp F
    (mapSpaceFigure_comp F
      (mapSpaceFigure_struct F (X := .of (A, true)) (λ_ _).inv _)
      (mapSpaceFigure_tensor F
        (mapSpaceFigure_coupon F
          (X := .unit) (Y := (FreeMonoidalCategory.of (B, true)).tensor (.of (A, false)))
          (f := f) (f' := f') ((congrArg F.mapArrow.obj (arrow_pairAbove _)).trans
            (h.trans (arrow_pairAbove (a := (F.obj B, true)) (b := (F.obj A, false)) f').symm)))
        (mapSpaceFigure_id F (.of (A, true)))))
    (mapSpaceFigure_comp F
      (mapSpaceFigure_struct F
        (X := ((FreeMonoidalCategory.of (B, true)).tensor (.of (A, false))).tensor (.of (A, true)))
        (α_ _ _ _).hom _)
      (mapSpaceFigure_comp F
        (mapSpaceFigure_tensor F (mapSpaceFigure_id F (.of (B, true))) (mapSpaceFigure_cap F A))
        (mapSpaceFigure_struct F
          (X := (FreeMonoidalCategory.of (B, true)).tensor .unit) (ρ_ _).hom _)))

end StandardForms.SkeinBaseChange

end
