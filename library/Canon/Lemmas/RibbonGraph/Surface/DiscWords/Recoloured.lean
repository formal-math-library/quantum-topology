/-
Expressions in elementary graphs with other colours.
-/
import Canon.RibbonDiagram.TangleCat
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonDiagram.SplitFigure

/-!
# Recolouring an expression without coupons

A colour that is a locally constant function of the point on the ribbons drawn by an expression
without coupons is the colour of the drawing of another expression: the expression with the same
elementary graphs between the rows that carry these colours.

## Main definitions

* `RibbonGraphB.Figure.recolour κ T`: the figure `T` with the colour `κ p` at the point `p`.
* `RibbonDiagramB.recolourRow k X`: the row `X` with the colour `k p` at the place of centre `p`.

## Main results

* `RibbonDiagramB.boundary_pts_recolourRow`: the boundary of a recoloured row.
* `RibbonDiagramB.IsTangle.exists_recolour`: the recoloured expression.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The figure with the colour `κ p` at each point `p` of its ribbons. -/
def Figure.recolour (κ : ℝ × ℝ × ℝ → C) (T : Figure C) : Figure C :=
  ((fun z => (z.1, z.2.1, z.2.2.1, κ z.1)) '' T.1, T.2)

/-- Recolouring commutes with a map of space. -/
theorem Figure.recolour_map (κ : ℝ × ℝ × ℝ → C) (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    (T.map f).recolour κ = (T.recolour (κ ∘ f)).map f :=
  Prod.ext (by simp only [Figure.recolour, Figure.map, image_image, Function.comp_apply]) rfl

/-- Recolouring commutes with the union of two figures. -/
theorem Figure.recolour_sup (κ : ℝ × ℝ × ℝ → C) (T U : Figure C) :
    (T ⊔ U).recolour κ = T.recolour κ ⊔ U.recolour κ :=
  Prod.ext (image_union _ _ _) rfl

/-- Recolouring commutes with the union of a family of figures. -/
theorem Figure.recolour_iSup {ι : Sort*} (κ : ℝ × ℝ × ℝ → C) (T : ι → Figure C) :
    (⨆ i, T i).recolour κ = ⨆ i, (T i).recolour κ := by
  refine Prod.ext ?_ ?_
  · simp only [Figure.recolour, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  · simp only [Figure.recolour, Prod.snd_iSup]

/-- The points of the image of a figure under a map of space. -/
theorem Figure.fst_image_map (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    Prod.fst '' (T.map f).1 = f '' (Prod.fst '' T.1) := by
  simp only [Figure.map, image_image]

/-- A locally constant function on a set stays one after a continuous map into the set. -/
theorem isLocallyConstant_domRestrict_comp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {κ : Y → Z} {f : X → Y} (hf : Continuous f) {S : Set Y} {S' : Set X}
    (h : MapsTo f S' S) (hκ : IsLocallyConstant (S.domRestrict κ)) :
    IsLocallyConstant (S'.domRestrict (κ ∘ f)) :=
  hκ.comp_continuous ((hf.comp continuous_subtype_val).subtype_mk fun x => h x.2)

/-- A locally constant function on a set is constant along a curve in the set. -/
theorem eq_of_isLocallyConstant_domRestrict {Y Z : Type*} [TopologicalSpace Y] {κ : Y → Z}
    {S : Set Y} (hκ : IsLocallyConstant (S.domRestrict κ)) {γ : ℝ → Y} (hγ : Continuous γ)
    (h : MapsTo γ (Icc 0 1) S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    κ (γ t) = κ (γ 0) :=
  (isLocallyConstant_domRestrict_comp hγ h hκ).apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ (⟨t, ht⟩ : Icc (0 : ℝ) 1)) (mem_univ (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1))

/-- Vertical ribbons, recoloured. -/
theorem Boundary.cylinder_recolour {A A' : Boundary C} {κ : ℝ × ℝ × ℝ → C} {k : ℝ × ℝ → C}
    (hA' : A'.pts = (fun a => (a.1, a.2.1, k a.1, a.2.2.2)) '' A.pts)
    (h : ∀ a ∈ A.pts, ∀ t ∈ Icc (0 : ℝ) 1, κ (a.1.1, a.1.2, t) = k a.1) :
    A'.cylinder = A.cylinder.recolour κ := by
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨a', ha', t, ht, x, hx, y, hy, w, rfl⟩
    rw [hA'] at ha'
    obtain ⟨a, ha, rfl⟩ := ha'
    exact ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, by simp only [h a ha t ht]⟩
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨_, hA' ▸ mem_image_of_mem _ ha, t, ht, x, hx, y, hy, w, by simp only [h a ha t ht]⟩

/-- The world line of a point of an object lies in the tube of the object. -/
theorem Boundary.tube_mem_tubeFigure (A : Boundary C) (P : ℝ → Block)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Block.tube P (a.1.1, a.1.2, t) ∈ Prod.fst '' (A.tubeFigure P).1 := by
  rw [Boundary.tubeFigure, Figure.fst_image_map]
  exact mem_image_of_mem _ ⟨_, ⟨a, ha, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

end RibbonGraphB

namespace RibbonDiagramB

section Rows

variable {C : Type u}

/-- The row with the colour `k p` at the place of centre `p` and the same signs. -/
def recolourRow : (ℝ × ℝ → C) → FreeMonoidalCategory (C × Bool) → FreeMonoidalCategory (C × Bool)
  | k, FreeMonoidalCategory.of a => FreeMonoidalCategory.of (k (1 / 2, 1 / 2), a.2)
  | _, FreeMonoidalCategory.unit => FreeMonoidalCategory.unit
  | k, FreeMonoidalCategory.tensor X Y =>
    FreeMonoidalCategory.tensor (recolourRow (k ∘ Block.lHalf.app) X)
      (recolourRow (k ∘ Block.rHalf.app) Y)

/-- The boundary of a recoloured row has the same points, with the given colours. -/
theorem boundary_pts_recolourRow (k : ℝ × ℝ → C) (X : FreeMonoidalCategory (C × Bool)) :
    (boundary (recolourRow k X)).pts =
      (fun a => (a.1, a.2.1, k a.1, a.2.2.2)) '' (boundary X).pts := by
  induction X generalizing k with
  | of a => simp [recolourRow, boundary, point]
  | unit => exact (image_empty _).symm
  | tensor X Y ihX ihY =>
    show Boundary.movePt Block.lHalf '' (boundary (recolourRow (k ∘ Block.lHalf.app) X)).pts ∪
        Boundary.movePt Block.rHalf '' (boundary (recolourRow (k ∘ Block.rHalf.app) Y)).pts =
      _ '' (Boundary.movePt Block.lHalf '' (boundary X).pts ∪
        Boundary.movePt Block.rHalf '' (boundary Y).pts)
    rw [ihX, ihY, image_union, image_image, image_image, image_image, image_image]
    rfl

/-- A recoloured row depends only on the colours at the points of the row. -/
theorem recolourRow_congr {k k' : ℝ × ℝ → C} (X : FreeMonoidalCategory (C × Bool))
    (h : ∀ a ∈ (boundary X).pts, k a.1 = k' a.1) : recolourRow k X = recolourRow k' X := by
  induction X generalizing k k' with
  | of a => simp only [recolourRow, h ((1 / 2, 1 / 2), (1, 0), a.1, a.2) rfl]
  | unit => rfl
  | tensor X Y ihX ihY =>
    simp only [recolourRow]
    congr 1
    · exact ihX fun a ha => h _ (Or.inl (mem_image_of_mem _ ha))
    · exact ihY fun a ha => h _ (Or.inr (mem_image_of_mem _ ha))

/-- A row recoloured twice has the last colours. -/
theorem recolourRow_recolourRow (k k' : ℝ × ℝ → C) (X : FreeMonoidalCategory (C × Bool)) :
    recolourRow k (recolourRow k' X) = recolourRow k X := by
  induction X generalizing k k' with
  | of a => rfl
  | unit => rfl
  | tensor X Y ihX ihY => simp only [recolourRow, ihX, ihY]

/-- A row recoloured by its own colours is unchanged. -/
theorem recolourRow_eq_self {k : ℝ × ℝ → C} (X : FreeMonoidalCategory (C × Bool))
    (h : ∀ a ∈ (boundary X).pts, k a.1 = a.2.2.1) : recolourRow k X = X := by
  induction X generalizing k with
  | of a => simp only [recolourRow, h ((1 / 2, 1 / 2), (1, 0), a.1, a.2) rfl]
  | unit => rfl
  | tensor X Y ihX ihY =>
    simp only [recolourRow]
    congr 1
    · exact ihX fun a ha => h _ (Or.inl (mem_image_of_mem _ ha))
    · exact ihY fun a ha => h _ (Or.inr (mem_image_of_mem _ ha))

/-- A recoloured row has the same places. -/
theorem places_recolourRow (k : ℝ × ℝ → C) (X : FreeMonoidalCategory (C × Bool)) :
    places (recolourRow k X) = places X := by
  induction X generalizing k with
  | of a => rfl
  | unit => rfl
  | tensor X Y ihX ihY => simp only [recolourRow, places, ihX, ihY]

/-- The entries of a recoloured row. -/
theorem ends_recolourRow (k : ℝ × ℝ → C) (X : FreeMonoidalCategory (C × Bool)) :
    ends (recolourRow k X) =
      ((places X).zip (ends X)).map fun z => (k (z.1.app (1 / 2, 1 / 2)), z.2.2) := by
  induction X generalizing k with
  | of a => simp [recolourRow, ends, places]
  | unit => rfl
  | tensor X Y ihX ihY =>
    have h : ((places X).map Block.lHalf.comp).length = (ends X).length := by
      simp [length_places]
    simp only [recolourRow, ends, places, ihX, ihY, List.zip_append h, List.map_append,
      List.zip_map_left, List.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd,
      Block.app_comp, id_eq]

end Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A colour that is locally constant on a set containing the tube of a row is constant along
the world lines, so the row at the end of the tube has the colours of the row at its start and
the tube is the tube of the recoloured row. -/
theorem recolour_tubeFigure {κ : ℝ × ℝ × ℝ → C} {S : Set (ℝ × ℝ × ℝ)}
    (hκ : IsLocallyConstant (S.domRestrict κ)) (X : FreeMonoidalCategory (C × Bool))
    {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (hS : Prod.fst '' ((boundary X).tubeFigure P).1 ⊆ S)
    {m m' : Block} (h0 : P 0 = m) (h1 : P 1 = m') :
    recolourRow (fun p => κ ((m'.app p).1, (m'.app p).2, level true)) X =
        recolourRow (fun p => κ ((m.app p).1, (m.app p).2, level false)) X ∧
      (boundary (recolourRow (fun p => κ ((m.app p).1, (m.app p).2, level false)) X)).tubeFigure P =
        ((boundary X).tubeFigure P).recolour κ := by
  subst h0 h1
  have hl : level false = 0 ∧ level true = 1 := by simp [level]
  have hc : ∀ a ∈ (boundary X).pts, ∀ t ∈ Icc (0 : ℝ) 1,
      κ (Block.tube P (a.1.1, a.1.2, t)) = κ (Block.tube P (a.1.1, a.1.2, 0)) := fun a ha t ht =>
    eq_of_isLocallyConstant_domRestrict hκ (γ := fun t => Block.tube P (a.1.1, a.1.2, t))
      ((Block.contDiff_tube hP).continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (fun s hs => hS ((boundary X).tube_mem_tubeFigure P ha hs)) ht
  refine ⟨recolourRow_congr X fun a ha => ?_, ?_⟩
  · simp only [hl.1, hl.2]
    exact hc a ha 1 (by simp)
  · rw [Boundary.tubeFigure, Boundary.tubeFigure, Figure.recolour_map]
    congr 1
    refine Boundary.cylinder_recolour
      (k := fun p => κ (((P 0).app p).1, ((P 0).app p).2, level false))
      (boundary_pts_recolourRow _ X) fun a ha t ht => ?_
    simp only [Function.comp_apply, hl.1]
    exact hc a ha t ht

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A colour that is locally constant on an arc is constant on it. -/
theorem recolour_arcsFigure {κ : ℝ × ℝ × ℝ → C} (top : Bool) (V : C)
    (hκ : IsLocallyConstant
      ((Prod.fst '' ((point (V, true)).arcsFigure top 0).1).domRestrict κ)) :
    κ ((Block.rHalf.app (1 / 2, 1 / 2)).1, (Block.rHalf.app (1 / 2, 1 / 2)).2, level top) =
        κ ((Block.lHalf.app (1 / 2, 1 / 2)).1, (Block.lHalf.app (1 / 2, 1 / 2)).2, level top) ∧
      (point (κ ((Block.lHalf.app (1 / 2, 1 / 2)).1, (Block.lHalf.app (1 / 2, 1 / 2)).2,
          level top), true)).arcsFigure top 0 =
        ((point (V, true)).arcsFigure top 0).recolour κ := by
  rw [arcsFigure_point] at hκ ⊢
  rw [arcsFigure_point]
  have hc : ∀ t ∈ Icc (0 : ℝ) 1,
      κ (arc top 0 (1 / 2, 1 / 2) t) = κ (arc top 0 (1 / 2, 1 / 2) 0) := fun t ht =>
    eq_of_isLocallyConstant_domRestrict hκ (contDiff_arc top 0 (1 / 2, 1 / 2)).continuous
      (fun u hu => ⟨_, ⟨u, hu, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩) ht
  have hs0 : ∀ a b : ℝ, a < b → 0 ≤ a → smoothStep a b 0 = 0 :=
    fun a b h h' => smoothStep_of_le h h'
  have hs1 : ∀ a b : ℝ, a < b → b ≤ 1 → smoothStep a b 1 = 1 :=
    fun a b h h' => smoothStep_of_ge h h'
  have e0 : arc top 0 (1 / 2, 1 / 2) 0 =
      ((Block.lHalf.app (1 / 2, 1 / 2)).1, (Block.lHalf.app (1 / 2, 1 / 2)).2, level top) := by
    simp only [arc, arcBump, arcHeight, hs0 (1 / 6) (1 / 3) (by norm_num) (by norm_num),
      hs0 (2 / 3) (5 / 6) (by norm_num) (by norm_num),
      hs0 (1 / 3) (2 / 3) (by norm_num) (by norm_num), Block.lHalf, Block.app_rect]
    norm_num
  have e1 : arc top 0 (1 / 2, 1 / 2) 1 =
      ((Block.rHalf.app (1 / 2, 1 / 2)).1, (Block.rHalf.app (1 / 2, 1 / 2)).2, level top) := by
    simp only [arc, arcBump, arcHeight, hs1 (1 / 6) (1 / 3) (by norm_num) (by norm_num),
      hs1 (2 / 3) (5 / 6) (by norm_num) (by norm_num),
      hs1 (1 / 3) (2 / 3) (by norm_num) (by norm_num), Block.rHalf, Block.app_rect]
    norm_num
  refine ⟨e1 ▸ e0 ▸ hc 1 (by simp), Prod.ext ?_ rfl⟩
  rw [← e0]
  ext z
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, by simp only [hc s hs]⟩
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    exact ⟨s, hs, a, ha, b, hb, e, by simp only [hc s hs]⟩

open Block in
/-- **Recolouring.** A colour that is locally constant on the ribbons drawn by an expression
without coupons is the colour of the drawing of an expression without coupons between the
recoloured rows. -/
theorem IsTangle.exists_recolour {X Y : FreeMonoidalCategory (C × Bool)}
    {D : RibbonDiagramB C X Y} (hD : D.IsTangle) (κ : ℝ × ℝ × ℝ → C)
    (hκ : IsLocallyConstant ((Prod.fst '' D.figure.1).domRestrict κ)) :
    ∃ D' : RibbonDiagramB C (recolourRow (fun p => κ (p.1, p.2, level false)) X)
        (recolourRow (fun p => κ (p.1, p.2, level true)) Y),
      D'.IsTangle ∧ D'.figure = D.figure.recolour κ := by
  have hl : level false = 0 ∧ level true = 1 := by simp [level]
  induction D generalizing κ with
  | id X =>
    have hc : ∀ a ∈ (boundary X).pts, ∀ t ∈ Icc (0 : ℝ) 1,
        κ (a.1.1, a.1.2, t) = κ (a.1.1, a.1.2, 0) := fun a ha t ht =>
      eq_of_isLocallyConstant_domRestrict hκ (γ := fun t => ((a.1.1, a.1.2, t) : ℝ × ℝ × ℝ))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun s hs =>
          ⟨((a.1.1, a.1.2, s), _, _, _), ⟨a, ha, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩)
        ht
    rw [recolourRow_congr X (k := fun p => κ (p.1, p.2, level true))
      (k' := fun p => κ (p.1, p.2, level false)) fun a ha => by
        simp only [hl.1, hl.2]; exact hc a ha 1 (by simp)]
    exact ⟨RibbonDiagramB.id _, trivial, Boundary.cylinder_recolour
      (k := fun p => κ (p.1, p.2, level false)) (boundary_pts_recolourRow _ X)
      fun a ha t ht => by simp only [hl.1]; exact hc a ha t ht⟩
  | comp f g ihf ihg =>
    have e0 : ∀ p : ℝ × ℝ, squeeze false (p.1, p.2, level false) = (p.1, p.2, level false) :=
      fun p => by simp [squeeze, hl.1]
    have e1 : ∀ p : ℝ × ℝ,
        squeeze false (p.1, p.2, level true) = squeeze true (p.1, p.2, level false) :=
      fun p => by simp [squeeze, hl.1, hl.2]
    have e2 : ∀ p : ℝ × ℝ, squeeze true (p.1, p.2, level true) = (p.1, p.2, level true) :=
      fun p => by simp [squeeze, hl.2]
    have hsub : ∀ (top : Bool) {T : Figure C}, (T.map (squeeze top)).1 ⊆ (f.comp g).figure.1 →
        MapsTo (squeeze top) (Prod.fst '' T.1) (Prod.fst '' (f.comp g).figure.1) := by
      intro top T h p hp
      refine image_mono h ?_
      rw [Figure.fst_image_map]
      exact mem_image_of_mem _ hp
    have hf' := ihf hD.1 (κ ∘ squeeze false) (isLocallyConstant_domRestrict_comp
      (contDiff_squeeze false).continuous (hsub false fun z hz => Or.inl hz) hκ)
    have hg' := ihg hD.2 (κ ∘ squeeze true) (isLocallyConstant_domRestrict_comp
      (contDiff_squeeze true).continuous (hsub true fun z hz => Or.inr hz) hκ)
    rw [show (fun p : ℝ × ℝ => (κ ∘ squeeze false) (p.1, p.2, level false)) =
        fun p => κ (p.1, p.2, level false) from funext fun p => congrArg κ (e0 p),
      show (fun p : ℝ × ℝ => (κ ∘ squeeze false) (p.1, p.2, level true)) =
        fun p => (κ ∘ squeeze true) (p.1, p.2, level false) from
          funext fun p => congrArg κ (e1 p)] at hf'
    rw [show (fun p : ℝ × ℝ => (κ ∘ squeeze true) (p.1, p.2, level true)) =
        fun p => κ (p.1, p.2, level true) from funext fun p => congrArg κ (e2 p)] at hg'
    obtain ⟨F, hF, hFfig⟩ := hf'
    obtain ⟨G, hG, hGfig⟩ := hg'
    refine ⟨F.comp G, ⟨hF, hG⟩, ?_⟩
    show F.figure.map (squeeze false) ⊔ G.figure.map (squeeze true) =
      (f.figure.map (squeeze false) ⊔ g.figure.map (squeeze true)).recolour κ
    rw [Figure.recolour_sup, Figure.recolour_map, Figure.recolour_map, hFfig, hGfig]
  | tensor f g ihf ihg =>
    have hsub : ∀ (m : Block) {T : Figure C},
        (T.map (tube fun _ => m)).1 ⊆ (f.tensor g).figure.1 →
        MapsTo (tube fun _ => m) (Prod.fst '' T.1) (Prod.fst '' (f.tensor g).figure.1) := by
      intro m T h p hp
      refine image_mono h ?_
      rw [Figure.fst_image_map]
      exact mem_image_of_mem _ hp
    obtain ⟨F, hF, hFfig⟩ := ihf hD.1 (κ ∘ tube fun _ => lHalf)
      (isLocallyConstant_domRestrict_comp (contDiff_tube_const lHalf).continuous
        (hsub lHalf fun z hz => Or.inl hz) hκ)
    obtain ⟨G, hG, hGfig⟩ := ihg hD.2 (κ ∘ tube fun _ => rHalf)
      (isLocallyConstant_domRestrict_comp (contDiff_tube_const rHalf).continuous
        (hsub rHalf fun z hz => Or.inr hz) hκ)
    refine ⟨F.tensor G, ⟨hF, hG⟩, ?_⟩
    show F.figure.map (tube fun _ => lHalf) ⊔ G.figure.map (tube fun _ => rHalf) =
      (f.figure.map (tube fun _ => lHalf) ⊔ g.figure.map (tube fun _ => rHalf)).recolour κ
    rw [Figure.recolour_sup, Figure.recolour_map, Figure.recolour_map, hFfig, hGfig]
  | @struct X Y s =>
    have hlen : (ends X).length = (ends Y).length := congrArg List.length (ends_eq_of_hom s)
    obtain ⟨k₀, hk₀⟩ : ∃ k : ℝ × ℝ → C, k = fun p => κ (p.1, p.2, level false) := ⟨_, rfl⟩
    obtain ⟨k₁, hk₁⟩ : ∃ k : ℝ × ℝ → C, k = fun p => κ (p.1, p.2, level true) := ⟨_, rfl⟩
    rw [← hk₀, ← hk₁]
    have hc : ∀ z ∈ ((places X).zip (places Y)).zip (ends X), ∀ t ∈ Icc (0 : ℝ) 1,
        κ (tube (slide z.1.1 z.1.2) (1 / 2, 1 / 2, t)) = k₀ (z.1.1.app (1 / 2, 1 / 2)) := by
      intro z hz t ht
      have hsub : Prod.fst '' ((point z.2).tubeFigure (slide z.1.1 z.1.2)).1 ⊆
          Prod.fst '' (RibbonDiagramB.struct s : RibbonDiagramB C X Y).figure.1 :=
        image_mono (le_iSup₂ (f := fun z (_ : z ∈ ((places X).zip (places Y)).zip (ends X)) =>
          (point z.2).tubeFigure (slide z.1.1 z.1.2)) z hz).1
      refine (eq_of_isLocallyConstant_domRestrict hκ
        (γ := fun t => tube (slide z.1.1 z.1.2) (1 / 2, 1 / 2, t))
        ((contDiff_tube (contDiff_slide _ _)).continuous.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
        (fun u hu => hsub ((point z.2).tube_mem_tubeFigure _
          (a := ((1 / 2, 1 / 2), (1, 0), z.2.1, z.2.2)) rfl hu)) ht).trans ?_
      simp only [hk₀, hl.1, tube, slide_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
    have he : ends (recolourRow k₀ X) = ends (recolourRow k₁ Y) := by
      rw [ends_recolourRow, ends_recolourRow, ← ends_eq_of_hom s]
      refine List.ext_getElem (by simp [length_places, hlen]) fun i hi hi' => ?_
      simp only [List.length_map, List.length_zip, lt_min_iff] at hi hi'
      have hz : ((places X)[i]'hi.1, (places Y)[i]'hi'.1) ∈ (places X).zip (places Y) :=
        List.mem_iff_getElem.2 ⟨i, by simp only [List.length_zip, lt_min_iff]; exact ⟨hi.1, hi'.1⟩,
          by simp⟩
      have hz' : (((places X)[i]'hi.1, (places Y)[i]'hi'.1), (ends X)[i]'hi.2) ∈
          ((places X).zip (places Y)).zip (ends X) :=
        List.mem_iff_getElem.2 ⟨i, by simp only [List.length_zip, lt_min_iff]
                                      exact ⟨⟨hi.1, hi'.1⟩, hi.2⟩, by simp⟩
      have := hc _ hz' 1 (by simp)
      simp only [tube, slide_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)] at this
      simp only [List.getElem_map, List.getElem_zip, hk₁, hl.2, ← this]
    obtain ⟨s'⟩ := nonempty_hom_of_ends_eq he
    refine ⟨RibbonDiagramB.struct s', trivial, ?_⟩
    have hzip : ((places (recolourRow k₀ X)).zip (places (recolourRow k₁ Y))).zip
        (ends (recolourRow k₀ X)) = (((places X).zip (places Y)).zip (ends X)).map
          fun z => (z.1, (k₀ (z.1.1.app (1 / 2, 1 / 2)), z.2.2)) := by
      simp only [places_recolourRow, ends_recolourRow]
      refine List.ext_getElem (by simp [length_places, hlen]) fun i hi hi' => ?_
      simp
    show ⨆ z ∈ ((places (recolourRow k₀ X)).zip (places (recolourRow k₁ Y))).zip
        (ends (recolourRow k₀ X)), (point z.2).tubeFigure (slide z.1.1 z.1.2) =
      (⨆ z ∈ ((places X).zip (places Y)).zip (ends X),
        (point z.2).tubeFigure (slide z.1.1 z.1.2)).recolour κ
    have key : ∀ z ∈ ((places X).zip (places Y)).zip (ends X),
        (point (k₀ (z.1.1.app (1 / 2, 1 / 2)), z.2.2)).tubeFigure (slide z.1.1 z.1.2) =
          ((point z.2).tubeFigure (slide z.1.1 z.1.2)).recolour κ := by
      intro z hz
      rw [Boundary.tubeFigure, Boundary.tubeFigure, Figure.recolour_map]
      congr 1
      refine Boundary.cylinder_recolour (k := fun _ => k₀ (z.1.1.app (1 / 2, 1 / 2)))
        (by simp [point]) ?_
      rintro _ rfl t ht
      exact hc z hz t ht
    simp only [Figure.recolour_iSup, hzip]
    refine le_antisymm (iSup₂_le fun w hw => ?_) (iSup₂_le fun z hz => ?_)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
      exact (key z hz).le.trans (le_iSup₂ (f := fun z (_ : z ∈ ((places X).zip (places Y)).zip
        (ends X)) => ((point z.2).tubeFigure (slide z.1.1 z.1.2)).recolour κ) z hz)
    · rw [← key z hz]
      exact le_iSup₂_of_le _ (List.mem_map_of_mem hz) le_rfl
  | crossing X Y =>
    have hS : ∀ {T : Figure C}, T.1 ⊆ ((boundary X).braidFigure (boundary Y)).1 →
        Prod.fst '' T.1 ⊆
          Prod.fst '' (RibbonDiagramB.crossing X Y : RibbonDiagramB C _ _).figure.1 :=
      fun h => image_mono h
    obtain ⟨r₁, f₁⟩ := recolour_tubeFigure hκ X (P := cross front lHalf rHalf)
      (contDiff_slide3 _ _ _ _) (hS fun z hz => Or.inl hz)
      (slide3_zero _ _ _ _) (slide3_one _ _ _ _)
    obtain ⟨r₂, f₂⟩ := recolour_tubeFigure hκ Y (P := cross back rHalf lHalf)
      (contDiff_slide3 _ _ _ _) (hS fun z hz => Or.inr hz)
      (slide3_zero _ _ _ _) (slide3_one _ _ _ _)
    simp only [recolourRow, Function.comp_def]
    rw [r₁, r₂]
    refine ⟨RibbonDiagramB.crossing _ _, trivial, ?_⟩
    show (boundary _).braidFigure (boundary _) =
      ((boundary X).braidFigure (boundary Y)).recolour κ
    rw [Boundary.braidFigure, Boundary.braidFigure, Figure.recolour_sup, ← f₁, ← f₂]
  | crossingInv X Y =>
    have hS : ∀ {T : Figure C},
        T.1 ⊆ (RibbonDiagramB.crossingInv X Y : RibbonDiagramB C _ _).figure.1 →
        Prod.fst '' T.1 ⊆
          Prod.fst '' (RibbonDiagramB.crossingInv X Y : RibbonDiagramB C _ _).figure.1 :=
      fun h => image_mono h
    obtain ⟨r₁, f₁⟩ := recolour_tubeFigure hκ Y (P := cross back lHalf rHalf)
      (contDiff_slide3 _ _ _ _) (hS fun z hz => Or.inl hz)
      (slide3_zero _ _ _ _) (slide3_one _ _ _ _)
    obtain ⟨r₂, f₂⟩ := recolour_tubeFigure hκ X (P := cross front rHalf lHalf)
      (contDiff_slide3 _ _ _ _) (hS fun z hz => Or.inr hz)
      (slide3_zero _ _ _ _) (slide3_one _ _ _ _)
    simp only [recolourRow, Function.comp_def]
    rw [r₁, r₂]
    refine ⟨RibbonDiagramB.crossingInv _ _, trivial, ?_⟩
    show (boundary _).tubeFigure _ ⊔ (boundary _).tubeFigure _ =
      ((boundary Y).tubeFigure (cross back lHalf rHalf) ⊔
        (boundary X).tubeFigure (cross front rHalf lHalf)).recolour κ
    rw [Figure.recolour_sup, ← f₁, ← f₂]
  | twist X =>
    obtain ⟨r, f⟩ := recolour_tubeFigure hκ X contDiff_fullTurn subset_rfl fullTurn_zero
      fullTurn_one
    simp only [app_one] at r f
    rw [r]
    exact ⟨RibbonDiagramB.twist _, trivial, f⟩
  | twistInv X =>
    obtain ⟨r, f⟩ := recolour_tubeFigure hκ X (P := fun t => fullTurn (1 - t))
      (contDiff_fullTurn.comp (contDiff_const.sub contDiff_id)) subset_rfl
      (by rw [sub_zero, fullTurn_one]) (by rw [sub_self, fullTurn_zero])
    simp only [app_one] at r f
    rw [r]
    exact ⟨RibbonDiagramB.twistInv _, trivial, f⟩
  | cup V =>
    obtain ⟨r, f⟩ := recolour_arcsFigure true V hκ
    simp only [recolourRow, Function.comp_apply]
    rw [r]
    exact ⟨RibbonDiagramB.cup _, trivial, f⟩
  | cap V =>
    obtain ⟨r, f⟩ := recolour_arcsFigure false V hκ
    simp only [recolourRow, Function.comp_apply]
    rw [r]
    exact ⟨RibbonDiagramB.cap _, trivial, f⟩
  | coupon X Y f => exact hD.elim

end RibbonDiagramB
