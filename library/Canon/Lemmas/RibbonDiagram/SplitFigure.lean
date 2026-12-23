/-
Expressions in elementary graphs whose figures miss the middle plane are juxtapositions.
-/
import Canon.Lemmas.RibbonDiagram.UprightFigure
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# Expressions with split figures

If the figure drawn by an expression in elementary graphs misses the plane of second coordinate
`1 / 2`, then its two rows split at that plane and the expression can be replaced by a
juxtaposition of two expressions that are not larger, with the same figure and the same value
under the functor of Reshetikhin and Turaev.

## Main definitions

* `RibbonDiagramB.numSteps`: the number of constructors of an expression.
* `RibbonDiagramB.leftRow`, `RibbonDiagramB.rightRow`: the two halves of a juxtaposed row.

## Main results

* `RibbonDiagramB.exists_halves_of_isSplit`: a split figure is drawn by a juxtaposition.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB

variable {C : Type u}

/-- The first factor of a juxtaposed row; a single entry counts as a first factor. -/
def leftRow : FreeMonoidalCategory (C × Bool) → FreeMonoidalCategory (C × Bool)
  | FreeMonoidalCategory.of a => FreeMonoidalCategory.of a
  | FreeMonoidalCategory.unit => FreeMonoidalCategory.unit
  | FreeMonoidalCategory.tensor X _ => X

/-- The second factor of a juxtaposed row; a single entry has the empty second factor. -/
def rightRow : FreeMonoidalCategory (C × Bool) → FreeMonoidalCategory (C × Bool)
  | FreeMonoidalCategory.of _ => FreeMonoidalCategory.unit
  | FreeMonoidalCategory.unit => FreeMonoidalCategory.unit
  | FreeMonoidalCategory.tensor _ Y => Y

/-- A row that is not a single entry is a rebracketing of the juxtaposition of its two
factors. -/
theorem nonempty_hom_halves : ∀ X : FreeMonoidalCategory (C × Bool),
    (∀ a, X ≠ FreeMonoidalCategory.of a) → Nonempty (X ⟶ (leftRow X).tensor (rightRow X))
  | FreeMonoidalCategory.of a, h => absurd rfl (h a)
  | FreeMonoidalCategory.unit, _ =>
    ⟨(λ_ (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).inv⟩
  | FreeMonoidalCategory.tensor X Y, _ => ⟨𝟙 (X.tensor Y)⟩

/-- The boundary of a row that is not a single entry is that of the juxtaposition of its two
factors. -/
theorem boundary_pts_halves : ∀ X : FreeMonoidalCategory (C × Bool),
    (∀ a, X ≠ FreeMonoidalCategory.of a) →
      (boundary X).pts = (boundary ((leftRow X).tensor (rightRow X))).pts
  | FreeMonoidalCategory.of a, h => absurd rfl (h a)
  | FreeMonoidalCategory.unit, _ => by
    show (∅ : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) =
      Boundary.movePt Block.lHalf '' ∅ ∪ Boundary.movePt Block.rHalf '' ∅
    simp
  | FreeMonoidalCategory.tensor X Y, _ => rfl

/-- The factors of a row without entries have no entries. -/
theorem ends_halves_eq_nil : ∀ X : FreeMonoidalCategory (C × Bool), ends X = [] →
    ends (leftRow X) = [] ∧ ends (rightRow X) = []
  | FreeMonoidalCategory.of _, h => absurd h (List.cons_ne_nil _ _)
  | FreeMonoidalCategory.unit, _ => ⟨rfl, rfl⟩
  | FreeMonoidalCategory.tensor _ _, h => List.append_eq_nil_iff.1 h

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The number of constructors of an expression. -/
def numSteps : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → ℕ
  | _, _, RibbonDiagramB.comp f g => numSteps f + numSteps g + 1
  | _, _, RibbonDiagramB.tensor f g => numSteps f + numSteps g + 1
  | _, _, _ => 1

/-- An expression has at least one constructor. -/
theorem one_le_numSteps {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) :
    1 ≤ numSteps D := by
  cases D <;> simp [numSteps]

/-- Rows with the same entries are rebracketings of one another. -/
theorem nonempty_hom_of_ends_eq {X Y : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y) :
    Nonempty (X ⟶ Y) := by
  obtain ⟨r, -⟩ := exists_rowMap_eq_rowIso X
  obtain ⟨r', -⟩ := exists_rowMap_eq_rowIso Y
  exact ⟨inv r ≫ eqToHom (congrArg listRow h) ≫ r'⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A split figure stays split when it was retracted onto a half of heights. -/
theorem isSplit_of_map_squeeze {top : Bool} {T : Figure C} (h : IsSplit (T.map (squeeze top))) :
    IsSplit T := by
  rw [Figure.map_squeeze] at h
  exact ⟨fun z hz => h.1 (squeeze top z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2) ⟨z, hz, rfl⟩,
    fun w hw q => h.2 (squeeze top ∘ w.1, w.2) ⟨w, hw, rfl⟩ q⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Both parts of a split union are split. -/
theorem isSplit_sup_iff {S T : Figure C} : IsSplit (S ⊔ T) ↔ IsSplit S ∧ IsSplit T := by
  simp only [IsSplit, Prod.fst_sup, Prod.snd_sup, sup_eq_union, mem_union, or_imp, forall_and]
  tauto

/-- Neither row of an expression with a split figure is a single entry. -/
theorem ne_of_of_isSplit {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y)
    (h : IsSplit D.figure) :
    (∀ a, X ≠ FreeMonoidalCategory.of a) ∧ ∀ a, Y ≠ FreeMonoidalCategory.of a := by
  have key : ∀ (top : Bool) (a : C × Bool),
      (if top then Y else X) ≠ FreeMonoidalCategory.of a := by
    intro top a he
    have hz : (((1 / 2 : ℝ), (1 / 2 : ℝ), level top), ((0 : ℝ), (0 : ℝ), 1 * outward a.2),
        ((1 : ℝ) * 1, (1 : ℝ) * 0, (0 : ℝ)), a.1) ∈
        (boundary (if top then Y else X)).cylinder.1 := by
      rw [he]
      exact ⟨_, centre_mem_boundary_of a, level top, by cases top <;> simp [level], 1, one_pos, 1,
        one_pos, 0, rfl⟩
    exact h.1 _ ((mem_figure_iff_of_height_eq_level D top rfl).2 hz) rfl
  exact ⟨fun a => key false a, fun a => key true a⟩

/-- A rebracketing of rows without entries is drawn by the empty figure. -/
theorem figure_struct_eq_bot {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y)
    (h : ends X = []) : (RibbonDiagramB.struct s : RibbonDiagramB C X Y).figure = ⊥ := by
  show (⨆ z ∈ ((places X).zip (places Y)).zip (ends X),
    (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)) = ⊥
  simp [h]

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- An expression with the empty figure is a juxtaposition of two rebracketings, for the figure
and for the value. -/
theorem exists_halves_of_figure_eq_bot (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) (h : D.figure = ⊥) :
    ∃ (Dl : RibbonDiagramB C (leftRow X) (leftRow Y))
      (Dr : RibbonDiagramB C (rightRow X) (rightRow Y)),
      numSteps Dl ≤ numSteps D ∧ numSteps Dr ≤ numSteps D ∧
        D.figure = (Dl.tensor Dr).figure ∧ EvalAgrees θ D (Dl.tensor Dr) := by
  obtain ⟨hX, s, hs⟩ := exists_hom_of_figure_eq_bot θ hθ D h
  have hY : ends Y = [] := (ends_eq_of_hom s).symm.trans hX
  obtain ⟨h1, h2⟩ := ends_halves_eq_nil X hX
  obtain ⟨h3, h4⟩ := ends_halves_eq_nil Y hY
  obtain ⟨sl⟩ := nonempty_hom_of_ends_eq (h1.trans h3.symm)
  obtain ⟨sr⟩ := nonempty_hom_of_ends_eq (h2.trans h4.symm)
  obtain ⟨a⟩ := nonempty_hom_of_ends_eq (X := X) (Y := (leftRow X).tensor (rightRow X))
    (hX.trans (by show [] = ends (leftRow X) ++ ends (rightRow X); rw [h1, h2]; rfl))
  refine ⟨.struct sl, .struct sr, one_le_numSteps D, one_le_numSteps D, ?_, ?_⟩
  · rw [h]
    show ⊥ = (RibbonDiagramB.struct sl : RibbonDiagramB C _ _).figure.map _ ⊔
      (RibbonDiagramB.struct sr : RibbonDiagramB C _ _).figure.map _
    rw [figure_struct_eq_bot sl h1, figure_struct_eq_bot sr h2,
      (Figure.map_eq_bot_iff _ _).2 rfl, (Figure.map_eq_bot_iff _ _).2 rfl, sup_idem]
  · exact EvalAgrees.of_rowMap (s' := (sl ⊗ₘ sr : _)) a hs
      ((eval_tensor θ _ _).trans (rowMap_tensor sl sr).symm)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] in
/-- The second coordinate of the centre of a place of a juxtaposed row is below `1 / 2` exactly
for the places of the first factor. -/
theorem app_centre_snd_places_tensor (A B : FreeMonoidalCategory (C × Bool)) (k : ℕ)
    (hk : k < (places (A.tensor B)).length) :
    (k < (ends A).length → (((places (A.tensor B))[k]).app (1 / 2, 1 / 2)).2 < 1 / 2) ∧
      ((ends A).length ≤ k → 1 / 2 < (((places (A.tensor B))[k]).app (1 / 2, 1 / 2)).2) := by
  have hrange : ∀ (Z : FreeMonoidalCategory (C × Bool)), ∀ m ∈ places Z,
      (m.app (1 / 2, 1 / 2)).2 ∈ Ioo (0 : ℝ) 1 := by
    intro Z m hm
    obtain ⟨-, -, -, h4, -, -, h7, h8⟩ := isRect_of_mem_places Z m hm
    rw [(app_lin_of_mem_places Z hm).1]
    constructor <;> dsimp only <;> linarith
  simp only [places]
  constructor
  · intro h
    rw [List.getElem_append_left (by rw [List.length_map, length_places]; exact h),
      List.getElem_map, Block.app_comp, Block.lHalf, Block.app_rect]
    have := (hrange A _ (List.getElem_mem (by rw [length_places]; exact h))).2
    dsimp only
    linarith
  · intro h
    rw [List.getElem_append_right (by rw [List.length_map, length_places]; exact h),
      List.getElem_map, Block.app_comp]
    simp only [Block.rHalf, Block.app_rect]
    have := (hrange B _ (List.getElem_mem (l := places B)
      (n := k - ((places A).map Block.lHalf.comp).length) (by
        simp only [places, List.length_append, List.length_map] at hk ⊢
        rw [length_places] at *
        omega))).1
    linarith

omit [BraidedCategory C] in
/-- In a split sliding rebracketing between juxtaposed rows the first factors have the same
entries, and so have the second factors. -/
theorem ends_eq_of_isSplit_struct {A B A' B' : FreeMonoidalCategory (C × Bool)}
    (s : A.tensor B ⟶ A'.tensor B')
    (h : IsSplit (RibbonDiagramB.struct s : RibbonDiagramB C _ _).figure) :
    ends A = ends A' ∧ ends B = ends B' := by
  have he : ends A ++ ends B = ends A' ++ ends B' := ends_eq_of_hom s
  have key : ∀ k, k < (ends A ++ ends B).length →
      (k < (ends A).length ↔ k < (ends A').length) := by
    intro k hk
    have hp : k < (places (A.tensor B)).length := by
      rw [length_places]
      exact hk
    have hp' : k < (places (A'.tensor B')).length := by
      rw [length_places]
      show k < (ends A' ++ ends B').length
      rw [← he]
      exact hk
    set m := (places (A.tensor B))[k]
    set m' := (places (A'.tensor B'))[k]
    obtain ⟨h1, h2⟩ := app_centre_snd_places_tensor A B k hp
    obtain ⟨h1', h2'⟩ := app_centre_snd_places_tensor A' B' k hp'
    have hnot : ¬(1 / 2 : ℝ) ∈ uIcc (m.app (1 / 2, 1 / 2)).2 (m'.app (1 / 2, 1 / 2)).2 := by
      intro hmem
      have hc : ContinuousOn (fun t => ((Block.slide m m' t).app (1 / 2, 1 / 2)).2)
          (uIcc (0 : ℝ) 1) := by
        have hP := (Block.contDiff_slide m m').continuous
        simp only [Block.app_snd]
        exact ((hP.fst.snd.add (continuous_const.mul hP.snd.fst.snd)).add
          (continuous_const.mul hP.snd.snd.snd)).continuousOn
      obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc
        (f := fun t => ((Block.slide m m' t).app (1 / 2, 1 / 2)).2) (a := 0) (b := 1) hc (by
          simpa only [Block.slide_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3),
            Block.slide_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)] using hmem)
      rw [uIcc_of_le zero_le_one] at ht
      have hk' : k < (((places (A.tensor B)).zip (places (A'.tensor B'))).zip
          (ends (A.tensor B))).length := by
        simp only [List.length_zip]
        exact lt_min (lt_min hp hp') hk
      obtain ⟨z, hz, hz1, -⟩ := exists_mem_tubeFigure_point
        (A := point ((ends (A.tensor B))[k]'hk)) (Block.contDiff_slide m m') rfl ht
      refine h.1 z ?_ (by rw [hz1]; exact hte)
      have hle := le_iSup₂ (f := fun (w : (Block × Block) × C × Bool)
        (_ : w ∈ ((places (A.tensor B)).zip (places (A'.tensor B'))).zip (ends (A.tensor B))) =>
          (point w.2).tubeFigure (Block.slide w.1.1 w.1.2)) _ (List.getElem_mem hk')
      refine hle.1 ?_
      simp only [List.getElem_zip]
      exact hz
    constructor <;> intro hlt <;> by_contra hge <;> rw [not_lt] at hge <;> apply hnot
    · exact mem_uIcc.2 (Or.inl ⟨(h1 hlt).le, (h2' hge).le⟩)
    · exact mem_uIcc.2 (Or.inr ⟨(h1' hlt).le, (h2 hge).le⟩)
  have hlen : (ends A).length = (ends A').length := by
    have hl : (ends A ++ ends B).length = (ends A' ++ ends B').length := congrArg List.length he
    simp only [List.length_append] at hl
    rcases Nat.lt_trichotomy (ends A).length (ends A').length with hlt | heq | hlt
    · have := (key (ends A).length (by simp only [List.length_append]; omega)).2 hlt
      omega
    · exact heq
    · have := (key (ends A').length (by simp only [List.length_append]; omega)).1 hlt
      omega
  exact List.append_inj he hlen

/-- The slide between two places moved into a half is the slide of the places, moved into the
half. -/
theorem slide_comp_left (n m m' : Block) (t : ℝ) :
    Block.slide (n.comp m) (n.comp m') t = n.comp (Block.slide m m' t) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;>
    simp only [Block.slide, Block.comp, Block.app, Block.lin, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

omit [BraidedCategory C] in
/-- A sliding rebracketing of two factors is drawn as the juxtaposition of the rebracketings of
the factors. -/
theorem figure_struct_tensor {A B A' B' : FreeMonoidalCategory (C × Bool)}
    (s : A.tensor B ⟶ A'.tensor B') (a : A ⟶ A') (b : B ⟶ B') :
    (RibbonDiagramB.struct s : RibbonDiagramB C _ _).figure =
      (RibbonDiagramB.tensor (.struct a) (.struct b) : RibbonDiagramB C _ _).figure := by
  have hz : ((places (A.tensor B)).zip (places (A'.tensor B'))).zip (ends (A.tensor B)) =
      (((places A).zip (places A')).zip (ends A)).map
          (fun z => ((Block.lHalf.comp z.1.1, Block.lHalf.comp z.1.2), z.2)) ++
        (((places B).zip (places B')).zip (ends B)).map
          (fun z => ((Block.rHalf.comp z.1.1, Block.rHalf.comp z.1.2), z.2)) := by
    have hA : (ends A).length = (ends A').length := congrArg List.length (ends_eq_of_hom a)
    simp only [places, ends]
    rw [List.zip_append (by simp [length_places, hA]),
      List.zip_append (by simp [List.length_zip, length_places, hA]), List.zip_map,
      List.zip_map, List.zip_map_left, List.zip_map_left]
    rfl
  have hpiece : ∀ (n : Block) (z : (Block × Block) × C × Bool),
      (point z.2).tubeFigure (Block.slide (n.comp z.1.1) (n.comp z.1.2)) =
        ((point z.2).tubeFigure (Block.slide z.1.1 z.1.2)).map (Block.tube fun _ => n) := by
    intro n z
    rw [Boundary.tubeFigure, Boundary.tubeFigure,
      Figure.map_tube_tube contDiff_const (Block.contDiff_slide _ _)]
    congr 2
    funext t
    exact slide_comp_left n _ _ t
  have hmap : ∀ (n : Block) (l : List ((Block × Block) × C × Bool)),
      (⨆ z ∈ l.map (fun z => ((n.comp z.1.1, n.comp z.1.2), z.2)),
        (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)) =
      (⨆ z ∈ l, (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)).map
        (Block.tube fun _ => n) := by
    intro n l
    conv_rhs => rw [iSup_subtype', Figure.map_iSup]
    rw [iSup_subtype']
    simp only [← hpiece]
    refine le_antisymm (iSup_le ?_) (iSup_le fun z => ?_)
    · rintro ⟨z', hz'⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hz'
      exact le_iSup_of_le ⟨z, hz⟩ le_rfl
    · exact le_iSup_of_le ⟨_, List.mem_map_of_mem z.2⟩ le_rfl
  show (⨆ z ∈ ((places (A.tensor B)).zip (places (A'.tensor B'))).zip (ends (A.tensor B)),
      (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)) =
    (⨆ z ∈ ((places A).zip (places A')).zip (ends A),
      (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)).map (Block.tube fun _ => Block.lHalf) ⊔
    (⨆ z ∈ ((places B).zip (places B')).zip (ends B),
      (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)).map (Block.tube fun _ => Block.rHalf)
  rw [hz, ← hmap, ← hmap]
  simp only [List.mem_append, iSup_or, iSup_sup_eq]

omit [BraidedCategory C] in
/-- Vertical ribbons over a juxtaposed row are juxtaposed vertical ribbons. -/
theorem figure_id_tensor (A B : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.id (A.tensor B) : RibbonDiagramB C _ _).figure =
      (RibbonDiagramB.tensor (.id A) (.id B) : RibbonDiagramB C _ _).figure := by
  show ((boundary A).tensor (boundary B)).cylinder = _
  rw [Boundary.cylinder_eq_iSup ![boundary A, boundary B] ![Block.lHalf, Block.rHalf]
    (Boundary.tensor_pts_eq_iUnion _ _), iSup_fin_two]
  rfl

/-- **An expression whose figure misses the middle plane of the second coordinate has the figure
and the value of a juxtaposition** of two expressions that are not larger. -/
theorem exists_halves_of_isSplit (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) (h : IsSplit D.figure) :
    ∃ (Dl : RibbonDiagramB C (leftRow X) (leftRow Y))
      (Dr : RibbonDiagramB C (rightRow X) (rightRow Y)),
      numSteps Dl ≤ numSteps D ∧ numSteps Dr ≤ numSteps D ∧
        D.figure = (Dl.tensor Dr).figure ∧ EvalAgrees θ D (Dl.tensor Dr) := by
  induction D with
  | id X =>
    cases X with
    | of a => exact absurd rfl ((ne_of_of_isSplit _ h).1 a)
    | unit =>
      exact exists_halves_of_figure_eq_bot hθ _ ((Boundary.cylinder_eq_bot_iff _).2 rfl)
    | tensor A B =>
      refine ⟨.id A, .id B, le_rfl, le_rfl, figure_id_tensor A B, ?_⟩
      exact EvalAgrees.of_rowMap (s := 𝟙 (A.tensor B)) (s' := 𝟙 (A.tensor B)) (𝟙 _)
        ((eval_id θ _).trans (rowMap_id _).symm)
        ((eval_tensor θ _ _).trans ((id_tensorHom_id _ _).trans (rowMap_id (A.tensor B)).symm))
  | @comp X Z Y f g ihf ihg =>
    obtain ⟨h1, h2⟩ := isSplit_sup_iff.1 h
    obtain ⟨fl, fr, hfl, hfr, hff, hfe⟩ := ihf (isSplit_of_map_squeeze h1)
    obtain ⟨gl, gr, hgl, hgr, hgf, hge⟩ := ihg (isSplit_of_map_squeeze h2)
    refine ⟨fl.comp gl, fr.comp gr, by simp only [numSteps]; omega,
      by simp only [numSteps]; omega, ?_, ?_⟩
    · show f.figure.map (squeeze false) ⊔ g.figure.map (squeeze true) =
        (fl.figure.map (squeeze false) ⊔ gl.figure.map (squeeze true)).map
            (Block.tube fun _ => Block.lHalf) ⊔
          (fr.figure.map (squeeze false) ⊔ gr.figure.map (squeeze true)).map
            (Block.tube fun _ => Block.rHalf)
      rw [hff, hgf]
      show (fl.figure.map _ ⊔ fr.figure.map _).map (squeeze false) ⊔
        (gl.figure.map _ ⊔ gr.figure.map _).map (squeeze true) = _
      simp only [Figure.map_sup, Figure.map_tube_const_squeeze]
      exact sup_sup_sup_comm _ _ _ _
    · obtain ⟨a, b, e⟩ := hfe.comp hge
      exact ⟨a, b, e.trans (congrArg (rowMap a ≫ ·) (tensorHom_comp_tensorHom _ _ _ _))⟩
  | @tensor X₁ Y₁ X₂ Y₂ f g =>
    exact ⟨f, g, Nat.le_succ_of_le (Nat.le_add_right _ _), Nat.le_succ_of_le (Nat.le_add_left _ _),
      rfl, EvalAgrees.refl θ (f.tensor g)⟩
  | @struct X Y s =>
    obtain ⟨hX, hY⟩ := ne_of_of_isSplit _ h
    cases X with
    | of a => exact absurd rfl (hX a)
    | unit => exact exists_halves_of_figure_eq_bot hθ _ (figure_struct_eq_bot s rfl)
    | tensor A B =>
      cases Y with
      | of a => exact absurd rfl (hY a)
      | unit =>
        exact exists_halves_of_figure_eq_bot hθ _ (figure_struct_eq_bot s (ends_eq_of_hom s))
      | tensor A' B' =>
        obtain ⟨e1, e2⟩ := ends_eq_of_isSplit_struct s h
        obtain ⟨a⟩ := nonempty_hom_of_ends_eq e1
        obtain ⟨b⟩ := nonempty_hom_of_ends_eq e2
        refine ⟨.struct a, .struct b, le_rfl, le_rfl, figure_struct_tensor s a b, ?_⟩
        exact EvalAgrees.of_rowMap (s := s) (s' := (a ⊗ₘ b : _)) (𝟙 _) rfl
          ((eval_tensor θ _ _).trans (rowMap_tensor a b).symm)
  | crossing X Y =>
    refine exists_halves_of_figure_eq_bot hθ _ ?_
    show (boundary X).tubeFigure _ ⊔ (boundary Y).tubeFigure _ = ⊥
    rw [sup_eq_bot_iff, Boundary.tubeFigure_eq_bot_iff, Boundary.tubeFigure_eq_bot_iff,
      ← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty]
    constructor <;> intro hne
    · obtain ⟨-, z, hz, hy⟩ := exists_not_upright_cross (X := X) hne (a := 1 / 2) (w := 1 / 2)
        (b := 0) (b' := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      exact h.1 z (Or.inl hz) hy
    · obtain ⟨-, z, hz, hy⟩ := exists_not_upright_cross (X := Y) hne (a := 0) (w := 1 / 2)
        (b := 1 / 2) (b' := 0) (by norm_num) (by norm_num) (by norm_num)
      exact h.1 z (Or.inr hz) hy
  | crossingInv X Y =>
    refine exists_halves_of_figure_eq_bot hθ _ ?_
    show (boundary Y).tubeFigure _ ⊔ (boundary X).tubeFigure _ = ⊥
    rw [sup_eq_bot_iff, Boundary.tubeFigure_eq_bot_iff, Boundary.tubeFigure_eq_bot_iff,
      ← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty]
    constructor <;> intro hne
    · obtain ⟨-, z, hz, hy⟩ := exists_not_upright_cross (X := Y) hne (a := 0) (w := 1 / 2)
        (b := 0) (b' := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      exact h.1 z (Or.inl hz) hy
    · obtain ⟨-, z, hz, hy⟩ := exists_not_upright_cross (X := X) hne (a := 1 / 2) (w := 1 / 2)
        (b := 1 / 2) (b' := 0) (by norm_num) (by norm_num) (by norm_num)
      exact h.1 z (Or.inr hz) hy
  | twist X =>
    refine exists_halves_of_figure_eq_bot hθ _ ((Boundary.tubeFigure_eq_bot_iff _ _).2 ?_)
    refine not_nonempty_iff_eq_empty.1 fun hne => ?_
    obtain ⟨-, z, hz, hy⟩ := exists_not_upright_fullTurn hne Block.contDiff_fullTurn
      Block.fullTurn_zero rfl
    exact h.1 z hz hy
  | twistInv X =>
    refine exists_halves_of_figure_eq_bot hθ _ ((Boundary.tubeFigure_eq_bot_iff _ _).2 ?_)
    refine not_nonempty_iff_eq_empty.1 fun hne => ?_
    obtain ⟨-, z, hz, hy⟩ := exists_not_upright_fullTurn hne
      (P := fun t => Block.fullTurn (1 - t))
      (Block.contDiff_fullTurn.comp (contDiff_const.sub contDiff_id))
      (by rw [sub_zero, Block.fullTurn_one]) (by norm_num)
    exact h.1 z hz hy
  | cup V =>
    obtain ⟨z, hz, -, hy, -⟩ := exists_mid_arc true (V, true)
    exact absurd hy (h.1 z hz)
  | cap V =>
    obtain ⟨z, hz, -, hy, -⟩ := exists_mid_arc false (V, true)
    exact absurd hy (h.1 z hz)
  | coupon X Y f =>
    obtain ⟨w, hw, q, -, hy⟩ := exists_mid_square X Y f
    exact absurd hy (h.2 w hw q)

end RibbonDiagramB

end
