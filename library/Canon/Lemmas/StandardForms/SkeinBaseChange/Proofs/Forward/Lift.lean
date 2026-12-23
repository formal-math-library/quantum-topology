/-
Ribbon graphs lifted to the colours compared along a monoidal functor.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.RecolourGraph
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Forward.Compared
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Forward.LegColours

/-!
# Lifted ribbon graphs

A graph coloured in `C` lifts to the category of colours compared along a functor: a ribbon
coloured `X` gets `X` with its image. The colour of a coupon lifts once the list of colours and
directions along its bases is known, and this list is seen in the manifold. So the lift of a
graph does not depend on the drawing, and loose data and expressions lift compatibly.

## Main definitions

* `StandardForms.SkeinBaseChange.liftShape`, `liftDrawing`, `liftGraph`, `liftExpr`: the lifts.

## Main results

* `StandardForms.SkeinBaseChange.figure_liftGraph_of_figure_eq`: loose data lift compatibly.
* `StandardForms.SkeinBaseChange.part_liftGraph_cube`, `part_liftGraph_compl`: the lifts of the
  graphs of a skein relation.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  (F : C ⥤ V) [F.Monoidal]

/-! ### Data and expressions -/

/-- Objects of the source with their images, as a functor. -/
def liftFunctor : C ⥤ Compared F where
  obj := Compared.lift F
  map f := InducedCategory.homMk f

/-- The object at a base in lifted colours lies over the object at the base. -/
theorem left_baseColour_lift (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons)
    (top : Bool) : (Γ.baseColour (Compared.lift F ∘ col) c top).left = Γ.baseColour col c top :=
  Compared.isStrictOnObjects_fst.obj_baseColour Γ (Compared.lift F ∘ col) c top

/-- A colouring lifted. -/
def liftColouring {Γ : RibbonGraphB} (K : Γ.Colouring C) : Γ.Colouring (Compared F) where
  ribbon := Compared.lift F ∘ K.ribbon
  coupon c := InducedCategory.homMk (eqToHom (left_baseColour_lift F Γ K.ribbon c false) ≫
    K.coupon c ≫ eqToHom (left_baseColour_lift F Γ K.ribbon c true).symm)

/-- Loose data lifted. -/
def liftShape (S : Shape C) : Shape (Compared F) :=
  Shape.mk S.graph (liftColouring F S.colouring) S.strand S.framing S.plaque

/-- A closed diagram lifted. -/
def liftDiagram (d : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    Diagram (Boundary.empty : Boundary (Compared F)) Boundary.empty :=
  { d with
    colouring := liftColouring F d.colouring
    boundary_covered := fun top a ha => by cases top <;> simp [Boundary.empty] at ha
    free_end := fun b hb => by
      obtain ⟨top, a, ha, -⟩ := d.free_end b hb
      cases top <;> simp [Boundary.empty] at ha }

/-- Lifted loose data are loose. -/
theorem isLoose_liftShape {S : Shape C} (h : S.IsLoose) : (liftShape F S).IsLoose :=
  ⟨h.closed, h.strand_contDiff, h.framing_contDiff, h.plaque_contDiff, h.framing_independent,
    h.plaque_immersion, h.annular_periodic, h.strand_injective, h.plaque_injective,
    h.strand_plaque, h.legs_attached⟩

/-- The figure of lifted data projects onto the figure of the data. -/
theorem mapSpaceFigure_fst_liftShape (S : Shape C) :
    mapSpaceFigure (Compared.fst F) (shapeFigure (liftShape F S)) = shapeFigure S := by
  have harr : ∀ c, (Compared.fst F).mapArrow.obj (Arrow.mk ((liftShape F S).colouring.coupon c)) =
      Arrow.mk (S.colouring.coupon c) :=
    fun c => arrow_mk_eq_of_heq (left_baseColour_lift F S.graph S.colouring.ribbon c false)
      (left_baseColour_lift F S.graph S.colouring.ribbon c true)
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
  · ext w
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, Prod.ext rfl (harr c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, ⟨c, rfl⟩, Prod.ext rfl (harr c)⟩

/-- The object of a lifted row lies over the object of the row. -/
theorem left_obj_mapRow_lift : ∀ X : FreeMonoidalCategory (C × Bool),
    (RibbonDiagramB.obj ((mapRow (liftFunctor F)).obj X)).left = RibbonDiagramB.obj X
  | .of (_, true) => rfl
  | .of (_, false) => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ (fun a b => a ⊗ b) (left_obj_mapRow_lift X) (left_obj_mapRow_lift Y)

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V]
  [F.Monoidal] in
/-- A lifted row projects onto the row. -/
theorem mapRow_fst_lift : ∀ X : FreeMonoidalCategory (C × Bool),
    (mapRow (Compared.fst F)).obj ((mapRow (liftFunctor F)).obj X) = X
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ FreeMonoidalCategory.tensor (mapRow_fst_lift X) (mapRow_fst_lift Y)

/-- An expression in elementary graphs lifted. -/
def liftExpr : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y →
    RibbonDiagramB (Compared F) ((mapRow (liftFunctor F)).obj X) ((mapRow (liftFunctor F)).obj Y)
  | _, _, .id X => .id ((mapRow (liftFunctor F)).obj X)
  | _, _, .comp f g => (liftExpr f).comp (liftExpr g)
  | _, _, .tensor f g => (liftExpr f).tensor (liftExpr g)
  | _, _, .struct s => .struct ((mapRow (liftFunctor F)).map s)
  | _, _, .crossing X Y =>
      .crossing ((mapRow (liftFunctor F)).obj X) ((mapRow (liftFunctor F)).obj Y)
  | _, _, .crossingInv X Y =>
      .crossingInv ((mapRow (liftFunctor F)).obj X) ((mapRow (liftFunctor F)).obj Y)
  | _, _, .twist X => .twist ((mapRow (liftFunctor F)).obj X)
  | _, _, .twistInv X => .twistInv ((mapRow (liftFunctor F)).obj X)
  | _, _, .cup W => .cup (Compared.lift F W)
  | _, _, .cap W => .cap (Compared.lift F W)
  | _, _, .coupon X Y f => .coupon ((mapRow (liftFunctor F)).obj X) ((mapRow (liftFunctor F)).obj Y)
      (InducedCategory.homMk (eqToHom (left_obj_mapRow_lift F X) ≫ f ≫
        eqToHom (left_obj_mapRow_lift F Y).symm))

/-- The ribbons of a lifted expression are the lifted ribbons. -/
theorem figure_fst_liftExpr {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) :
    (RibbonDiagramB.figure (liftExpr F D)).1 =
      (mapSpaceFigure (liftFunctor F) (RibbonDiagramB.figure D)).1 := by
  induction D with
  | id X => exact congrArg Prod.fst (cylinder_of_pts _ (pts_boundary_mapRow (liftFunctor F) X))
  | comp f g hf hg =>
    change _ = (mapSpaceFigure _ (_ ⊔ _)).1
    rw [mapSpaceFigure_sup, mapSpaceFigure_map, mapSpaceFigure_map]
    exact congrArg₂ (· ∪ ·) (congrArg (image _) hf) (congrArg (image _) hg)
  | tensor f g hf hg =>
    change _ = (mapSpaceFigure _ (_ ⊔ _)).1
    rw [mapSpaceFigure_sup, mapSpaceFigure_map, mapSpaceFigure_map]
    exact congrArg₂ (· ∪ ·) (congrArg (image _) hf) (congrArg (image _) hg)
  | struct s =>
    simp only [liftExpr, RibbonDiagramB.figure]
    rw [places_mapRow, places_mapRow, ends_mapRow, List.zip_map_right, iSup_mem_map]
    simp only [mapSpaceFigure_iSup]
    exact congrArg Prod.fst (iSup_congr fun z => iSup_congr fun _ =>
      tubeFigure_of_pts (liftFunctor F) (pts_boundary_mapRow (liftFunctor F) (.of z.2)) _)
  | crossing X Y =>
    simp only [liftExpr, RibbonDiagramB.figure, Boundary.braidFigure, mapSpaceFigure_sup,
      tubeFigure_of_pts _ (pts_boundary_mapRow (liftFunctor F) X),
      tubeFigure_of_pts _ (pts_boundary_mapRow (liftFunctor F) Y)]
  | crossingInv X Y =>
    simp only [liftExpr, RibbonDiagramB.figure, mapSpaceFigure_sup,
      tubeFigure_of_pts _ (pts_boundary_mapRow (liftFunctor F) X),
      tubeFigure_of_pts _ (pts_boundary_mapRow (liftFunctor F) Y)]
  | twist X =>
    exact congrArg Prod.fst (tubeFigure_of_pts _ (pts_boundary_mapRow (liftFunctor F) X) _)
  | twistInv X =>
    exact congrArg Prod.fst (tubeFigure_of_pts _ (pts_boundary_mapRow (liftFunctor F) X) _)
  | cup W =>
    exact congrArg Prod.fst
      (arcsFigure_of_pts _ (pts_boundary_mapRow (liftFunctor F) (.of (W, true))) _ _)
  | cap W =>
    exact congrArg Prod.fst
      (arcsFigure_of_pts _ (pts_boundary_mapRow (liftFunctor F) (.of (W, true))) _ _)
  | coupon X Y f =>
    simp only [liftExpr, RibbonDiagramB.figure, mapSpaceFigure_sup, legs_mapRow, Prod.fst_sup]
    simp [mapSpaceFigure]

/-- Expressions between equal rows that are equal have one figure. -/
theorem figure_eq_of_heq {W : Type*} [Category W] [MonoidalCategory W] [RightRigidCategory W]
    {X X' Y Y' : FreeMonoidalCategory (W × Bool)} {D : RibbonDiagramB W X Y}
    {D' : RibbonDiagramB W X' Y'} (hX : X = X') (hY : Y = Y') (h : D ≍ D') :
    RibbonDiagramB.figure D = RibbonDiagramB.figure D' := by
  subst hX hY h
  rfl

/-- Expressions between equal rows that are equal have one value. -/
theorem eval_heq_of_heq [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    {X X' Y Y' : FreeMonoidalCategory (C × Bool)} {D : RibbonDiagramB C X Y}
    {D' : RibbonDiagramB C X' Y'} (hX : X = X') (hY : Y = Y') (h : D ≍ D') :
    RibbonDiagramB.eval θ D ≍ RibbonDiagramB.eval θ D' := by
  subst hX hY h
  rfl

variable [BraidedCategory C]

/-- A lifted expression projects onto the expression. -/
theorem mapDiagram_fst_liftExpr (θ : 𝟭 C ≅ 𝟭 C) {X Y : FreeMonoidalCategory (C × Bool)}
    (D : RibbonDiagramB C X Y) :
    LatticeConjectures.Skein.mapDiagram (Compared.isRecolouring_fst (F := F) θ)
      (liftExpr F D) ≍ D := by
  have hX := mapRow_fst_lift F
  have hcomp : ∀ {X X' Y Y' Z Z' : FreeMonoidalCategory (C × Bool)} {f : RibbonDiagramB C X Y}
      {f' : RibbonDiagramB C X' Y'} {g : RibbonDiagramB C Y Z} {g' : RibbonDiagramB C Y' Z'},
      X = X' → Y = Y' → Z = Z' → f ≍ f' → g ≍ g' → f.comp g ≍ f'.comp g' := by
    intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    rfl
  have htensor : ∀ {X X' Y Y' Z Z' W W' : FreeMonoidalCategory (C × Bool)}
      {f : RibbonDiagramB C X Y} {f' : RibbonDiagramB C X' Y'} {g : RibbonDiagramB C Z W}
      {g' : RibbonDiagramB C Z' W'},
      X = X' → Y = Y' → Z = Z' → W = W' → f ≍ f' → g ≍ g' → f.tensor g ≍ f'.tensor g' := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    rfl
  have hstruct : ∀ {X X' Y Y' : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) (s' : X' ⟶ Y'),
      X = X' → Y = Y' → RibbonDiagramB.struct s ≍ RibbonDiagramB.struct s' := by
    intro _ _ _ _ s s' h1 h2
    subst h1 h2
    rw [Subsingleton.elim s s']
  have hcoupon : ∀ {X X' Y Y' : FreeMonoidalCategory (C × Bool)}
      (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y)
      (f' : RibbonDiagramB.obj X' ⟶ RibbonDiagramB.obj Y'),
      X = X' → Y = Y' → f ≍ f' →
      RibbonDiagramB.coupon X Y f ≍ RibbonDiagramB.coupon X' Y' f' := by
    intro _ _ _ _ f f' h1 h2 h3
    subst h1 h2 h3
    rfl
  have hcrossing : ∀ {X X' Y Y' : FreeMonoidalCategory (C × Bool)}, X = X' → Y = Y' →
      RibbonDiagramB.crossing X Y ≍ RibbonDiagramB.crossing X' Y' ∧
        RibbonDiagramB.crossingInv X Y ≍ RibbonDiagramB.crossingInv X' Y' := by
    intro _ _ _ _ h1 h2
    subst h1 h2
    exact ⟨HEq.rfl, HEq.rfl⟩
  induction D with
  | id X => exact congr_arg_heq RibbonDiagramB.id (hX X)
  | comp f g hf hg => exact hcomp (hX _) (hX _) (hX _) hf hg
  | tensor f g hf hg => exact htensor (hX _) (hX _) (hX _) (hX _) hf hg
  | struct s => exact hstruct _ _ (hX _) (hX _)
  | crossing X Y => exact (hcrossing (hX X) (hX Y)).1
  | crossingInv X Y => exact (hcrossing (hX X) (hX Y)).2
  | twist X => exact congr_arg_heq RibbonDiagramB.twist (hX X)
  | twistInv X => exact congr_arg_heq RibbonDiagramB.twistInv (hX X)
  | cup W => rfl
  | cap W => rfl
  | coupon X Y f =>
    exact hcoupon _ _ (hX X) (hX Y) (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))

/-- The figure of a lifted expression projects onto the figure of the expression. -/
theorem mapSpaceFigure_fst_liftExpr (θ : 𝟭 C ≅ 𝟭 C) {X Y : FreeMonoidalCategory (C × Bool)}
    (D : RibbonDiagramB C X Y) :
    mapSpaceFigure (Compared.fst F) (RibbonDiagramB.figure (liftExpr F D)) =
      RibbonDiagramB.figure D := by
  rw [← figure_mapDiagram (Compared.isRecolouring_fst (F := F) θ)]
  exact figure_eq_of_heq (mapRow_fst_lift F X) (mapRow_fst_lift F Y)
    (mapDiagram_fst_liftExpr F θ D)

/-- The value of a lifted expression lies over the value of the expression. -/
theorem eval_liftExpr_heq (θ : 𝟭 C ≅ 𝟭 C) {X Y : FreeMonoidalCategory (C × Bool)}
    (D : RibbonDiagramB C X Y) :
    (RibbonDiagramB.eval (Compared.twist F θ) (liftExpr F D)).hom ≍ RibbonDiagramB.eval θ D := by
  refine HEq.trans ?_ (eval_heq_of_heq θ (mapRow_fst_lift F X) (mapRow_fst_lift F Y)
    (mapDiagram_fst_liftExpr F θ D))
  rw [eval_mapDiagram (Compared.isRecolouring_fst (F := F) θ) (θ := Compared.twist F θ)]
  exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

/-! ### Colours of arrows and points -/

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [MonoidalCategory V]
  [RightRigidCategory V] [F.Monoidal] in
variable {F} in
/-- Arrows between equal objects with one projection are equal. -/
theorem arrow_eq_of_fst {a b : Arrow (Compared F)} (hl : a.left = b.left) (hr : a.right = b.right)
    (h : (Compared.fst F).mapArrow.obj a = (Compared.fst F).mapArrow.obj b) : a = b := by
  obtain ⟨l, r, f⟩ := a
  obtain ⟨l', r', g⟩ := b
  change l = l' at hl
  change r = r' at hr
  subst hl hr
  exact congrArg Arrow.mk (InducedCategory.hom_ext (Arrow.mk_injective _ _ h))

/-! ### Parts of lifted figures -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}

/-- All ribbons of the data have lifted colours. -/
def IsLifted (S : Shape (Compared F)) : Prop :=
  ∀ r, S.colouring.ribbon r = Compared.lift F (S.colouring.ribbon r).left

variable {F}

/-- A map into a manifold fit to place data: injective, continuous and differentiable on their
points, with injective differentials. -/
structure IsPlaced (I : ModelWithCorners ℝ E H) (ψ : ℝ × ℝ × ℝ → M) {W : Type*} [Category W]
    [MonoidalCategory W] [RightRigidCategory W] (S : Shape W) : Prop where
  injOn : InjOn ψ (shapePoints S)
  continuousOn : ContinuousOn ψ (shapePoints S)
  mdifferentiableAt : ∀ p ∈ shapePoints S, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p
  mfderiv_injective : ∀ p ∈ shapePoints S,
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p)

omit [MonoidalCategory V] [RightRigidCategory V] [MonoidalCategory C] [RightRigidCategory C]
  [F.Monoidal] [BraidedCategory C] [T2Space M] in
/-- A chart places the data in its domain. -/
theorem isPlaced_of_chart {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} (hψ : IsSpaceChart o ψ N)
    {W : Type*} [Category W] [MonoidalCategory W] [RightRigidCategory W] {S : Shape W}
    (hN : shapePoints S ⊆ N) : IsPlaced I ψ S where
  injOn := hψ.injOn.mono hN
  continuousOn := hψ.contMDiffOn.continuousOn.mono hN
  mdifferentiableAt p hp := hψ.mdifferentiableAt (hN hp)
  mfderiv_injective p hp := by
    obtain ⟨A, hA, -⟩ := hψ.preservesAt p (hN hp)
    intro v w h
    exact A.injective ((hA v).trans (h.trans (hA w).symm))

variable {ψ ψ' : ℝ × ℝ × ℝ → M} {S S' : Shape (Compared F)}

omit [BraidedCategory C] in
/-- **A part of a lifted figure is determined by its projection.** -/
theorem part_image_eq_of_fst (hS : HasLegs S) (hS' : HasLegs S') (hl : IsLifted F S)
    (hl' : IsLifted F S') (hψ : IsPlaced I ψ S) (hψ' : IsPlaced I ψ' S') {K : Set M}
    (hK : ∀ c, (∃ q ∈ unitSquare, ψ (S.plaque c q) ∈ K) → ∀ q ∈ unitSquare,
      ∀ᶠ p in 𝓝[shapePoints S] (S.plaque c q), ψ p ∈ K)
    (h : mapFigure (Compared.fst F) (ManifoldFigure.part (Figure.image I ψ (shapeFigure S)) K) =
      mapFigure (Compared.fst F) (ManifoldFigure.part (Figure.image I ψ' (shapeFigure S')) K)) :
    ManifoldFigure.part (Figure.image I ψ (shapeFigure S)) K =
      ManifoldFigure.part (Figure.image I ψ' (shapeFigure S')) K := by
  have hcol : ∀ {φ : ℝ × ℝ × ℝ → M} {T : Shape (Compared F)}, IsLifted F T →
      ∀ {z}, z ∈ (Figure.image I φ (shapeFigure T)).1 →
        z.2.2.2 = Compared.lift F z.2.2.2.left := by
    rintro φ T hT _ ⟨_, ⟨r, s, -, a, -, b, -, c, rfl⟩, rfl⟩
    exact hT r
  have hinj : ∀ {z z' : Σ x : M, TangentSpace I x × TangentSpace I x × Compared F},
      z.2.2.2 = Compared.lift F z.2.2.2.left → z'.2.2.2 = Compared.lift F z'.2.2.2.left →
      (⟨z.1, z.2.1, z.2.2.1, z.2.2.2.left⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) =
        ⟨z'.1, z'.2.1, z'.2.2.1, z'.2.2.2.left⟩ → z = z' := by
    rintro ⟨x, a, b, X⟩ ⟨x', a', b', X'⟩ hX hX' heq
    obtain ⟨rfl, heq⟩ := Sigma.mk.inj heq
    obtain ⟨rfl, rfl, hL⟩ : a = a' ∧ b = b' ∧ X.left = X'.left := by
      simpa only [heq_eq_eq, Prod.mk.injEq] using heq
    change X = Compared.lift F X.left at hX
    change X' = Compared.lift F X'.left at hX'
    rw [show X = X' from hX.trans (hL ▸ hX'.symm)]
  -- the ribbons
  have hstr : (ManifoldFigure.part (Figure.image I ψ (shapeFigure S)) K).1 =
      (ManifoldFigure.part (Figure.image I ψ' (shapeFigure S')) K).1 := by
    have h1 := congrArg Prod.fst h
    ext z
    constructor <;> intro hz
    · obtain ⟨z', hz', he⟩ := h1.subset (mem_image_of_mem _ hz)
      exact hinj (hcol hl' hz'.1) (hcol hl hz.1) he ▸ hz'
    · obtain ⟨z', hz', he⟩ := h1.superset (mem_image_of_mem _ hz)
      exact hinj (hcol hl hz'.1) (hcol hl' hz.1) he ▸ hz'
  -- coupons with one square and one projection have one colour
  have key : ∀ {w w' : (unitSquare → M) × Arrow (Compared F)},
      w ∈ (ManifoldFigure.part (Figure.image I ψ (shapeFigure S)) K).2 →
      w' ∈ (ManifoldFigure.part (Figure.image I ψ' (shapeFigure S')) K).2 → w'.1 = w.1 →
      (Compared.fst F).mapArrow.obj w'.2 = (Compared.fst F).mapArrow.obj w.2 → w' = w := by
    rintro ⟨w, a⟩ ⟨w', a'⟩ ⟨⟨_, ⟨c, rfl⟩, rfl, hs⟩, hmeet⟩ ⟨⟨_, ⟨c', rfl⟩, rfl, hs'⟩, -⟩ hw harr
    change w' = w at hw
    subst hw
    have hsame := hs.trans hs'.symm
    obtain ⟨_, ⟨q₀, rfl⟩, hq₀⟩ := hmeet
    have hmeetc : ∃ q ∈ unitSquare, ψ (S.plaque c q) ∈ K := by
      obtain ⟨q, hq⟩ := hs.range_eq.subset (mem_range_self q₀)
      exact ⟨q, q.2, (show ψ (S.plaque c q) = _ from hq) ▸ hq₀⟩
    have hrange : range (ψ' ∘ unitSquare.domRestrict (S'.plaque c')) ⊆ K := by
      rw [hsame.range_eq]
      rintro _ ⟨q, rfl⟩
      exact (hK c hmeetc q q.2).self_of_nhdsWithin (plaque_mem_shapePoints c q.2)
    have hlist := map_signedLeg_eq_of_image hS hS' hsame hψ.injOn hψ'.injOn hψ'.continuousOn
      (fun q hq => hψ.mdifferentiableAt _ (plaque_mem_shapePoints c hq))
      (fun q hq => ⟨hψ'.mdifferentiableAt _ (plaque_mem_shapePoints c' hq),
        hψ'.mfderiv_injective _ (plaque_mem_shapePoints c' hq)⟩)
      (hK c hmeetc) (fun z hz hzK => (hstr.subset ⟨hz, hzK⟩).1)
      (fun z hz hzc => (hstr.superset ⟨hz, hrange hzc⟩).1)
    exact Prod.ext rfl (arrow_eq_of_fst (baseColour_eq_of_signedLeg (hlist false))
      (baseColour_eq_of_signedLeg (hlist true)) harr)
  refine Prod.ext hstr (Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩)
  · obtain ⟨w', hw', he⟩ := (congrArg Prod.snd h).subset (mem_image_of_mem _ hw)
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    exact key hw hw' he1 he2 ▸ hw'
  · obtain ⟨w', hw', he⟩ := (congrArg Prod.snd h).superset (mem_image_of_mem _ hw)
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    exact (key hw' hw he1.symm he2.symm).symm ▸ hw'

/-! ### Lifted graphs -/

variable (F)

/-- A drawing lifted. -/
def liftDrawing (P : InManifold.Drawing C o) : InManifold.Drawing (Compared F) o :=
  ⟨(liftDiagram F P.diagram, P.nhd, P.chart), P.2⟩

open Classical in
/-- A ribbon graph lifted. -/
def liftGraph (T : InManifold C o) : InManifold (Compared F) o :=
  if h : ∃ P : InManifold.Drawing C o, P.graph = T then (liftDrawing F h.choose).graph
  else InManifold.void o

omit [BraidedCategory C] [T2Space M] in
/-- A graph of a manifold with a point lifts through a drawing. -/
theorem exists_drawing_liftGraph [Nonempty M] (T : InManifold C o) :
    ∃ P : InManifold.Drawing C o, P.graph = T ∧ liftGraph F T = (liftDrawing F P).graph :=
  have h := InManifold.exists_graph_eq T
  ⟨h.choose, h.choose_spec, dif_pos h⟩

omit [BraidedCategory C] [T2Space M] in
/-- The lifted graph projects onto the graph. -/
theorem mapFigure_fst_liftGraph (T : InManifold C o) :
    mapFigure (Compared.fst F) (liftGraph F T).figure = T.figure := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have hc : ∀ {W : Type _} [Category W] (A : ManifoldFigure W I M), A = (∅, ∅) := fun A =>
      Prod.ext (eq_empty_of_forall_notMem fun z => hM.elim z.1)
        (eq_empty_of_forall_notMem fun w => hM.elim (w.1 ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl,
          zero_le_one⟩))
    rw [hc T.figure, hc (mapFigure _ _)]
  · obtain ⟨P, hP, h⟩ := exists_drawing_liftGraph F T
    rw [h, ← hP, figure_graph_drawing, figure_graph_drawing, mapFigure_image]
    exact congrArg (Figure.image I P.chart) (mapSpaceFigure_fst_liftShape F P.diagram.shape)

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [IsManifold I ∞ M]
  [T2Space M] in
/-- The part of a figure in the whole manifold is the figure. -/
theorem part_univ {W : Type*} [Category W] (A : ManifoldFigure W I M) : A.part univ = A := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  exact Prod.ext (sep_eq_self_iff_mem_true.2 fun _ _ => mem_univ _)
    (sep_eq_self_iff_mem_true.2 fun w _ => ⟨w.1 ⟨_, h0⟩, mem_range_self _, mem_univ _⟩)

omit [BraidedCategory C] in
/-- **Loose data lift compatibly**, so the lift of a graph does not depend on the drawing. -/
theorem figure_liftGraph_of_figure_eq {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
    (hψ : IsSpaceChart o ψ N) {S : Shape C} (hS : S.IsLoose) (hN : shapePoints S ⊆ N)
    {T : InManifold C o} (hT : T.figure = Figure.image I ψ (shapeFigure S)) :
    (liftGraph F T).figure = Figure.image I ψ (shapeFigure (liftShape F S)) := by
  have : Nonempty M := ⟨ψ (0, 0, 0)⟩
  obtain ⟨P, hP, h⟩ := exists_drawing_liftGraph F T
  have hfst := mapFigure_fst_liftGraph F T
  rw [h, figure_graph_drawing] at hfst ⊢
  have e := part_image_eq_of_fst (S := (liftDrawing F P).diagram.shape) (S' := liftShape F S)
    (hasLegs_shape _) (hasLegs_of_isLoose (isLoose_liftShape F hS)) (fun _ => rfl) (fun _ => rfl)
    (isPlaced_of_chart (isSpaceChart_drawing (liftDrawing F P))
      (liftDrawing F P).support_subset_nhd)
    (isPlaced_of_chart hψ hN) (K := univ) (fun _ _ _ _ => Eventually.of_forall fun _ => trivial)
    (by
      rw [part_univ, part_univ, hfst, mapFigure_image, mapSpaceFigure_fst_liftShape, hT])
  rwa [part_univ, part_univ] at e

variable {β : ℝ × ℝ × ℝ → M} {A B : FreeMonoidalCategory (C × Bool)}

/-- **The lift in a cube** of a graph drawn there by an expression is drawn by the lifted
expression. -/
theorem part_liftGraph_cube (hβ : IsOrientedCube o β) {T : InManifold C o}
    {D : RibbonDiagramB C A B}
    (hD : ManifoldFigure.part T.figure (β '' Icc 0 1) = Figure.image I β D.figure) :
    ManifoldFigure.part (liftGraph F T).figure (β '' Icc 0 1) =
      Figure.image I β (RibbonDiagramB.figure (liftExpr F D)) := by
  have : Nonempty M := ⟨β (0, 0, 0)⟩
  obtain ⟨P, hP, h⟩ := exists_drawing_liftGraph F T
  have hfst := mapFigure_fst_liftGraph F T
  rw [h, figure_graph_drawing] at hfst ⊢
  obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn (liftExpr F D)
  have hcube : shapePoints D'.shape ⊆ Icc (0 : ℝ × ℝ × ℝ) 1 := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := D'.mem_openSquare_and_mem_Icc_of_mem_support hp
    exact ⟨⟨h1.1.le, h2.1.le, h3.1⟩, ⟨h1.2.le, h2.2.le, h3.2⟩⟩
  have hplaced : IsPlaced I β D'.shape :=
    { injOn := hβ.2.2.mono hcube
      continuousOn := hβ.1.continuous.continuousOn
      mdifferentiableAt := fun p _ => (hβ.1 p).mdifferentiableAt (by simp)
      mfderiv_injective := fun p _ v w e => by
        obtain ⟨L, hL, -⟩ := hβ.2.1 p
        exact L.injective ((hL v).trans (e.trans (hL w).symm)) }
  have hlift : IsLifted F D'.shape := fun r => by
    have hz : (D'.strand r 0, ((1 : ℝ) * outward (D'.graph.dir r)) • deriv (D'.strand r) 0,
        (1 : ℝ) • D'.framing r 0 + (0 : ℝ) • deriv (D'.strand r) 0, D'.colouring.ribbon r) ∈
        D'.figure.1 :=
      ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hD', figure_fst_liftExpr] at hz
    obtain ⟨z, -, he⟩ := hz
    have hc := congrArg (fun z => z.2.2.2) he
    change Compared.lift F z.2.2.2 = D'.colouring.ribbon r at hc
    change D'.colouring.ribbon r = Compared.lift F (D'.colouring.ribbon r).left
    rw [← hc]
    rfl
  have hall : ManifoldFigure.part (Figure.image I β (shapeFigure D'.shape)) (β '' Icc 0 1) =
      Figure.image I β (shapeFigure D'.shape) := by
    refine Prod.ext (sep_eq_self_iff_mem_true.2 ?_) (sep_eq_self_iff_mem_true.2 ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_image_of_mem β (hcube (fst_mem_shapePoints hz))
    · rintro ⟨w, a⟩ ⟨_, ⟨c, rfl⟩, -, hs⟩
      let q₀ : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      refine ⟨w q₀, mem_range_self _, ?_⟩
      obtain ⟨q, hq⟩ := hs.range_eq.subset (mem_range_self q₀)
      exact ⟨_, hcube (plaque_mem_shapePoints c q.2), hq⟩
  have e := part_image_eq_of_fst (S := D'.shape) (S' := (liftDrawing F P).diagram.shape)
    (hasLegs_shape _) (hasLegs_shape _) hlift (fun _ => rfl) hplaced
    (isPlaced_of_chart (isSpaceChart_drawing (liftDrawing F P))
      (liftDrawing F P).support_subset_nhd)
    (K := β '' Icc 0 1)
    (fun _ _ q _ => eventually_nhdsWithin_of_forall fun p hp => mem_image_of_mem β (hcube hp))
    (by
      rw [hall, mapFigure_image, shapeFigure_shape, hD', mapSpaceFigure_fst_liftExpr F (Iso.refl _),
        ← part_mapFigure, hfst, hD])
  rw [hall, shapeFigure_shape, hD'] at e
  exact e.symm

omit [BraidedCategory C] in
/-- **The lifts outside a cube** of two graphs that agree there agree. -/
theorem part_liftGraph_compl (hβ : IsOrientedCube o β) {T T' : InManifold C o}
    {D : RibbonDiagramB C A B}
    (hD : ManifoldFigure.part T.figure (β '' Icc 0 1) = Figure.image I β D.figure)
    (h : ManifoldFigure.part T.figure (β '' Icc 0 1)ᶜ =
      ManifoldFigure.part T'.figure (β '' Icc 0 1)ᶜ) :
    ManifoldFigure.part (liftGraph F T).figure (β '' Icc 0 1)ᶜ =
      ManifoldFigure.part (liftGraph F T').figure (β '' Icc 0 1)ᶜ := by
  have : Nonempty M := ⟨β (0, 0, 0)⟩
  obtain ⟨P, hP, hl⟩ := exists_drawing_liftGraph F T
  obtain ⟨P', hP', hl'⟩ := exists_drawing_liftGraph F T'
  have hfst := mapFigure_fst_liftGraph F T
  have hfst' := mapFigure_fst_liftGraph F T'
  rw [hl, figure_graph_drawing] at hfst ⊢
  rw [hl', figure_graph_drawing] at hfst' ⊢
  obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn D
  have hopen : IsOpen (β '' Icc 0 1)ᶜ :=
    (isCompact_Icc.image hβ.1.continuous).isClosed.isOpen_compl
  refine part_image_eq_of_fst (S := (liftDrawing F P).diagram.shape)
    (S' := (liftDrawing F P').diagram.shape) (hasLegs_shape _) (hasLegs_shape _) (fun _ => rfl)
    (fun _ => rfl)
    (isPlaced_of_chart (isSpaceChart_drawing (liftDrawing F P))
      (liftDrawing F P).support_subset_nhd)
    (isPlaced_of_chart (isSpaceChart_drawing (liftDrawing F P'))
      (liftDrawing F P').support_subset_nhd) ?_ ?_
  · rintro c ⟨q₀, hq₀, hq₀K⟩ q hq
    -- a coupon with a point outside the cube has none inside
    have hout : P.chart (P.diagram.plaque c q) ∈ (β '' Icc 0 1)ᶜ := by
      intro hin
      have hw : (P.chart ∘ unitSquare.domRestrict (P.diagram.plaque c),
          Arrow.mk (P.diagram.colouring.coupon c)) ∈
          (ManifoldFigure.part T.figure (β '' Icc 0 1)).2 :=
        ⟨hP ▸ ⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩, P.chart (P.diagram.plaque c q),
          ⟨⟨q, hq⟩, rfl⟩, hin⟩
      rw [hD, ← hD'] at hw
      obtain ⟨_, ⟨c', rfl⟩, -, hs⟩ := hw
      obtain ⟨q', hq'⟩ := hs.range_eq.subset (mem_range_self ⟨q₀, hq₀⟩)
      obtain ⟨⟨h1, h2⟩, h3⟩ := D'.mem_openSquare_and_mem_Icc_of_mem_support
        (plaque_mem_shapePoints (S := D'.shape) c' q'.2)
      exact hq₀K ⟨_, ⟨⟨h1.1.le, h2.1.le, h3.1⟩, ⟨h1.2.le, h2.2.le, h3.2⟩⟩, hq'⟩
    refine Tendsto.eventually ?_ (hopen.mem_nhds hout)
    exact (P.continuousOn_chart.mono P.support_subset_nhd) _
      (plaque_mem_shapePoints (S := P.diagram.shape) c hq)
  · rw [← part_mapFigure, ← part_mapFigure, hfst, hfst', h]

end StandardForms.SkeinBaseChange

end
