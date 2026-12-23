import Canon.CategoryTheory.Monoidal.AlgebraObject
import Mathlib.CategoryTheory.Monoidal.End

universe u

namespace SSet.WriterEnd

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

/-- The endofunctors of `Type`, a type of their own for the composition monoidal structure. -/
def WEnd : Type 1 := Type ⥤ Type

/-- The category of endofunctors of `Type`, natural transformations as morphisms. -/
scoped instance : Category.{1} WEnd := inferInstanceAs (Category (Type ⥤ Type))

/-- Composition `F ⊗ G = F ⋙ G` of endofunctors, with unit the identity functor. -/
scoped instance : MonoidalCategory WEnd := endofunctorMonoidalCategory Type

/-- The homotopy between equal maps of simplicial sets. -/
noncomputable def wHomotopyOfEq {X Y : SSet.{u}} {a b : X ⟶ Y} (e : a = b) : Homotopy a b :=
  RelativeMorphism.Homotopy.ofEq (congrArg RelativeMorphism.botEquiv.symm e)

/-- The components of the homotopy of an equality are degenerate edges. -/
theorem component_wHomotopyOfEq {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) (x : X _⦋0⦌) :
    ((wHomotopyOfEq h).component x).edge = Y.σ 0 (f.app _ x) := by
  simp only [Homotopy.component, Homotopy.toSimplicialObjectHomotopy, wHomotopyOfEq,
    RelativeMorphism.Homotopy.ofEq_h, RelativeMorphism.botEquiv_symm_apply_map,
    whiskerRight_fst_assoc, yonedaEquiv_symm_comp, NatTrans.comp_app, Monoidal.tensorObj_obj,
    Functor.Monoidal.fst_app, Fin.isValue, Nat.reduceAdd, yonedaEquiv_symm_zero, const_app,
    TypeCat.ofHom_apply, Edge.mk_edge]
  rw [Subsingleton.elim (⦋1⦌.const ⦋0⦌ 0) (SimplexCategory.σ 0)]
  rfl

/-- The components of the homotopy of an equality are invertible. -/
theorem componentwiseInvertible_wHomotopyOfEq {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) :
    (wHomotopyOfEq h).ComponentwiseInvertible :=
  fun x => ⟨(Edge.InvStruct.invStructId _).ofEq (component_wHomotopyOfEq h x).symm⟩

/-- The composition of endofunctors as a map of nerves. -/
def tensorN : nerve WEnd ⊗ nerve WEnd ⟶ nerve WEnd where
  app _ := ↾fun p => p.1.prod' p.2 ⋙ tensor WEnd
  naturality _ _ _ := rfl

/-- Horizontal composition of natural transformations of endofunctors of `Type` is strictly
associative. -/
theorem hcomp_assoc' {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type ⥤ Type} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (h : X₃ ⟶ Y₃) : (f ◫ g) ◫ h = f ◫ (g ◫ h) := by
  ext X
  simp

/-- The tensor product of morphisms of `WEnd` is strictly associative. -/
theorem tensorHom_assoc {X₁ X₂ X₃ Y₁ Y₂ Y₃ : WEnd} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : X₃ ⟶ Y₃) :
    (f ⊗ₘ g) ⊗ₘ h = f ⊗ₘ (g ⊗ₘ h) :=
  hcomp_assoc' (X₁ := (X₁ : Type ⥤ Type)) f g h

/-- The composition of endofunctors is associative on the nerve. -/
theorem tensorN_assoc : (α_ (nerve WEnd) (nerve WEnd) (nerve WEnd)).inv ≫ tensorN ▷ nerve WEnd ≫
    tensorN = nerve WEnd ◁ tensorN ≫ tensorN := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_)
  obtain ⟨a, b, c⟩ := p
  change ((a.prod' b ⋙ tensor WEnd).prod' c ⋙ tensor WEnd : ComposableArrows WEnd _) =
    a.prod' (b.prod' c ⋙ tensor WEnd) ⋙ tensor WEnd
  refine ComposableArrows.ext (fun i => rfl) (fun i hi => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact tensorHom_assoc _ _ _

/-- The identity functor, the unit of `WEnd`, as a vertex of the nerve. -/
abbrev unitN : (nerve WEnd) _⦋0⦌ := ComposableArrows.mk₀ (𝟙_ WEnd)

/-- Horizontal composition with the identity of the identity functor, on the left. -/
theorem id_hcomp' {F G : Type ⥤ Type} (f : F ⟶ G) : 𝟙 (𝟭 Type) ◫ f = f := by
  ext
  simp

/-- Whiskering on the left by the identity functor is the identity. -/
theorem unit_tensorHom {X Y : WEnd} (f : X ⟶ Y) : 𝟙 (𝟙_ WEnd) ⊗ₘ f = f :=
  id_hcomp' (F := (X : Type ⥤ Type)) f

/-- Whiskering on the right by the identity functor is the identity. -/
theorem tensorHom_unit {X Y : WEnd} (f : X ⟶ Y) : f ⊗ₘ 𝟙 (𝟙_ WEnd) = f :=
  NatTrans.ext (funext fun Z => Category.id_comp (f.app Z))

/-- The identity functor is a left unit for composition on the nerve. -/
theorem tensorN_one_left : lift (const unitN) (𝟙 _) ≫ tensorN = 𝟙 (nerve WEnd) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_)
  change ((show ComposableArrows WEnd n.unop.len from (const unitN).app n p).prod'
    (show ComposableArrows WEnd n.unop.len from p) ⋙ tensor WEnd) =
    (show ComposableArrows WEnd n.unop.len from p)
  exact ComposableArrows.ext (fun i => rfl) (fun i hi => unit_tensorHom _)

/-- The identity functor is a right unit for composition on the nerve. -/
theorem tensorN_one_right : lift (𝟙 _) (const unitN) ≫ tensorN = 𝟙 (nerve WEnd) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_)
  change ((show ComposableArrows WEnd n.unop.len from p).prod'
    (show ComposableArrows WEnd n.unop.len from (const unitN).app n p) ⋙ tensor WEnd) =
    (show ComposableArrows WEnd n.unop.len from p)
  exact ComposableArrows.ext (fun i => rfl) (fun i hi => tensorHom_unit _)

/-- `(End(Type), ⋙, 𝟭)` as a first-order monoidal ∞-category on its nerve, with identity
associator and unitors. -/
noncomputable def monEnd : MonoidalData (nerve WEnd) where
  tensor := tensorN
  unit := unitN
  associator := wHomotopyOfEq tensorN_assoc
  leftUnitor := wHomotopyOfEq tensorN_one_left
  rightUnitor := wHomotopyOfEq tensorN_one_right
  invertible := ⟨componentwiseInvertible_wHomotopyOfEq _,
    componentwiseInvertible_wHomotopyOfEq _, componentwiseInvertible_wHomotopyOfEq _⟩

/-- On vertices, the tensor product of `monEnd` is the composition of functors. -/
theorem monEnd_tensor_zero (X Y : WEnd) : monEnd.tensor.app (.op ⦋0⦌)
    ((ComposableArrows.mk₀ X : (nerve WEnd) _⦋0⦌), ComposableArrows.mk₀ Y) =
      ComposableArrows.mk₀ (X ⊗ Y) :=
  ComposableArrows.ext₀ rfl

/-- On edges, the tensor product of `monEnd` is the horizontal composite. -/
theorem monEnd_tensor_one {X X' Y Y' : WEnd} (f : X ⟶ X') (g : Y ⟶ Y') :
    monEnd.tensor.app (.op ⦋1⦌)
      ((ComposableArrows.mk₁ f : (nerve WEnd) _⦋1⦌), ComposableArrows.mk₁ g) =
      ComposableArrows.mk₁ (f ⊗ₘ g) :=
  ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-- A degenerate edge of the nerve of `WEnd` is an identity. -/
theorem σ_zero_eq (x : (nerve WEnd) _⦋0⦌) :
    (nerve WEnd).σ 0 x = ComposableArrows.mk₁ (𝟙 (x.obj 0)) := by
  obtain ⟨y, rfl⟩ := ComposableArrows.mk₀_surjective x
  exact nerve.σ₀_mk₀_eq y

/-- The associator of `monEnd` at three vertices is the associator of `WEnd`. -/
theorem monEnd_associator (X Y Z : WEnd) :
    (monEnd.associator.component ((ComposableArrows.mk₀ X : (nerve WEnd) _⦋0⦌),
      ComposableArrows.mk₀ Y, ComposableArrows.mk₀ Z)).edge =
      ComposableArrows.mk₁ (α_ X Y Z).hom :=
  (component_wHomotopyOfEq tensorN_assoc _).trans ((σ_zero_eq _).trans rfl)

/-- The left unitor of `monEnd` at a vertex is the left unitor of `WEnd`. -/
theorem monEnd_leftUnitor (X : WEnd) :
    (monEnd.leftUnitor.component (ComposableArrows.mk₀ X)).edge =
      ComposableArrows.mk₁ (λ_ X).hom :=
  (component_wHomotopyOfEq tensorN_one_left _).trans ((σ_zero_eq _).trans rfl)

/-- The right unitor of `monEnd` at a vertex is the right unitor of `WEnd`. -/
theorem monEnd_rightUnitor (X : WEnd) :
    (monEnd.rightUnitor.component (ComposableArrows.mk₀ X)).edge =
      ComposableArrows.mk₁ (ρ_ X).hom :=
  (component_wHomotopyOfEq tensorN_one_right _).trans ((σ_zero_eq _).trans rfl)

/-- In the nerve of `WEnd`, `f ≫ g` is a composite of `f` then `g`. -/
theorem isComposite_comp {X Y Z : WEnd} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (w : f ≫ g = h) :
    IsComposite (C := nerve WEnd) (ComposableArrows.mk₁ f) (ComposableArrows.mk₁ g)
      (ComposableArrows.mk₁ h) := by
  subst w
  exact ⟨ComposableArrows.mk₂ f g, nerve.δ₂_mk₂_eq f g, nerve.δ₀_mk₂_eq f g,
    nerve.δ₁_mk₂_eq f g⟩

/-- In the nerve of `WEnd`, edges equal to `f`, `g`, `h` with `f ≫ g = h` form a composite. -/
theorem isComposite_of_eq_wEnd {a b c : (nerve WEnd) _⦋1⦌} {X Y Z : WEnd} {f : X ⟶ Y}
    {g : Y ⟶ Z} {h : X ⟶ Z} (ha : a = ComposableArrows.mk₁ f) (hb : b = ComposableArrows.mk₁ g)
    (hc : c = ComposableArrows.mk₁ h) (w : f ≫ g = h) : IsComposite a b c := by
  subst ha hb hc
  exact isComposite_comp f g w

/-- In a nerve, a constant map sends an edge to the identity. -/
theorem const_app_one_wEnd {K : SSet.{1}} (X : WEnd) (y : K _⦋1⦌) :
    (const (X := K) (Y := nerve WEnd) (ComposableArrows.mk₀ X)).app (.op ⦋1⦌) y =
      ComposableArrows.mk₁ (𝟙 X) := by
  change (nerve WEnd).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ = _
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
  exact nerve.σ₀_mk₀_eq X

/-- `X ⊗ -` on the edge `g` is `X ◁ g`. -/
theorem monEnd_tensorLeft_app_mk₁ (X : WEnd) {Y Y' : WEnd} (g : Y ⟶ Y') :
    (monEnd.tensorLeft (ComposableArrows.mk₀ X)).app (.op ⦋1⦌) (ComposableArrows.mk₁ g) =
      ComposableArrows.mk₁ (X ◁ g) := by
  change monEnd.tensor.app (.op ⦋1⦌) ((const (X := nerve WEnd) (Y := nerve WEnd)
    (ComposableArrows.mk₀ X)).app (.op ⦋1⦌) (ComposableArrows.mk₁ g),
      (ComposableArrows.mk₁ g : (nerve WEnd) _⦋1⦌)) = _
  exact (congrArg (fun z ↦ monEnd.tensor.app (.op ⦋1⦌)
    (z, (ComposableArrows.mk₁ g : (nerve WEnd) _⦋1⦌)))
    (const_app_one_wEnd (K := nerve WEnd) X (ComposableArrows.mk₁ g))).trans
      ((monEnd_tensor_one _ _).trans (congrArg ComposableArrows.mk₁ (id_tensorHom X g)))

/-- `- ⊗ Y` on the edge `f` is `f ▷ Y`. -/
theorem monEnd_tensorRight_app_mk₁ (Y : WEnd) {X X' : WEnd} (f : X ⟶ X') :
    (monEnd.tensorRight (ComposableArrows.mk₀ Y)).app (.op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (f ▷ Y) := by
  change monEnd.tensor.app (.op ⦋1⦌) ((ComposableArrows.mk₁ f : (nerve WEnd) _⦋1⦌),
    (const (X := nerve WEnd) (Y := nerve WEnd) (ComposableArrows.mk₀ Y)).app (.op ⦋1⦌)
      (ComposableArrows.mk₁ f)) = _
  exact (congrArg (fun z ↦ monEnd.tensor.app (.op ⦋1⦌)
    ((ComposableArrows.mk₁ f : (nerve WEnd) _⦋1⦌), z))
    (const_app_one_wEnd (K := nerve WEnd) Y (ComposableArrows.mk₁ f))).trans
      ((monEnd_tensor_one _ _).trans (congrArg ComposableArrows.mk₁ (tensorHom_id f Y)))

variable (W : Type) [Monoid W]

/-- The writer functor `X ↦ W × X` of a monoid `W`. -/
def writer : Type ⥤ Type where
  obj X := W × X
  map f := ↾(Prod.map id f)

/-- The unit `x ↦ (1, x)` of the writer monad. -/
def writerOne : 𝟭 Type ⟶ writer W where
  app X := ↾fun x => (1, x)

/-- The multiplication `(w₁, (w₂, x)) ↦ (w₁ w₂, x)` of the writer monad. -/
def writerMul : writer W ⋙ writer W ⟶ writer W where
  app X := ↾fun p => (p.1 * p.2.1, p.2.2)

/-- The writer functor as an object of `WEnd`. -/
abbrev wT : WEnd := writer W

/-- The unit of the writer monad, a morphism `𝟙_ ⟶ T` of `WEnd`. -/
def wOne : 𝟙_ WEnd ⟶ wT W := writerOne W

/-- The multiplication of the writer monad, a morphism `T ⊗ T ⟶ T` of `WEnd`. -/
def wMul : wT W ⊗ wT W ⟶ wT W := writerMul W

/-- Associativity of the writer multiplication: `(w₁ w₂) w₃ = w₁ (w₂ w₃)`. -/
theorem wMul_assoc : (α_ (wT W) (wT W) (wT W)).hom ≫ wT W ◁ wMul W ≫ wMul W =
    wMul W ▷ wT W ≫ wMul W :=
  NatTrans.ext (funext fun _ => by
    ext p
    exact Prod.ext (mul_assoc _ _ _) rfl)

/-- Left unitality of the writer monad: `w · 1 = w` on `(w, x) ↦ (w, (1, x))`. -/
theorem wOne_mul : wOne W ▷ wT W ≫ wMul W = (λ_ (wT W)).hom :=
  NatTrans.ext (funext fun _ => by
    ext p
    exact Prod.ext (mul_one _) rfl)

/-- Right unitality of the writer monad: `1 · w = w` on `(w, x) ↦ (1, (w, x))`. -/
theorem wMul_one : wT W ◁ wOne W ≫ wMul W = (ρ_ (wT W)).hom :=
  NatTrans.ext (funext fun _ => by
    ext p
    exact Prod.ext (one_mul _) rfl)

/-- The writer monad of `W` as an algebra object of `monEnd`. -/
noncomputable def writerAlg : monEnd.AlgebraObject where
  X := ComposableArrows.mk₀ (wT W)
  one := Edge.mk (ComposableArrows.mk₁ (wOne W)) (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ rfl)
  mul := Edge.mk (ComposableArrows.mk₁ (wMul W)) (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ rfl)
  assoc := ⟨ComposableArrows.mk₁ (wMul W ▷ wT W ≫ wMul W),
    ComposableArrows.mk₁ (wT W ◁ wMul W ≫ wMul W),
    isComposite_of_eq_wEnd (monEnd_tensorRight_app_mk₁ (wT W) (wMul W)) rfl rfl rfl,
    isComposite_of_eq_wEnd (monEnd_tensorLeft_app_mk₁ (wT W) (wMul W)) rfl rfl rfl,
    isComposite_of_eq_wEnd (monEnd_associator _ _ _) rfl rfl (wMul_assoc W)⟩
  one_mul := isComposite_of_eq_wEnd (monEnd_tensorRight_app_mk₁ (wT W) (wOne W)) rfl
    (monEnd_leftUnitor _) (wOne_mul W)
  mul_one := isComposite_of_eq_wEnd (monEnd_tensorLeft_app_mk₁ (wT W) (wOne W)) rfl
    (monEnd_rightUnitor _) (wMul_one W)

/-- The natural map `(w, x) ↦ (1, x)`, forgetting the written value. -/
def writerForget : 𝟭 Type ⋙ writer W ⟶ writer W where
  app X := ↾fun p => (1, p.2)

/-- The map `(w, x) ↦ (1, x)` as a morphism `𝟙_ ⊗ T ⟶ T` of `WEnd`. -/
def wForget : 𝟙_ WEnd ⊗ wT W ⟶ wT W := writerForget W

/-- For a nontrivial monoid `W`, forgetting the written value is not a map of right modules:
`f ∘ (𝟙 ⊗ μ) ∘ α` sends `(w, (1, x))` to `(1, x)`, `μ ∘ (f ⊗ T)` sends it to `(w, x)`. -/
theorem wForget_not_comm [Nontrivial W] :
    (α_ (𝟙_ WEnd) (wT W) (wT W)).hom ≫ 𝟙_ WEnd ◁ wMul W ≫ wForget W ≠
      wForget W ▷ wT W ≫ wMul W := by
  intro h
  obtain ⟨w, hw⟩ := exists_ne (1 : W)
  have e := congrArg (fun φ : (𝟙_ WEnd ⊗ wT W) ⊗ wT W ⟶ wT W =>
    (ConcreteCategory.hom (NatTrans.app φ PUnit) (w, ((1 : W), PUnit.unit))).1) h
  have e' : (1 : W) = w * 1 := e
  exact hw (by rw [mul_one] at e'; exact e'.symm)

end SSet.WriterEnd
