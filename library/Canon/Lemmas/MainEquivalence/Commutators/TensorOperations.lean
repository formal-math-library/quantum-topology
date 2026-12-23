import Canon.Lemmas.InfinityCat.Operators.BraidedFunctor

/-!
# Operations with values in a monoidal category

Let a monoidal category map to the colours of a category of operators.  An operation to the image of
an object of it can be followed by maps of this category, and two operations with different
positions have a tensor product.  Maps of categories of operators carry operations to operations.

## Main definitions and results

* `SatakeTheory.MainEquivalence.OpTo`: the operations, with `OpTo.map` and `OpTo.tensor`.
* `SatakeTheory.MainEquivalence.OpTo.tensor_map`, `SatakeTheory.MainEquivalence.OpTo.tensor_associator`,
  `SatakeTheory.MainEquivalence.OpTo.tensor_braiding`: the maps of tensor products.
* `SatakeTheory.MainEquivalence.OpTo.push_tensor`: maps of categories of operators.
-/

universe w u u' v v'

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators
open Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {A : Type u} [Category.{v} A] {E : Type u'} [Category.{v'} E] {P : E ⥤ FinPtd.{w}}
  {hP : IsOperatorCategory P} (G : A ⥤ Colours hP) {a b : E} {x x' y y' z : A}

/-- The operations to the image of an object. -/
abbrev OpTo (a : E) (x : A) : Type v' := a ⟶ (G.obj x).1

namespace OpTo

variable {G}

/-- The positions of an operation. -/
abbrev positions (f : OpTo G a x) : P.obj a ⟶ FinPtd.of.{w} 1 :=
  selection (P := P) (x := G.obj x) f

/-- An operation, followed by a map. -/
def map (f : OpTo G a x) (s : x ⟶ y) : OpTo G a y := f ≫ (G.map s).1

@[simp]
theorem positions_map (f : OpTo G a x) (s : x ⟶ y) : (f.map s).positions = f.positions :=
  selection_comp_colourHom _ _

theorem map_id (f : OpTo G a x) : f.map (𝟙 x) = f :=
  (congrArg (fun s => f ≫ s.1) (G.map_id x)).trans (Category.comp_id _)

theorem map_comp (f : OpTo G a x) (s : x ⟶ y) (t : y ⟶ z) :
    f.map (s ≫ t) = (f.map s).map t :=
  (congrArg (fun s => f ≫ s.1) (G.map_comp s t)).trans (Category.assoc _ _ _).symm

theorem map_eqToHom (f : OpTo G a x) (h : x = y) :
    f.map (eqToHom h) = f ≫ eqToHom (congrArg (fun z => (G.obj z).1) h) := by
  subst h
  exact (map_id f).trans (Category.comp_id _).symm

/-- An operation, after a morphism. -/
abbrev comp (p : b ⟶ a) (f : OpTo G a x) : OpTo G b x := p ≫ f

theorem comp_map (p : b ⟶ a) (f : OpTo G a x) (s : x ⟶ y) :
    (f.comp p).map s = (f.map s).comp p :=
  Category.assoc _ _ _

theorem positions_comp (p : b ⟶ a) (f : OpTo G a x) :
    (f.comp p).positions = P.map p ≫ f.positions :=
  selection_comp _ _

variable {f : OpTo G a x} {g : OpTo G a y} {h : OpTo G a z}

theorem disjoint_comp (p : b ⟶ a) (H : Disjoint f.positions g.positions) :
    Disjoint (f.comp p).positions (g.comp p).positions := by
  rw [positions_comp, positions_comp]
  exact H.comp _

variable [MonoidalCategory A] [G.Monoidal]

/-- The tensor product of two operations. -/
def tensor (f : OpTo G a x) (g : OpTo G a y) (H : Disjoint f.positions g.positions) :
    OpTo G a (x ⊗ y) :=
  combine hP f g H ≫ (μ G x y).1

theorem positions_tensor (H : Disjoint f.positions g.positions) :
    (f.tensor g H).positions = union f.positions g.positions :=
  (selection_comp_colourHom _ _).trans (selection_combine hP _ _ _)

theorem tensor_congr {f' : OpTo G a x} {g' : OpTo G a y} (hf : f = f') (hg : g = g')
    (H : Disjoint f.positions g.positions) : f.tensor g H = f'.tensor g' (hf ▸ hg ▸ H) := by
  subst hf hg
  rfl

theorem comp_tensor (p : b ⟶ a) (H : Disjoint f.positions g.positions) :
    (f.tensor g H).comp p = (f.comp p).tensor (g.comp p) (disjoint_comp p H) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (μ G x y).1) (comp_combine hP p f g H))

theorem isUniversalArrow_tensor (H : Disjoint f.positions g.positions)
    (hf : IsUniversalArrow P f) (hg : IsUniversalArrow P g) :
    IsUniversalArrow P (f.tensor g H) :=
  (isUniversalArrow_combine hP H hf hg).comp
    (isUniversalArrow_of_isIso (Functor.Fiber.fiberInclusion.mapIso
      (Functor.Monoidal.μIso G x y)).hom)

/-- The tensor product of maps acts on the factors. -/
theorem tensor_map (H : Disjoint f.positions g.positions) (s : x ⟶ x') (t : y ⟶ y') :
    (f.tensor g H).map (s ⊗ₘ t) = (f.map s).tensor (g.map t) (by simpa using H) := by
  have e := congrArg Subtype.val (μ_natural G s t)
  refine (Category.assoc _ _ _).trans ((congrArg (combine hP f g H ≫ ·) e.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (μ G x' y').1) (combine_tensorMap hP f g H _ _))

/-- The associator acts on operations. -/
theorem tensor_associator (H : Disjoint f.positions g.positions)
    (H' : Disjoint (f.tensor g H).positions h.positions) (H₁ : Disjoint g.positions h.positions)
    (H₂ : Disjoint f.positions (g.tensor h H₁).positions) :
    ((f.tensor g H).tensor h H').map (α_ x y z).hom = f.tensor (g.tensor h H₁) H₂ := by
  have e : (μ G x y ▷ G.obj z).1 ≫ (μ G (x ⊗ y) z).1 ≫ (G.map (α_ x y z).hom).1 =
      (α_ (G.obj x) (G.obj y) (G.obj z)).hom.1 ≫ (G.obj x ◁ μ G y z).1 ≫ (μ G x (y ⊗ z)).1 :=
    congrArg Subtype.val (associativity G x y z)
  have H₃ : Disjoint (selection (x := tensorColour hP (G.obj x) (G.obj y)) (combine hP f g H))
      h.positions :=
    (congrArg (Disjoint · h.positions) ((selection_combine hP f g H).trans
      (positions_tensor H).symm)).mpr H'
  have H₄ : Disjoint f.positions (selection (x := tensorColour hP (G.obj y) (G.obj z))
      (combine hP g h H₁)) :=
    (congrArg (Disjoint f.positions) ((selection_combine hP g h H₁).trans
      (positions_tensor H₁).symm)).mpr H₂
  have h₁ : (f.tensor g H).tensor h H' = combine hP (combine hP f g H) h H₃ ≫
      (μ G x y ▷ G.obj z).1 ≫ (μ G (x ⊗ y) z).1 := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ (μ G (x ⊗ y) z).1) ?_
    refine Eq.trans ?_ (combine_tensorMap hP _ h H₃ (μ G x y) (𝟙 (G.obj z))).symm
    exact combine_congr hP rfl (Category.comp_id _).symm _
  have h₂ : f.tensor (g.tensor h H₁) H₂ = combine hP f (combine hP g h H₁) H₄ ≫
      (G.obj x ◁ μ G y z).1 ≫ (μ G x (y ⊗ z)).1 := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ (μ G x (y ⊗ z)).1) ?_
    refine Eq.trans ?_ (combine_tensorMap hP f _ H₄ (𝟙 (G.obj x)) (μ G y z)).symm
    exact combine_congr hP (Category.comp_id _).symm rfl _
  refine (congrArg (· ≫ (G.map (α_ x y z).hom).1) h₁).trans (Eq.trans ?_ h₂.symm)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans e)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (combine_assocIso hP f g h H H₃))

omit [MonoidalCategory A] [G.Monoidal] in
/-- The braiding exchanges the factors. -/
theorem tensor_braiding [MonoidalCategory A] [BraidedCategory A] [G.Braided]
    (H : Disjoint f.positions g.positions) :
    (f.tensor g H).map (β_ x y).hom = g.tensor f H.symm := by
  have e : (μ G x y).1 ≫ (G.map (β_ x y).hom).1 =
      (β_ (G.obj x) (G.obj y)).hom.1 ≫ (μ G y x).1 :=
    congrArg Subtype.val (Functor.LaxBraided.braided (F := G) x y)
  refine (Category.assoc _ _ _).trans ((congrArg (combine hP f g H ≫ ·) e).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (combine_swap hP f g H))

theorem disjoint_tensor_left (H : Disjoint f.positions g.positions)
    (H₁ : Disjoint f.positions h.positions) (H₂ : Disjoint g.positions h.positions) :
    Disjoint (f.tensor g H).positions h.positions := by
  rw [positions_tensor]
  exact disjoint_union_left.2 ⟨H₁, H₂⟩

theorem disjoint_map_tensor (H : Disjoint g.positions h.positions)
    (H₁ : Disjoint f.positions g.positions) (H₂ : Disjoint f.positions h.positions) {w : A}
    (s : y ⊗ z ⟶ w) : Disjoint f.positions ((g.tensor h H).map s).positions := by
  rw [positions_map, positions_tensor]
  exact disjoint_union_right.2 ⟨H₁, H₂⟩

/-- The first of three factors apart. -/
theorem tensor_map_left (H : Disjoint f.positions g.positions)
    (H' : Disjoint (f.tensor g H).positions h.positions) (H₁ : Disjoint g.positions h.positions)
    {w : A} (s : y ⊗ z ⟶ w) (H₂ : Disjoint f.positions ((g.tensor h H₁).map s).positions) :
    ((f.tensor g H).tensor h H').map ((α_ x y z).hom ≫ x ◁ s) =
      f.tensor ((g.tensor h H₁).map s) H₂ := by
  have H₃ : Disjoint f.positions (g.tensor h H₁).positions := by simpa using H₂
  rw [map_comp, tensor_associator H H' H₁ H₃, ← id_tensorHom, tensor_map]
  exact tensor_congr (map_id f) rfl _

/-- The last of three factors apart. -/
theorem tensor_map_right (H : Disjoint f.positions g.positions)
    (H' : Disjoint (f.tensor g H).positions h.positions) {w : A} (s : x ⊗ y ⟶ w)
    (H₂ : Disjoint ((f.tensor g H).map s).positions h.positions) :
    ((f.tensor g H).tensor h H').map (s ▷ z) = ((f.tensor g H).map s).tensor h H₂ := by
  rw [← tensorHom_id, tensor_map]
  exact tensor_congr rfl (map_id h) _

omit [MonoidalCategory A] [G.Monoidal] in
/-- The middle one of three factors apart. -/
theorem tensor_map_middle [MonoidalCategory A] [BraidedCategory A] [G.Braided]
    (H : Disjoint f.positions g.positions) (H' : Disjoint (f.tensor g H).positions h.positions)
    (H₁ : Disjoint f.positions h.positions) {w : A} (s : x ⊗ z ⟶ w)
    (H₂ : Disjoint ((f.tensor h H₁).map s).positions g.positions) :
    ((f.tensor g H).tensor h H').map
        ((α_ x y z).hom ≫ x ◁ (β_ y z).hom ≫ (α_ x z y).inv ≫ s ▷ y) =
      ((f.tensor h H₁).map s).tensor g H₂ := by
  have H₃ : Disjoint g.positions h.positions :=
    (disjoint_union_left.1 (positions_tensor H ▸ H')).2
  have H₄ : Disjoint f.positions (g.tensor h H₃).positions := by
    rw [positions_tensor]
    exact disjoint_union_right.2 ⟨H, H₁⟩
  have H₅ : Disjoint f.positions (h.tensor g H₃.symm).positions := by
    rw [positions_tensor]
    exact disjoint_union_right.2 ⟨H₁, H⟩
  have H₆ : Disjoint (f.tensor h H₁).positions g.positions := by simpa using H₂
  have e : (f.tensor (h.tensor g H₃.symm) H₅).map (α_ x z y).inv = (f.tensor h H₁).tensor g H₆ := by
    rw [← tensor_associator H₁ H₆ H₃.symm H₅, ← map_comp, Iso.hom_inv_id, map_id]
  rw [map_comp, tensor_associator H H' H₃ H₄, map_comp, ← id_tensorHom, tensor_map, map_comp,
    tensor_congr (map_id f) (tensor_braiding H₃), e, tensor_map_right]

section Push

variable {A' : Type*} [Category* A'] {E' : Type*} [Category* E'] {P' : E' ⥤ FinPtd.{w}}
  {hP' : IsOperatorCategory P'} (Q : OperatorMap P P') {G' : A' ⥤ Colours hP'} {F : A ⥤ A'}
  (e : G ⋙ colourFunctor hP hP' Q ⟶ F ⋙ G')

omit [MonoidalCategory A] [G.Monoidal]

/-- The image of an operation under a map of categories of operators. -/
def push (f : OpTo G a x) : OpTo G' (Q.functor.obj a) (F.obj x) :=
  Q.functor.map f ≫ (e.app x).1

theorem positions_push (f : OpTo G a x) :
    (f.push Q e).positions = eqToHom (Q.obj_eq a) ≫ f.positions :=
  (selection_comp_colourHom _ _).trans (selection_op Q f)

theorem disjoint_push (H : Disjoint f.positions g.positions) :
    Disjoint (f.push Q e).positions (g.push Q e).positions := by
  rw [positions_push, positions_push]
  exact H.comp _

theorem push_map (f : OpTo G a x) (s : x ⟶ y) :
    (f.map s).push Q e = (f.push Q e).map (F.map s) := by
  have h : Q.functor.map (G.map s).1 ≫ (e.app y).1 = (e.app x).1 ≫ (G'.map (F.map s)).1 :=
    congrArg Subtype.val (e.naturality s)
  refine (congrArg (· ≫ (e.app y).1) (Q.functor.map_comp _ _)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)

theorem push_comp (p : b ⟶ a) (f : OpTo G a x) :
    (f.comp p).push Q e = (f.push Q e).comp (Q.functor.map p) :=
  (congrArg (· ≫ (e.app x).1) (Q.functor.map_comp _ _)).trans (Category.assoc _ _ _)

variable [MonoidalCategory A] [G.Monoidal] [MonoidalCategory A'] [G'.Monoidal] [F.Monoidal]
  [NatTrans.IsMonoidal e]

/-- **Maps of categories of operators keep the tensor products of operations.** -/
theorem push_tensor (H : Disjoint f.positions g.positions) :
    (f.tensor g H).push Q e =
      ((f.push Q e).tensor (g.push Q e) (disjoint_push Q e H)).map (μ F x y) := by
  have h : (μ (colourFunctor hP hP' Q) (G.obj x) (G.obj y)).1 ≫ Q.functor.map (μ G x y).1 ≫
        (e.app (x ⊗ y)).1 = (e.app x ⊗ₘ e.app y).1 ≫ (μ G' (F.obj x) (F.obj y)).1 ≫
          (G'.map (μ F x y)).1 :=
    (Category.assoc _ _ _).symm.trans
      (congrArg Subtype.val (NatTrans.IsMonoidal.tensor (τ := e) x y))
  have h₁ : Q.functor.map (combine hP f g H) = combine hP' (Q.op f) (Q.op g) (disjoint_op Q H) ≫
      (μ (colourFunctor hP hP' Q) (G.obj x) (G.obj y)).1 :=
    (combine_tensorComparison hP hP' Q f g H).symm
  have h₂ : (f.push Q e).tensor (g.push Q e) (disjoint_push Q e H) =
      combine hP' (Q.op f) (Q.op g) (disjoint_op Q H) ≫ (e.app x ⊗ₘ e.app y).1 ≫
        (μ G' (F.obj x) (F.obj y)).1 := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ (μ G' (F.obj x) (F.obj y)).1)
      (combine_tensorMap hP' (Q.op f) (Q.op g) (disjoint_op Q H) _ _).symm
  refine (congrArg (· ≫ (e.app (x ⊗ y)).1) ((Q.functor.map_comp _ _).trans
    (congrArg (· ≫ _) h₁))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ (G'.map (μ F x y)).1) h₂).symm
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end Push

end OpTo

end SatakeTheory.MainEquivalence
