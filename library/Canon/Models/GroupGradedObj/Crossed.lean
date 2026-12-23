import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided.Equivalence
import Canon.Lemmas.CategoryTheory.GroupGradedObj.Grading

/-!
# Graded objects as a braided `G`-crossed category

For a finite group `G` and a braided monoidal preadditive category `V`, the `G`-graded objects
of `V` carry the conjugation action of `G` (`T_g` moves the part of degree `h` to degree
`g h g⁻¹`), the grading by degree, and the crossed braiding `X ⊗ Y ≅ T_g(Y) ⊗ X` for `X` of
degree `g`, given by the braiding of `V`. For `V` the finite-dimensional vector spaces this is
the braided `G`-crossed category `Vec_G`; `G` need not be abelian, and then the action moves
the degrees.

* `CategoryTheory.GroupGradedObj.conjTensorAction`: the conjugation action;
* `CategoryTheory.GroupGradedObj.conjObj_single`: `T_g` carries an object placed in degree `h`
  to the same object placed in degree `g h g⁻¹`;
* `CategoryTheory.GroupGradedObj.degreeGrading`: the grading by degree, of
  `Canon.Lemmas.CategoryTheory.GroupGradedObj.Grading`;
* `CategoryTheory.GroupGradedObj.crossed`: the braided `G`-crossed category.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

namespace GroupGradedObj

variable {G : Type w} [Group G] [Fintype G] [DecidableEq G] {V : Type u} [Category.{v} V]
  [Preadditive V] [MonoidalCategory V] [MonoidalPreadditive V]

omit [Group G] [Fintype G] [DecidableEq G] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] in
/-- The identity commutes with two equal families of endomorphisms. -/
theorem comp_id_eq_id_comp {A : V} {p p' : G → (A ⟶ A)} (h : ∀ g, p g = p' g) (g : G) :
    p g ≫ 𝟙 A = 𝟙 A ≫ p' g := by
  rw [Category.comp_id, Category.id_comp, h]

/-- The graded object `X` with its degrees conjugated by `g`: the part of degree `h` of
`conjObj g X` is the part of degree `g⁻¹ h g` of `X`, so that the part of degree `h` of `X`
has degree `g h g⁻¹` in `conjObj g X`. -/
abbrev conjObj (g : G) (X : GroupGradedObj G V) : GroupGradedObj G V where
  obj := X.obj
  proj h := X.proj (g⁻¹ * h * g)
  proj_comp a b := by
    rw [X.proj_comp]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos (by rw [hab])]
    · rw [if_neg hab, if_neg fun h => hab (mul_left_cancel (mul_right_cancel h))]
  sum_proj :=
    (Fintype.sum_equiv (MulAut.conj g⁻¹).toEquiv (fun h => X.proj (g⁻¹ * h * g)) X.proj
      fun h => by rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply,
        inv_inv]).trans X.sum_proj

/-- Conjugation of the degrees by `g`, as a functor. -/
abbrev conj (g : G) : GroupGradedObj G V ⥤ GroupGradedObj G V where
  obj := conjObj g
  map f := homMk f.val fun h => f.comm (g⁻¹ * h * g)

omit [MonoidalCategory V] [MonoidalPreadditive V] in
/-- Conjugating by `g` moves an object placed in degree `h` to degree `g h g⁻¹`. -/
theorem conjObj_single (g h : G) (A : V) :
    conjObj g (single h A : GroupGradedObj G V) = single (g * h * g⁻¹) A := by
  rw [GroupGradedObj.mk.injEq]
  refine ⟨rfl, heq_of_eq (funext fun n => ?_)⟩
  show (if g⁻¹ * n * g = h then 𝟙 A else 0) = if n = g * h * g⁻¹ then 𝟙 A else 0
  by_cases hn : n = g * h * g⁻¹
  · rw [if_pos hn, if_pos (by rw [hn]; group)]
  · rw [if_neg hn, if_neg fun H => hn (by rw [← H]; group)]

instance (g : G) : (conj g : GroupGradedObj G V ⥤ GroupGradedObj G V).Additive where

instance (g : G) {k : Type*} [Semiring k] [Linear k V] :
    (conj g : GroupGradedObj G V ⥤ GroupGradedObj G V).Linear k where
  map_smul _ _ := rfl

omit [MonoidalCategory V] [MonoidalPreadditive V] in
/-- The unit object is fixed by conjugation of the degrees. -/
theorem single_one_proj_conj (g h : G) (A : V) :
    (single 1 A : GroupGradedObj G V).proj h =
      (single 1 A : GroupGradedObj G V).proj (g⁻¹ * h * g) := by
  rw [single_proj, single_proj]
  by_cases hh : h = 1
  · rw [if_pos hh, if_pos (by rw [hh, mul_one, inv_mul_cancel])]
  · rw [if_neg hh, if_neg fun H => hh (by
      have := congrArg (fun x => g * x * g⁻¹) H
      simpa [mul_assoc] using this)]

omit [MonoidalPreadditive V] in
/-- Conjugating the degrees of both factors conjugates the degrees of the tensor product. -/
theorem tensorProj_conj (g : G) (X Y : GroupGradedObj G V) (n : G) :
    tensorProj (conjObj g X) (conjObj g Y) n = tensorProj X Y (g⁻¹ * n * g) := by
  unfold tensorProj
  refine Fintype.sum_equiv (MulAut.conj g⁻¹).toEquiv _ _ fun i => ?_
  rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv,
    show (g⁻¹ * i * g)⁻¹ * (g⁻¹ * n * g) = g⁻¹ * (i⁻¹ * n) * g by group]

instance conjMonoidal (g : G) : (conj g : GroupGradedObj G V ⥤ GroupGradedObj G V).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk (Iso.refl (𝟙_ V)) (comp_id_eq_id_comp fun h => single_one_proj_conj g h _)
      μIso := fun X Y => isoMk (Iso.refl (X.obj ⊗ Y.obj))
        (comp_id_eq_id_comp fun n => tensorProj_conj g X Y n)
      μIso_hom_natural_left := fun {X Y} f X' => hom_ext
        (show f.val ▷ X'.obj ≫ 𝟙 (Y.obj ⊗ X'.obj) = 𝟙 (X.obj ⊗ X'.obj) ≫ f.val ▷ X'.obj by
          rw [Category.comp_id, Category.id_comp])
      μIso_hom_natural_right := fun {X Y} X' f => hom_ext
        (show X'.obj ◁ f.val ≫ 𝟙 (X'.obj ⊗ Y.obj) = 𝟙 (X'.obj ⊗ X.obj) ≫ X'.obj ◁ f.val by
          rw [Category.comp_id, Category.id_comp])
      associativity := fun X Y Z => hom_ext
        (show 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 ((X.obj ⊗ Y.obj) ⊗ Z.obj) ≫
            (α_ X.obj Y.obj Z.obj).hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫
            𝟙 (X.obj ⊗ Y.obj ⊗ Z.obj) by
          rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp,
            Category.comp_id, Category.comp_id])
      left_unitality := fun X => hom_ext
        (show (λ_ X.obj).hom = 𝟙 (𝟙_ V) ▷ X.obj ≫ 𝟙 (𝟙_ V ⊗ X.obj) ≫ (λ_ X.obj).hom by
          rw [id_whiskerRight, Category.id_comp, Category.id_comp])
      right_unitality := fun X => hom_ext
        (show (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ V) ≫ 𝟙 (X.obj ⊗ 𝟙_ V) ≫ (ρ_ X.obj).hom by
          rw [whiskerLeft_id, Category.id_comp, Category.id_comp]) }

/-- Two morphisms of lax monoidal endofunctors of the graded objects agree once the underlying
morphisms of their components do. -/
theorem laxHom_ext {F F' : LaxMonoidalFunctor (GroupGradedObj G V) (GroupGradedObj G V)}
    {a b : F ⟶ F'} (h : ∀ X, (a.hom.app X).val = (b.hom.app X).val) : a = b :=
  LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext fun X => hom_ext (h X)))

variable (V) in
/-- Conjugation of the degrees by `g`, as a lax monoidal endofunctor. -/
abbrev conjLax (g : G) : LaxMonoidalFunctor (GroupGradedObj G V) (GroupGradedObj G V) :=
  LaxMonoidalFunctor.of (conj g)

/-- `T_g ≅ T_h` for `g = h`, with identity components. -/
def conjLaxIso {g h : G} (e : g = h) : conjLax V g ≅ conjLax V h :=
  LaxMonoidalFunctor.isoOfComponents
    (fun X => isoMk (Iso.refl X.obj) (comp_id_eq_id_comp fun n => by rw [e]))
    (fun {X Y} f => hom_ext (show f.val ≫ 𝟙 Y.obj = 𝟙 X.obj ≫ f.val by
      rw [Category.comp_id, Category.id_comp]))
    (hom_ext (show 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V) from Category.comp_id _))
    (fun X Y => hom_ext (show 𝟙 (X.obj ⊗ Y.obj) ≫ 𝟙 (X.obj ⊗ Y.obj) =
        (𝟙 X.obj ▷ Y.obj ≫ X.obj ◁ 𝟙 Y.obj) ≫ 𝟙 (X.obj ⊗ Y.obj) by
      rw [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.comp_id]))

/-- `T_g ∘ T_h ≅ T_{gh}`, with identity components. -/
def conjLaxMulIso (g h : G) : conjLax V g ⊗ conjLax V h ≅ conjLax V (g * h) :=
  LaxMonoidalFunctor.isoOfComponents
    (fun X => isoMk (Iso.refl X.obj) (comp_id_eq_id_comp fun n =>
      show X.proj (h⁻¹ * (g⁻¹ * n * g) * h) = X.proj ((g * h)⁻¹ * n * (g * h)) by
        rw [show h⁻¹ * (g⁻¹ * n * g) * h = (g * h)⁻¹ * n * (g * h) by group]))
    (fun {X Y} f => hom_ext (show f.val ≫ 𝟙 Y.obj = 𝟙 X.obj ≫ f.val by
      rw [Category.comp_id, Category.id_comp]))
    (hom_ext (show (𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V)) ≫ 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V) by
      rw [Category.comp_id, Category.comp_id]))
    (fun X Y => hom_ext (show (𝟙 (X.obj ⊗ Y.obj) ≫ 𝟙 (X.obj ⊗ Y.obj)) ≫ 𝟙 (X.obj ⊗ Y.obj) =
        (𝟙 X.obj ▷ Y.obj ≫ X.obj ◁ 𝟙 Y.obj) ≫ 𝟙 (X.obj ⊗ Y.obj) by
      rw [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.comp_id]))

variable (G V) in
/-- `𝟭 ≅ T_1`, with identity components. -/
def conjLaxOneIso :
    𝟙_ (LaxMonoidalFunctor (GroupGradedObj G V) (GroupGradedObj G V)) ≅ conjLax V (1 : G) :=
  LaxMonoidalFunctor.isoOfComponents
    (fun X => isoMk (Iso.refl X.obj) (comp_id_eq_id_comp fun n =>
      show X.proj n = X.proj (1⁻¹ * n * 1) by rw [inv_one, one_mul, mul_one]))
    (fun {X Y} f => hom_ext (show f.val ≫ 𝟙 Y.obj = 𝟙 X.obj ≫ f.val by
      rw [Category.comp_id, Category.id_comp]))
    (hom_ext (show 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V) from Category.comp_id _))
    (fun X Y => hom_ext (show 𝟙 (X.obj ⊗ Y.obj) ≫ 𝟙 (X.obj ⊗ Y.obj) =
        (𝟙 X.obj ▷ Y.obj ≫ X.obj ◁ 𝟙 Y.obj) ≫ 𝟙 (X.obj ⊗ Y.obj) by
      rw [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.comp_id]))

variable (G V) in
/-- The conjugation action `g ↦ T_g` of `G` on the graded objects. -/
def conjAction :
    Discrete G ⥤ LaxMonoidalFunctor (GroupGradedObj G V) (GroupGradedObj G V) where
  obj g := conjLax V g.as
  map f := (conjLaxIso (Discrete.eq_of_hom f)).hom
  map_id _ := laxHom_ext fun X => show 𝟙 X.obj = 𝟙 X.obj from rfl
  map_comp _ _ := laxHom_ext fun X => show 𝟙 X.obj = 𝟙 X.obj ≫ 𝟙 X.obj from
    (Category.comp_id _).symm

instance conjActionMonoidal : (conjAction G V).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := conjLaxOneIso G V
      μIso := fun g h => conjLaxMulIso g.as h.as
      μIso_hom_natural_left := fun f X' => laxHom_ext fun W =>
        show 𝟙 W.obj ≫ 𝟙 W.obj = 𝟙 W.obj ≫ 𝟙 W.obj from rfl
      μIso_hom_natural_right := fun X' f => laxHom_ext fun W =>
        show 𝟙 W.obj ≫ 𝟙 W.obj = 𝟙 W.obj ≫ 𝟙 W.obj from rfl
      associativity := fun X Y Z => laxHom_ext fun W =>
        show 𝟙 W.obj ≫ 𝟙 W.obj ≫ 𝟙 W.obj = 𝟙 W.obj ≫ 𝟙 W.obj ≫ 𝟙 W.obj from rfl
      left_unitality := fun X => laxHom_ext fun W =>
        show 𝟙 W.obj = 𝟙 W.obj ≫ 𝟙 W.obj ≫ 𝟙 W.obj by
          rw [Category.comp_id, Category.comp_id]
      right_unitality := fun X => laxHom_ext fun W =>
        show 𝟙 W.obj = 𝟙 W.obj ≫ 𝟙 W.obj ≫ 𝟙 W.obj by
          rw [Category.comp_id, Category.comp_id] }

variable (G V) in
/-- The conjugation action of `G` on the graded objects, an action by linear tensor
autoequivalences: `T_g` moves the part of degree `h` to degree `g h g⁻¹`. -/
def conjTensorAction (k : Type*) [Field k] [Linear k V] :
    TensorAction k G (GroupGradedObj G V) where
  action := conjAction G V
  isStrong g := ⟨inferInstanceAs (IsIso (ε (conj g : GroupGradedObj G V ⥤ _))),
    fun X Y => inferInstanceAs (IsIso (μ (conj g) X Y))⟩
  isLinear g := ⟨inferInstanceAs (conj g : GroupGradedObj G V ⥤ _).Additive,
    inferInstanceAs ((conj g : GroupGradedObj G V ⥤ _).Linear k)⟩

section Braiding

variable [BraidedCategory V]

/-- For `X` concentrated in degree `g`, the braiding of `V` carries the projections of `X ⊗ Y`
to those of `T_g(Y) ⊗ X`. -/
theorem tensorProj_comp_braiding {g : G} {X : GroupGradedObj G V} (hX : X.proj g = 𝟙 X.obj)
    (Y : GroupGradedObj G V) (n : G) :
    tensorProj X Y n ≫ (β_ X.obj Y.obj).hom =
      (β_ X.obj Y.obj).hom ≫ tensorProj (conjObj g Y) X n := by
  rw [tensorProj_of_left hX Y n, tensorProj_of_right (conjObj g Y) hX n]
  show X.obj ◁ Y.proj (g⁻¹ * n) ≫ _ = _ ≫ Y.proj (g⁻¹ * (n * g⁻¹) * g) ▷ X.obj
  rw [show g⁻¹ * (n * g⁻¹) * g = g⁻¹ * n by group]
  exact BraidedCategory.braiding_naturality_right X.obj (Y.proj (g⁻¹ * n))

variable (G V) in
/-- The graded objects of a braided category `V` form a braided `G`-crossed category: the
grading by degree, the conjugation action, and `c_{X,Y} : X ⊗ Y ≅ T_g(Y) ⊗ X` the braiding of
`V`, for `X` of degree `g`. -/
noncomputable def crossed (k : Type*) [Field k] [Linear k V] [HasFiniteBiproducts V]
    [IsIdempotentComplete V] : BraidedGCrossedCategory k G (GroupGradedObj G V) where
  toGroupGrading := degreeGrading G V
  toTensorAction := conjTensorAction G V k
  component_act {g h X} hX :=
    show X.proj (g⁻¹ * (g * h * g⁻¹) * g) = 𝟙 X.obj by
      rw [show g⁻¹ * (g * h * g⁻¹) * g = h by group]
      exact hX
  braiding {g X} hX Y := isoMk (β_ X.obj Y.obj) (tensorProj_comp_braiding hX Y)
  braiding_naturality_left {g X X'} _ _ f Y := hom_ext
    (show f.val ▷ Y.obj ≫ (β_ X'.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ Y.obj ◁ f.val from
      BraidedCategory.braiding_naturality_left f.val Y.obj)
  braiding_naturality_right {g X} _ {Y Y'} f := hom_ext
    (show X.obj ◁ f.val ≫ (β_ X.obj Y'.obj).hom = (β_ X.obj Y.obj).hom ≫ f.val ▷ X.obj from
      BraidedCategory.braiding_naturality_right X.obj f.val)
  hexagon_right {g X} _ Y Z := hom_ext
    (show (β_ X.obj (Y.obj ⊗ Z.obj)).hom =
        (α_ X.obj Y.obj Z.obj).inv ≫ (β_ X.obj Y.obj).hom ▷ Z.obj ≫
          (α_ Y.obj X.obj Z.obj).hom ≫ Y.obj ◁ (β_ X.obj Z.obj).hom ≫
            (α_ Y.obj Z.obj X.obj).inv ≫ 𝟙 (Y.obj ⊗ Z.obj) ▷ X.obj by
      rw [id_whiskerRight, Category.comp_id, BraidedCategory.braiding_tensor_right_hom])
  hexagon_left {g h X Y} _ _ Z := hom_ext
    (show (β_ (X.obj ⊗ Y.obj) Z.obj).hom =
        (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ (β_ Y.obj Z.obj).hom ≫
          (α_ X.obj Z.obj Y.obj).inv ≫ (β_ X.obj Z.obj).hom ▷ Y.obj ≫
            (α_ Z.obj X.obj Y.obj).hom ≫ 𝟙 Z.obj ▷ (X.obj ⊗ Y.obj) by
      rw [id_whiskerRight, Category.comp_id, BraidedCategory.braiding_tensor_left_hom])
  braiding_act a {g X} _ Y := hom_ext
    (show 𝟙 (X.obj ⊗ Y.obj) ≫ (β_ X.obj Y.obj).hom =
        (β_ X.obj Y.obj).hom ≫ (𝟙 Y.obj ≫ 𝟙 Y.obj ≫ 𝟙 Y.obj) ▷ X.obj ≫ 𝟙 (Y.obj ⊗ X.obj) by
      simp only [Category.id_comp, Category.comp_id, id_whiskerRight])

end Braiding

end GroupGradedObj

end CategoryTheory
