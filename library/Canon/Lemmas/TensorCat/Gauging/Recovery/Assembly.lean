/-
The induced-module functor respects the crossed braiding and the translations.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedCrossed
import Canon.TensorCat.Gauging.EquivariantBraiding

/-!
# The induced-module functor is a crossed functor

Let `S` be a braided `G`-crossed structure on a linear category `C`, and let the
equivariantization carry the braiding induced by `S`.  With the monoidal structure given by the
projection onto the diagonal summands the induced-module functor is linear, its comparisons with
the translations are monoidal and it carries the crossed braiding to the morphism induced by the
braiding (Drinfeld–Gelaki–Nikshych–Ostrik, §4.4.7).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u w

namespace TensorCat.Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- Four composable morphisms rewritten along three squares. -/
theorem comp_eq_of_three {E : Type*} [Category E] {A B A' B' B'' Z : E} {p : A ⟶ B} {t : B ⟶ B'}
    {q : A ⟶ A'} {p' : A' ⟶ B'} {m : B' ⟶ B''} {p'' : A' ⟶ B''} {n : B'' ⟶ Z} {o : A' ⟶ Z}
    (h₁ : q ≫ p' = p ≫ t) (h₂ : p' ≫ m = p'') (h₃ : p'' ≫ n = o) :
    q ≫ o = p ≫ t ≫ m ≫ n := by
  rw [← reassoc_of% h₁, reassoc_of% h₂, h₃]

namespace RegularPoints

section General

variable {a : GroupAction G C} [∀ g, (a.F g).Additive]
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)} (P : RegularPoints T)

/-- The induced-module functor is linear. -/
instance indModuleFunctor_linear [MonoidalLinear k C] [∀ g, (a.F g).Linear k] :
    P.indModuleFunctor.Linear k where
  map_smul {_ _} f c := Mod.hom_ext _ _ ((Equivariant.indFunctor a).map_smul c f)

variable [MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal]
  (h : T.IsRelativeTensor inferInstance inferInstance)

omit [Linear k C] [HasFiniteBiproducts C] [MonoidalPreadditive C] [DecidableEq G]
  [∀ g, (a.F g).Additive] [Preadditive C] in
include h in
/-- Two morphisms out of the unit module that agree on the unit are equal. -/
theorem unit_hom_ext {N : Mod (Equivariant a) T.regularAlgebra.X}
    {f f' : 𝟙_ (Mod (Equivariant a) T.regularAlgebra.X) ⟶ N}
    (e : ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫ f.hom =
      ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫ f'.hom) : f = f' := by
  obtain ⟨u, hu⟩ := h.1
  rw [← cancel_epi u.hom]
  have key : ∀ (φ : Mod.regular T.regularAlgebra.X ⟶ N) (φ' : T.regularAlgebra.X ⟶ N.X),
      φ.hom = φ' → φ' = (ρ_ T.regularAlgebra.X).inv ≫
        T.regularAlgebra.X ◁ (MonObj.one (X := T.regularAlgebra.X) ≫ φ') ≫
        ModObj.smul (M := T.regularAlgebra.X) (X := N.X) := fun φ φ' hφ => by
    have h1 : MonObj.mul (X := T.regularAlgebra.X) ≫ φ' =
        T.regularAlgebra.X ◁ φ' ≫ ModObj.smul (M := T.regularAlgebra.X) (X := N.X) := by
      rw [← hφ]
      exact IsModHom.smul_hom (A := T.regularAlgebra.X) (f := φ.hom)
    rw [MonoidalCategory.whiskerLeft_comp_assoc, ← h1, MonObj.mul_one_assoc,
      Iso.inv_hom_id_assoc]
  refine Mod.hom_ext _ _ ?_
  rw [hu] at e
  refine (key (u.hom ≫ f) _ rfl).trans (Eq.trans ?_ (key (u.hom ≫ f') _ rfl).symm)
  exact congrArg (fun t => (ρ_ T.regularAlgebra.X).inv ≫ T.regularAlgebra.X ◁ t ≫ _)
    ((Category.assoc _ _ _).symm.trans (e.trans (Category.assoc _ _ _)))

variable {M : P.indModuleFunctor.CoreMonoidal}
  (hμ : ∀ X Y, proj T (P.indModule X) (P.indModule Y) ≫ (M.μIso X Y).hom.hom = P.indMul X Y)
  (hε : ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫ M.εIso.hom.hom =
    ε (Equivariant.indFunctor a))
  [∀ g, (T.translationFunctor g).Monoidal]
  (hs : ∀ g, T.IsTranslationMonoidal inferInstance inferInstance g inferInstance)

include h hμ hε hs in
omit [Linear k C] in
/-- The comparisons with the translations are monoidal. -/
theorem isMonoidal_indTranslationIso (g : G) :
    letI := M.toMonoidal
    NatTrans.IsMonoidal (P.indTranslationIso g).hom := by
  let := M.toMonoidal
  refine ⟨unit_hom_ext h (Equivariant.hom_ext ?_), fun X Y => Mod.hom_ext _ _
    (proj_hom_ext h _ _ (Equivariant.hom_ext ?_))⟩
  · have e1 := congrArg Subtype.val hε
    have e2 := congrArg Subtype.val (hs g).1
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) e1)))).trans ((Category.assoc _ _ _).trans ?_)
    refine (indUnitHom_translationHom g).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e2)).symm
    exact e1.symm
  · have e1 := fun X Y => congrArg Subtype.val (hμ X Y)
    have e2 := congrArg Subtype.val ((hs g).2 (P.indModule X) (P.indModule Y))
    have e3 := congrArg Subtype.val (proj_naturality (T := T)
      ((P.indTranslationIso g).hom.app X) ((P.indTranslationIso g).hom.app Y))
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (e1 ((a.F g).obj X) ((a.F g).obj Y)))))).trans
        ((Category.assoc _ _ _).trans ?_)
    refine (translationHom_indMulHom g X Y).trans ?_
    exact (congrArg (· ≫ _) (Equivariant.tensorHom_val _ _).symm).trans
      (comp_eq_of_three e3 e2 (e1 X Y))

end General

section Crossed

variable {S : BraidedGCrossed k G C} [BraidedCategory (Equivariant S.action)]
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant S.action)} (P : RegularPoints T)
  [MonoidalCategory (Mod (Equivariant S.action) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant S.action) T.regularAlgebra.X).LaxMonoidal]
  {M : P.indModuleFunctor.CoreMonoidal}
  (hμ : ∀ X Y, proj T (P.indModule X) (P.indModule Y) ≫ (M.μIso X Y).hom.hom = P.indMul X Y)

include hμ in
/-- The induced-module functor carries the crossed braiding to a morphism induced by the
braiding. -/
theorem map_braiding (hb : S.BraidingRule) (h : T.IsRelativeTensor inferInstance inferInstance)
    {g : G} {X : C} (hX : S.grading.component g X) (Y : C)
    (c' : P.indModule X ⊗ P.indModule Y ⟶
      (T.translationFunctor g).obj (P.indModule Y) ⊗ P.indModule X)
    (hc' : proj T (P.indModule X) (P.indModule Y) ≫ c'.hom =
      (β_ (P.indModule X).X (P.indModule Y).X).hom ≫
        proj T ((T.translationFunctor g).obj (P.indModule Y)) (P.indModule X)) :
    P.indModuleFunctor.map (S.braiding g X hX Y).hom ≫
        (M.μIso ((S.action.F g).obj Y) X).inv ≫
          (P.indTranslationIso g).hom.app Y ▷ P.indModule X =
      (M.μIso X Y).inv ≫ c' := by
  let φ : P.indModule (X ⊗ Y) ⟶ P.indModule ((S.action.F g).obj Y ⊗ X) :=
    P.indModuleFunctor.map (S.braiding g X hX Y).hom
  let θ := P.translationObjIso g Y
  let μ₁ : P.indModule X ⊗ P.indModule Y ≅ P.indModule (X ⊗ Y) := M.μIso X Y
  let μ₂ : P.indModule ((S.action.F g).obj Y) ⊗ P.indModule X ≅
      P.indModule ((S.action.F g).obj Y ⊗ X) := M.μIso ((S.action.F g).obj Y) X
  change φ ≫ μ₂.inv ≫ θ.hom ▷ P.indModule X = μ₁.inv ≫ c'
  rw [Iso.eq_inv_comp]
  refine Mod.hom_ext _ _ (proj_hom_ext h _ _ ?_)
  simp only [Mod.comp_hom']
  rw [hc']
  have e1 : proj T (P.indModule X) (P.indModule Y) ≫ μ₁.hom.hom = P.indMul X Y := hμ X Y
  have e2 : proj T (P.indModule ((S.action.F g).obj Y)) (P.indModule X) =
      P.indMul ((S.action.F g).obj Y) X ≫ μ₂.inv.hom := by
    have : proj T (P.indModule ((S.action.F g).obj Y)) (P.indModule X) ≫ μ₂.hom.hom =
        P.indMul ((S.action.F g).obj Y) X := hμ _ _
    rw [← this, Category.assoc, ← Mod.comp_hom', μ₂.hom_inv_id]
    exact (Category.comp_id _).symm
  have e3 : proj T ((T.translationFunctor g).obj (P.indModule Y)) (P.indModule X) =
      θ.inv.hom ▷ (P.indModule X).X ≫
        proj T (P.indModule ((S.action.F g).obj Y)) (P.indModule X) ≫
          (θ.hom ▷ P.indModule X).hom := by
    rw [proj_whiskerRight, ← comp_whiskerRight_assoc, ← Mod.comp_hom', θ.inv_hom_id]
    exact ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm
  have e4 : (β_ (P.indModule X).X (P.indModule Y).X).hom ≫ θ.inv.hom ▷ (P.indModule X).X ≫
      P.indMul ((S.action.F g).obj Y) X = P.indMul X Y ≫ φ.hom :=
    Equivariant.hom_ext (braiding_indMulHom hb hX Y)
  rw [reassoc_of% e1, e3, e2, Category.assoc]
  have := e4 =≫ (μ₂.inv.hom ≫ (θ.hom ▷ P.indModule X).hom)
  simp only [Category.assoc] at this
  exact this.symm.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

end Crossed

end RegularPoints

end TensorCat.Gauging
