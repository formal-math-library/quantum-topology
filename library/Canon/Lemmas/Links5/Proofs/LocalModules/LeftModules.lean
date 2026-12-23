import Canon.Lemmas.Links3.Proofs.Category.LocalModules
import Canon.Published5.LocalModules.RibbonCategory
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# The ribbon category of local left modules

Let `A` be a commutative algebra of a braided category `C`.  Kirillov and Ostrik take as modules
over `A` objects `V` with an action `A ⊗ V ⟶ V` from the left.  The tensor product over `A` of two
local modules `V` and `W` is the quotient of `V ⊗ W` at which the action on `V` agrees with the
braiding past `V` followed by the action on `W`; the braiding of `C` passes to these quotients, and
so does the twist of `C`, if the algebra is rigid with `θ_A = 𝟙`.

The library's ribbon category of local modules, `Published5.LocalModules.ribbonCategory`, consists
of right modules.  The inverse braiding of `C` turns a left action into a right action, and this is
an equivalence of braided categories that respects the twists.

## Main results

* `Links5.LeftModules.IsRepZero`: the braided monoidal category of local left modules.
* `Published5.LocalModules.exists_isRepZero`: it is equivalent to the library's ribbon category.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj Limits TensorCat
open Published3.Links.LocalModules

noncomputable section

namespace Links5.LeftModules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable (A : C) [MonObj A] [IsCommMonObj A]

/-! ### Left and right modules -/

/-- Local left modules as local right modules. -/
def toRightFunctor : CategoryTheory.LocalMod A ⥤ TensorCat.LocalMod A where
  obj := toRight
  map f := ⟨f.hom.hom, rightAct_hom f.hom⟩

/-- Local right modules as local left modules. -/
def toLeftFunctor : TensorCat.LocalMod A ⥤ CategoryTheory.LocalMod A where
  obj M := ⟨ofRight M.act M.act_one M.act_mul, (localModules_iff _).2 <| by
    rw [rightAct_ofRight]
    exact (Category.assoc _ _ _).trans M.act_local⟩
  map {M N} f := ObjectProperty.homMk <| homMk (M := ofRight M.act M.act_one M.act_mul)
    (N := ofRight N.act N.act_one N.act_mul) f.1 <| by
      rw [rightAct_ofRight, rightAct_ofRight]
      exact f.2

variable {A} in
/-- A map that commutes with the right actions, as a map of local left modules. -/
def leftHom {V W : CategoryTheory.LocalMod A} (f : V.obj.X ⟶ W.obj.X)
    (h : rightAct V.obj ≫ f = f ▷ A ≫ rightAct W.obj) : V ⟶ W :=
  ObjectProperty.homMk (homMk f h)

/-- A right module has the same action after it was made a left module. -/
theorem rightAct_toLeft (M : TensorCat.LocalMod A) :
    rightAct ((toLeftFunctor A).obj M).obj = M.act :=
  rightAct_ofRight M.act M.act_one M.act_mul

omit [BraidedCategory C] [MonObj A] [IsCommMonObj A] in
/-- The identity commutes with equal actions. -/
theorem comp_id_eq {X : C} {r s : X ⊗ A ⟶ X} (h : r = s) : r ≫ 𝟙 X = 𝟙 X ▷ A ≫ s := by
  rw [Category.comp_id, id_whiskerRight, Category.id_comp, h]

/-- Local right modules are equivalent to local left modules. -/
def equivalence : TensorCat.LocalMod A ≌ CategoryTheory.LocalMod A where
  functor := toLeftFunctor A
  inverse := toRightFunctor A
  unitIso := NatIso.ofComponents
    (fun M => LocalMod.isoMk (N := (toRightFunctor A).obj ((toLeftFunctor A).obj M)) (Iso.refl M.X)
      (comp_id_eq A (rightAct_toLeft A M).symm))
    fun f => Subtype.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
  counitIso := NatIso.ofComponents
    (fun V =>
      { hom := leftHom (V := (toLeftFunctor A).obj ((toRightFunctor A).obj V)) (𝟙 V.obj.X)
          (comp_id_eq A (rightAct_toLeft A ((toRightFunctor A).obj V)))
        inv := leftHom (W := (toLeftFunctor A).obj ((toRightFunctor A).obj V)) (𝟙 V.obj.X)
          (comp_id_eq A (rightAct_toLeft A ((toRightFunctor A).obj V)).symm)
        hom_inv_id := by
          ext
          exact Category.comp_id (𝟙 V.obj.X)
        inv_hom_id := by
          ext
          exact Category.comp_id (𝟙 V.obj.X) })
    fun f => by
      ext
      exact (Category.comp_id f.hom.hom).trans (Category.id_comp f.hom.hom).symm
  functor_unitIso_comp M := by
    ext
    exact Category.comp_id (𝟙 M.X)

/-! ### The braided category of local left modules -/

variable {A} in
/-- The action of `A` on the first factor of `V ⊗ W`. -/
def actFirst (V W : CategoryTheory.LocalMod A) : A ⊗ V.obj.X ⊗ W.obj.X ⟶ V.obj.X ⊗ W.obj.X :=
  (α_ A V.obj.X W.obj.X).inv ≫ ModObj.smul (M := A) (X := V.obj.X) ▷ W.obj.X

variable {A} in
/-- The action of `A` on the second factor of `V ⊗ W`, after the braiding past the first. -/
def actSecond (V W : CategoryTheory.LocalMod A) : A ⊗ V.obj.X ⊗ W.obj.X ⟶ V.obj.X ⊗ W.obj.X :=
  (α_ A V.obj.X W.obj.X).inv ≫ (β_ A V.obj.X).hom ▷ W.obj.X ≫ (α_ V.obj.X A W.obj.X).hom ≫
    V.obj.X ◁ ModObj.smul (M := A) (X := W.obj.X)

/-- A braided monoidal structure on the local left modules is the one of Kirillov and Ostrik
(pp. 7–8), with projections `p` from `V ⊗ W` to the tensor product over `A` and an isomorphism `u`
from `A` to the unit object. -/
structure IsRepZero [MonoidalCategory (CategoryTheory.LocalMod A)]
    [BraidedCategory (CategoryTheory.LocalMod A)]
    (p : ∀ V W : CategoryTheory.LocalMod A, V.obj.X ⊗ W.obj.X ⟶ (V ⊗ W).obj.X)
    (u : A ≅ (𝟙_ (CategoryTheory.LocalMod A)).obj.X) : Prop where
  /-- Both actions of `A` on `V ⊗ W` agree in the tensor product. -/
  condition : ∀ V W, actFirst V W ≫ p V W = actSecond V W ≫ p V W
  /-- The tensor product is the largest such quotient. -/
  isCoequalizer : ∀ V W, Nonempty (IsColimit (Cofork.ofπ (p V W) (condition V W)))
  /-- The algebra acts on the tensor product by either of the two actions. -/
  smul_tensor : ∀ V W, A ◁ p V W ≫ ModObj.smul (M := A) (X := (V ⊗ W).obj.X) =
    actFirst V W ≫ p V W
  /-- The tensor product of two maps comes from the one in `C`. -/
  tensorHom : ∀ {V V' W W' : CategoryTheory.LocalMod A} (f : V ⟶ V') (g : W ⟶ W'),
    p V W ≫ (f ⊗ₘ g).hom.hom = (f.hom.hom ⊗ₘ g.hom.hom) ≫ p V' W'
  /-- The associator comes from the one of `C`. -/
  associator : ∀ U V W, p U V ▷ W.obj.X ≫ p (U ⊗ V) W ≫ (α_ U V W).hom.hom.hom =
    (α_ U.obj.X V.obj.X W.obj.X).hom ≫ U.obj.X ◁ p V W ≫ p U (V ⊗ W)
  /-- The unit object is `A` with its multiplication. -/
  smul_unit : A ◁ u.hom ≫ ModObj.smul (M := A) (X := (𝟙_ (CategoryTheory.LocalMod A)).obj.X) =
    μ[A] ≫ u.hom
  /-- The left unitor is the action. -/
  leftUnitor : ∀ V, u.hom ▷ V.obj.X ≫ p (𝟙_ _) V ≫ (λ_ V).hom.hom.hom =
    ModObj.smul (M := A) (X := V.obj.X)
  /-- The braiding comes from the one of `C`. -/
  braiding : ∀ V W, p V W ≫ (β_ V W).hom.hom.hom = (β_ V.obj.X W.obj.X).hom ≫ p W V

variable {A} in
omit [IsCommMonObj A] in
/-- The right action after the braiding is the left action. -/
theorem braiding_rightAct (V : CategoryTheory.LocalMod A) :
    (β_ A V.obj.X).hom ≫ rightAct V.obj = ModObj.smul (M := A) (X := V.obj.X) :=
  Iso.hom_inv_id_assoc _ _

variable {A} in
omit [IsCommMonObj A] in
/-- The action on the first factor in terms of the right action. -/
theorem actFirst_eq (V W : CategoryTheory.LocalMod A) : actFirst V W =
    ((α_ A V.obj.X W.obj.X).inv ≫ (β_ A V.obj.X).hom ▷ W.obj.X) ≫ rightAct V.obj ▷ W.obj.X := by
  rw [Category.assoc, ← comp_whiskerRight, braiding_rightAct]
  rfl

variable {A} in
omit [IsCommMonObj A] in
/-- The action on the second factor in terms of the right action. -/
theorem actSecond_eq (V W : CategoryTheory.LocalMod A) : actSecond V W =
    ((α_ A V.obj.X W.obj.X).inv ≫ (β_ A V.obj.X).hom ▷ W.obj.X) ≫
      (α_ V.obj.X A W.obj.X).hom ≫ V.obj.X ◁ ((β_ A W.obj.X).hom ≫ rightAct W.obj) := by
  rw [Category.assoc, braiding_rightAct]
  rfl

omit [MonoidalCategory C] [BraidedCategory C] in
/-- A composite of five maps, from composites of parts of it. -/
theorem comp_eq {P Q R S T U : C} {f : P ⟶ Q} {g : Q ⟶ R} {h : R ⟶ S} {i : S ⟶ T} {j : T ⟶ U}
    {g' : Q ⟶ S} {i' : P ⟶ T} {j' : P ⟶ U} (h1 : g ≫ h = g') (h2 : f ≫ g' ≫ i = i')
    (h3 : i' ≫ j = j') : f ≫ g ≫ h ≫ i ≫ j = j' := by
  rw [← h3, ← h2, ← h1]
  simp only [Category.assoc]

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The monoidal category of local left modules. -/
@[instance_reducible]
def monoidal : MonoidalCategory (CategoryTheory.LocalMod A) :=
  inferInstanceAs (MonoidalCategory (Monoidal.Transported (equivalence A)))

/-- The braiding of local left modules. -/
@[instance_reducible]
def braided : letI := monoidal A; BraidedCategory (CategoryTheory.LocalMod A) :=
  inferInstanceAs (BraidedCategory (Monoidal.Transported (equivalence A)))

attribute [local instance] monoidal braided

/-- The functor from left to right modules is braided. -/
@[instance_reducible]
def toRightBraided : (toRightFunctor A).Braided :=
  inferInstanceAs (Monoidal.equivalenceTransported (equivalence A)).inverse.Braided

/-- The projection to the tensor product over `A`. -/
def proj (V W : CategoryTheory.LocalMod A) : V.obj.X ⊗ W.obj.X ⟶ (V ⊗ W).obj.X :=
  LocalMod.tensorπ (toRight V) (toRight W)

/-- Both actions of `A` agree in the tensor product. -/
theorem proj_condition (V W : CategoryTheory.LocalMod A) :
    actFirst V W ≫ proj A V W = actSecond V W ≫ proj A V W := by
  rw [actFirst_eq, actSecond_eq, Category.assoc, Category.assoc _ _ (proj A V W)]
  exact congrArg (((α_ A V.obj.X W.obj.X).inv ≫ (β_ A V.obj.X).hom ▷ W.obj.X) ≫ ·)
    ((LocalMod.tensorπ_condition (toRight V) (toRight W)).trans (Category.assoc _ _ _).symm)

/-- The tensor product is the coequalizer of the two actions. -/
theorem proj_isCoequalizer (V W : CategoryTheory.LocalMod A) :
    Nonempty (IsColimit (Cofork.ofπ (proj A V W) (proj_condition A V W))) := by
  have h := isCoequalizerEpiComp (coequalizerIsCoequalizer (rightAct V.obj ▷ W.obj.X)
    ((α_ V.obj.X A W.obj.X).hom ≫ V.obj.X ◁ (toRight W).toBimod.actLeft))
    ((α_ A V.obj.X W.obj.X).inv ≫ (β_ A V.obj.X).hom ▷ W.obj.X)
  generalize_proofs w
  revert w
  rw [actFirst_eq, actSecond_eq]
  exact fun w => ⟨h⟩

/-- The action on the tensor product. -/
theorem proj_smul (V W : CategoryTheory.LocalMod A) :
    A ◁ proj A V W ≫ ModObj.smul (M := A) (X := (V ⊗ W).obj.X) = actFirst V W ≫ proj A V W := by
  have h : proj A V W ▷ A ≫ rightAct (V ⊗ W).obj =
      (α_ V.obj.X W.obj.X A).hom ≫ V.obj.X ◁ rightAct W.obj ≫ proj A V W := by
    have h1 : rightAct (V ⊗ W).obj = (toRight V ⊗ toRight W).act := rightAct_toLeft A _
    rw [h1]
    exact LocalMod.tensorπ_act (toRight V) (toRight W)
  rw [proj_condition, ← braiding_rightAct, BraidedCategory.braiding_naturality_right_assoc, h,
    actSecond, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← braiding_rightAct,
    MonoidalCategory.whiskerLeft_comp]

/-- The associator. -/
theorem proj_associator (U V W : CategoryTheory.LocalMod A) :
    proj A U V ▷ W.obj.X ≫ proj A (U ⊗ V) W ≫ (α_ U V W).hom.hom.hom =
      (α_ U.obj.X V.obj.X W.obj.X).hom ≫ U.obj.X ◁ proj A V W ≫ proj A U (V ⊗ W) := by
  let M := toRight U
  let N := toRight V
  let K := toRight W
  have h1 : proj A (U ⊗ V) W ≫ ((equivalence A).unitIso.inv.app (M ⊗ N) ▷ K).1 =
      LocalMod.tensorπ (M ⊗ N) K :=
    (LocalMod.tensorπ_whiskerRight ((equivalence A).unitIso.inv.app (M ⊗ N)) K).trans <|
      (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)
  have h2 : LocalMod.tensorπ M (N ⊗ K) ≫ (M ◁ (equivalence A).unitIso.hom.app (N ⊗ K)).1 =
      proj A U (V ⊗ W) :=
    (LocalMod.tensorπ_whiskerLeft M ((equivalence A).unitIso.hom.app (N ⊗ K))).trans <|
      (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)
  refine comp_eq (f := proj A U V ▷ W.obj.X) h1 (LocalMod.tensorπ_associator M N K) ?_
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
    (congrArg (fun f => (α_ U.obj.X V.obj.X W.obj.X).hom ≫ U.obj.X ◁ proj A V W ≫ f) h2)

/-- The left unitor. -/
theorem proj_leftUnitor (V : CategoryTheory.LocalMod A) :
    𝟙 A ▷ V.obj.X ≫ proj A (𝟙_ _) V ≫ (λ_ V).hom.hom.hom =
      ModObj.smul (M := A) (X := V.obj.X) := by
  let M := toRight V
  have h1 : proj A (𝟙_ _) V ≫ ((equivalence A).unitIso.inv.app (𝟙_ _) ▷ M).1 =
      LocalMod.tensorπ (𝟙_ _) M :=
    (LocalMod.tensorπ_whiskerRight ((equivalence A).unitIso.inv.app (𝟙_ _)) M).trans <|
      (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)
  have h2 : 𝟙 A ▷ V.obj.X ≫ LocalMod.tensorπ (𝟙_ _) M ≫ (λ_ M).hom.1 =
      ModObj.smul (M := A) (X := V.obj.X) :=
    (congrArg (· ≫ _) (id_whiskerRight _ _)).trans <| (Category.id_comp _).trans <|
      (LocalMod.tensorπ_leftUnitor M).trans (braiding_rightAct V)
  have h3 : (λ_ V).hom.hom.hom = (((equivalence A).unitIso.inv.app (𝟙_ _) ▷ M).1 ≫
      (λ_ M).hom.1) ≫ 𝟙 V.obj.X := rfl
  exact (congrArg (fun f => 𝟙 A ▷ V.obj.X ≫ proj A (𝟙_ _) V ≫ f)
    (h3.trans (Category.assoc _ _ _))).trans (comp_eq h1 h2 (Category.comp_id _))

/-- The structure taken over from right modules is that of Kirillov and Ostrik. -/
theorem isRepZero : IsRepZero A (proj A) (Iso.refl A) where
  condition := proj_condition A
  isCoequalizer := proj_isCoequalizer A
  smul_tensor := proj_smul A
  tensorHom f g :=
    LocalMod.tensorπ_tensorHom ((toRightFunctor A).map f) ((toRightFunctor A).map g)
  associator := proj_associator A
  smul_unit := by
    have h : A ◁ 𝟙 A ≫ (β_ A A).hom ≫ μ[A] = μ[A] ≫ 𝟙 A := by simp
    exact h
  leftUnitor := proj_leftUnitor A
  braiding V W := LocalMod.tensorπ_braiding (toRight V) (toRight W)

end Links5.LeftModules

namespace Published5.LocalModules

open Links5.LeftModules

/-- **The library's ribbon category of local modules is that of Kirillov and Ostrik.**  Theirs
consists of the local left modules over `A`, with the tensor product over `A` and the braiding of
`C`.  There is a braided equivalence `F` from it to the library's category of right modules, which
turns the twists `θ_V` of `C` into the library's twist and respects linear combinations. -/
theorem exists_isRepZero {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    {θ : 𝟭 C ≅ 𝟭 C} {A : C} [MonObj A] [IsCommMonObj A]
    (h : IsRigidAlgebra k θ A) (hA : θ.hom.app A = 𝟙 A) :
    ∃ (_ : MonoidalCategory (CategoryTheory.LocalMod A))
      (_ : BraidedCategory (CategoryTheory.LocalMod A))
      (p : ∀ V W : CategoryTheory.LocalMod A, V.obj.X ⊗ W.obj.X ⟶ (V ⊗ W).obj.X)
      (u : A ≅ (𝟙_ (CategoryTheory.LocalMod A)).obj.X)
      (F : CategoryTheory.LocalMod A ⥤ (ribbonCategory h hA).Obj) (_ : F.Braided),
      IsRepZero A p u ∧ F.IsEquivalence ∧
      (∀ V : CategoryTheory.LocalMod A, ∃ t : V ⟶ V, t.hom.hom = θ.hom.app V.obj.X ∧
        F.map t = (ribbonCategory h hA).twist.hom.app (F.obj V)) ∧
      ∀ (V W : CategoryTheory.LocalMod A) (f g : V ⟶ W) (c : k),
        ∃ s : V ⟶ W, s.hom.hom = f.hom.hom + c • g.hom.hom ∧
          F.map s = F.map f + c • F.map g :=
  ⟨monoidal A, braided A, proj A, Iso.refl A, toRightFunctor A, toRightBraided A,
    isRepZero A, inferInstanceAs (equivalence A).inverse.IsEquivalence,
    fun V => ⟨leftHom (θ.hom.app V.obj.X) (LocalMod.act_comp_twist_app h.1.1 hA (toRight V)),
      rfl, rfl⟩,
    fun _ _ f g c => ⟨leftHom (f.hom.hom + c • g.hom.hom)
      ((toRightFunctor A).map f + c • (toRightFunctor A).map g).2, rfl, rfl⟩⟩

end Published5.LocalModules
