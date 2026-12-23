/-
Schauenburg's theorem: local modules are the Drinfeld centre of the category of modules.
-/
import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.Lemmas.Published5.CentralFree
import Canon.Lemmas.Published5.LocalCentre

/-!
# The Drinfeld centre of the category of modules

Let `A` be a commutative algebra of the Drinfeld centre of a monoidal category `D`.  The functor
`Published5.CentralMod.localCentre A` from the local `A`-modules to the Drinfeld centre of the
category of right modules is an equivalence (P. Schauenburg).  A half-braiding of a right module `M`
with the free modules `X ⊗ F(A)` is a half-braiding of the underlying object of `M` in `D`, as
`M ⊗_A (X ⊗ F(A))` and `(X ⊗ F(A)) ⊗_A M` are `M ⊗ X` and `X ⊗ M`.

## Main result

* `Published5.CentralMod.isEquivalence_localCentre`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj Limits TensorCat DrinfeldCenter
open scoped CategoryTheory.Obj

namespace Published5.CentralMod

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
variable {A : DrinfeldCenter D} [MonObj A]

/-- The right module over the underlying algebra of a module. -/
def toRight (V : CentralMod A) : RightMod ((forget D).obj A) :=
  ⟨V.X, V.act, V.toBimod.actRight_one, V.toBimod.right_assoc⟩

/-- The isomorphism of `D` underlying an isomorphism of modules. -/
def isoX {M N : CentralMod A} (e : M ≅ N) : M.X ≅ N.X where
  hom := val e.hom
  inv := val e.inv
  hom_inv_id := congrArg val e.hom_inv_id
  inv_hom_id := congrArg val e.inv_hom_id

variable [IsCommMonObj A]

/-- The map of modules from a free module that extends a morphism of the generating object. -/
noncomputable def freeDesc (V : CentralMod A) {X : D} (g : X ⟶ V.X) : free A X ⟶ V :=
  homMk (RightMod.freeDesc V.toRight g).1 (RightMod.freeDesc V.toRight g).2

/-- The map `freeDesc` extends the given morphism. -/
@[reassoc]
theorem unitFree_freeDesc (V : CentralMod A) {X : D} (g : X ⟶ V.X) :
    unitFree A X ≫ val (freeDesc V g) = g :=
  RightMod.unit_whiskerRight_act V.toRight g

variable [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The morphism `rightGen` followed by a map out of the free module. -/
@[reassoc]
theorem rightGen_whiskerLeft (M : CentralMod A) {X : D} {V : CentralMod A} (f : free A X ⟶ V) :
    rightGen M X ≫ val (M ◁ f) = M.X ◁ (unitFree A X ≫ val f) ≫ tensorπ M V := by
  rw [rightGen, Category.assoc, tensorπ_whiskerLeft, whiskerLeft_comp, Category.assoc]

/-- The morphism `leftGen` followed by a map out of the free module. -/
@[reassoc]
theorem leftGen_whiskerRight {X : D} {V : CentralMod A} (f : free A X ⟶ V) (M : CentralMod A) :
    leftGen X M ≫ val (f ▷ M) = (unitFree A X ≫ val f) ▷ M.X ≫ tensorπ V M := by
  rw [leftGen, Category.assoc, tensorπ_whiskerRight, comp_whiskerRight, Category.assoc]

/-! ### The functor is full -/

/-- The half-braiding of a local module with a free module, on the generating object. -/
theorem rightGen_halfBraidingIso (M : LocalMod A) (X : D) :
    rightGen (ofLocal M) X ≫ val (halfBraidingIso M (free A X)).hom =
      (localβ M X).hom ≫ leftGen X (ofLocal M) := by
  rw [rightGen, Category.assoc, tensorπ_halfBraidingIso, reassoc_of% localβ_naturality, leftGen]

/-- The morphism `rightGen` is natural in the module. -/
@[reassoc]
theorem whiskerRight_rightGen {M N : CentralMod A} (f : M ⟶ N) (X : D) :
    val f ▷ X ≫ rightGen N X = rightGen M X ≫ val (f ▷ free A X) := by
  rw [rightGen, rightGen, Category.assoc, tensorπ_whiskerRight, whisker_exchange_assoc]

/-- The morphism `leftGen` is natural in the module. -/
@[reassoc]
theorem whiskerLeft_leftGen (X : D) {M N : CentralMod A} (f : M ⟶ N) :
    X ◁ val f ≫ leftGen X N = leftGen X M ≫ val (free A X ◁ f) := by
  rw [leftGen, leftGen, Category.assoc, tensorπ_whiskerLeft, whisker_exchange_assoc]

/-- A map of modules that commutes with the half-braidings over `A` commutes with those of `D`. -/
theorem whiskerRight_localβ {M N : LocalMod A} (f : ofLocal M ⟶ ofLocal N)
    (hf : ∀ V : CentralMod A,
      f ▷ V ≫ (halfBraidingIso N V).hom = (halfBraidingIso M V).hom ≫ V ◁ f) (X : D) :
    val f ▷ X ≫ (localβ N X).hom = (localβ M X).hom ≫ X ◁ val f := by
  have h : val (f ▷ free A X) ≫ val (halfBraidingIso N (free A X)).hom =
      val (halfBraidingIso M (free A X)).hom ≫ val (free A X ◁ f) := congrArg val (hf (free A X))
  rw [← cancel_mono (leftGen X (ofLocal N)), Category.assoc, Category.assoc,
    ← rightGen_halfBraidingIso, whiskerRight_rightGen_assoc, h, whiskerLeft_leftGen,
    reassoc_of% rightGen_halfBraidingIso]

/-- The functor from local modules to the centre is full. -/
theorem full_localCentre : (localCentre A).Full where
  map_surjective f :=
    ⟨⟨DrinfeldCenter.homMk (val f.f) (whiskerRight_localβ f.f f.comm),
      DrinfeldCenter.hom_ext (act_val f.f)⟩, Center.ext _ _ (hom_ext rfl)⟩

/-- The functor from local modules to the centre is faithful. -/
theorem faithful_localCentre : (localCentre A).Faithful where
  map_injective h := Subtype.ext (DrinfeldCenter.hom_ext (congrArg val (congrArg Center.Hom.f h)))

/-! ### The functor is essentially surjective -/

section EssSurj

variable {M : CentralMod A} (b : HalfBraiding M)

/-- The half-braiding in `D` of the object underlying `M` that a half-braiding of `M` with the free
modules gives. -/
noncomputable def freeβ (X : D) : M.X ⊗ X ≅ X ⊗ M.X :=
  asIso (rightGen M X) ≪≫ isoX (b.β (free A X)) ≪≫ (asIso (leftGen X M)).symm

/-- The half-braiding `freeβ` is the given one, read on `M ⊗ X` and `X ⊗ M`. -/
@[reassoc]
theorem freeβ_leftGen (X : D) :
    (freeβ b X).hom ≫ leftGen X M = rightGen M X ≫ val (b.β (free A X)).hom := by
  simp [freeβ, isoX]

/-- The half-braiding `freeβ` is natural. -/
theorem freeβ_naturality {X Y : D} (f : X ⟶ Y) :
    M.X ◁ f ≫ (freeβ b Y).hom = (freeβ b X).hom ≫ f ▷ M.X := by
  let F : free A X ⟶ free A Y := freeDesc (free A Y) (f ≫ unitFree A Y)
  have hF : unitFree A X ≫ val F = f ≫ unitFree A Y := unitFree_freeDesc _ _
  have h : val (M ◁ F) ≫ val (b.β (free A Y)).hom = val (b.β (free A X)).hom ≫ val (F ▷ M) :=
    congrArg val (b.naturality F)
  have hr : M.X ◁ f ≫ rightGen M Y = rightGen M X ≫ val (M ◁ F) := by
    rw [rightGen_whiskerLeft, hF, whiskerLeft_comp, Category.assoc, rightGen]
  have hl : f ▷ M.X ≫ leftGen Y M = leftGen X M ≫ val (F ▷ M) := by
    rw [leftGen_whiskerRight, hF, comp_whiskerRight, Category.assoc, leftGen]
  rw [← cancel_mono (leftGen Y M), Category.assoc, Category.assoc, freeβ_leftGen,
    reassoc_of% hr, h, hl, freeβ_leftGen_assoc]

/-- The half-braiding `freeβ` induces the given half-braiding of `M`. -/
@[reassoc]
theorem tensorπ_β (V : CentralMod A) :
    tensorπ M V ≫ val (b.β V).hom = (freeβ b V.X).hom ≫ tensorπ V M := by
  let a : free A V.X ⟶ V := freeDesc V (𝟙 V.X)
  have ha : unitFree A V.X ≫ val a = 𝟙 V.X := unitFree_freeDesc _ _
  have h : val (M ◁ a) ≫ val (b.β V).hom = val (b.β (free A V.X)).hom ≫ val (a ▷ M) :=
    congrArg val (b.naturality a)
  have hr : tensorπ M V = rightGen M V.X ≫ val (M ◁ a) := by
    rw [rightGen_whiskerLeft, ha, whiskerLeft_id, Category.id_comp]
  have hl : tensorπ V M = leftGen V.X M ≫ val (a ▷ M) := by
    rw [leftGen_whiskerRight, ha, id_whiskerRight, Category.id_comp]
  rw [hr, hl, Category.assoc, h, freeβ_leftGen_assoc]

/-- The action on `M` is compatible with the half-braiding `freeβ`. -/
theorem act_freeβ (X : D) :
    M.act ▷ X ≫ (freeβ b X).hom =
      (α_ _ _ _).hom ≫ M.X ◁ (halfBraiding A X).hom ≫ (α_ _ _ _).inv ≫
        (freeβ b X).hom ▷ (forget D).obj A ≫ (α_ _ _ _).hom ≫ X ◁ M.act := by
  have h : val (b.β (free A X)).hom ▷ (forget D).obj A ≫ (free A X ⊗ M).act =
      (M ⊗ free A X).act ≫ val (b.β (free A X)).hom := (act_val (b.β (free A X)).hom).symm
  have h' : (freeβ b X).hom ▷ (forget D).obj A ≫ (α_ _ _ _).hom ≫ X ◁ M.act ≫ leftGen X M =
      (α_ _ _ _).hom ≫ M.X ◁ (halfBraiding A X).inv ≫ (α_ _ _ _).inv ≫ M.act ▷ X ≫
        (freeβ b X).hom ≫ leftGen X M := by
    rw [← leftGen_act, ← comp_whiskerRight_assoc, freeβ_leftGen, comp_whiskerRight, Category.assoc,
      h, reassoc_of% rightGen_act]
  rw [← cancel_mono (leftGen X M)]
  simp only [Category.assoc]
  rw [h']
  simp

/-- The half-braiding with the algebra does not change the action. -/
theorem freeβ_local :
    (freeβ b ((forget D).obj A)).hom ≫ (halfBraiding A M.X).hom ≫ M.act = M.act := by
  have h : tensorπ M (𝟙_ (CentralMod A)) ≫ val (b.β (𝟙_ (CentralMod A))).hom ≫ val (λ_ M).hom =
      M.act := by
    rw [← comp_val, b.β_tensorUnit_hom_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      tensorπ_rightUnitor]
  have h' := tensorπ_β_assoc b (𝟙_ (CentralMod A)) (val (λ_ M).hom)
  rw [tensorπ_leftUnitor] at h'
  exact h'.symm.trans h

/-- Moving `M` past two tensor factors of `D`, read in `(V ⊗_A W) ⊗_A M`. -/
theorem whiskerLeft_tensorπ_freeβ (V W : CentralMod A) :
    M.X ◁ tensorπ V W ≫ (freeβ b (V ⊗ W).X).hom ≫ tensorπ (V ⊗ W) M =
      (α_ _ _ _).inv ≫ (freeβ b V.X).hom ▷ W.X ≫ (α_ _ _ _).hom ≫ V.X ◁ (freeβ b W.X).hom ≫
        (α_ _ _ _).inv ≫ tensorπ V W ▷ M.X ≫ tensorπ (V ⊗ W) M := by
  have h : val (b.β (V ⊗ W)).hom = val (α_ M V W).inv ≫ val ((b.β V).hom ▷ W) ≫
      val (α_ V M W).hom ≫ val (V ◁ (b.β W).hom) ≫ val (α_ V W M).inv :=
    congrArg val (b.monoidal V W)
  rw [← tensorπ_β, h, tensorπ_associator_inv_assoc, tensorπ_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, tensorπ_β, comp_whiskerRight_assoc, tensorπ_associator_assoc,
    tensorπ_whiskerLeft_assoc, ← whiskerLeft_comp_assoc, tensorπ_β, whiskerLeft_comp_assoc,
    tensorπ_associator_inv]

/-- The morphism from `(X ⊗ Y) ⊗ M` to the tensor product over `F(A)` of the free modules on `X` and
`Y` and of `M`. -/
noncomputable def leftGen₂ (X Y : D) (M : CentralMod A) :
    (X ⊗ Y) ⊗ M.X ⟶ ((free A X ⊗ free A Y) ⊗ M).X :=
  ((unitFree A X ⊗ₘ unitFree A Y) ≫ tensorπ (free A X) (free A Y)) ▷ M.X ≫
    tensorπ (free A X ⊗ free A Y) M

instance mono_leftGen₂ (X Y : D) (M : CentralMod A) : Mono (leftGen₂ X Y M) := by
  have h : leftGen₂ X Y M ≫ val (α_ (free A X) (free A Y) M).hom =
      (α_ X Y M.X).hom ≫ X ◁ leftGen Y M ≫ leftGen X (free A Y ⊗ M) := by
    rw [leftGen₂, comp_whiskerRight, Category.assoc, Category.assoc, tensorπ_associator,
      MonoidalCategory.tensorHom_def', comp_whiskerRight, Category.assoc,
      associator_naturality_left_assoc, associator_naturality_middle_assoc,
      ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, leftGen, leftGen]
  have : Mono (leftGen₂ X Y M ≫ val (α_ (free A X) (free A Y) M).hom) := by
    rw [h]
    infer_instance
  exact mono_of_mono _ (val (α_ (free A X) (free A Y) M).hom)

/-- Moving `M` past two factors, one after the other. -/
noncomputable def freeβ₂ (X Y : D) : M.X ⊗ X ⊗ Y ⟶ (X ⊗ Y) ⊗ M.X :=
  (α_ _ _ _).inv ≫ (freeβ b X).hom ▷ Y ≫ (α_ _ _ _).hom ≫ X ◁ (freeβ b Y).hom ≫ (α_ _ _ _).inv

/-- Moving `M` past two factors is natural in the factors. -/
theorem freeβ₂_naturality {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    M.X ◁ (f ⊗ₘ g) ≫ freeβ₂ b X' Y' = freeβ₂ b X Y ≫ (f ⊗ₘ g) ▷ M.X := by
  have hf : M.X ◁ (f ▷ Y) ≫ freeβ₂ b X' Y = freeβ₂ b X Y ≫ (f ▷ Y) ▷ M.X := by
    simp only [freeβ₂, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, freeβ_naturality,
      comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left]
  have hg : M.X ◁ (X' ◁ g) ≫ freeβ₂ b X' Y' = freeβ₂ b X' Y ≫ (X' ◁ g) ▷ M.X := by
    simp only [freeβ₂, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, freeβ_naturality,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle]
  rw [MonoidalCategory.tensorHom_def, whiskerLeft_comp, Category.assoc, hg, reassoc_of% hf,
    comp_whiskerRight]

/-- Moving `M` past a tensor product is moving it past the factors. -/
theorem freeβ_tensor (X Y : D) : (freeβ b (X ⊗ Y)).hom = freeβ₂ b X Y := by
  rw [← cancel_mono (leftGen₂ X Y M), leftGen₂, ← reassoc_of% freeβ_naturality, whiskerLeft_comp,
    Category.assoc, whiskerLeft_tensorπ_freeβ, comp_whiskerRight, Category.assoc,
    ← reassoc_of% freeβ₂_naturality]
  simp only [freeβ₂, Category.assoc]

/-- The object of `Z(D)` underlying `M`, with the half-braiding `freeβ`. -/
noncomputable def freeObj : DrinfeldCenter D :=
  DrinfeldCenter.mk M.X
    { β := freeβ b
      monoidal := freeβ_tensor b
      naturality := freeβ_naturality b }

/-- The local module of the centre underlying `M`. -/
noncomputable def localOf : LocalMod A where
  X := freeObj b
  act := DrinfeldCenter.homMk (X := freeObj b ⊗ A) (Y := freeObj b) M.act fun X => by
    have h : M.act ▷ X ≫ (freeβ b X).hom = ((α_ _ _ _).hom ≫ M.X ◁ (halfBraiding A X).hom ≫
        (α_ _ _ _).inv ≫ (freeβ b X).hom ▷ (forget D).obj A ≫ (α_ _ _ _).hom) ≫ X ◁ M.act := by
      rw [act_freeβ]
      simp only [Category.assoc]
    exact h
  act_one := by
    have h : M.X ◁ (forget D).map η[A] ≫ M.act = (ρ_ M.X).hom := by
      rw [← one_forget]
      exact M.toBimod.actRight_one
    exact DrinfeldCenter.hom_ext h
  act_mul := by
    have h : (α_ _ _ _).hom ≫ M.X ◁ (forget D).map μ[A] ≫ M.act =
        M.act ▷ (forget D).obj A ≫ M.act := by
      rw [← mul_forget]
      exact (act_act M).symm
    rw [Iso.eq_inv_comp]
    exact DrinfeldCenter.hom_ext h
  act_local := DrinfeldCenter.hom_ext (freeβ_local b)

/-- The right module underlying `localOf b` is `M`. -/
noncomputable def localOfIso : ofLocal (localOf b) ≅ M :=
  isoMk (Iso.refl M.X) ((Category.comp_id _).trans
    ((congrArg (· ≫ M.act) (id_whiskerRight M.X ((forget D).obj A))).trans
      (Category.id_comp M.act)).symm)

/-- The half-braiding of `localOf b` over `A` is the given half-braiding of `M`. -/
theorem localOfIso_halfBraiding (V : CentralMod A) :
    (localOfIso b).hom ▷ V ≫ (b.β V).hom =
      (halfBraidingIso (localOf b) V).hom ≫ V ◁ (localOfIso b).hom := by
  have h : tensorπ V (ofLocal (localOf b)) ≫ val (V ◁ (localOfIso b).hom) = tensorπ V M :=
    (tensorπ_whiskerLeft V (localOfIso b).hom).trans
      ((congrArg (· ≫ tensorπ V M) (whiskerLeft_id V.X M.X)).trans (Category.id_comp _))
  refine hom_ext ((cancel_epi (tensorπ (ofLocal (localOf b)) V)).1 ?_)
  refine (tensorπ_whiskerRight_assoc (localOfIso b).hom V _).trans
    (((congrArg (· ≫ _) (id_whiskerRight M.X V.X)).trans (Category.id_comp _)).trans ?_)
  refine (tensorπ_β b V).trans (Eq.trans ?_ (tensorπ_halfBraidingIso_assoc (localOf b) V _).symm)
  exact congrArg ((freeβ b V.X).hom ≫ ·) h.symm

end EssSurj

/-- The functor from local modules to the centre is essentially surjective. -/
theorem essSurj_localCentre : (localCentre A).EssSurj where
  mem_essImage W :=
    ⟨localOf W.2, ⟨@Center.isoMk _ _ _ ((localCentre A).obj (localOf W.2)) W
      ⟨(localOfIso W.2).hom, localOfIso_halfBraiding W.2⟩ (Iso.isIso_hom _)⟩⟩

/-- **Schauenburg's theorem**: the local modules over a commutative algebra `A` of the Drinfeld
centre of `D` are the Drinfeld centre of the category of right modules over `A` in `D`. -/
theorem isEquivalence_localCentre : (localCentre A).IsEquivalence where
  faithful := faithful_localCentre
  full := full_localCentre
  essSurj := essSurj_localCentre

end Published5.CentralMod
