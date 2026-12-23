/-
The half-braidings of local modules over a commutative algebra of the Drinfeld centre.
-/
import Canon.Lemmas.Published5.CentralModule
import Canon.Lemmas.TensorCat.DrinfeldCenterColimit

/-!
# Local modules over a commutative algebra of the Drinfeld centre

Let `A` be a commutative algebra of the Drinfeld centre of a monoidal category `D`.  A local
`A`-module `M` of the centre has an underlying right module `F(M)` over `F(A)`, an object of
`Published5.CentralMod A`.  The half-braiding `F(M) ⊗ V ≅ V ⊗ F(M)` of `M` at a right module `V`
descends to an isomorphism `F(M) ⊗_A V ≅ V ⊗_A F(M)`, and these isomorphisms are a half-braiding of
`F(M)`.  They are compatible with maps of local modules, with the tensor product over `A` and with
the braiding of local modules.

## Main definitions

* `Published5.CentralMod.forgetLocal`: the functor `M ↦ F(M)`.
* `Published5.CentralMod.localHalfBraiding M`: the half-braiding of `F(M)`.
* `Published5.CentralMod.localCentre`: the functor from local modules to the Drinfeld centre of
  `Published5.CentralMod A`, a braided functor.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj Limits TensorCat DrinfeldCenter
open scoped CategoryTheory.Obj

namespace Published5.CentralMod

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
variable {A : DrinfeldCenter D} [MonObj A]

/-! ### The underlying right module -/

/-- The unit of the underlying algebra. -/
theorem one_forget : η[(forget D).obj A] = (forget D).map η[A] :=
  Category.id_comp _

/-- The multiplication of the underlying algebra. -/
theorem mul_forget : μ[(forget D).obj A] = (forget D).map μ[A] :=
  Category.id_comp _

/-- Acting by a product on a local module is acting twice. -/
theorem associator_act_mul (M : LocalMod A) :
    (α_ M.X A A).hom ≫ M.X ◁ μ[A] ≫ M.act = M.act ▷ A ≫ M.act := by
  rw [M.act_mul, Iso.hom_inv_id_assoc]

/-- The right module over the underlying algebra that underlies a local module of the centre. -/
noncomputable def toRightMod (M : LocalMod A) : RightMod ((forget D).obj A) where
  X := (forget D).obj M.X
  act := (forget D).map M.act
  act_one := by
    rw [one_forget]
    exact congrArg (forget D).map M.act_one
  act_mul := by
    rw [mul_forget, Iso.eq_inv_comp]
    exact congrArg (forget D).map (associator_act_mul M)

variable [IsCommMonObj A]

/-- The right module of `D` underlying a local module of the centre. -/
noncomputable def ofLocal (M : LocalMod A) : CentralMod A :=
  ofRightMod (toRightMod M)

/-- The forgetful functor from the local modules of the centre to the right modules of `D`. -/
noncomputable def forgetLocal : LocalMod A ⥤ CentralMod A where
  obj := ofLocal
  map {M N} f := homMk (M := ofLocal M) (N := ofLocal N) ((forget D).map f.1)
    (congrArg (forget D).map f.2)

/-! ### The half-braiding of a local module in `D` -/

/-- The half-braiding of a local module of the centre, on its underlying object. -/
noncomputable def localβ (M : LocalMod A) (V : D) : (ofLocal M).X ⊗ V ≅ V ⊗ (ofLocal M).X :=
  halfBraiding M.X V

/-- Locality: the half-braidings of `M` and `A` do not change the action. -/
theorem localβ_act (M : LocalMod A) :
    (localβ M ((forget D).obj A)).hom ≫ (halfBraiding A (ofLocal M).X).hom ≫ (ofLocal M).act =
      (ofLocal M).act :=
  congrArg (forget D).map M.act_local

/-- The half-braiding is natural. -/
theorem localβ_naturality (M : LocalMod A) {V W : D} (f : V ⟶ W) :
    (ofLocal M).X ◁ f ≫ (localβ M W).hom = (localβ M V).hom ≫ f ▷ (ofLocal M).X :=
  halfBraiding_naturality M.X f

/-- The half-braiding at a tensor product. -/
theorem localβ_tensor (M : LocalMod A) (V W : D) :
    (localβ M (V ⊗ W)).hom = (α_ _ _ _).inv ≫ (localβ M V).hom ▷ W ≫ (α_ _ _ _).hom ≫
      V ◁ (localβ M W).hom ≫ (α_ _ _ _).inv :=
  halfBraiding_tensor M.X V W

/-- The action on a local module is a morphism of the centre. -/
theorem act_localβ (M : LocalMod A) (V : D) :
    (ofLocal M).act ▷ V ≫ (localβ M V).hom =
      (α_ _ _ _).hom ≫ (ofLocal M).X ◁ (halfBraiding A V).hom ≫ (α_ _ _ _).inv ≫
        (localβ M V).hom ▷ (forget D).obj A ≫ (α_ _ _ _).hom ≫ V ◁ (ofLocal M).act := by
  refine (halfBraiding_comm M.act V).trans ((congrArg (· ≫ V ◁ (forget D).map M.act)
    (halfBraiding_tensorObj M.X A V)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))

variable [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-! ### The half-braiding over the algebra -/

/-- The half-braiding of a local module, followed by the projection, does not see on which factor
the algebra acts. -/
theorem localβ_condition (M : LocalMod A) (V : CentralMod A) :
    (ofLocal M).act ▷ V.X ≫ (localβ M V.X).hom ≫ tensorπ V (ofLocal M) =
      (α_ (ofLocal M).X _ V.X).hom ≫ (ofLocal M).X ◁ ((halfBraiding A V.X).hom ≫ V.act) ≫
        (localβ M V.X).hom ≫ tensorπ V (ofLocal M) := by
  have hM : V.X ◁ (ofLocal M).act ≫ tensorπ V (ofLocal M) =
      V.X ◁ (localβ M ((forget D).obj A)).hom ≫ (α_ _ _ _).inv ≫
        V.act ▷ (ofLocal M).X ≫ tensorπ V (ofLocal M) := by
    rw [tensorπ_condition, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, localβ_act]
  rw [reassoc_of% act_localβ M V.X, hM, whiskerLeft_comp, Category.assoc,
    reassoc_of% localβ_naturality M V.act, localβ_tensor]
  simp only [Category.assoc]

/-- The inverse half-braiding of a local module, followed by the projection, does not see on which
factor the algebra acts. -/
theorem localβ_inv_condition (M : LocalMod A) (V : CentralMod A) :
    V.act ▷ (ofLocal M).X ≫ (localβ M V.X).inv ≫ tensorπ (ofLocal M) V =
      (α_ V.X _ (ofLocal M).X).hom ≫
        V.X ◁ ((halfBraiding A (ofLocal M).X).hom ≫ (ofLocal M).act) ≫
          (localβ M V.X).inv ≫ tensorπ (ofLocal M) V := by
  have hV : (ofLocal M).X ◁ V.act ≫ tensorπ (ofLocal M) V =
      (ofLocal M).X ◁ (halfBraiding A V.X).inv ≫ (α_ _ _ _).inv ≫
        (ofLocal M).act ▷ V.X ≫ tensorπ (ofLocal M) V := by
    rw [tensorπ_condition, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc]
  have hM : (localβ M V.X).hom ▷ (forget D).obj A ≫ (α_ _ _ _).hom ≫ V.X ◁ (ofLocal M).act ≫
      (localβ M V.X).inv = (α_ _ _ _).hom ≫ (ofLocal M).X ◁ (halfBraiding A V.X).inv ≫
        (α_ _ _ _).inv ≫ (ofLocal M).act ▷ V.X := by
    rw [← cancel_mono (localβ M V.X).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [act_localβ M V.X]
    simp
  rw [← cancel_epi (localβ M (V.X ⊗ (forget D).obj A)).hom,
    ← reassoc_of% localβ_naturality M V.act, Iso.hom_inv_id_assoc, hV, localβ_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, localβ_act, reassoc_of% hM, Iso.inv_hom_id_assoc]

/-- A morphism of tensor products over `A` induced by the half-braiding of a local module commutes
with the actions. -/
theorem localβ_hom_act (M : LocalMod A) (V : CentralMod A)
    {g : (ofLocal M ⊗ V).X ⟶ (V ⊗ ofLocal M).X}
    (hg : tensorπ (ofLocal M) V ≫ g = (localβ M V.X).hom ≫ tensorπ V (ofLocal M)) :
    (ofLocal M ⊗ V).act ≫ g = g ▷ (forget D).obj A ≫ (V ⊗ ofLocal M).act := by
  rw [← cancel_epi (tensorπ (ofLocal M) V ▷ (forget D).obj A), tensorπ_act_assoc, hg,
    ← comp_whiskerRight_assoc, hg, comp_whiskerRight, Category.assoc, tensorπ_act,
    reassoc_of% localβ_naturality M V.act, tensorπ_condition V (ofLocal M), localβ_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc, localβ_act]

/-- The isomorphism `F(M) ⊗_A V ≅ V ⊗_A F(M)` of right modules, for a local module `M` of the centre
and a right module `V`, that the half-braiding `F(M) ⊗ V ≅ V ⊗ F(M)` of `M` induces. -/
noncomputable def halfBraidingIso (M : LocalMod A) (V : CentralMod A) :
    ofLocal M ⊗ V ≅ V ⊗ ofLocal M :=
  isoMk
    { hom := tensorDesc ((localβ M V.X).hom ≫ tensorπ V (ofLocal M)) (localβ_condition M V)
      inv := tensorDesc ((localβ M V.X).inv ≫ tensorπ (ofLocal M) V) (localβ_inv_condition M V)
      hom_inv_id := by
        rw [← cancel_epi (tensorπ (ofLocal M) V), tensorπ_desc_assoc, Category.assoc, tensorπ_desc,
          Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi (tensorπ V (ofLocal M)), tensorπ_desc_assoc, Category.assoc, tensorπ_desc,
          Iso.inv_hom_id_assoc, Category.comp_id] }
    (localβ_hom_act M V (tensorπ_desc _ (localβ_condition M V)))

/-- The isomorphism `F(M) ⊗_A V ≅ V ⊗_A F(M)` is induced by the half-braiding of `M`. -/
@[reassoc]
theorem tensorπ_halfBraidingIso (M : LocalMod A) (V : CentralMod A) :
    tensorπ (ofLocal M) V ≫ val (halfBraidingIso M V).hom =
      (localβ M V.X).hom ≫ tensorπ V (ofLocal M) :=
  tensorπ_desc _ (localβ_condition M V)

/-- The half-braiding of the right module underlying a local module of the centre: the isomorphisms
`F(M) ⊗_A V ≅ V ⊗_A F(M)` that the half-braiding of `M` induces. -/
noncomputable def localHalfBraiding (M : LocalMod A) : HalfBraiding (ofLocal M) where
  β := halfBraidingIso M
  monoidal V W := by
    refine hom_ext ((cancel_epi (tensorπ (ofLocal M) (V ⊗ W))).1
      ((cancel_epi ((ofLocal M).X ◁ tensorπ V W)).1 ?_))
    simp only [comp_val]
    rw [tensorπ_halfBraidingIso, reassoc_of% localβ_naturality M (tensorπ V W),
      tensorπ_associator_inv_assoc, tensorπ_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      tensorπ_halfBraidingIso, comp_whiskerRight, Category.assoc, tensorπ_associator_assoc,
      tensorπ_whiskerLeft_assoc, ← whiskerLeft_comp_assoc, tensorπ_halfBraidingIso,
      whiskerLeft_comp, Category.assoc, tensorπ_associator_inv, localβ_tensor]
    simp only [Category.assoc]
  naturality {V W} f := by
    refine hom_ext ((cancel_epi (tensorπ (ofLocal M) V)).1 ?_)
    simp only [comp_val]
    rw [tensorπ_whiskerLeft_assoc, tensorπ_halfBraidingIso, reassoc_of% localβ_naturality M,
      tensorπ_halfBraidingIso_assoc, tensorπ_whiskerRight]

/-- A map of local modules commutes with the half-braidings. -/
theorem halfBraidingIso_naturality {M N : LocalMod A} (f : M ⟶ N) (V : CentralMod A) :
    forgetLocal.map f ▷ V ≫ (halfBraidingIso N V).hom =
      (halfBraidingIso M V).hom ≫ V ◁ forgetLocal.map f := by
  have h : val (forgetLocal.map f) ▷ V.X ≫ (localβ N V.X).hom =
      (localβ M V.X).hom ≫ V.X ◁ val (forgetLocal.map f) := halfBraiding_comm f.1 V.X
  refine hom_ext ((cancel_epi (tensorπ (ofLocal M) V)).1 ?_)
  refine (tensorπ_whiskerRight_assoc (forgetLocal.map f) V
    (val (halfBraidingIso N V).hom)).trans ?_
  refine (congrArg (_ ≫ ·) (tensorπ_halfBraidingIso N V)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ tensorπ V (ofLocal N)) h)).trans ?_
  refine Eq.trans ?_ (tensorπ_halfBraidingIso_assoc M V _).symm
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (tensorπ_whiskerLeft V (forgetLocal.map f)).symm)

variable (A) in
/-- The functor from the local `A`-modules of the centre to the Drinfeld centre of the category of
right modules: a local module `M` is sent to its underlying right module, with the half-braiding
that the half-braiding of `M` induces. -/
noncomputable def localCentre : LocalMod A ⥤ Center (CentralMod A) where
  obj M := ⟨ofLocal M, localHalfBraiding M⟩
  map f := ⟨forgetLocal.map f, halfBraidingIso_naturality f⟩

/-! ### The tensor product -/

/-- The inverse right unitor of a right module on its action. -/
theorem act_rightUnitor_inv (V : CentralMod A) :
    V.act ≫ val (ρ_ V).inv = tensorπ V (𝟙_ (CentralMod A)) := by
  have h : val (ρ_ V).hom ≫ val (ρ_ V).inv = 𝟙 _ := congrArg val (ρ_ V).hom_inv_id
  exact (congrArg (· ≫ val (ρ_ V).inv) (tensorπ_rightUnitor V).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.comp_id _)))

/-- The Drinfeld centre has coequalizers when `D` has coequalizers preserved by tensoring. -/
instance hasCoequalizers_drinfeldCenter : HasCoequalizers (DrinfeldCenter D) :=
  ⟨fun K => hasColimit_of_forget K⟩

variable [∀ X : DrinfeldCenter D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : DrinfeldCenter D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection onto the tensor product of two local modules, on the underlying objects. -/
noncomputable def localπ (M N : LocalMod A) :
    (ofLocal M).X ⊗ (ofLocal N).X ⟶ (ofLocal (M ⊗ N)).X :=
  (forget D).map (LocalMod.tensorπ M N)

/-- The half-braiding of a tensor product of local modules moves first the second factor across,
then the first. -/
theorem localπ_localβ (M N : LocalMod A) (V : D) :
    localπ M N ▷ V ≫ (localβ (M ⊗ N) V).hom =
      (α_ _ _ _).hom ≫ (ofLocal M).X ◁ (localβ N V).hom ≫ (α_ _ _ _).inv ≫
        (localβ M V).hom ▷ (ofLocal N).X ≫ (α_ _ _ _).hom ≫ V ◁ localπ M N := by
  refine (halfBraiding_comm (LocalMod.tensorπ M N) V).trans
    ((congrArg (· ≫ _) (halfBraiding_tensorObj M.X N.X V)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))

/-- The underlying object of a tensor product of local modules is the tensor product over `F(A)`:
the forgetful functor from the centre preserves coequalizers. -/
noncomputable def tensorIsoX (M N : LocalMod A) :
    (ofLocal M ⊗ ofLocal N).X ≅ (ofLocal (M ⊗ N)).X :=
  have : PreservesColimit (parallelPair (M.act ▷ N.X)
      ((α_ M.X A N.X).hom ≫ M.X ◁ N.toBimod.actLeft)) (forget D) := preservesColimit_forget _
  PreservesCoequalizer.iso (forget D) (M.act ▷ N.X) ((α_ M.X A N.X).hom ≫ M.X ◁ N.toBimod.actLeft)

/-- The isomorphism `tensorIsoX` is compatible with the projections. -/
theorem tensorπ_tensorIsoX (M N : LocalMod A) :
    tensorπ (ofLocal M) (ofLocal N) ≫ (tensorIsoX M N).hom = localπ M N :=
  ι_comp_coequalizerComparison (M.act ▷ N.X) ((α_ M.X A N.X).hom ≫ M.X ◁ N.toBimod.actLeft)
    (forget D)

/-- The isomorphism `tensorIsoX` commutes with the actions. -/
theorem tensorIsoX_act (M N : LocalMod A) :
    (ofLocal M ⊗ ofLocal N).act ≫ (tensorIsoX M N).hom =
      (tensorIsoX M N).hom ▷ (forget D).obj A ≫ (ofLocal (M ⊗ N)).act := by
  rw [← cancel_epi (tensorπ (ofLocal M) (ofLocal N) ▷ (forget D).obj A), tensorπ_act_assoc,
    tensorπ_tensorIsoX, ← comp_whiskerRight_assoc, tensorπ_tensorIsoX]
  exact (congrArg (forget D).map (LocalMod.tensorπ_act M N)).symm

/-- The right module underlying a tensor product of local modules of the centre is the tensor
product over `F(A)` of the underlying right modules. -/
noncomputable def tensorIso (M N : LocalMod A) : ofLocal M ⊗ ofLocal N ≅ ofLocal (M ⊗ N) :=
  isoMk (tensorIsoX M N) (tensorIsoX_act M N)

/-- The isomorphism `tensorIso` is compatible with the projections. -/
@[reassoc]
theorem tensorπ_tensorIso (M N : LocalMod A) :
    tensorπ (ofLocal M) (ofLocal N) ≫ val (tensorIso M N).hom = localπ M N :=
  tensorπ_tensorIsoX M N

/-- The isomorphism `tensorIso` commutes with the half-braidings. -/
theorem tensorIso_halfBraiding (M N : LocalMod A) (V : CentralMod A) :
    (tensorIso M N).hom ▷ V ≫ (halfBraidingIso (M ⊗ N) V).hom =
      ((α_ (ofLocal M) (ofLocal N) V).hom ≫ ofLocal M ◁ (halfBraidingIso N V).hom ≫
        (α_ (ofLocal M) V (ofLocal N)).inv ≫ (halfBraidingIso M V).hom ▷ ofLocal N ≫
          (α_ V (ofLocal M) (ofLocal N)).hom) ≫ V ◁ (tensorIso M N).hom := by
  refine hom_ext ((cancel_epi (tensorπ (ofLocal M ⊗ ofLocal N) V)).1
    ((cancel_epi (tensorπ (ofLocal M) (ofLocal N) ▷ V.X)).1 ?_))
  simp only [comp_val, Category.assoc]
  rw [tensorπ_whiskerRight_assoc, ← comp_whiskerRight_assoc, tensorπ_tensorIso,
    tensorπ_halfBraidingIso, reassoc_of% localπ_localβ M N V.X, tensorπ_associator_assoc,
    tensorπ_whiskerLeft_assoc, ← whiskerLeft_comp_assoc, tensorπ_halfBraidingIso,
    whiskerLeft_comp, Category.assoc, tensorπ_associator_inv_assoc, tensorπ_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, tensorπ_halfBraidingIso, comp_whiskerRight, Category.assoc,
    tensorπ_associator_assoc, tensorπ_whiskerLeft, ← whiskerLeft_comp_assoc, tensorπ_tensorIso]

/-- The isomorphism `tensorIso` is natural in the first module. -/
theorem tensorIso_natural_left {M M' : LocalMod A} (f : M ⟶ M') (N : LocalMod A) :
    forgetLocal.map f ▷ ofLocal N ≫ (tensorIso M' N).hom =
      (tensorIso M N).hom ≫ forgetLocal.map (f ▷ N) := by
  have h : localπ M N ≫ val (forgetLocal.map (f ▷ N)) =
      val (forgetLocal.map f) ▷ (ofLocal N).X ≫ localπ M' N :=
    congrArg (forget D).map (LocalMod.tensorπ_whiskerRight f N)
  refine hom_ext ((cancel_epi (tensorπ (ofLocal M) (ofLocal N))).1 ?_)
  refine (tensorπ_whiskerRight_assoc (forgetLocal.map f) (ofLocal N) _).trans
    ((congrArg (_ ≫ ·) (tensorπ_tensorIso M' N)).trans ?_)
  exact h.symm.trans (tensorπ_tensorIso_assoc M N _).symm

/-- The isomorphism `tensorIso` is natural in the second module. -/
theorem tensorIso_natural_right (M : LocalMod A) {N N' : LocalMod A} (f : N ⟶ N') :
    ofLocal M ◁ forgetLocal.map f ≫ (tensorIso M N').hom =
      (tensorIso M N).hom ≫ forgetLocal.map (M ◁ f) := by
  have h : localπ M N ≫ val (forgetLocal.map (M ◁ f)) =
      (ofLocal M).X ◁ val (forgetLocal.map f) ≫ localπ M N' :=
    congrArg (forget D).map (LocalMod.tensorπ_whiskerLeft M f)
  refine hom_ext ((cancel_epi (tensorπ (ofLocal M) (ofLocal N))).1 ?_)
  refine (tensorπ_whiskerLeft_assoc (ofLocal M) (forgetLocal.map f) _).trans
    ((congrArg (_ ≫ ·) (tensorπ_tensorIso M N')).trans ?_)
  exact h.symm.trans (tensorπ_tensorIso_assoc M N _).symm

/-- The isomorphism `tensorIso` is compatible with the associators. -/
theorem tensorIso_associativity (M N K : LocalMod A) :
    (tensorIso M N).hom ▷ ofLocal K ≫ (tensorIso (M ⊗ N) K).hom ≫ forgetLocal.map (α_ M N K).hom =
      (α_ (ofLocal M) (ofLocal N) (ofLocal K)).hom ≫ ofLocal M ◁ (tensorIso N K).hom ≫
        (tensorIso M (N ⊗ K)).hom := by
  have h : localπ M N ▷ (ofLocal K).X ≫ localπ (M ⊗ N) K ≫ val (forgetLocal.map (α_ M N K).hom) =
      (α_ _ _ _).hom ≫ (ofLocal M).X ◁ localπ N K ≫ localπ M (N ⊗ K) :=
    congrArg (forget D).map (LocalMod.tensorπ_associator M N K)
  have h' : tensorπ (ofLocal M) (ofLocal N) ▷ (ofLocal K).X ≫
      tensorπ (ofLocal M ⊗ ofLocal N) (ofLocal K) ≫ val ((α_ (ofLocal M) (ofLocal N)
        (ofLocal K)).hom ≫ ofLocal M ◁ (tensorIso N K).hom ≫ (tensorIso M (N ⊗ K)).hom) =
      (α_ _ _ _).hom ≫ (ofLocal M).X ◁ localπ N K ≫ localπ M (N ⊗ K) := by
    simp only [comp_val]
    rw [tensorπ_associator_assoc, tensorπ_whiskerLeft_assoc, ← whiskerLeft_comp_assoc,
      tensorπ_tensorIso, tensorπ_tensorIso]
  refine hom_ext ((cancel_epi (tensorπ (ofLocal M ⊗ ofLocal N) (ofLocal K))).1
    ((cancel_epi (tensorπ (ofLocal M) (ofLocal N) ▷ (ofLocal K).X)).1 (Eq.trans ?_ h'.symm)))
  rw [comp_val, tensorπ_whiskerRight_assoc, ← comp_whiskerRight_assoc, tensorπ_tensorIso]
  exact (congrArg (_ ≫ ·) (tensorπ_tensorIso_assoc (M ⊗ N) K _)).trans h

/-- The right module underlying the unit local module is the unit right module. -/
noncomputable def unitIso : 𝟙_ (CentralMod A) ≅ ofLocal (𝟙_ (LocalMod A)) :=
  isoMk (Iso.refl (𝟙_ (CentralMod A)).X) (by
    have h : (𝟙_ (CentralMod A)).act = (ofLocal (𝟙_ (LocalMod A))).act := Category.id_comp _
    exact (Category.comp_id _).trans (h.trans
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm))

/-- The isomorphism `tensorIso` is compatible with the left unitors. -/
theorem tensorIso_left_unitality (M : LocalMod A) :
    (λ_ (ofLocal M)).hom = unitIso.hom ▷ ofLocal M ≫ (tensorIso (𝟙_ (LocalMod A)) M).hom ≫
      forgetLocal.map (λ_ M).hom := by
  have h : localπ (𝟙_ (LocalMod A)) M ≫ val (forgetLocal.map (λ_ M).hom) =
      (halfBraiding A (ofLocal M).X).hom ≫ (ofLocal M).act :=
    congrArg (forget D).map (LocalMod.tensorπ_leftUnitor M)
  refine hom_ext ((cancel_epi (tensorπ (𝟙_ (CentralMod A)) (ofLocal M))).1 ?_)
  refine (tensorπ_leftUnitor (ofLocal M)).trans (h.symm.trans ?_)
  refine Eq.trans ?_ (tensorπ_whiskerRight_assoc unitIso.hom (ofLocal M) _).symm
  refine Eq.trans ?_ ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm
  exact (tensorπ_tensorIso_assoc (𝟙_ (LocalMod A)) M _).symm

/-- The isomorphism `tensorIso` is compatible with the right unitors. -/
theorem tensorIso_right_unitality (M : LocalMod A) :
    (ρ_ (ofLocal M)).hom = ofLocal M ◁ unitIso.hom ≫ (tensorIso M (𝟙_ (LocalMod A))).hom ≫
      forgetLocal.map (ρ_ M).hom := by
  have h : localπ M (𝟙_ (LocalMod A)) ≫ val (forgetLocal.map (ρ_ M).hom) = (ofLocal M).act :=
    congrArg (forget D).map (LocalMod.tensorπ_rightUnitor M)
  refine hom_ext ((cancel_epi (tensorπ (ofLocal M) (𝟙_ (CentralMod A)))).1 ?_)
  refine (tensorπ_rightUnitor (ofLocal M)).trans (h.symm.trans ?_)
  refine Eq.trans ?_ (tensorπ_whiskerLeft_assoc (ofLocal M) unitIso.hom _).symm
  refine Eq.trans ?_
    ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm
  exact (tensorπ_tensorIso_assoc M (𝟙_ (LocalMod A)) _).symm

/-- The half-braiding of the unit local module is the one given by the unitors. -/
theorem unitIso_halfBraiding (V : CentralMod A) :
    unitIso.hom ▷ V ≫ (halfBraidingIso (𝟙_ (LocalMod A)) V).hom =
      ((λ_ V).hom ≫ (ρ_ V).inv) ≫ V ◁ unitIso.hom := by
  have h : tensorπ V (𝟙_ (CentralMod A)) ≫ val (V ◁ unitIso.hom) =
      tensorπ V (ofLocal (𝟙_ (LocalMod A))) :=
    (tensorπ_whiskerLeft V unitIso.hom).trans
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _))
  have h' : tensorπ V (ofLocal (𝟙_ (LocalMod A))) =
      V.act ≫ val (ρ_ V).inv ≫ val (V ◁ unitIso.hom) :=
    h.symm.trans ((congrArg (· ≫ _) (act_rightUnitor_inv V).symm).trans (Category.assoc _ _ _))
  refine hom_ext ((cancel_epi (tensorπ (𝟙_ (CentralMod A)) V)).1 ?_)
  refine (tensorπ_whiskerRight_assoc unitIso.hom V _).trans
    (((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).trans ?_)
  refine (tensorπ_halfBraidingIso (𝟙_ (LocalMod A)) V).trans ?_
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (tensorπ_leftUnitor_assoc V (val (ρ_ V).inv ≫ val (V ◁ unitIso.hom)))).symm
  exact (congrArg ((halfBraiding A V.X).hom ≫ ·) h').trans (Category.assoc _ _ _).symm

/-- The isomorphism `tensorIso` is compatible with the braidings. -/
theorem tensorIso_braiding (M N : LocalMod A) :
    (tensorIso M N).hom ≫ forgetLocal.map (β_ M N).hom =
      (halfBraidingIso M (ofLocal N)).hom ≫ (tensorIso N M).hom := by
  have h : localπ M N ≫ val (forgetLocal.map (β_ M N).hom) =
      (localβ M (ofLocal N).X).hom ≫ localπ N M :=
    congrArg (forget D).map (LocalMod.tensorπ_braiding M N)
  refine hom_ext ((cancel_epi (tensorπ (ofLocal M) (ofLocal N))).1 ?_)
  refine (tensorπ_tensorIso_assoc M N _).trans (h.trans ?_)
  refine Eq.trans ?_ (tensorπ_halfBraidingIso_assoc M (ofLocal N) _).symm
  exact congrArg (_ ≫ ·) (tensorπ_tensorIso N M).symm

/-- The functor from local modules to the centre is monoidal. -/
noncomputable instance localCentreMonoidal : (localCentre A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := @Center.isoMk _ _ _ (𝟙_ (Center (CentralMod A)))
        ((localCentre A).obj (𝟙_ (LocalMod A))) ⟨unitIso.hom, unitIso_halfBraiding⟩
        (Iso.isIso_hom _)
      μIso M N := @Center.isoMk _ _ _ ((localCentre A).obj M ⊗ (localCentre A).obj N)
        ((localCentre A).obj (M ⊗ N)) ⟨(tensorIso M N).hom, tensorIso_halfBraiding M N⟩
        (Iso.isIso_hom _)
      μIso_hom_natural_left f N := Center.ext _ _ (tensorIso_natural_left f N)
      μIso_hom_natural_right M f := Center.ext _ _ (tensorIso_natural_right M f)
      associativity M N K := Center.ext _ _ (tensorIso_associativity M N K)
      left_unitality M := Center.ext _ _ (tensorIso_left_unitality M)
      right_unitality M := Center.ext _ _ (tensorIso_right_unitality M) }

/-- The functor from local modules to the centre is braided. -/
noncomputable instance localCentreBraided : (localCentre A).Braided where
  braided M N := Center.ext _ _ (tensorIso_braiding M N)

end Published5.CentralMod
