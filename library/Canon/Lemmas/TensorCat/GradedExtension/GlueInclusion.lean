/-
The extension glued from gluing data.
-/
import Canon.Lemmas.TensorCat.GradedExtension.GlueAction
import Canon.Lemmas.TensorCat.GradedExtension.GlueGrading
import Canon.Lemmas.TensorCat.GradedExtension.GlueRigid
import Canon.TensorCat.GradedExtension

/-!
# The extension glued from gluing data

`c ↦ c ⊙ e`, the idempotent object acted on by `C`, is a tensor equivalence of `C` with the
families of degree one, so the glued category is rigid and is an extension of `C`.

* `TensorCat.GluingData.inclusion`: the monoidal functor from `C`.
* `TensorCat.GluingData.singleTensorIso_assoc`: the associator on homogeneous families.
* `TensorCat.GluingData.extension`: the extension.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {M : G → FinBimodCat k C C}

namespace GluingData

variable [Finite G] (Γ : GluingData M)

/-- The product of two objects as the tensor product of their families. -/
abbrev singleTensor {g h m : G} (p : g * h = m) (x : (M g).carrier) (y : (M h).carrier) :
    (Γ.single m).obj (Γ.box p x y) ≅ (Γ.single g).obj x ⊗ (Γ.single h).obj y :=
  Γ.singleTensorIso p x y

@[reassoc]
theorem singleTensor_naturality_left {g h m : G} (p : g * h = m) {x x' : (M g).carrier}
    (f : x ⟶ x') (y : (M h).carrier) :
    (Γ.single m).map (Γ.boxMap p f (𝟙 y)) ≫ (Γ.singleTensor p x' y).hom =
      (Γ.singleTensor p x y).hom ≫ (Γ.single g).map f ▷ (Γ.single h).obj y := by
  refine (singleTensorIso_naturality p f (𝟙 y)).trans ?_
  rw [CategoryTheory.Functor.map_id]
  rfl

@[reassoc]
theorem singleTensor_naturality_right {g h m : G} (p : g * h = m) (x : (M g).carrier)
    {y y' : (M h).carrier} (f : y ⟶ y') :
    (Γ.single m).map (Γ.boxMap p (𝟙 x) f) ≫ (Γ.singleTensor p x y').hom =
      (Γ.singleTensor p x y).hom ≫ (Γ.single g).obj x ◁ (Γ.single h).map f := by
  refine (singleTensorIso_naturality p (𝟙 x) f).trans ?_
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The associator of homogeneous families is the associativity isomorphism. -/
theorem singleTensorIso_assoc {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl)
    (p' : gh * l = m) (q' : g * hl = m) (x : (M g).carrier) (y : (M h).carrier)
    (z : (M l).carrier) :
    (Γ.singleTensor p' (Γ.box p x y) z).hom ≫
        (Γ.singleTensor p x y).hom ▷ (Γ.single l).obj z ≫
          (α_ ((Γ.single g).obj x) ((Γ.single h).obj y) ((Γ.single l).obj z)).hom =
      (Γ.single m).map ((Γ.assoc p q p' q').iso x y z).hom ≫
        (Γ.singleTensor q' x (Γ.box q y z)).hom ≫
          (Γ.single g).obj x ◁ (Γ.singleTensor q y z).hom := by
  refine hom_ext fun j => ?_
  by_cases hj : m = j
  · subst hj
    change (Γ.singleTensorIso p' (Γ.box p x y) z).hom m ≫
        Γ.tensorHom (Γ.singleTensorIso p x y).hom (𝟙 ((Γ.single l).obj z)) m ≫
          Γ.assocApp ((Γ.single g).obj x) ((Γ.single h).obj y) ((Γ.single l).obj z) m =
      (Γ.single m).map ((Γ.assoc p q p' q').iso x y z).hom m ≫
        (Γ.singleTensorIso q' x (Γ.box q y z)).hom m ≫
          Γ.tensorHom (𝟙 ((Γ.single g).obj x)) (Γ.singleTensorIso q y z).hom m
    simp only [singleTensorIso, isoSingle_hom_self, singleTensorApp, single_map_self,
      Category.assoc, incl_tensorHom, incl_tensorHom_assoc, id_apply, boxMap_comp_assoc,
      Iso.inv_hom_id_assoc, Category.comp_id]
    have h₁ : ∀ {X Y Z : Γ.Total} {a : (M g).carrier} {b : (M h).carrier} {c : (M l).carrier}
        (f : a ⟶ X.obj g) (f' : b ⟶ Y.obj h) (f'' : c ⟶ Z.obj l),
        Γ.boxMap p' (Γ.boxMap p f f' ≫ Γ.incl X Y p) f'' ≫ Γ.incl (Γ.tensorObj X Y) Z p' =
          Γ.boxMap p' (Γ.boxMap p f f') f'' ≫ Γ.inclLeft X Y Z p p' := fun f f' f'' => by
      simp [inclLeft]
    rw [reassoc_of% h₁, inclLeft_assocApp _ _ _ p q p' q', boxMap_assoc_assoc p q p' q']
    simp [inclRight]
  · exact (Γ.isZero_single hj _).eq_of_src _ _

/-- The left unitor of a homogeneous family. -/
theorem singleTensor_leftUnitor (g : G) (x : (M g).carrier) :
    (Γ.singleTensor (one_mul g) Γ.idem x).hom ≫ (λ_ ((Γ.single g).obj x)).hom =
      (Γ.single g).map (Γ.leftUnitApp g x).hom := by
  refine hom_ext fun j => ?_
  by_cases hj : g = j
  · subst hj
    change (Γ.singleTensorIso (one_mul g) Γ.idem x).hom g ≫
      (Γ.leftUnitorFamily ((Γ.single g).obj x)).hom g = _
    simp [singleTensorIso, leftUnitApp]
  · exact (Γ.isZero_single hj _).eq_of_src _ _

/-- The right unitor of a homogeneous family. -/
theorem singleTensor_rightUnitor (g : G) (x : (M g).carrier) :
    (Γ.singleTensor (mul_one g) x Γ.idem).hom ≫ (ρ_ ((Γ.single g).obj x)).hom =
      (Γ.single g).map (Γ.rightUnitApp g x).hom := by
  refine hom_ext fun j => ?_
  by_cases hj : g = j
  · subst hj
    change (Γ.singleTensorIso (mul_one g) x Γ.idem).hom g ≫
      (Γ.rightUnitorFamily ((Γ.single g).obj x)).hom g = _
    simp [singleTensorIso, rightUnitApp]
  · exact (Γ.isZero_single hj _).eq_of_src _ _

/-- The inclusion of `C` as the families of degree one. -/
def inclusion : C.carrier ⥤ Γ.Total :=
  (MonoidalLeftAction.curriedAction C.carrier (M 1).carrier).flip.obj Γ.idem ⋙ Γ.single 1

/-- The product of two objects of `C` acting on the idempotent. -/
def inclusionMul (c d : C.carrier) :
    Γ.box (one_mul 1) (c ⊙ₗ Γ.idem) (d ⊙ₗ Γ.idem) ≅ (c ⊗ d) ⊙ₗ Γ.idem :=
  Γ.leftAct 1 c (d ⊙ₗ Γ.idem) ≪≫ (αₗ c d Γ.idem).symm

/-- The tensorators of the inclusion. -/
def inclusionμ (c d : C.carrier) :
    (Γ.single 1).obj (c ⊙ₗ Γ.idem) ⊗ (Γ.single 1).obj (d ⊙ₗ Γ.idem) ≅
      (Γ.single 1).obj ((c ⊗ d) ⊙ₗ Γ.idem) :=
  (Γ.singleTensor (one_mul 1) (c ⊙ₗ Γ.idem) (d ⊙ₗ Γ.idem)).symm ≪≫
    (Γ.single 1).mapIso (Γ.inclusionMul c d)

theorem inclusionMul_naturality_left {c c' : C.carrier} (f : c ⟶ c') (d : C.carrier) :
    Γ.boxMap (one_mul 1) (f ⊵ₗ Γ.idem) (𝟙 _) ≫ (Γ.inclusionMul c' d).hom =
      (Γ.inclusionMul c d).hom ≫ (f ▷ d) ⊵ₗ Γ.idem := by
  simp only [inclusionMul, Iso.trans_hom, Iso.symm_hom]
  rw [leftAct_naturality_assoc, MonoidalLeftAction.actionHom_id, Category.assoc]
  simp

theorem inclusionMul_naturality_right (c : C.carrier) {d d' : C.carrier} (f : d ⟶ d') :
    Γ.boxMap (one_mul 1) (𝟙 _) (f ⊵ₗ Γ.idem) ≫ (Γ.inclusionMul c d').hom =
      (Γ.inclusionMul c d).hom ≫ (c ◁ f) ⊵ₗ Γ.idem := by
  simp only [inclusionMul, Iso.trans_hom, Iso.symm_hom]
  rw [← MonoidalLeftAction.id_actionHomLeft, leftAct_naturality_assoc,
    MonoidalLeftAction.id_actionHom, Category.assoc]
  simp

theorem inclusionMul_assoc (c d l : C.carrier) :
    Γ.boxMap (one_mul 1) (Γ.inclusionMul c d).hom (𝟙 _) ≫ (Γ.inclusionMul (c ⊗ d) l).hom ≫
        (α_ c d l).hom ⊵ₗ Γ.idem =
      ((Γ.assoc (one_mul 1) (one_mul 1) (one_mul 1) (one_mul 1)).iso
          (c ⊙ₗ Γ.idem) (d ⊙ₗ Γ.idem) (l ⊙ₗ Γ.idem)).hom ≫
        Γ.boxMap (one_mul 1) (𝟙 _) (Γ.inclusionMul d l).hom ≫
          (Γ.inclusionMul c (d ⊗ l)).hom := by
  have h : Γ.boxMap (one_mul 1) (𝟙 (c ⊙ₗ Γ.idem)) (αₗ d l Γ.idem).inv ≫
      (Γ.leftAct 1 c ((d ⊗ l) ⊙ₗ Γ.idem)).hom =
      (Γ.leftAct 1 c (d ⊙ₗ (l ⊙ₗ Γ.idem))).hom ≫ c ⊴ₗ (αₗ d l Γ.idem).inv := by
    rw [← MonoidalLeftAction.id_actionHomLeft, leftAct_naturality, MonoidalLeftAction.id_actionHom]
  simp only [inclusionMul, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.id_comp (𝟙 (c ⊙ₗ Γ.idem)), ← boxMap_comp_assoc, reassoc_of% h,
    reassoc_of% leftAct_assoc]
  congr 2
  rw [Iso.inv_comp_eq, ← MonoidalLeftAction.associator_actionHom_assoc]
  simp

/-- The inclusion is monoidal. -/
def inclusionCoreMonoidal : Γ.inclusion.CoreMonoidal where
  εIso := (Γ.single 1).mapIso (λₗ Γ.idem).symm
  μIso := Γ.inclusionμ
  μIso_hom_natural_left {c c'} f d := by
    change (Γ.single 1).map (f ⊵ₗ Γ.idem) ▷ _ ≫ (Γ.inclusionμ c' d).hom =
      (Γ.inclusionμ c d).hom ≫ (Γ.single 1).map ((f ▷ d) ⊵ₗ Γ.idem)
    rw [← cancel_epi (Γ.singleTensor (one_mul 1) (c ⊙ₗ Γ.idem) (d ⊙ₗ Γ.idem)).hom,
      ← reassoc_of% singleTensor_naturality_left]
    simp only [inclusionμ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, ← Functor.map_comp, inclusionMul_naturality_left]
  μIso_hom_natural_right {d d'} c f := by
    change _ ◁ (Γ.single 1).map (f ⊵ₗ Γ.idem) ≫ (Γ.inclusionμ c d').hom =
      (Γ.inclusionμ c d).hom ≫ (Γ.single 1).map ((c ◁ f) ⊵ₗ Γ.idem)
    rw [← cancel_epi (Γ.singleTensor (one_mul 1) (c ⊙ₗ Γ.idem) (d ⊙ₗ Γ.idem)).hom,
      ← reassoc_of% singleTensor_naturality_right]
    simp only [inclusionμ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, ← Functor.map_comp, inclusionMul_naturality_right]
  associativity c d l := by
    change (Γ.inclusionμ c d).hom ▷ (Γ.single 1).obj (l ⊙ₗ Γ.idem) ≫
        (Γ.inclusionμ (c ⊗ d) l).hom ≫ (Γ.single 1).map ((α_ c d l).hom ⊵ₗ Γ.idem) =
      (α_ ((Γ.single 1).obj (c ⊙ₗ Γ.idem)) ((Γ.single 1).obj (d ⊙ₗ Γ.idem))
          ((Γ.single 1).obj (l ⊙ₗ Γ.idem))).hom ≫
        (Γ.single 1).obj (c ⊙ₗ Γ.idem) ◁ (Γ.inclusionμ d l).hom ≫
          (Γ.inclusionμ c (d ⊗ l)).hom
    let x := c ⊙ₗ Γ.idem
    let y := d ⊙ₗ Γ.idem
    let z := l ⊙ₗ Γ.idem
    rw [← cancel_epi ((Γ.singleTensor (one_mul 1) x y).hom ▷ (Γ.single 1).obj z),
      ← cancel_epi (Γ.singleTensor (one_mul 1) (Γ.box (one_mul 1) x y) z).hom,
      reassoc_of% Γ.singleTensorIso_assoc (one_mul 1) (one_mul 1) (one_mul 1) (one_mul 1) x y z]
    simp only [inclusionμ, x, y, z, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv_assoc]
    rw [← reassoc_of% singleTensor_naturality_left, ← reassoc_of% singleTensor_naturality_right]
    simp only [Iso.hom_inv_id_assoc, ← Functor.map_comp, inclusionMul_assoc]
  left_unitality c := by
    change (λ_ ((Γ.single 1).obj (c ⊙ₗ Γ.idem))).hom =
      (Γ.single 1).map (λₗ Γ.idem).inv ▷ (Γ.single 1).obj (c ⊙ₗ Γ.idem) ≫
        (Γ.inclusionμ (𝟙_ C.carrier) c).hom ≫ (Γ.single 1).map ((λ_ c).hom ⊵ₗ Γ.idem)
    rw [← cancel_epi (Γ.singleTensor (one_mul 1) Γ.idem (c ⊙ₗ Γ.idem)).hom,
      singleTensor_leftUnitor, ← reassoc_of% singleTensor_naturality_left]
    simp only [inclusionμ, inclusionMul, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, ← leftAct_unit]
    simp [MonoidalLeftAction.leftUnitor_actionHom]
  right_unitality c := by
    change (ρ_ ((Γ.single 1).obj (c ⊙ₗ Γ.idem))).hom =
      (Γ.single 1).obj (c ⊙ₗ Γ.idem) ◁ (Γ.single 1).map (λₗ Γ.idem).inv ≫
        (Γ.inclusionμ c (𝟙_ C.carrier)).hom ≫ (Γ.single 1).map ((ρ_ c).hom ⊵ₗ Γ.idem)
    rw [← cancel_epi (Γ.singleTensor (mul_one 1) (c ⊙ₗ Γ.idem) Γ.idem).hom,
      singleTensor_rightUnitor, ← reassoc_of% singleTensor_naturality_right]
    simp only [inclusionμ, inclusionMul, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
    congr 1
    rw [← MonoidalLeftAction.id_actionHomLeft, leftAct_naturality_assoc, leftAct_idem]
    simp [MonoidalLeftAction.rightUnitor_actionHom]

instance : Γ.inclusion.Monoidal :=
  Γ.inclusionCoreMonoidal.toMonoidal

/-- An exact pairing in `C` gives one of the families of degree one. -/
@[instance_reducible]
def inclusionExactPairing (c d : C.carrier) [ExactPairing c d] :
    ExactPairing (Γ.inclusion.obj c) (Γ.inclusion.obj d) :=
  Functor.Monoidal.mapExactPairing Γ.inclusion c d

omit [Finite G] in
/-- Every family of degree one is the image of an object of `C`. -/
theorem exists_inclusion_iso (x : (M 1).carrier) :
    ∃ c, Nonempty ((Γ.single 1).obj x ≅ Γ.inclusion.obj c) := by
  have := Γ.isEquivalence_action_idem
  let F := (MonoidalLeftAction.curriedAction C.carrier (M 1).carrier).flip.obj Γ.idem
  exact ⟨F.objPreimage x, ⟨((Γ.single 1).mapIso (F.objObjPreimageIso x)).symm⟩⟩

/-- A glued category over a fusion category is rigid. -/
theorem nonempty_rigidCategory_total (hC : IsFusion k C.carrier) :
    Nonempty (RigidCategory Γ.Total) := by
  obtain ⟨r⟩ := C.rigid
  refine nonempty_rigidCategory hC (fun x => ?_) fun x => ?_
  · obtain ⟨c, ⟨i⟩⟩ := Γ.exists_inclusion_iso x
    let := Γ.inclusionExactPairing c cᘁ
    exact ⟨@HasRightDual.mk _ _ _ _ (Γ.inclusion.obj cᘁ)
      (exactPairingCongrLeft (X' := Γ.inclusion.obj c) i)⟩
  · obtain ⟨c, ⟨i⟩⟩ := Γ.exists_inclusion_iso x
    let := Γ.inclusionExactPairing (ᘁc) c
    exact ⟨@HasLeftDual.mk _ _ _ _ (Γ.inclusion.obj (ᘁc))
      (exactPairingCongrRight (Y' := Γ.inclusion.obj c) i)⟩

/-- The identification of `C` with the component of degree one. -/
def componentInclusion : C.carrier ⥤ (Γ.grading.component 1).FullSubcategory :=
  ObjectProperty.lift _ Γ.inclusion fun _ => homogeneous_single 1 _

/-- The identification of `C` with the component of degree one is monoidal. -/
def componentInclusionCoreMonoidal : Γ.componentInclusion.CoreMonoidal where
  εIso := ObjectProperty.isoMk _ (Functor.Monoidal.εIso Γ.inclusion)
  μIso c d := ObjectProperty.isoMk _ (Functor.Monoidal.μIso Γ.inclusion c d)
  μIso_hom_natural_left f d :=
    ObjectProperty.hom_ext _ (Functor.LaxMonoidal.μ_natural_left Γ.inclusion f d)
  μIso_hom_natural_right c f :=
    ObjectProperty.hom_ext _ (Functor.LaxMonoidal.μ_natural_right Γ.inclusion c f)
  associativity c d l :=
    ObjectProperty.hom_ext _ (Functor.LaxMonoidal.associativity Γ.inclusion c d l)
  left_unitality c := ObjectProperty.hom_ext _ (Functor.LaxMonoidal.left_unitality Γ.inclusion c)
  right_unitality c :=
    ObjectProperty.hom_ext _ (Functor.LaxMonoidal.right_unitality Γ.inclusion c)

instance : Γ.componentInclusion.Monoidal :=
  Γ.componentInclusionCoreMonoidal.toMonoidal

instance : Γ.componentInclusion.IsEquivalence := by
  have := Γ.isEquivalence_action_idem
  have : Γ.inclusion.Full := Functor.Full.comp _ _
  have : Γ.inclusion.Faithful := Functor.Faithful.comp _ _
  have : (Γ.componentInclusion ⋙ (Γ.grading.component 1).ι).Full := ‹Γ.inclusion.Full›
  have : (Γ.componentInclusion ⋙ (Γ.grading.component 1).ι).Faithful := ‹Γ.inclusion.Faithful›
  have := Functor.Full.of_comp_faithful Γ.componentInclusion (Γ.grading.component 1).ι
  have := Functor.Faithful.of_comp Γ.componentInclusion (Γ.grading.component 1).ι
  refine { essSurj := ⟨fun X => ?_⟩ }
  obtain ⟨x, ⟨i⟩⟩ := (grading_component_iff 1 X.obj).1 X.property
  obtain ⟨c, ⟨j⟩⟩ := Γ.exists_inclusion_iso x
  exact ⟨c, ⟨ObjectProperty.isoMk _ (j.symm ≪≫ i)⟩⟩

/-- The identification of `C` with the component of degree one is a tensor functor. -/
theorem isTensorFunctor_componentInclusion : IsTensorFunctor k Γ.componentInclusion := by
  obtain ⟨hadd, hlin, -⟩ := (M 1).leftAction_bilinear.2 Γ.idem
  have : Γ.inclusion.Additive := by unfold inclusion; infer_instance
  have : Γ.inclusion.Linear k := by unfold inclusion; infer_instance
  exact ⟨⟨fun {_ _ f f'} => ObjectProperty.hom_ext _ (Γ.inclusion.map_add (f := f) (g := f'))⟩,
    ⟨fun f r => ObjectProperty.hom_ext _ (Γ.inclusion.map_smul r f)⟩,
    inferInstance, inferInstance, inferInstance⟩

/-- The extension glued from gluing data over a fusion category. -/
def extension (hC : IsFusion k C.carrier) : GradedExtension C G where
  total := Γ.total hC (Γ.nonempty_rigidCategory_total hC)
  isFusion := isFusion_total hC (Γ.nonempty_rigidCategory_total hC)
  grading := Γ.grading
  isFaithful := isFaithful_grading hC
  ι := Γ.componentInclusion
  ιMonoidal := (inferInstance : Γ.componentInclusion.Monoidal)
  ι_isTensorFunctor := Γ.isTensorFunctor_componentInclusion
  ι_isEquivalence := (inferInstance : Γ.componentInclusion.IsEquivalence)

end GluingData

end TensorCat

end
