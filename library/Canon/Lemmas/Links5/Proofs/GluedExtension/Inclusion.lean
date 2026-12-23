/-
The embedding of the category in the glued extension is the one of the proofs.
-/
import Canon.Lemmas.Links5.Proofs.GluedExtension.Total
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Monoidality

/-!
# The embedding in the glued extension

* `Links5.oneIso`: the two units of the part of degree one are isomorphic.
* `Links5.inclusionIso`: hence so are the two embeddings of `C`, as monoidal functors
  (`Links5.isMonoidal_inclusionIso`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Published5

open scoped MonoidalLeftAction

namespace Links5

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  (D : ExtensionData C G) [Finite G]

/-- The unit of the glued extension is the idempotent object of the gluing data. -/
def oneIso : D.familyUnit.obj ≅ D.gluingData.idem :=
  (D.familyUnit.left 1).preimageIso
    (D.familyUnit.iso ≪≫ (D.gluingData.rightUnitApp 1 D.familyUnit.obj).symm)

theorem boxMap_oneIso :
    D.gluingData.boxMap (one_mul 1) (𝟙 D.familyUnit.obj) (oneIso D).hom ≫
      (D.gluingData.rightUnitApp 1 D.familyUnit.obj).hom = D.familyUnit.iso.hom := by
  have h : ((D.familyTensor.mul (one_mul 1)).obj D.familyUnit.obj).map (oneIso D).hom =
      D.familyUnit.iso.hom ≫ (D.gluingData.rightUnitApp 1 D.familyUnit.obj).inv :=
    (D.familyUnit.left 1).map_preimage _
  rw [GluingData.boxMap_id_left]
  exact (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _)))

theorem assoc_boxMap_leftUnitApp (x : (D.component 1).carrier) :
    ((D.gluingData.assoc (one_mul 1) (one_mul 1) (one_mul 1) (one_mul 1)).iso
        D.familyUnit.obj D.familyUnit.obj x).hom ≫
      D.gluingData.boxMap (one_mul 1) (𝟙 D.familyUnit.obj)
        (D.gluingData.boxMap (one_mul 1) (oneIso D).hom (𝟙 x) ≫
          (D.gluingData.leftUnitApp 1 x).hom) =
      D.gluingData.boxMap (one_mul 1) D.familyUnit.iso.hom (𝟙 x) := by
  have h := D.gluingData.triangle_app (one_mul 1) D.familyUnit.obj x
  rw [← Category.id_comp (𝟙 D.familyUnit.obj), ← GluingData.boxMap_comp,
    ← GluingData.boxMap_assoc_assoc (one_mul 1) (one_mul 1) (one_mul 1) (one_mul 1), h,
    GluingData.boxMap_comp, boxMap_oneIso, Category.comp_id]
  rfl

/-- The left unitors of degree one correspond. -/
theorem boxMap_leftUnitApp (x : (D.component 1).carrier) :
    D.gluingData.boxMap (one_mul 1) (oneIso D).hom (𝟙 x) ≫ (D.gluingData.leftUnitApp 1 x).hom =
      (D.familyUnit.one.leftUnitor x).hom := by
  apply (D.familyUnit.left 1).map_injective
  refine Eq.trans ?_ (D.familyUnit.one.map_leftUnitor x).symm
  refine (Iso.eq_inv_comp _).2 ?_
  refine (congrArg _ (GluingData.boxMap_id_left (Γ := D.gluingData) _ _ _).symm).trans ?_
  exact (assoc_boxMap_leftUnitApp D x).trans
    (GluingData.boxMap_id_right (Γ := D.gluingData) _ D.familyUnit.iso.hom x)

/-- The actions on the units correspond. -/
theorem boxMap_leftAct (c : C.carrier) (x : (D.component 1).carrier) :
    letI := D.familyUnit.one.monoidalCategory
    D.gluingData.boxMap (one_mul 1) (c ⊴ₗ (oneIso D).hom) (𝟙 x) ≫
        (D.gluingData.leftAct 1 c x).hom =
      (D.commutingAction.actIso c x).hom := by
  let := D.familyUnit.one.monoidalCategory
  have h : (D.commutingAction.actIso c x).hom =
      (D.gluingData.leftLine (one_mul 1) c D.familyUnit.obj x).hom ≫
        c ⊴ₗ (D.familyUnit.one.leftUnitor x).hom := rfl
  rw [h, GluingData.leftAct_hom, GluingData.leftLine_naturality_right_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, boxMap_leftUnitApp]

/-- The products of two objects of `C` acting on the units correspond. -/
theorem boxMap_inclusionMul (c d : C.carrier) :
    letI := D.familyUnit.one.monoidalCategory
    D.gluingData.boxMap (one_mul 1) (c ⊴ₗ (oneIso D).hom) (d ⊴ₗ (oneIso D).hom) ≫
        (D.gluingData.inclusionMul c d).hom =
      (D.commutingAction.tensorator c d).hom ≫ (c ⊗ d) ⊴ₗ (oneIso D).hom := by
  have h := D.gluingData.leftAct_naturality 1 (𝟙 c) (d ⊴ₗ (oneIso D).hom)
  rw [MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.id_actionHom] at h
  have h' : D.gluingData.boxMap (one_mul 1) (c ⊴ₗ (oneIso D).hom) (d ⊴ₗ (oneIso D).hom) ≫
      (D.gluingData.inclusionMul c d).hom = ((D.gluingData.boxMap (one_mul 1)
        (c ⊴ₗ (oneIso D).hom) (𝟙 _) ≫ (D.gluingData.leftAct 1 c (d ⊙ₗ D.familyUnit.obj)).hom) ≫
          (αₗ c d D.familyUnit.obj).inv) ≫ (c ⊗ d) ⊴ₗ (oneIso D).hom := by
    rw [GluingData.inclusionMul, Iso.trans_hom, Iso.symm_hom,
      ← Category.comp_id (c ⊴ₗ (oneIso D).hom), ← Category.id_comp (d ⊴ₗ (oneIso D).hom),
      ← GluingData.boxMap_comp_assoc, reassoc_of% h, MonoidalLeftAction.tensor_actionHomRight]
    simp
  exact h'.trans (congrArg (fun f => (f ≫ (αₗ c d D.familyUnit.obj).inv) ≫ _)
    (boxMap_leftAct D c (d ⊙ₗ D.familyUnit.obj)))

/-- The underlying categories of the components. -/
abbrev Parts (g : G) : Type (w + 1) :=
  (D.component g).carrier

/-- An object of degree `g`, placed there. -/
abbrev placed (g : G) (x : Parts D g) : D.gluingData.Total :=
  ⟨(single (Parts D) g).obj x⟩

/-- An object of degree `g`, placed there in the two ways. -/
def singleIso (g : G) (x : Parts D g) : (D.gluingData.single g).obj x ≅ placed D g x :=
  GluingData.isoSingle (fun _ h => isZero_single (M := Parts D) h x)
    (singleSelf (M := Parts D) x).symm

omit [Finite G] in
theorem singleIso_hom_self (g : G) (x : Parts D g) :
    (singleIso D g x).hom g =
      (D.gluingData.singleSelfIso g x).hom ≫ (singleSelf (M := Parts D) x).inv :=
  GluingData.isoSingle_hom_self _ _

omit [Finite G] in
theorem singleIso_naturality {g : G} {x y : Parts D g} (f : x ⟶ y) :
    (D.gluingData.single g).map f ≫ (singleIso D g y).hom =
      (singleIso D g x).hom ≫ ((single (Parts D) g).map f : placed D g x ⟶ placed D g y) :=
  GluingData.hom_ext fun j => by
    by_cases h : g = j
    · subst h
      rw [GluingData.comp_apply, GluingData.comp_apply, singleIso_hom_self, singleIso_hom_self,
        GluingData.single_map_self, single_map_apply (M := Parts D)]
      simp
    · exact (D.gluingData.isZero_single h x).eq_of_src _ _

/-- The product of two objects of degree one, placed there. -/
def placedMul (x y : Parts D 1) : D.gluingData.tensorObj (placed D 1 x) (placed D 1 y) ⟶
    placed D 1 (D.gluingData.box (one_mul 1) x y) :=
  (D.familyTensor.singleMul x y).hom

theorem incl_placedMul (x y : Parts D 1) :
    D.gluingData.incl (placed D 1 x) (placed D 1 y) (one_mul 1) ≫ placedMul D x y 1 =
      D.gluingData.boxMap (one_mul 1) (singleSelf (M := Parts D) x).hom
        (singleSelf (M := Parts D) y).hom ≫ (singleSelf (M := Parts D) _).inv :=
  (FamilyTensor.inj_singleMul (T := D.familyTensor) x y).trans (Category.assoc _ _ _).symm

theorem singleTensorIso_placedMul (x y : Parts D 1) :
    (D.gluingData.singleTensorIso (one_mul 1) x y).hom ≫
        D.gluingData.tensorHom (singleIso D 1 x).hom (singleIso D 1 y).hom ≫ placedMul D x y =
      (singleIso D 1 (D.gluingData.box (one_mul 1) x y)).hom :=
  GluingData.hom_ext fun j => by
    by_cases h : 1 = j
    · subst h
      rw [GluingData.comp_apply, GluingData.comp_apply, singleIso_hom_self]
      simp only [GluingData.singleTensorIso, GluingData.isoSingle_hom_self,
        GluingData.singleTensorApp, Category.assoc]
      rw [GluingData.incl_tensorHom_assoc, GluingData.boxMap_comp_assoc, singleIso_hom_self,
        singleIso_hom_self, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, incl_placedMul,
        GluingData.boxMap_comp_assoc]
      simp
    · exact (D.gluingData.isZero_single h _).eq_of_src _ _

/-- **The embeddings of `C` are the same**, the units being identified. -/
def inclusionIso : D.gluingData.inclusion ≅ D.inclusion ⋙ D.toGluing :=
  NatIso.ofComponents
    (fun c => (D.gluingData.single 1).mapIso
      (((MonoidalLeftAction.curriedAction C.carrier (Parts D 1)).obj c).mapIso (oneIso D).symm) ≪≫
        singleIso D 1 (c ⊙ₗ D.familyUnit.obj))
    fun {c c'} f => by
      have h : (D.gluingData.single 1).map (f ⊵ₗ D.gluingData.idem) ≫
            (D.gluingData.single 1).map (c' ⊴ₗ (oneIso D).inv) ≫
              (singleIso D 1 (c' ⊙ₗ D.familyUnit.obj)).hom =
          ((D.gluingData.single 1).map (c ⊴ₗ (oneIso D).inv) ≫
            (singleIso D 1 (c ⊙ₗ D.familyUnit.obj)).hom) ≫
              ((single (Parts D) 1).map (f ⊵ₗ D.familyUnit.obj) : placed D 1 _ ⟶ placed D 1 _) := by
        rw [Category.assoc, ← singleIso_naturality, ← Functor.map_comp_assoc,
          ← Functor.map_comp_assoc, MonoidalLeftAction.action_exchange]
      exact h

/-- The product of two objects of `C` acting on the unit. -/
def unitMul (c d : C.carrier) :
    D.gluingData.box (one_mul 1) (c ⊙ₗ D.familyUnit.obj) (d ⊙ₗ D.familyUnit.obj) ⟶
      (c ⊗ d) ⊙ₗ D.familyUnit.obj :=
  letI := D.familyUnit.one.monoidalCategory
  (D.commutingAction.tensorator c d).hom

theorem inclusionMul_unitMul (c d : C.carrier) :
    (D.gluingData.inclusionMul c d).hom ≫ (c ⊗ d) ⊴ₗ (oneIso D).inv =
      D.gluingData.boxMap (one_mul 1) (c ⊴ₗ (oneIso D).inv) (d ⊴ₗ (oneIso D).inv) ≫
        unitMul D c d := by
  have h : D.gluingData.boxMap (one_mul 1) (c ⊴ₗ (oneIso D).hom) (d ⊴ₗ (oneIso D).hom) ≫
      (D.gluingData.inclusionMul c d).hom = unitMul D c d ≫ (c ⊗ d) ⊴ₗ (oneIso D).hom :=
    boxMap_inclusionMul D c d
  rw [← cancel_epi (D.gluingData.boxMap (one_mul 1) (c ⊴ₗ (oneIso D).hom)
    (d ⊴ₗ (oneIso D).hom)), reassoc_of% h, GluingData.boxMap_comp_assoc]
  simp only [← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
    MonoidalLeftAction.actionHomRight_id, GluingData.boxMap_id, Category.id_comp, Category.comp_id]

/-- The product of two objects of degree one, placed there, in the glued extension. -/
def placedTensor (x y : Parts D 1) :
    placed D 1 x ⊗ placed D 1 y ⟶ placed D 1 (D.gluingData.box (one_mul 1) x y) :=
  placedMul D x y

theorem singleTensor_placedTensor (x y : Parts D 1) :
    (D.gluingData.singleTensor (one_mul 1) x y).hom ≫
        ((singleIso D 1 x).hom ⊗ₘ (singleIso D 1 y).hom) ≫ placedTensor D x y =
      (singleIso D 1 (D.gluingData.box (one_mul 1) x y)).hom :=
  singleTensorIso_placedMul D x y

theorem inclusionμ_placedTensor (c d : C.carrier) :
    (D.gluingData.inclusionμ c d).hom ≫
        (D.gluingData.single 1).map ((c ⊗ d) ⊴ₗ (oneIso D).inv) ≫ (singleIso D 1 _).hom =
      (((D.gluingData.single 1).map (c ⊴ₗ (oneIso D).inv) ≫ (singleIso D 1 _).hom) ⊗ₘ
          ((D.gluingData.single 1).map (d ⊴ₗ (oneIso D).inv) ≫ (singleIso D 1 _).hom)) ≫
        placedTensor D (c ⊙ₗ D.familyUnit.obj) (d ⊙ₗ D.familyUnit.obj) ≫
          ((single (Parts D) 1).map (unitMul D c d) : placed D 1 _ ⟶ placed D 1 _) := by
  have h : (D.gluingData.single 1).map
        (D.gluingData.boxMap (one_mul 1) (c ⊴ₗ (oneIso D).inv) (d ⊴ₗ (oneIso D).inv)) ≫
          (D.gluingData.singleTensor (one_mul 1) _ _).hom =
      (D.gluingData.singleTensor (one_mul 1) _ _).hom ≫
        ((D.gluingData.single 1).map (c ⊴ₗ (oneIso D).inv) ⊗ₘ
          (D.gluingData.single 1).map (d ⊴ₗ (oneIso D).inv)) :=
    GluingData.singleTensorIso_naturality (one_mul 1) _ _
  rw [GluingData.inclusionμ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_comp_eq, ← Functor.map_comp_assoc, inclusionMul_unitMul, Functor.map_comp,
    Category.assoc, singleIso_naturality, ← singleTensor_placedTensor, Category.assoc,
    Category.assoc, reassoc_of% h, tensorHom_comp_tensorHom_assoc]

/-- The embeddings of `C` are the same as monoidal functors. -/
theorem isMonoidal_inclusionIso : NatTrans.IsMonoidal (inclusionIso D).hom :=
  FieldTheoryResults.isMonoidal_of_tensor (inclusionIso D) fun c d => by
    refine (inclusionμ_placedTensor D c d).trans (congrArg (_ ≫ ·) ?_)
    refine Eq.trans ?_ (Functor.LaxMonoidal.comp_μ D.inclusion D.toGluing c d).symm
    rw [ExtensionData.μ_toGluing]
    exact (Category.id_comp _).symm

end Links5
