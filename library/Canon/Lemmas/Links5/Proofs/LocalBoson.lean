/-
The algebra of a local boson: the published version and the one of the proofs agree.
-/
import Canon.Lemmas.Links5.Proofs.LocalBoson.BosonSum
import Canon.Lemmas.Links5.Proofs.LocalBoson.CentralAlgebra
import Canon.Lemmas.Links5.Proofs.LocalBoson.LocalImage
import Canon.Lemmas.TensorCat.LocalModule.Biproducts
import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
import Canon.Published5.LocalBosonAlgebra

/-!
# The algebra of a local boson in the centre of the category of modules

Let `A` be a separable commutative algebra of a braided monoidal category `C`.  The published
algebra of a local boson is the image of the algebra `A ⊕ M` of local modules in the Drinfeld centre
of the category of right `A`-modules.  The proofs use `Canon.BosonData.centralAlgebra`, in which
modules are idempotents of free modules.  The monoidal equivalence between the two categories of
modules carries the algebra of the proofs to the published one (`nonempty_centralAlgebra_iso`), and
every published algebra arises in this way (`exists_nonempty_centralAlgebra_iso`).

The two differ in this convention: for the same braiding the published half-braiding
`M ⊗_A V ⟶ V ⊗_A M` comes from `c_{M,V}`, the one of the proofs from `c_{V,M}⁻¹`.  So the version of
the proofs is taken for the reverse braiding of `C`.
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj Limits

namespace Links5

open Canon Canon.CentralAlgebra TensorCat TensorCat.CenterTransport

/-- The value of a monoidal functor at an endomorphism of a tensor product is the identity between
the tensor products of the values if and only if the endomorphism is the identity. -/
theorem μ_comp_map_comp_δ_eq_id_iff {D E : Type*} [Category D] [Category E] [MonoidalCategory D]
    [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal] [F.Faithful] {X Y : D} (f : X ⊗ Y ⟶ X ⊗ Y) :
    Functor.LaxMonoidal.μ F X Y ≫ F.map f ≫ Functor.OplaxMonoidal.δ F X Y = 𝟙 _ ↔ f = 𝟙 _ := by
  rw [← F.map_injective.eq_iff, F.map_id, ← cancel_epi (Functor.LaxMonoidal.μ F X Y),
    ← cancel_mono (Functor.OplaxMonoidal.δ F X Y)]
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj A] in
instance : (completionRight A).Faithful :=
  have := functorExtension₂_obj_faithful (freeRight A)
  inferInstanceAs ((functorExtension₂ _ _).obj (freeRight A) ⋙
    (toKaroubiEquivalence (RightMod A)).inverse).Faithful

/-- A local module of the proofs braids trivially with itself if and only if its image does. -/
theorem braiding_localImage_eq_id_iff (P : LocalModules (RevBraided.of A)) :
    (β_ (localImage P) (localImage P)).hom = 𝟙 (localImage P ⊗ localImage P) ↔
      (β_ P P).hom = 𝟙 (P ⊗ P) := by
  have h1 : (LocalMod.toRightMod A).map (β_ (localImage P) (localImage P)).hom =
      Functor.LaxMonoidal.μ (completionRight A) P.obj P.obj ≫
        (completionRight A).map (β_ P P).inv.hom ≫
          Functor.OplaxMonoidal.δ (completionRight A) P.obj P.obj :=
    (Category.id_comp _).symm.trans ((congrArg Center.Hom.f (Functor.LaxBraided.braided
      (F := Published5.RightMod.localCentre A) (localImage P) (localImage P))).trans
        ((Category.comp_id _).trans (halfBraiding_localImage P P.obj)))
  have h2 := μ_comp_map_comp_δ_eq_id_iff (completionRight A) (X := P.obj) (Y := P.obj)
    (β_ P P).inv.hom
  have h3 : (β_ P P).inv.hom = 𝟙 (P.obj ⊗ P.obj) ↔ (β_ P P).hom = 𝟙 (P ⊗ P) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : (β_ P P).inv = 𝟙 (P ⊗ P) := ObjectProperty.hom_ext _ h
      rw [← cancel_epi (β_ P P).inv, Iso.inv_hom_id, h', Category.comp_id]
    · have h' : (β_ P P).inv = 𝟙 (P ⊗ P) := by
        rw [← cancel_epi (β_ P P).hom, Iso.hom_inv_id, h, Category.comp_id]
      exact congrArg (fun f => f.hom) h'
  refine (((LocalMod.toRightMod A).map_injective.eq_iff).symm.trans ?_).trans (h2.trans h3)
  exact ⟨fun h => h1.symm.trans (h.trans
      ((LocalMod.toRightMod A).map_id (localImage P ⊗ localImage P))),
    fun h => h1.trans (h.trans
      ((LocalMod.toRightMod A).map_id (localImage P ⊗ localImage P)).symm)⟩

variable (b : BosonData (LocalModules (RevBraided.of A)))

/-- The isomorphism of the square of the local module of a boson with the unit module. -/
noncomputable def imageSquare : localImage b.obj ⊗ localImage b.obj ≅ 𝟙_ (LocalMod A) :=
  (LocalMod.toRightModFullyFaithful A).preimageIso
    (Functor.Monoidal.μIso (completionRight A) b.obj.obj b.obj.obj ≪≫
      (completionRight A).mapIso ((isLocalModule (RevBraided.of A)).ι.mapIso b.mulIso) ≪≫
        (Functor.Monoidal.εIso (completionRight A)).symm)

/-- The braiding of the local module of a boson with itself is the identity. -/
theorem braiding_localImage :
    (β_ (localImage b.obj) (localImage b.obj)).hom = 𝟙 (localImage b.obj ⊗ localImage b.obj) :=
  (braiding_localImage_eq_id_iff b.obj).2 b.braiding_self

variable (A) in
/-- The comparison of the units of the functor from local modules to the centre is the identity. -/
theorem localCentre_η_f :
    (Functor.OplaxMonoidal.η (Published5.RightMod.localCentre A)).f = 𝟙 (𝟙_ (RightMod A)) :=
  (Category.id_comp _).symm.trans
    (congrArg Center.Hom.f (Functor.Monoidal.ε_η (Published5.RightMod.localCentre A)))

/-- The isomorphism of a boson of the proofs with its local module, in the centre, respects the
isomorphisms of the squares with the unit object. -/
theorem centreIso_tensor_comp (hA : IsSeparableAlgebra A) :
    ((centreIso hA b.obj).hom ⊗ₘ (centreIso hA b.obj).hom) ≫
        Functor.LaxMonoidal.μ (Published5.RightMod.localCentre A) (localImage b.obj)
          (localImage b.obj) ≫ (Published5.RightMod.localCentre A).map (imageSquare b).hom ≫
            Functor.OplaxMonoidal.η (Published5.RightMod.localCentre A) =
      Functor.LaxMonoidal.μ (centerFunctor (completionEquivalence hA)) (LocalModules.centre b.obj)
        (LocalModules.centre b.obj) ≫
          (centerFunctor (completionEquivalence hA)).map (centreSquare b).hom ≫
            Functor.OplaxMonoidal.η (centerFunctor (completionEquivalence hA)) := by
  have h1 : (Functor.OplaxMonoidal.η (centerFunctor (completionEquivalence hA))).f =
      Functor.OplaxMonoidal.η (completionRight A) :=
    (cancel_epi (Functor.LaxMonoidal.ε (completionRight A))).1
      ((congrArg Center.Hom.f
        (Functor.Monoidal.ε_η (centerFunctor (completionEquivalence hA)))).trans
          (Functor.Monoidal.ε_η (completionRight A)).symm)
  have h2 : (LocalMod.toRightMod A).map (imageSquare b).hom =
      Functor.LaxMonoidal.μ (completionRight A) b.obj.obj b.obj.obj ≫
        (completionRight A).map b.mulIso.hom.hom ≫
          Functor.OplaxMonoidal.η (completionRight A) :=
    (LocalMod.toRightModFullyFaithful A).map_preimage _
  refine Center.ext _ _ (Eq.trans ?_ (h2.trans (congrArg₂ (fun s t =>
    Functor.LaxMonoidal.μ (completionRight A) b.obj.obj b.obj.obj ≫
      (completionRight A).map s ≫ t) (centreSquare_hom_f b) h1).symm))
  exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans ((Category.id_comp _).trans
    ((Category.id_comp _).trans ((congrArg (_ ≫ ·) (localCentre_η_f A)).trans
      (Category.comp_id _))))

variable [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]

instance : HasFiniteBiproducts (RevBraided C) :=
  inferInstanceAs (HasFiniteBiproducts C)

instance : HasBinaryBiproducts (LocalMod A) :=
  have := LocalMod.hasFiniteBiproducts A
  hasBinaryBiproducts_of_finite_biproducts _

attribute [local instance] centrePreadditive centreMonoidalPreadditive

instance : (Published5.RightMod.localCentre A).Additive where
  map_add := rfl

instance : (freeRight A).Additive where
  map_add := rfl

instance (hA : IsSeparableAlgebra A) : (centerFunctor (completionEquivalence hA)).Additive where
  map_add {_ _ f g} :=
    have := functorExtension_obj_additive (freeRight A)
    Center.ext _ _ ((completionRight A).map_add (f := f.f) (g := g.f))

/-- **The algebra of a local boson in the proofs is the published one.**  The equivalence between
the idempotents of free modules and the right modules carries `Canon.BosonData.centralAlgebra`, for
the reverse braiding, to the published algebra of the local module of the boson. -/
theorem nonempty_centralAlgebra_iso (hA : IsSeparableAlgebra A) :
    Nonempty ((centerFunctor (completionEquivalence hA)).mapCommMon.obj
      (CommMon.mk b.centralAlgebra) ≅
        Published5.centralBosonAlgebra ⟨Published5.RightMod.localCentre A⟩ (localImage b.obj)
          (imageSquare b) (braiding_localImage b)) :=
  nonempty_iso_of_isBosonSum
    (isBosonSum_obj (centerFunctor (completionEquivalence hA)) (isBosonSum_centralAlgebra b))
    (isBosonSum_obj (Published5.RightMod.localCentre A)
      (isBosonSum_bosonAlgebra (imageSquare b) (braiding_localImage b)))
    (centreIso hA b.obj) (centreIso_tensor_comp b hA)

/-- **Every published algebra of a local boson is one of the proofs.**  A local module with an
isomorphism of its square with the unit and trivial braiding with itself comes from a boson of the
proofs, up to an isomorphism of the algebras. -/
theorem exists_nonempty_centralAlgebra_iso (hA : IsSeparableAlgebra A) (M : LocalMod A)
    (ε : M ⊗ M ≅ 𝟙_ (LocalMod A)) (h : (β_ M M).hom = 𝟙 (M ⊗ M)) :
    ∃ b : BosonData (LocalModules (RevBraided.of A)),
      Nonempty ((centerFunctor (completionEquivalence hA)).mapCommMon.obj
        (CommMon.mk b.centralAlgebra) ≅
          Published5.centralBosonAlgebra ⟨Published5.RightMod.localCentre A⟩ M ε h) := by
  obtain ⟨P, i, p, hip, hpi⟩ :=
    exists_localIdempotent_freeRight hA (M := (LocalMod.toRightMod A).obj M) M.act_local
  let t : M ≅ localImage P := (LocalMod.toRightModFullyFaithful A).preimageIso
    (imageIso (freeRight A) P.obj i p hip hpi)
  have := completionRight_isEquivalence hA
  let s : P.obj ⊗ P.obj ≅ 𝟙_ (ModuleCompletion (centralOf (RevBraided.of A))) :=
    (completionRight A).preimageIso ((Functor.Monoidal.μIso (completionRight A) P.obj P.obj).symm ≪≫
      (LocalMod.toRightMod A).mapIso ((t.symm ⊗ᵢ t.symm) ≪≫ ε) ≪≫
        Functor.Monoidal.εIso (completionRight A))
  have h1 : (β_ (localImage P) (localImage P)).hom = 𝟙 (localImage P ⊗ localImage P) := by
    rw [← cancel_epi (t.hom ⊗ₘ t.hom), BraidedCategory.braiding_naturality, h, Category.id_comp,
      Category.comp_id]
  let b : BosonData (LocalModules (RevBraided.of A)) :=
    { obj := P
      mulIso := (isLocalModule (RevBraided.of A)).isoMk s
      braiding_self := (braiding_localImage_eq_id_iff P).1 h1 }
  have key : ∀ {f : (completionRight A).obj P.obj ⊗ (completionRight A).obj P.obj ⟶ 𝟙_ _}
      {g : P.obj ⊗ P.obj ⟶ 𝟙_ _}, (completionRight A).map g =
        Functor.OplaxMonoidal.δ (completionRight A) P.obj P.obj ≫ f ≫
          Functor.LaxMonoidal.ε (completionRight A) →
        Functor.LaxMonoidal.μ (completionRight A) P.obj P.obj ≫ (completionRight A).map g ≫
          Functor.OplaxMonoidal.η (completionRight A) = f := fun hg => by
    rw [hg]
    simp
  have h2 : (LocalMod.toRightMod A).map (imageSquare b).hom =
      (LocalMod.toRightMod A).map ((t.symm ⊗ᵢ t.symm) ≪≫ ε).hom :=
    ((LocalMod.toRightModFullyFaithful A).map_preimage _).trans
      (key ((completionRight A).map_preimage _))
  have h3 : (t.hom ⊗ₘ t.hom) ≫ (imageSquare b).hom = ε.hom := by
    rw [(LocalMod.toRightMod A).map_injective h2]
    simp [tensorHom_comp_tensorHom_assoc]
  obtain ⟨e⟩ := nonempty_centralAlgebra_iso b hA
  obtain ⟨f⟩ := nonempty_iso_of_isBosonSum (isBosonSum_bosonAlgebra ε h)
    (isBosonSum_bosonAlgebra (imageSquare b) h1) t h3
  exact ⟨b, ⟨e ≪≫ ((Published5.RightMod.localCentre A).mapCommMon.mapIso f).symm⟩⟩

end Links5
