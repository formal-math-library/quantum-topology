import Canon.Lemmas.CategoryTheory.Sites.LocallyFlatFamilies
import Canon.Lemmas.Supplements.WebsterWilliamson.LimitCohomology.WeilSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.SchemeSystems

/-!
# The global sections of a Weil sheaf on a variety

Let `X` be a separated scheme locally of finite type over a finite field, regarded as the quotient
of `X` by the trivial group. The global sections over an algebraic extension `F` of the field of a
Weil sheaf on `X` are those of its restriction to the étale site of the base change of `X` to `F`.

## Main definitions

* `WebsterWilliamson.SmallSite.weilRestriction X F R`: the restriction to the étale site.
* `WebsterWilliamson.SmallSite.sectionsIso X F R`: the global sections.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme GrothendieckTopology

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack LisseEtale

/-- The underlying abelian group of a representation. -/
abbrev repGroup (R G : Type) [CommRing R] [Monoid G] : Rep.{1} R G ⥤ AddCommGrpCat.{1} :=
  forget₂ (Rep.{1} R G) (ModuleCat.{1} R) ⋙ forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1}

/-- The sections of abelian sheaves over the whole scheme. -/
abbrev wholeSections (Y : Scheme.{0}) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation _ _).obj (op (Scheme.Etale.mk (𝟙 Y)))

section

variable {R : Type} [CommRing R] {X : Scheme.{0}}

/-- The structure map of an étale scheme over `X`. -/
def toSelf (U : X.Etale) : U ⟶ Scheme.Etale.mk (𝟙 X) :=
  (MorphismProperty.Over.mkIdTerminal _ _).from U

theorem eq_toSelf {U : X.Etale} (f : U ⟶ Scheme.Etale.mk (𝟙 X)) : f = toSelf U :=
  (MorphismProperty.Over.mkIdTerminal _ _).hom_ext _ _

variable (N : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R))

/-- The compatible families of sections of a sheaf over the affine étale schemes. -/
def compatibleFamilies : AddSubgroup (∀ c : X.AffineEtale, N.obj.obj (op c)) where
  carrier := {t | ∀ ⦃c d⦄ (f : c ⟶ d), N.obj.map f.op (t d) = t c}
  add_mem' hs ht _ _ f := (map_add _ _ _).trans (congrArg₂ _ (hs f) (ht f))
  zero_mem' _ _ _ := map_zero _
  neg_mem' ht _ _ f := (map_neg _ _).trans (congrArg _ (ht f))

/-- The family of sections over the affine étale schemes of a global section. -/
def familyOfSection : ((abelianSheaf R X).obj N).obj.obj (op (Scheme.Etale.mk (𝟙 X))) →+
    compatibleFamilies N where
  toFun x := ⟨fun c ↦ (sectionEquiv N c).symm
    (((abelianSheaf R X).obj N).obj.map (toSelf _).op x), fun c d f ↦ by
      rw [AddEquiv.eq_symm_apply, ← map_sectionEquiv, AddEquiv.apply_symm_apply,
        ← Functor.map_comp_apply, ← op_comp, eq_toSelf (_ ≫ _)]⟩
  map_zero' := Subtype.ext (funext fun _ ↦ by simp)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp)

/-- A compatible family of sections of a sheaf over the affine étale schemes comes from one section
over the whole scheme. -/
theorem bijective_familyOfSection : Function.Bijective (familyOfSection N) := by
  let M := (abelianSheaf R X).obj N
  refine Function.bijective_iff_existsUnique _ |>.2 fun t ↦ ?_
  obtain ⟨s, ⟨hs, hs'⟩, h⟩ := IsLocallyFlat.existsUnique_family (T := X.smallEtaleTopology)
    (G := Scheme.AffineEtale.Spec X) (K := M.obj ⋙ CategoryTheory.forget _)
    ((isSheaf_iff_isSheaf_of_type _ _).1 (HasSheafCompose.isSheaf M.obj M.property))
    (t := fun c ↦ sectionEquiv N c (t.1 c)) fun f ↦
      (map_sectionEquiv f _).trans (congrArg (sectionEquiv N _) (t.2 f))
  refine ⟨s _, Subtype.ext (funext fun c ↦ ?_), fun x hx ↦ ?_⟩
  · refine (sectionEquiv N c).symm_apply_eq.2 ((hs _).trans (hs' c))
  · have h' := h (fun U ↦ M.obj.map (toSelf U).op x) ⟨fun {U V} f ↦
      (Functor.map_comp_apply M.obj (toSelf V).op f.op x).symm.trans
        (congr(M.obj.map $(eq_toSelf (f ≫ toSelf V)).op x)), fun c ↦
          ((sectionEquiv N c).symm_apply_eq.1 congr(($hx).1 c))⟩
    have h₁ : M.obj.map (𝟙 (op (Scheme.Etale.mk (𝟙 X)))) x = M.obj.map (toSelf _).op x :=
      congr(M.obj.map $(eq_toSelf (𝟙 _)).op x)
    exact (congr($(M.obj.map_id _) x)).symm.trans (h₁.trans congr($h' _))

theorem familyOfSection_map {N L : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R)}
    (φ : N ⟶ L) (x : ((abelianSheaf R X).obj N).obj.obj (op (Scheme.Etale.mk (𝟙 X))))
    (c : X.AffineEtale) : (familyOfSection L (((abelianSheaf R X).map φ).hom.app _ x)).1 c =
      φ.hom.app _ ((familyOfSection N x).1 c) := by
  refine (sectionEquiv L c).symm_apply_eq.2 ?_
  rw [← map_abelianSheaf_app]
  refine (NatTrans.naturality_apply ((abelianSheaf R X).map φ).hom _ x).symm.trans ?_
  exact congrArg (((abelianSheaf R X).map φ).hom.app _) ((sectionEquiv N c).apply_symm_apply _).symm

end

section

variable {k : Type} [Field k] [Fintype k] {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  [IsSeparated X.hom] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type}
  [CommRing R]

/-- The family of sections over the affine étale schemes of a global section of a Weil sheaf. -/
def familyOfWeilSection (V : WeilModule (schemeStack X) F R) :
    (WeilModule.sections (schemeStack X) F R).obj V →+
      compatibleFamilies ((toEtaleSite X F R).obj ((WeilModule.forget _ F R).obj V)) where
  toFun (s : Weil.globalSections ((WeilModule.const _ F R).obj V).obj.a) :=
    ⟨fun c ↦ s.1 (op 0) (op ((etaleToLisse X F).obj c)), fun _ _ _ ↦ s.2.1 (op 0) _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A compatible family of sections over the affine étale schemes comes from one global section of
the Weil sheaf. -/
theorem bijective_familyOfWeilSection (V : WeilModule (schemeStack X) F R) :
    Function.Bijective (familyOfWeilSection V) := by
  let K := (WeilModule.forget _ F R).obj V
  let Γ := Weil.globalSections ((WeilModule.const _ F R).obj V).obj.a
  refine Function.bijective_iff_existsUnique _ |>.2 fun t ↦ ?_
  obtain ⟨s, ⟨hs, hs'⟩, h⟩ := IsLocallyFlat.existsUnique_family
    (T := lisseEtaleTopology (schemeStack X) F) (G := etaleToLisse X F)
    (K := K.obj ⋙ CategoryTheory.forget _) ((isSheaf_iff_isSheaf_of_type _ _).1
      (HasSheafCompose.isSheaf K.obj K.property)) (t := t.1) fun f ↦ t.2 f
  let s' : Γ := ⟨fun _ p ↦ s p.unop, fun _ _ _ f ↦ hs f.unop, fun _ _ _ _ ↦ rfl⟩
  refine ⟨s', Subtype.ext (funext hs'), fun (x : Γ) hx ↦ Subtype.ext (funext₂ fun m p ↦ ?_)⟩
  have h' := h (fun p ↦ x.1 (op 0) (op p)) ⟨fun f ↦ x.2.1 (op 0) f.op, fun c ↦ congr(($hx).1 c)⟩
  exact (x.2.2 (homOfLE m.unop.zero_le).op p).trans congr($h' p.unop)

variable (X F R) in
/-- The abelian sheaf on the étale site of a Weil sheaf. -/
abbrev weilRestriction : WeilModule (schemeStack X) F R ⥤
    Sheaf (baseChange X F).smallEtaleTopology AddCommGrpCat.{0} :=
  WeilModule.forget _ F R ⋙ etaleRestriction X F R

/-- The global sections of a Weil sheaf over the algebraic closure are those of its restriction to
the étale site. -/
def sectionsEquiv (V : WeilModule (schemeStack X) F R) :
    (WeilModule.sections (schemeStack X) F R).obj V ≃+
      (weilRestriction X F R ⋙ wholeSections _).obj V :=
  (AddEquiv.ofBijective _ (bijective_familyOfWeilSection V)).trans
    (AddEquiv.ofBijective _ (bijective_familyOfSection _)).symm

theorem familyOfSection_sectionsEquiv {V : WeilModule (schemeStack X) F R}
    (s : (WeilModule.sections (schemeStack X) F R).obj V) :
    familyOfSection _ (sectionsEquiv V s) = familyOfWeilSection V s :=
  (AddEquiv.ofBijective _ (bijective_familyOfSection _)).apply_symm_apply _

theorem sectionsEquiv_map {V W : WeilModule (schemeStack X) F R} (φ : V ⟶ W)
    (s : (WeilModule.sections (schemeStack X) F R).obj V) :
    sectionsEquiv W ((WeilModule.sections _ F R).map φ s) =
      (weilRestriction X F R ⋙ wholeSections _).map φ (sectionsEquiv V s) := by
  refine (bijective_familyOfSection _).1 (Subtype.ext (funext fun c ↦ ?_))
  rw [familyOfSection_sectionsEquiv]
  refine Eq.trans ?_ (familyOfSection_map _ _ c).symm
  rw [familyOfSection_sectionsEquiv]
  rfl

variable (X F R) in
/-- The global sections of Weil sheaves, without the action of the Weil group. -/
def sectionsIso : WeilModule.sections (schemeStack X) F R ⋙ repGroup R _ ≅
    weilRestriction X F R ⋙ wholeSections _ ⋙ AddCommGrpCat.uliftFunctor.{1, 0} :=
  NatIso.ofComponents (fun V ↦ ((sectionsEquiv V).trans AddEquiv.ulift.symm).toAddCommGrpIso)
    fun φ ↦ AddCommGrpCat.ext fun s ↦ congrArg ULift.up (sectionsEquiv_map φ s)

end

end WebsterWilliamson.SmallSite
