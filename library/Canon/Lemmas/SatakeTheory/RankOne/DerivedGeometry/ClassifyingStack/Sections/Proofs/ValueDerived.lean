import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.Detection
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.CofreeComplex
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Sections.CofreeValue
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Sections.OriginBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.ValueAtCofree
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.VectorSpaces.Proofs.DerivedCategory

/-!
# The derived value of sections at the origin

The value of sections at the origin, moved to the field by base change, is a functor to the
derived category of vector spaces.  It detects isomorphisms, on complexes of representations it
forgets the coaction, and maps into the sections of cofree complexes are the maps of values.

## Main results

* `DerivedGeometry.Comod.exists_valueDerived`.
-/

universe w u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry.Koszul
open SSet.Truncated (HomotopyCategory mapHomotopyCategory mapHomotopyCategory_homMk)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

/-- Two arrows that are equal as arrows, up to isomorphisms at both ends, give one square. -/
theorem square_of_arrowMk_eq {C : Type*} [Category C] {A B A' B' P Q : C} {a : A ⟶ B}
    {b : A' ⟶ B'} (h : Arrow.mk a = Arrow.mk b) (hA : A = A') (hB : B = B') {p : A' ⟶ P}
    {q : B' ⟶ Q} {m : P ⟶ Q} (hm : b ≫ q = p ≫ m) :
    a ≫ eqToHom hB ≫ q = (eqToHom hA ≫ p) ≫ m := by
  subst hA hB
  obtain rfl : a = b := (Arrow.mk_inj _ _).1 h
  simpa using hm

/-- A comparison on an object, followed by a map, is the comparison at its other end after the
image of a map lying over it. -/
theorem map_comp_comparison {A B D : Type*} [Category A] [Category B] [Category D] {E : A ⥤ B}
    {Q : D ⥤ B} {a a' b b' : A} {p q r s v : D} {κ : a ⟶ a'} {η' : a' ⟶ b'} {η : a ⟶ b}
    {m : b ⟶ b'} (hκ : κ ≫ η' = η ≫ m) {ι : E.obj b ⟶ Q.obj p} {ι' : E.obj b' ⟶ Q.obj q}
    {t : p ⟶ q} (hι : E.map m ≫ ι' = ι ≫ Q.map t) {i : p ⟶ r} {c : r ⟶ s} {e : s ≅ q}
    (ht : t = i ≫ c ≫ e.hom) (ρ : s ⟶ v) {β : E.obj a ⟶ Q.obj r}
    (hβ : β = E.map η ≫ ι ≫ Q.map i) :
    β ≫ Q.map (c ≫ ρ) = E.map κ ≫ E.map η' ≫ ι' ≫ Q.map (e.inv ≫ ρ) := by
  rw [← E.map_comp_assoc, hκ, E.map_comp_assoc, reassoc_of% hι, hβ, Category.assoc,
    Category.assoc, ← Q.map_comp, ← Q.map_comp, ht, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- An edge of the modules with the simplex of a chain map, as an arrow of the homotopy category
of modules. -/
theorem arrowMk_homMk_eq_moduleHo_map {k : Type u} [Field k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P Q : SemifreeModuleCat R.1.obj} (g : P ⟶ Q)
    {x y : (moduleCategory R) _⦋0⦌} (e : SSet.Edge x y)
    (he : e.edge = (chainMapEdge (DGModule.homCycleOfHom g.hom)).edge) :
    Arrow.mk (HomotopyCategory.homMk e.toTruncated) = Arrow.mk ((moduleHo R).map g) := by
  let Φ := nerveMap (moduleFunctor R) ≫ CoherentNerve.ofNerve (semifreeModules R).Obj ≫
    toModuleCategory R
  let e' := (nerve.edgeMk g).map Φ
  have he' : e'.edge = e.edge := by
    refine Eq.trans ?_ ((toModuleCategory_edge g.hom).trans he.symm)
    exact congrArg ((CoherentNerve.ofNerve (semifreeModules R).Obj ≫ toModuleCategory R).app
      (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have key : ∀ {a b : (moduleCategory R) _⦋0⦌} (e' : SSet.Edge a b), e'.edge = e.edge →
      Arrow.mk (HomotopyCategory.homMk e.toTruncated) =
        Arrow.mk (HomotopyCategory.homMk e'.toTruncated) := by
    intro a b e' h
    obtain rfl : a = x := e'.src_eq.symm.trans ((congrArg _ h).trans e.src_eq)
    obtain rfl : b = y := e'.tgt_eq.symm.trans ((congrArg _ h).trans e.tgt_eq)
    obtain rfl : e' = e := SSet.Edge.ext h
    rfl
  exact (key e' he').trans
    (congrArg Arrow.mk (mapHomotopyCategory_homMk _ (nerve.edgeMk g).toTruncated).symm)

namespace Comod

open _root_.DerivedGeometry.ComoduleTuple SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple
  _root_.DerivedGeometry.ComoduleComplex SatakeTheory.RankOne.DerivedGeometry.ComoduleComplex
  _root_.DerivedGeometry.TrivialTorsors SatakeTheory.RankOne.DerivedGeometry.TrivialTorsors

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k) in
/-- Base change to the field, on the homotopy categories of modules. -/
abbrev baseChangeHo :
    hoFunctor.obj (moduleCategory (resolvedGround k)) ⥤
      hoFunctor.obj (moduleCategory (groundSemifree k)) :=
  mapHomotopyCategory ((truncation 2).map (moduleCategoryBaseChange (R := resolvedGround k)
    (S := groundSemifree k) (resolvedToGround k)))

variable (k H) in
/-- The value at the origin, moved to the field. -/
abbrev valueHo :
    hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1}) ⥤
      hoFunctor.obj (moduleCategory (groundSemifree k)) :=
  mapHomotopyCategory ((truncation 2).map (sectionsValueUnderlying k H)) ⋙ baseChangeHo k

/-- The base change of the resolved extension of a complex, as a semifree complex. -/
abbrev originObj (M : ComoduleComplex k H) : SemifreeModuleCat (groundAlgebra k).obj :=
  (originModule M).baseChange (resolvedToGround k).hom

/-- The map onto the model, in the category of semifree complexes. -/
abbrev originArrow (M : ComoduleComplex k H) : originObj M ⟶ M.model :=
  InducedCategory.homMk (originModelMap M)

/-- The class of the map onto the model is invertible. -/
theorem isIso_moduleHo_originArrow (M : ComoduleComplex k H) :
    IsIso ((moduleHo (groundSemifree k)).map (originArrow M)) := by
  have := isLocalization_moduleHo (groundSemifree k)
  exact Localization.inverts (moduleHo (groundSemifree k))
    (SemifreeModuleCat.quasiIsomorphisms (groundAlgebra k).obj) _
      (quasiIsomorphisms_originModelMap M)

/-- The image of a map with the edge of a chain map is the class of its base change. -/
theorem arrowMk_baseChangeHo_map {P Q : SemifreeModule (resolvedGround k).1.obj}
    (g : P.toDGModule ⟶ Q.toDGModule) {x y : (moduleCategory (resolvedGround k)) _⦋0⦌}
    (e : SSet.Edge x y) (he : e.edge = (chainMapEdge (DGModule.homCycleOfHom g)).edge) :
    Arrow.mk ((baseChangeHo k).map (HomotopyCategory.homMk e.toTruncated)) =
      Arrow.mk ((moduleHo (groundSemifree k)).map (InducedCategory.homMk
        (SemifreeModule.baseChangeHom (resolvedToGround k).hom g) :
          @Quiver.Hom (SemifreeModuleCat (groundAlgebra k).obj) _
            (P.baseChange (resolvedToGround k).hom) (Q.baseChange (resolvedToGround k).hom))) := by
  refine (congrArg Arrow.mk (mapHomotopyCategory_homMk _ e.toTruncated)).trans
    (arrowMk_homMk_eq_moduleHo_map (R := groundSemifree k) _
      (e.map (moduleCategoryBaseChange (R := resolvedGround k) (S := groundSemifree k)
        (resolvedToGround k))) ?_)
  exact (congrArg _ he).trans (moduleCategoryBaseChange_chainMapEdge _ g)

/-- The value of the image of a map of complexes is the class of a map that the maps onto the
models carry to the map of the models. -/
theorem exists_valueHo_map {M N : ComoduleComplex k H}
    (φ : ComoduleTuple.point M ⟶ ComoduleTuple.point N) :
    ∃ b : originObj M ⟶ originObj N,
      Arrow.mk ((toSectionsHo k H ⋙ valueHo k H).map φ) =
        Arrow.mk ((moduleHo (groundSemifree k)).map b) ∧
      b ≫ originArrow N = originArrow M ≫ (modelModule k H).map φ := by
  obtain ⟨g, hg, hsq⟩ := exists_originModule_map φ
  refine ⟨InducedCategory.homMk (SemifreeModule.baseChangeHom _ g), ?_,
    InducedCategory.hom_ext hsq⟩
  refine (congrArg Arrow.mk (congrArg (baseChangeHo k).map (mapHomotopyCategory_homMk _
    ((nerve.edgeMk φ).map (toSectionsUnderlying k H)).toTruncated))).trans ?_
  exact arrowMk_baseChangeHo_map g _ hg

/-- The value of the section of a complex is that of its resolved extension. -/
theorem valueHo_obj (M : ComoduleComplex k H) :
    (valueHo k H).obj ((toSectionsHo k H).obj (ComoduleTuple.point M)) =
      (moduleHo (groundSemifree k)).obj (originObj M) := by
  obtain ⟨b, hb, -⟩ := exists_valueHo_map (𝟙 (ComoduleTuple.point M))
  exact congrArg Arrow.leftFunc.obj hb

/-- The value of the section of an object over the point. -/
theorem valueHo_obj_point (X : Point k H) :
    (toSectionsHo k H ⋙ valueHo k H).obj X =
      (moduleHo (groundSemifree k)).obj (originObj (complexOf X)) := by
  obtain ⟨M, rfl⟩ := exists_eq_point X
  exact valueHo_obj M

/-- The value of the section of a complex, compared with its model. -/
def valueHoIsoApp (X : Point k H) :
    (toSectionsHo k H ⋙ valueHo k H).obj X ≅
      (modelModule k H ⋙ moduleHo (groundSemifree k)).obj X :=
  eqToIso (valueHo_obj_point X) ≪≫
    @asIso _ _ _ _ ((moduleHo (groundSemifree k)).map (originArrow (complexOf X)))
      (isIso_moduleHo_originArrow (complexOf X))

/-- The comparison with the models is natural. -/
theorem valueHoIsoApp_naturality {X Y : Point k H} (φ : X ⟶ Y) :
    (toSectionsHo k H ⋙ valueHo k H).map φ ≫ (valueHoIsoApp Y).hom =
      (valueHoIsoApp X).hom ≫ (modelModule k H ⋙ moduleHo (groundSemifree k)).map φ := by
  obtain ⟨M, rfl⟩ := exists_eq_point X
  obtain ⟨N, rfl⟩ := exists_eq_point Y
  obtain ⟨b, hb, hsq⟩ := exists_valueHo_map φ
  exact square_of_arrowMk_eq hb (valueHo_obj M) (valueHo_obj N)
    (((moduleHo _).map_comp _ _).symm.trans ((congrArg (moduleHo _).map hsq).trans
      ((moduleHo _).map_comp _ _)))

variable (k H) in
/-- **The value of sections of complexes is the models.** -/
def valueHoIso :
    toSectionsHo k H ⋙ valueHo k H ≅ modelModule k H ⋙ moduleHo (groundSemifree k) :=
  NatIso.ofComponents valueHoIsoApp fun φ => valueHoIsoApp_naturality φ

variable (k H) in
/-- The value at the origin detects isomorphisms. -/
theorem isIso_of_isIso_valueHo_map
    {X Y : hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1})} (f : X ⟶ Y)
    (hf : IsIso ((valueHo k H).map f)) : IsIso f := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (underlying (sectionsProj k H) : SSet.{u + 1}) :=
    have := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration.1
    quasicategory_fibre _ _
  have := quasicategory_moduleCategory (resolvedGround k)
  have : (baseChangeHo k).IsEquivalence := isEquivalence_baseChange_resolvedToGround k
  have hv : IsIso ((mapHomotopyCategory ((truncation 2).map
      (sectionsValueUnderlying k H))).map f) :=
    @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ (baseChangeHo k)
      (Functor.FullyFaithful.ofFullyFaithful _) _ _ _ hf
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective Y
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  refine (isInvertibleEdge_iff_isIso_homMk e).1
    ((isInvertibleEdge_iff_edge e).1 ((isInvertibleEdge_iff_sectionsValueUnderlying e).2 ?_))
  rw [mapHomotopyCategory_homMk] at hv
  exact (isInvertibleEdge_iff_edge _).2
    ((isInvertibleEdge_iff_isIso_homMk (e.map (sectionsValueUnderlying k H))).2 hv)

/-- A map to a complex with trivial coaction through which the coaction is bijective has a map of
values that lies over the map of the models and makes maps into the sections maps of values. -/
theorem exists_counitValueHom {M W : ComoduleComplex k H}
    (hW : ∀ w, W.toComod.coact w = w ⊗ₜ[k] (1 : H))
    (ε : M.toComod.carrier →ₗ[k] W.toComod.carrier)
    (hε : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → ε x ∈ W.deg n)
    (hd : ∀ x, ε (M.diff x) = W.diff (ε x))
    (hbij : Function.Bijective (ε.rTensor H ∘ₗ M.toComod.coact)) :
    ∃ κ : (mapHomotopyCategory ((truncation 2).map (sectionsValueUnderlying k H))).obj
        ((toSectionsHo k H).obj (ComoduleTuple.point M)) ⟶
        (mapHomotopyCategory ((truncation 2).map (sectionsValueUnderlying k H))).obj
          ((toSectionsHo k H).obj (ComoduleTuple.point W)),
      (baseChangeHo k).map κ ≫ (valueHoIsoApp (ComoduleTuple.point W)).hom =
        (valueHoIsoApp (ComoduleTuple.point M)).hom ≫ (moduleHo (groundSemifree k)).map
          (InducedCategory.homMk (modelHom (counitHom ε hε hd)) :
            @Quiver.Hom (SemifreeModuleCat (groundAlgebra k).obj) _ M.model W.model) ∧
      ∀ X, Function.Bijective fun f : X ⟶ (toSectionsHo k H).obj (ComoduleTuple.point M) =>
        (mapHomotopyCategory ((truncation 2).map (sectionsValueUnderlying k H))).map f ≫ κ := by
  obtain ⟨γ, hγ⟩ := exists_counitValueEdge hW ε hε hd
  obtain ⟨g, hg, hsq⟩ := exists_counit_originModule hW ε hε hd
  have hκ := arrowMk_baseChangeHo_map g γ (Subtype.ext (Subtype.ext (hγ.trans hg.symm)))
  refine ⟨HomotopyCategory.homMk γ.toTruncated, ?_, fun X => ?_⟩
  · refine square_of_arrowMk_eq hκ (valueHo_obj M) (valueHo_obj W) ?_
    refine ((moduleHo (groundSemifree k)).map_comp _ _).symm.trans ?_
    refine (congrArg (moduleHo (groundSemifree k)).map (InducedCategory.hom_ext hsq)).trans ?_
    exact (moduleHo (groundSemifree k)).map_comp (originArrow M) _
  · obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    exact bijective_map_sectionsValueUnderlying_comp_counit hW ε hε hd hbij x γ hγ

variable [HasDerivedCategory.{w} (Comod.{u, u, u} k H)]
  [HasDerivedCategory.{w} (ModuleCat.{u} k)]

variable (k H) in
/-- **The derived value of sections.** A functor from the sections to the derived category of
vector spaces that detects isomorphisms and, for every functor from the derived category of
comodules that gives the sections of complexes, forgets the coaction and makes maps into images
of cofree objects the maps of values. -/
theorem exists_valueDerived :
    ∃ U : hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1}) ⥤
        DerivedCategory (ModuleCat.{u} k),
      (∀ {X Y} (f : X ⟶ Y), IsIso (U.map f) → IsIso f) ∧
      ∀ (Φ : DerivedCategory (Comod.{u, u, u} k H) ⥤
          hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1})),
        Nonempty (toCochainFunctor k H ⋙ DerivedCategory.Q ⋙ Φ ≅ toSectionsHo k H) →
        ∃ α : Φ ⋙ U ≅ _root_.Comod.forgetDerived k H, ∀ X W, Function.Bijective
          (_root_.Comod.valueAtCofree Φ α :
            (X ⟶ Φ.obj ((_root_.Comod.cofreeDerived k H).obj W)) → _) := by
  obtain ⟨E, ⟨ι⟩⟩ := exists_equivalence_ho_vect_derivedCategory (k := k)
  have : (baseChangeHo k).IsEquivalence := isEquivalence_baseChange_resolvedToGround k
  let U := valueHo k H ⋙ E.functor
  let β : toSectionsHo k H ⋙ U ≅ toCochainFunctor k H ⋙
      (_root_.Comod.forget k H).mapHomologicalComplex _ ⋙ DerivedCategory.Q :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (valueHoIso k H) E.functor ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (modelModule k H) ι ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (modelModuleIso k H).symm DerivedCategory.Q ≪≫
      Functor.associator _ _ _
  refine ⟨U, fun {X Y} f hf => ?_, fun Φ hΦ => ?_⟩
  · have : IsIso (E.functor.map ((valueHo k H).map f)) := hf
    exact isIso_of_isIso_valueHo_map k H f (isIso_of_reflects_iso _ E.functor)
  refine Comod.exists_bijective_valueAtCofree (toCochainFunctor k H) (toSectionsHo k H) U β
    (fun V => ?_) Φ hΦ.some
  obtain ⟨M, W, ε, hε, hd, hW, hbij, θ, ρ, hθ⟩ := exists_cofreeComplex (H := H) V
  refine ⟨ComoduleTuple.point M, θ, fun X => ?_⟩
  obtain ⟨κ, hκη, hP⟩ := exists_counitValueHom hW ε hε hd hbij
  let m : @Quiver.Hom (SemifreeModuleCat (groundAlgebra k).obj) _ M.model W.model :=
    InducedCategory.homMk (modelHom (counitHom ε hε hd))
  have hc := toCochainVect_map_modelHom_counitHom ε hε hd
  let j : (baseChangeHo k ⋙ E.functor).obj ((mapHomotopyCategory ((truncation 2).map
      (sectionsValueUnderlying k H))).obj ((toSectionsHo k H).obj (ComoduleTuple.point W))) ≅
      DerivedCategory.Q.obj V :=
    E.functor.mapIso (valueHoIsoApp (ComoduleTuple.point W)) ≪≫ ι.app _ ≪≫
      DerivedCategory.Q.mapIso (W.modelCochainIso.symm ≪≫ ρ)
  refine (congrArg Function.Bijective (funext fun f => ?_)).mpr
    ((Iso.homToEquiv j).bijective.comp
      (((Functor.FullyFaithful.ofFullyFaithful (baseChangeHo k ⋙ E.functor)).map_bijective
        _ _).comp (hP X)))
  refine (congrArg (fun t : ((_root_.Comod.forget k H).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M.toCochain ⟶ V =>
        U.map f ≫ β.hom.app (ComoduleTuple.point M) ≫ DerivedCategory.Q.map t) hθ).trans ?_
  change _ = E.functor.map ((baseChangeHo k).map ((mapHomotopyCategory ((truncation 2).map
      (sectionsValueUnderlying k H))).map f ≫ κ)) ≫ j.hom
  refine Eq.trans ?_ (congrArg (· ≫ j.hom) ((congrArg E.functor.map
    ((baseChangeHo k).map_comp _ κ)).trans (E.functor.map_comp _ _))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (U.map f ≫ ·) ?_
  refine (map_comp_comparison (E := E.functor) (Q := DerivedCategory.Q)
    (t := (SemifreeModuleCat.toCochainVect k).map m) hκη (ι.hom.naturality m)
    (e := W.modelCochainIso) hc ρ.hom ?_).trans
    (congrArg (E.functor.map _ ≫ ·) rfl)
  simp [β, valueHoIso, modelModuleIso]
  exact Category.id_comp _

end Comod

end SatakeTheory.RankOne.DerivedGeometry
