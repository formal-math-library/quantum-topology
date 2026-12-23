import Canon.Lemmas.InfinityCat.Descent.TransportComposite
import Canon.Lemmas.InfinityCat.Descent.TransportUniversal
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.TransportFormula
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleObjectFibre

/-!
# Classes of objects over tuples

An object over a tuple of colours, in the homotopy category of a full family of sheaves on spaces
over operations, has a sheaf at each position of the tuple.  Over a tuple with one position its
isomorphism class determines the object, and strongly cocartesian arrows multiply the classes.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10.

## Main definitions and results

* `SatakeTheory.objectClass`: the class of the sheaf at a position.
* `SatakeTheory.pullbackClass_objectClass`: the class at the end of a strongly cocartesian arrow.
* `SatakeTheory.exists_iso_of_objectClass_eq`, `SatakeTheory.exists_objectClass_eq`: objects of a class.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- Isomorphisms over an identity come from a model of the fibre. -/
theorem _root_.CategoryTheory.Functor.IsFibreModel.nonempty_iso {𝒮 𝒳 A : Type*} [Category* 𝒮]
    [Category* 𝒳] [Category* A] {π : 𝒳 ⥤ 𝒮} {R : 𝒮} {ι : A ⥤ 𝒳} (h : π.IsFibreModel R ι) {x y : A}
    (e : ι.obj x ≅ ι.obj y) (he : π.IsHomLift (𝟙 R) e.hom) : Nonempty (x ≅ y) := by
  obtain ⟨f, hf⟩ := h.exists_map_eq e.hom he
  obtain ⟨g, hg⟩ := h.exists_map_eq e.inv inferInstance
  exact ⟨f, g, h.map_injective (by simp [hf, hg]), h.map_injective (by simp [hf, hg])⟩

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} (hW : SSet.leftFibrations (lift ω a))
  {P : Set ((operationSheaves ω a) _⦋0⦌)} (hP : IsClosedUnderEquivalences P)

/-- The sheaf at a position of the objects of the fibre over a tuple. -/
def fibreSheaf {Z : O} (c : Fin (π.obj Z).card) :
    (fibre (fullPartProj P) (ComposableArrows.mk₀ Z) : SSet.{u + 1}) ⟶
      (QCoh (positionPrestack hW (ComposableArrows.mk₀ Z) c) : SSet.{u + 1}) :=
  (exists_isPositionSheaf hW hP (ComposableArrows.mk₀ Z) c).choose

theorem isPositionSheaf_fibreSheaf {Z : O} (c : Fin (π.obj Z).card) :
    IsPositionSheaf hW (fibreSheaf hW hP c) :=
  (exists_isPositionSheaf hW hP (ComposableArrows.mk₀ Z) c).choose_spec

variable [InnerFibration (fullPartProj P)] {Y Z : O}
  {x y : ((truncation 2).obj (InfinityCat.fullSubcomplex _ P : SSet.{u + 1})).HomotopyCategory}

/-- **The class of the sheaf at a position** of an object of the homotopy category over a tuple. -/
def objectClass (hy : (indexFunctor (fullPartProj P)).obj y = Z) (c : Fin (π.obj Z).card) :
    SheafClasses (positionPrestack hW (ComposableArrows.mk₀ Z) c) :=
  sheafClass ((fibreSheaf hW hP c).app _ (exists_fibre_vertex_mk y hy).choose)

/-- The class of an object of the fibre. -/
theorem objectClass_mk {v : (fibreQCat (fullPartProj P) Z).obj _⦋0⦌}
    (hv : (indexFunctor (fullPartProj P)).obj (HomotopyCategory.mk v.1) = Z)
    (c : Fin (π.obj Z).card) :
    objectClass hW hP hv c = sheafClass ((fibreSheaf hW hP c).app _ v) := by
  have h := exists_fibre_vertex_mk (p := fullPartProj P) (HomotopyCategory.mk v.1) hv
  have h' : v = h.choose := Subtype.ext (congrArg (fun z => z.as.as) h.choose_spec)
  exact congrArg (fun z => sheafClass ((fibreSheaf hW hP c).app _ z)) h'.symm

/-- Isomorphic objects have sheaves of one class. -/
theorem objectClass_eq_of_iso (hx : (indexFunctor (fullPartProj P)).obj x = Z)
    (hy : (indexFunctor (fullPartProj P)).obj y = Z) (e : x ≅ y)
    (he : (indexFunctor (fullPartProj P)).IsHomLift (𝟙 Z) e.hom) (c : Fin (π.obj Z).card) :
    objectClass hW hP hx c = objectClass hW hP hy c := by
  obtain ⟨v, rfl⟩ := exists_fibre_vertex_mk x hx
  obtain ⟨w, rfl⟩ := exists_fibre_vertex_mk y hy
  rw [objectClass_mk, objectClass_mk]
  obtain ⟨i⟩ := (isFibreModel_fibreHo (p := fullPartProj P) Z).nonempty_iso
    (x := HomotopyCategory.mk v) (y := HomotopyCategory.mk w) e he
  exact sheafClass_eq_iff.2 ⟨(hoFunctor.map (fibreSheaf hW hP c)).toFunctor.mapIso i⟩

omit [InnerFibration (fullPartProj P)] in
/-- Over one position the sheaf is fully faithful on homotopy categories. -/
theorem full_and_faithful_fibreSheaf {c : Fin (π.obj Z).card} (hc : ∀ c', c = c') :
    (hoFunctor.map (fibreSheaf hW hP c)).toFunctor.Full ∧
      (hoFunctor.map (fibreSheaf hW hP c)).toFunctor.Faithful := by
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := innerFibration_proj_of_leftFibration _ _ (leftFibrations_dgLift hW) hp
    (hasPartitionExtensions_moduleFamilyProj k)
  have := Prestack.quasicategory_qcoh (positionPrestack hW (ComposableArrows.mk₀ Z) c)
  have := quasicategory_fibre (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) (ComposableArrows.mk₀ Z)
  have := (LevelFibre.isEquivalence_toFibre (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₀ Z) hp).1
  obtain ⟨h₁, h₂, δ, h, h'⟩ := isEquivalence_toFullFibre hP (ComposableArrows.mk₀ Z) hp
  have hδ : InfinityCat.IsEquivalence δ := ⟨h₂, h₁, _, h'.symm, h.symm⟩
  obtain ⟨i⟩ := ((isPositionSheaf_fibreSheaf hW hP c).areNaturallyEquivalent_inverse hW
    h').nonempty_iso_hoFunctor
  have := isIso_valueAt (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) (ComposableArrows.mk₀ Z) (r := c) hc
  have : IsIso (positionSheaf hW (ComposableArrows.mk₀ Z) c) := IsIso.comp_isIso
  let D := (hoFunctor.map δ).toFunctor
  let I := (hoFunctor.map (sectionsInto P (ComposableArrows.mk₀ Z)).ι).toFunctor
  let V := (hoFunctor.map (positionSheaf hW (ComposableArrows.mk₀ Z) c)).toFunctor
  have : D.IsEquivalence := isEquivalence_hoFunctor_map hδ
  have : V.IsEquivalence := isEquivalence_hoFunctor_map (isEquivalence_of_isIso _)
  have : I.Full := full_mapHomotopyCategory_ι _
  have : I.Faithful := faithful_mapHomotopyCategory_ι _
  have e : (hoFunctor.map (δ ≫ (sectionsInto P (ComposableArrows.mk₀ Z)).ι ≫
      positionSheaf hW (ComposableArrows.mk₀ Z) c)).toFunctor = D ⋙ I ⋙ V := by
    rw [hoFunctor.map_comp, hoFunctor.map_comp]
    rfl
  rw [e] at i
  exact ⟨Functor.Full.of_iso i, Functor.Faithful.of_iso i⟩

/-- **Objects over one position** with sheaves of one class are isomorphic. -/
theorem exists_iso_of_objectClass_eq {c : Fin (π.obj Z).card} (hc : ∀ c', c = c')
    (hx : (indexFunctor (fullPartProj P)).obj x = Z)
    (hy : (indexFunctor (fullPartProj P)).obj y = Z)
    (h : objectClass hW hP hx c = objectClass hW hP hy c) :
    ∃ e : x ≅ y, (indexFunctor (fullPartProj P)).IsHomLift (𝟙 Z) e.hom := by
  obtain ⟨v, rfl⟩ := exists_fibre_vertex_mk x hx
  obtain ⟨w, rfl⟩ := exists_fibre_vertex_mk y hy
  rw [objectClass_mk, objectClass_mk] at h
  obtain ⟨_, _⟩ := full_and_faithful_fibreSheaf hW hP hc
  obtain ⟨i⟩ := sheafClass_eq_iff.1 h
  let e := (hoFunctor.map (fibreSheaf hW hP c)).toFunctor.preimageIso (X := HomotopyCategory.mk v)
    (Y := HomotopyCategory.mk w) i
  exact ⟨(fibreHo (fullPartProj P) Z).mapIso e, (isFibreModel_fibreHo Z).isHomLift e.hom⟩

/-- **Every class over one position** is that of an object, when all sheaves over the tuple are in
the full part. -/
theorem exists_objectClass_eq {c : Fin (π.obj Z).card} (hc : ∀ c', c = c')
    (hZ : ∀ v : (sheavesOver ω a (ComposableArrows.mk₀ Z)) _⦋0⦌, (toFamily
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)
        (ComposableArrows.mk₀ Z)).app _ v ∈ P)
    (s : SheafClasses (positionPrestack hW (ComposableArrows.mk₀ Z) c)) :
    ∃ (y : ((truncation 2).obj (InfinityCat.fullSubcomplex _ P : SSet.{u + 1})).HomotopyCategory)
      (hy : (indexFunctor (fullPartProj P)).obj y = Z), objectClass hW hP hy c = s := by
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq s
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := innerFibration_proj_of_leftFibration _ _ (leftFibrations_dgLift hW) hp
    (hasPartitionExtensions_moduleFamilyProj k)
  have := isIso_valueAt (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) (ComposableArrows.mk₀ Z) (r := c) hc
  have : IsIso (positionSheaf hW (ComposableArrows.mk₀ Z) c) := IsIso.comp_isIso
  have hinv : ∀ {A B : SSet.{u + 1}} (f : A ⟶ B) [IsIso f] (x : B _⦋0⦌), ∃ y, f.app _ y = x :=
    fun f _ x => ⟨(inv f).app _ x, ConcreteCategory.congr_hom
      (NatTrans.congr_app (IsIso.inv_hom_id f) _) x⟩
  obtain ⟨v, hv⟩ := hinv (positionSheaf hW (ComposableArrows.mk₀ Z) c) M
  let w : (sectionsInto P (ComposableArrows.mk₀ Z) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨v, (vertex_mem_fullSubcomplex_iff v).2 (hZ v)⟩
  let t : (fibreQCat (fullPartProj P) Z).obj _⦋0⦌ :=
    (toFullFibre P (ComposableArrows.mk₀ Z)).app _ w
  have ht : (indexFunctor (fullPartProj P)).obj (HomotopyCategory.mk t.1) = Z :=
    (congrArg nerveEquiv ((vertex_mem_fibre_iff (fullPartProj P) _ t.1).1 t.2)).trans
      (Equiv.apply_symm_apply _ _)
  have : Quasicategory (sectionsInto P (ComposableArrows.mk₀ Z) : SSet.{u + 1}) :=
    (isEquivalence_toFullFibre hP (ComposableArrows.mk₀ Z) hp).1
  exact ⟨_, ht, (objectClass_mk hW hP ht c).trans ((sheafClass_app_eq
    (isPositionSheaf_fibreSheaf hW hP c) w).trans (congrArg _ hv))⟩

/-- **Strongly cocartesian arrows multiply classes**, when transport of points to the outputs is an
equivalence. -/
theorem pullbackClass_objectClass (hA : IsCoCartesianFibration (fullPartProj P))
    (hend : ∀ e, IsUniversalEdge (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k) e →
        (operationSheaves ω a).δ 1 e ∈ P → (operationSheaves ω a).δ 0 e ∈ P)
    {f : Y ⟶ Z} (M : ∀ c, OutputMaps hW f c) (hM : ∀ c, IsPointwiseEquivalence (M c).toOutput)
    {θ : x ⟶ y} (hθ : (indexFunctor (fullPartProj P)).IsStronglyCocartesian f θ)
    (hx : (indexFunctor (fullPartProj P)).obj x = Y)
    (hy : (indexFunctor (fullPartProj P)).obj y = Z) (c : Fin (π.obj Z).card) :
    pullbackClass (M c).toOutput (objectClass hW hP hy c) =
      ∏ i, pullbackClass ((M c).toInput i) (objectClass hW hP hx ((M c).input i)) := by
  obtain ⟨v, rfl⟩ := exists_fibre_vertex_mk x hx
  obtain ⟨t⟩ := Transport.exists_transport hA f
  have ht := t.isStronglyCocartesian_arrow v
  obtain ⟨e, he, -⟩ := Functor.exists_iso_of_isStronglyCocartesian
    (π := indexFunctor (fullPartProj P)) (f := f) θ (t.arrow v)
  have hT : IsAssociatedFunctor (fullPartProj P) (nerve.edgeMk f) t.functor.hom :=
    ⟨t.homotopy, t.isCoCartesian, t.ι₀_homotopy, t.ι₁_homotopy⟩
  have hz := IsHomLift.codomain_eq (indexFunctor (fullPartProj P)) f (t.arrow v)
  refine (congrArg _ ((objectClass_eq_of_iso hW hP hy hz e he c).trans
    (objectClass_mk hW hP hz c))).trans ((pullbackClass_transport hW hP hA hend M hM hT
      (isPositionSheaf_fibreSheaf hW hP) (isPositionSheaf_fibreSheaf hW hP) c v).trans ?_)
  exact Finset.prod_congr rfl fun i _ => congrArg _ (objectClass_mk hW hP hx _).symm

end SatakeTheory

end
