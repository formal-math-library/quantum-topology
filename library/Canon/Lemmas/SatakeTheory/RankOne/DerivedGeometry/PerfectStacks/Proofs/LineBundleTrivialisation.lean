import Canon.Lemmas.CategoryTheory.Monoidal.TensorHomIso
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.InvertibleLocally
import Canon.Lemmas.DerivedGeometry.DGModule.ScalarEndomorphisms
import Canon.Lemmas.DerivedGeometry.DGModule.TransportBaseChange
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineShift
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.ChartSheaf

/-!
# Line bundles are trivial near each prime of a dg point

Let `L` be a line bundle and `y` a dg point over `R`.  Near a prime of `π₀ R` two maps out of the
unit into the values of `L` and of its inverse multiply to a function `f` outside the prime.
Transport of modules is monoidal and is base change on single modules, so where `f` is invertible
the transport of the product is, and then of both factors, as tensor products of maps out of units
are invertible only together.  So `L` has a generator on every affine open there.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.exists_forall_nonempty_value_iso_unit`: the function.
* `DerivedGeometry.PerfectStacks.exists_isIso_generatorMap`: a trivial value gives a generator.
* `DerivedGeometry.PerfectStacks.exists_forall_generator`: generators on the basic open.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The action of an invertible class is invertible. -/
theorem isIso_scalarEnd {r : R.1.zeroHomology} (hr : IsUnit r)
    (Z : hoFunctor.obj (moduleCategory R)) : IsIso (scalarEnd r Z) := by
  have hst : IsStableCategory (moduleCategory R) := isStableCategory_moduleCategory R
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨r', h⟩ := hr.exists_right_inv
  have key : ∀ a b : R.1.zeroHomology, a * b = 1 → scalarEnd b Z ≫ scalarEnd a Z = 𝟙 Z :=
    fun a b hab => (congrArg (fun m : CatCenter _ => m.app Z)
      ((scalarCenter R).map_mul a b)).symm.trans ((congrArg (fun c => scalarEnd c Z) hab).trans
        (congrArg (fun m : CatCenter _ => m.app Z) (scalarCenter R).map_one))
  exact ⟨scalarEnd r' Z, key r' r ((mul_comm r' r).trans h), key r r' h⟩

/-- An endomorphism conjugate to an image, pulled back along a left inverse. -/
lemma conj_map_eq_of_leftInverse {C D : Type*} [Category C] [Category D] (G : C ⥤ D) (I : D ⥤ C)
    (e : G ⋙ I ≅ 𝟭 C) {A B : D} {P : C} (w : A ≅ B) (h : G.obj P = B) (f : P ⟶ P) :
    I.map (w.hom ≫ (eqToHom h.symm ≫ G.map f ≫ eqToHom h) ≫ w.inv) =
      (I.mapIso (w ≪≫ eqToIso h.symm) ≪≫ e.app P).hom ≫ f ≫
        (I.mapIso (w ≪≫ eqToIso h.symm) ≪≫ e.app P).inv := by
  subst h
  have := (NatIso.naturality_2 e f).symm
  simp at this ⊢
  rw [reassoc_of% this]

/-- **Two maps out of the unit into connective modules with unit tensor product multiply to a
scalar outside a prime.** -/
theorem exists_pairing_scalar {A A' : HomotopyMod R} {M M' : SemifreeModule R.1.obj}
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)
    (hM' : ∀ m < 0, M'.toDGModule.HomologyVanishes m) (e : A ≅ moduleColour R M)
    (e' : A' ≅ moduleColour R M') (φ : A ⊗ A' ≅ 𝟙_ _) (p : Ideal R.1.zeroHomology) [p.IsPrime] :
    haveI := isEquivalence_underlyingToColours (modTensorCategory R)
    ∃ c : R.1.zeroHomology, c ∉ p ∧ ∃ (u : 𝟙_ (HomotopyMod R) ⟶ A) (v : 𝟙_ (HomotopyMod R) ⟶ A')
      (e₁ : 𝟙_ (HomotopyMod R) ≅ 𝟙_ _ ⊗ 𝟙_ _) (e₂ : A ⊗ A' ≅ 𝟙_ _),
      (underlyingToColours (modTensorCategory R)).inv.map (e₁.hom ≫ (u ⊗ₘ v) ≫ e₂.hom) =
        scalarEnd c _ := by
  have hst : IsStableCategory (moduleCategory R) := isStableCategory_moduleCategory R
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  let LD := underlyingToColours (modTensorCategory R)
  have : LD.IsEquivalence := isEquivalence_underlyingToColours (modTensorCategory R)
  obtain ⟨c, u, v, θ, ψ, hc, hcomp⟩ := exists_scalar_tensor_of_connective hM hM'
    ((tensorIso e e').symm ≪≫ φ) p
  obtain ⟨j⟩ := nonempty_unitShift_iso_unit R
  let U := (SemifreeModule.unit R.1.obj).shift 0
  refine ⟨_, hc, j.inv ≫ u ≫ e.inv, j.inv ≫ v ≫ e'.inv, j.symm ≪≫ θ ≪≫ tensorIso j j,
    tensorIso e e' ≪≫ ψ ≪≫ j, ?_⟩
  have hmid : (j.symm ≪≫ θ ≪≫ tensorIso j j).hom ≫ ((j.inv ≫ u ≫ e.inv) ⊗ₘ (j.inv ≫ v ≫ e'.inv))
      ≫ (tensorIso e e' ≪≫ ψ ≪≫ j).hom =
      j.inv ≫ chainColourHom (SemifreeModule.unitShiftScalar 0 c) ≫ j.hom := by
    rw [← hcomp]
    simp
  rw [hmid, chainColourHom_eq, moduleClass_unitShiftScalar]
  exact (conj_map_eq_of_leftInverse LD LD.inv LD.asEquivalence.unitIso.symm j.symm
    (colour_moduleObject U) _).trans (scalarEnd_eq_conj _ _).symm

/-- **Connective invertible modules are free where the product of two of their sections is
invertible.** -/
theorem exists_forall_baseChange_iso_unit {A A' : HomotopyMod R} {M M' : SemifreeModule R.1.obj}
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)
    (hM' : ∀ m < 0, M'.toDGModule.HomologyVanishes m) (e : A ≅ moduleColour R M)
    (e' : A' ≅ moduleColour R M') (φ : A ⊗ A' ≅ 𝟙_ _) (p : Ideal R.1.zeroHomology) [p.IsPrime] :
    haveI := isEquivalence_underlyingToColours (modTensorCategory R)
    ∃ c : R.1.zeroHomology, c ∉ p ∧ ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (χ : R.1 ⟶ S.1), IsUnit (CommDGAlgCat.zeroHomologyMap χ c) →
        Nonempty ((hoFunctor.map (moduleCategoryBaseChange χ)).toFunctor.obj
          ((underlyingToColours (modTensorCategory R)).inv.obj A) ≅ hoObj (unitObject S)) := by
  let LR := underlyingToColours (modTensorCategory R)
  have : LR.IsEquivalence := isEquivalence_underlyingToColours (modTensorCategory R)
  obtain ⟨c, hc, u, v, e₁, e₂, hcomp⟩ := exists_pairing_scalar hM hM' e e' φ p
  refine ⟨c, hc, fun S χ hu => ?_⟩
  have : Quasicategory (underlying (modProj (algebraVertex R)) : SSet.{u + 1}) :=
    quasicategory_moduleCategory R
  have : Quasicategory (underlying (modProj (algebraVertex S)) : SSet.{u + 1}) :=
    quasicategory_moduleCategory S
  obtain ⟨F, -, -, hF, hFm, -⟩ := exists_transport_restriction χ
  let LS := underlyingToColours (modTensorCategory S)
  have : LS.IsEquivalence := isEquivalence_underlyingToColours (modTensorCategory S)
  let G := (hoFunctor.map (moduleCategoryBaseChange χ)).toFunctor
  obtain ⟨i⟩ := (areNaturallyEquivalent_underlyingMap_baseChange χ hF hFm).nonempty_iso_hoFunctor
  let E := colourMap (C := modTensorCategory R) (D := modTensorCategory S) hFm
  -- on homotopy categories the transport is base change
  let κ : E ⋙ LS.inv ≅ LR.inv ⋙ G :=
    Functor.isoWhiskerRight ((Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight LR.asEquivalence.counitIso.symm _ ≪≫ Functor.associator _ _ _) _ ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft LR.inv
      (underlyingColoursIso (C := modTensorCategory R) (D := modTensorCategory S) hFm).symm)
        LS.inv ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft LR.inv
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ LS.asEquivalence.unitIso.symm ≪≫
        Functor.rightUnitor _ ≪≫ i)
  have hs : IsIso (E.map (e₁.hom ≫ (u ⊗ₘ v) ≫ e₂.hom)) := by
    have : IsIso (G.map (LR.inv.map (e₁.hom ≫ (u ⊗ₘ v) ≫ e₂.hom))) :=
      (congrArg (fun m => IsIso m) ((congrArg G.map hcomp).trans
        (map_baseChange_scalarEnd χ c _))).mpr (isIso_scalarEnd hu _)
    have : IsIso (LS.inv.map (E.map (e₁.hom ≫ (u ⊗ₘ v) ≫ e₂.hom))) :=
      (NatIso.isIso_map_iff κ _).2 this
    exact isIso_of_reflects_iso _ LS.inv
  rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_tensor] at hs
  have : IsIso (E.map u ⊗ₘ E.map v) := by
    have h₂ := IsIso.of_isIso_comp_left (E.map e₁.hom)
      ((Functor.OplaxMonoidal.δ E _ _ ≫ (E.map u ⊗ₘ E.map v) ≫ Functor.LaxMonoidal.μ E A A') ≫
        E.map e₂.hom)
    have h₃ := IsIso.of_isIso_comp_right (Functor.OplaxMonoidal.δ E _ _ ≫
      (E.map u ⊗ₘ E.map v) ≫ Functor.LaxMonoidal.μ E A A') (E.map e₂.hom)
    have h₄ := IsIso.of_isIso_comp_left (Functor.OplaxMonoidal.δ E _ _)
      ((E.map u ⊗ₘ E.map v) ≫ Functor.LaxMonoidal.μ E A A')
    exact IsIso.of_isIso_comp_right _ (Functor.LaxMonoidal.μ E A A')
  obtain ⟨hu', -⟩ := isIso_of_isIso_tensorHom (Functor.Monoidal.εIso E).symm
    (Functor.Monoidal.εIso E).symm (E.map u) (E.map v)
  obtain ⟨j⟩ := nonempty_objColour_iso_unit (C := modTensorCategory S) (x := unitObject S)
    (isUnitObject_unitObject S (modTensorCategory S).isSymmetricMonoidal)
  exact ⟨(κ.app A).symm ≪≫ LS.inv.mapIso ((asIso (E.map u)).symm ≪≫
    (Functor.Monoidal.εIso E).symm ≪≫ j.symm) ≪≫ LS.asEquivalence.unitIso.symm.app _⟩

variable {X : Prestack k} (hY : IsSymmetricMonoidal (qcohProj X))
  {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hR : (dgPoints.algebra X).app _ y = algebraVertex R)
  {L L' : (QCoh X : SSet.{u + 1}) _⦋0⦌}

include hR in
/-- **Near each prime of a dg point some function makes the values of a line bundle units where
it is invertible.** -/
theorem exists_forall_nonempty_value_iso_unit (hL : IsLineBundle X L)
    (p : Ideal R.1.zeroHomology) [p.IsPrime] :
    ∃ f : R.1.zeroHomology, f ∉ p ∧ ∀ {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
      {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      (_ : (dgPoints.algebra X).app _ z = algebraVertex S) (φ : R.1 ⟶ S.1) (e : SSet.Edge y z),
      (dgPoints.algebra X).app _ e.edge = (algebraEdge φ).edge →
      IsUnit (CommDGAlgCat.zeroHomologyMap φ f) →
      Nonempty (𝟙_ _ ≅ (evaluationColours hY z).obj (PerfectStacks.homotopyClass hY L)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hconn, L', hconn', t, h, h₁⟩ := hL
  let C := qcohTensorCategory X hY
  have ht : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk t) = FinPtd.of 1 := by
    obtain ⟨w, -, e, he, hpe⟩ := id h₁
    have := (isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u + 1} 0) e he hpe).toIsHomLift
    exact IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u + 1} 0)
      (Operators.edgeClass C e)
  obtain ⟨a₂⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := L) (y := L') h ht
  obtain ⟨a₀⟩ := nonempty_iso_unit_of_isTensorOf (C := C) h₁ ht
  suffices key : ∀ (w : (DGAlgebra k) _⦋0⦌) (_ : w = algebraVertex R)
      (F : (QCohTensor X : SSet.{u + 1}) ⟶ DerivedGeometry.Mod w)
      (hF : IsSymMonFunctor (qcohProj X) (modProj w) F),
      InfinityCat.underlyingMap F hF.1 ≫ (underlying (modProj w)).ι ≫ (DerivedGeometry.Mod w).ι =
          Prestack.pointValue hR ≫ moduleCategoryIncl R →
      (∀ x ∈ ({L, L'} : Set ((QCoh X : SSet.{u + 1}) _⦋0⦌)), ∀ a, ∀ i : ℤ, i < 0 →
        ((tupleOf ((F ≫ (DerivedGeometry.Mod w).ι).app _ x.1)).obj a).toDGModule.HomologyVanishes i)
        →
      ∃ c : R.1.zeroHomology, c ∉ p ∧ ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (χ : R.1 ⟶ S.1), IsUnit (CommDGAlgCat.zeroHomologyMap χ c) →
          Nonempty ((hoFunctor.map (moduleCategoryBaseChange χ)).toFunctor.obj
            ((pointFunctor hY hR).obj (PerfectStacks.homotopyClass hY L)) ≅ hoObj (unitObject S)) by
    obtain ⟨c, hc, hcS⟩ := key _ hR (Prestack.evaluation X y)
      (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) X y)
      (underlyingMap_evaluation_incl hR) fun x hx => by
        rcases hx with rfl | rfl
        exacts [hconn y, hconn' y]
    refine ⟨c, hc, fun {z S} hS φ e he hu => ?_⟩
    obtain ⟨d⟩ := hcS S φ hu
    obtain ⟨K, hK, ⟨iz⟩, ⟨k₁⟩⟩ := exists_pointFunctor_iso hY hS
    have := hK
    obtain ⟨jz⟩ := nonempty_pointFunctor_edgeIso hY hR hS φ e he
    exact ⟨K.preimageIso (k₁ ≪≫ d.symm ≪≫ (jz.app _).symm ≪≫ (iz.app _).symm)⟩
  rintro w rfl F hF h hconn
  let D := moduleTensorCategoryAt (algebraVertex R)
  let E := colourMap (C := qcohTensorCategory X hY) (D := D) hF
  let LD := underlyingToColours D
  have : LD.IsEquivalence := isEquivalence_underlyingToColours D
  obtain ⟨i⟩ := nonempty_colourMap_iso_pointFunctor hY hR F hF h
  -- the values are connective modules
  have hval : ∀ x ∈ ({L, L'} : Set ((QCoh X : SSet.{u + 1}) _⦋0⦌)),
      ∃ M : SemifreeModule R.1.obj, (∀ m < 0, M.toDGModule.HomologyVanishes m) ∧
        Nonempty (E.obj (PerfectStacks.homotopyClass hY x) ≅ moduleColour R M) := by
    intro x hx
    obtain ⟨M, hM⟩ := exists_eq_moduleObject ((InfinityCat.underlyingMap F hF.1).app _ x)
    refine ⟨M, fun m hm => ?_, ⟨((underlyingColoursIso (C := qcohTensorCategory X hY) (D := D)
      hF).app (Truncated.HomotopyCategory.mk x)).symm ≪≫
        eqToIso ((congrArg (fun z => LD.obj (Truncated.HomotopyCategory.mk z)) hM).trans
          (colour_moduleObject M))⟩⟩
    have hx' : tupleOf ((F ≫ (DerivedGeometry.Mod (algebraVertex R)).ι).app _ x.1) = oneTuple R M :=
      (congrArg (fun z => tupleOf ((moduleCategoryIncl R).app _ z)) hM).trans
        ((tupleOf_moduleCategoryIncl R _).trans (congrArg (oneTuple R) (moduleOf_moduleObject M)))
    have h' := hconn x hx
    rw [hx'] at h'
    exact h' (⟨0, Nat.one_pos⟩ : Fin 1) m hm
  obtain ⟨M, hM, ⟨e⟩⟩ := hval L (Set.mem_insert _ _)
  obtain ⟨M', hM', ⟨e'⟩⟩ := hval L' (Set.mem_insert_of_mem _ rfl)
  obtain ⟨c, hc, hcS⟩ := exists_forall_baseChange_iso_unit hM hM' e e'
    (Functor.Monoidal.μIso E _ _ ≪≫ E.mapIso (a₂.symm ≪≫ a₀) ≪≫
      (Functor.Monoidal.εIso E).symm) p
  refine ⟨c, hc, fun S χ hu => ?_⟩
  obtain ⟨d⟩ := hcS S χ hu
  exact ⟨(hoFunctor.map (moduleCategoryBaseChange χ)).toFunctor.mapIso (i.app _).symm ≪≫ d⟩

variable (hdiag : HasAffineDiagonal X.proj)

/-- **A line bundle trivial at the initial point of an affine open has a generator on it.** -/
theorem exists_isIso_generatorMap (hy : IsAffineOpenPoint X y.1.1)
    (i : 𝟙_ _ ≅ (evaluationColours hY y).obj (PerfectStacks.homotopyClass hY L)) :
    ∃ g : 𝟙_ (HomotopyQCoh X hY) ⟶ PerfectStacks.homotopyClass hY L ⊗ chartSheaf hY hdiag hy,
      IsIso (generatorMap g) := by
  let A := chartSheaf hY hdiag hy
  let Ey := evaluationColours hY y
  let adj := chartAdjunction hY hdiag hy
  have hA : IsIso (adj.unit.app A) := inferInstanceAs
    (IsIso (adj.unit.app ((chartPushforward hY hdiag hy).obj (𝟙_ _))))
  have : IsIso (adj.unit.app (PerfectStacks.homotopyClass hY L ⊗ A)) :=
    adj.isIso_unit_app_tensor_right (isIso_chartAdjunction_unit_tensor hY hdiag hy) _ hA
  have : IsIso (Ey.map ((ρ_ (PerfectStacks.homotopyClass hY L)).inv ≫
    PerfectStacks.homotopyClass hY L ◁ η[A])) := by
    rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft]
    infer_instance
  obtain ⟨g, hg⟩ := (adj.bijective_map_of_local (𝟙_ _) (Y :=
    PerfectStacks.homotopyClass hY L ⊗ A)).2
    (Functor.OplaxMonoidal.η Ey ≫ i.hom ≫
      Ey.map ((ρ_ (PerfectStacks.homotopyClass hY L)).inv ≫
        PerfectStacks.homotopyClass hY L ◁ η[A]))
  refine ⟨g, ?_⟩
  have hgen : η[A] ≫ generatorMap g = g := by
    rw [generatorMap, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.mul_one,
      ← rightUnitor_tensor_hom, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  have : IsIso (Ey.map η[A] ≫ Ey.map (generatorMap g)) := by
    rw [← Functor.map_comp, hgen, show Ey.map g = _ from hg]
    infer_instance
  have : IsIso (Ey.map (generatorMap g)) := IsIso.of_isIso_comp_left (Ey.map η[A]) _
  exact adj.isIso_of_isIso_map_of_local _

include hR hdiag in
/-- **Line bundles have generators on a basic open around each point of an affine open.** -/
theorem exists_forall_generator (hL : IsLineBundle X L) (p : Ideal R.1.zeroHomology) [p.IsPrime] :
    ∃ f : R.1.zeroHomology, f ∉ p ∧ ∀ {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
      {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      (_ : (dgPoints.algebra X).app _ z = algebraVertex S) (φ : R.1 ⟶ S.1) (e : SSet.Edge y z),
      (dgPoints.algebra X).app _ e.edge = (algebraEdge φ).edge →
      IsUnit (CommDGAlgCat.zeroHomologyMap φ f) → ∀ hz : IsAffineOpenPoint X z.1.1,
      ∃ g : 𝟙_ (HomotopyQCoh X hY) ⟶ PerfectStacks.homotopyClass hY L ⊗ chartSheaf hY hdiag hz,
        IsIso (generatorMap g) := by
  obtain ⟨f, hf, hfz⟩ := exists_forall_nonempty_value_iso_unit hY hR hL p
  refine ⟨f, hf, fun hS φ e he hu hz => ?_⟩
  obtain ⟨i⟩ := hfz hS φ e he hu
  exact exists_isIso_generatorMap hY hdiag hz i

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
