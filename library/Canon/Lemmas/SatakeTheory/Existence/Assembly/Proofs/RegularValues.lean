import Canon.Lemmas.SatakeTheory.Existence.Assembly.HalfTwist.Proofs.RegularSums
import Canon.Lemmas.SatakeTheory.Existence.Assembly.HalfTwist.Proofs.StepObjects
import Canon.Lemmas.SatakeTheory.Existence.Pairs.MapSums

/-!
# The regular representation as a sum of values

Let `r` send the representations of a connected reductive group to their sheaves over one label on
the spectral space.  The sheaf of the regular representation over one label is a small sum of values
of `r`.

## Main definitions and results

* `CategoryTheory.Functor.IsFibreModel.isFiberSum`: coproducts in a model of a fibre.
* `SatakeTheory.stepObjects`: the objects over one step that are copies of a class of sheaves.
* `SatakeTheory.exists_isFiberSum_regularSheaf`: the sum.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors LanglandsSpectral
  LanglandsStatement LanglandsTheory AlgebraicGeometry ClassicalLanglands CartesianMonoidalCategory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

/-- **Coproducts in a model of a fibre** are coproducts of the objects over one object. -/
theorem _root_.CategoryTheory.Functor.IsFibreModel.isFiberSum {O 𝒳 A : Type*} [Category* O]
    [Category* 𝒳] [Category* A] {P : 𝒳 ⥤ O} {R : O} {ι : A ⥤ 𝒳} (h : P.IsFibreModel R ι)
    {Λ : Type*} {F : Λ → A} {c : Cofan F} (L : IsColimit c) :
    IsFiberSum P R fun l => ι.map (c.inj l) := by
  intro D hD φ hφ
  obtain ⟨a, rfl⟩ := h.exists_obj_eq D hD
  choose m hm using fun l => h.exists_map_eq (φ l) (hφ l)
  refine ⟨ι.map (Cofan.IsColimit.desc L m), ⟨h.isHomLift _, fun l => ?_⟩, fun ψ ⟨hψ, hψ'⟩ => ?_⟩
  · rw [← ι.map_comp, Cofan.IsColimit.fac, hm]
  · obtain ⟨n, rfl⟩ := h.exists_map_eq ψ hψ
    congr 1
    refine Cofan.IsColimit.hom_ext L _ _ fun l => h.map_injective ?_
    rw [Cofan.IsColimit.fac, hm, ← hψ', ι.map_comp]

/-- **Coproducts of images in a fibre** under a map that preserves small colimits. -/
theorem exists_isFiberSum_of_isColimit {S : Type (u + 1)} [Category.{0} S] {A B : SSet.{u + 1}}
    [Quasicategory B] {p : A ⟶ nerve S} [InnerFibration p] {Y : S}
    {T : B ⟶ (fibre p (nerveEquiv.symm Y) : SSet.{u + 1})} (hB : SSet.IsCocomplete.{u} B)
    (hT : SSet.PreservesSmallColimits.{u} T) {J : Type u} {F : J → B _⦋0⦌}
    {c : Cofan fun j => hoObj (F j)} (L : IsColimit c) {E : B _⦋0⦌} (hE : c.pt = hoObj E)
    {x : J → (fibre p (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    {v : (fibre p (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (e : ∀ j, Nonempty (hoObj (x j) ≅ hoObj (T.app _ (F j))))
    (i : Nonempty (hoObj (T.app _ E) ≅ hoObj v)) :
    ∃ ι : ∀ j, HomotopyCategory.mk (V := (truncation 2).obj A) (x j).1 ⟶ HomotopyCategory.mk v.1,
      (∀ j, (indexFunctor p).IsHomLift (𝟙 Y) (ι j)) ∧ IsFiberSum (indexFunctor p) Y ι := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_fibre p (nerveEquiv.symm Y)
  have : PreservesColimitsOfShape (Discrete J) (mapHo T) :=
    DiscreteDiagram.preservesCoproducts _ hB
      (fun K hK D d hD => (preservesSmallColimits_iff.{u} _).1 hT _ (fun _ => hK) D d hD) J
  have h := isFibreModel_fibreHo (p := p) Y
  let e := fun j => (e j).some
  let s : (mapHo T).obj c.pt ≅ hoObj v := (mapHo T).mapIso (eqToIso hE) ≪≫ i.some
  refine ⟨fun j => (fibreHo p Y).map ((e j).hom ≫ (mapHo T).map (c.inj j) ≫ s.hom),
    fun j => h.isHomLift _, (h.isFiberSum (Cofan.isColimitMapCoconeEquiv _ _ _
      (isColimitOfPreserves (mapHo T) L))).of_iso (fun j => (fibreHo p Y).mapIso (e j).symm)
        ((fibreHo p Y).mapIso s) (fun j => h.isHomLift _) (h.isHomLift _) fun j => ?_⟩
  refine ((fibreHo p Y).map_comp _ _).symm.trans (Eq.trans ?_ ((fibreHo p Y).map_comp _ _))
  exact congrArg (fibreHo p Y).map ((e j).inv_hom_id_assoc _)

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {A : Type u} [CommRing A]
  [HopfAlgebra k A] [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}

variable (X) in
/-- Objects over one step whose sheaf at the label is a copy of `R`. -/
def stepObjects (R : SheafClasses W) :
    ObjectProperty ((truncation 2).obj (sheafFamily (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))).HomotopyCategory :=
  fun x => ∃ v : (fibre (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W)) (nerveEquiv.symm (steps.{u + 1} 1)) : SSet.{u + 1}) _⦋0⦌,
    colourClass (leftFibrations_lift_spectralSpace X W) v (0 : Fin 1) =
      firstLabelClass X R (U := steps.{u + 1} 1) (a := (0 : Fin 1)) rfl ∧ x = hoObj v.1

omit [IsAlgClosed k] in
/-- These objects are isomorphic. -/
theorem exists_iso_of_stepObjects {R : SheafClasses W}
    {v v' : ((truncation 2).obj (sheafFamily (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))).HomotopyCategory}
    (hv : stepObjects X R v) (hv' : stepObjects X R v') : ∃ i : v ≅ v',
      (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
        (spectralSpace.toAlgebras X W))).IsHomLift (𝟙 (steps 1)) i.hom := by
  obtain ⟨w, hw, rfl⟩ := hv
  obtain ⟨w', hw', rfl⟩ := hv'
  obtain ⟨i⟩ := nonempty_iso_of_colourClass (leftFibrations_lift_spectralSpace X W) (x := w)
    (y := w') fun a => by
      obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact hw.trans hw'.symm
  exact ⟨(fibreHo (sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W)) (steps.{u + 1} 1)).mapIso i,
      (isFibreModel_fibreHo _).isHomLift i.hom⟩

/-- **The sheaf of the regular representation over one label** is a small sum of values of `r`. -/
theorem exists_isFiberSum_regularSheaf (hA : HopfAlgebra.IsReductive k A)
    (hη : IsClassifyingStack k A η)
    {S : sheafColours (pointSlice W (η.left.app _ (trivialTorsor k A))) ⥤ sheafColours W}
    (adj : colourPullback (pointSlice.toBase W (η.left.app _ (trivialTorsor k A))) ⊣ S)
    {r : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
      (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)))}
    (hr : ∀ V, ∃ O, r.toFunctor.obj V = HomotopyCategory.mk O ∧
      IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O)
    {v : (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
      (nerveEquiv.symm (steps.{u + 1} 1)) : SSet.{u + 1}) _⦋0⦌}
    (hv : colourClass (leftFibrations_lift_spectralSpace X W) v (0 : Fin 1) =
      firstLabelClass X (toSkeleton (S.obj (𝟙_ _))) (U := steps.{u + 1} 1) (a := (0 : Fin 1)) rfl) :
    ∃ (J : Type u) (U : J → FDComod.{u, u} k A)
      (ι : ∀ j, r.toFunctor.obj (U j) ⟶ HomotopyCategory.mk v.1),
      (∀ j, (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
        (spectralSpace.toAlgebras X W))).IsHomLift (𝟙 (steps 1)) (ι j)) ∧
        IsFiberSum (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
          (spectralSpace.toAlgebras X W))) (steps 1) ι := by
  have := quasicategory_dgAlgebra k
  have hV := leftFibrations_lift_spectralSpace X W
  have := (isCoCartesianFibration_spectralSheaves X W).1
  have := quasicategory_qcoh W
  obtain ⟨E, hE⟩ := exists_sheafClass_eq (toSkeleton (S.obj (𝟙_ _)))
  obtain ⟨T, hT, hTE⟩ := exists_stepObjects X W
  obtain ⟨J, V, F, c, hF, ⟨L⟩, hcE⟩ := exists_isColimit_regularSheaf hA hη adj hE
  choose O hO hO' using fun j => hr (V j)
  -- objects over one step are known from their classes
  have key {v w : (fibre (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W)) (nerveEquiv.symm (steps.{u + 1} 1)) : SSet.{u + 1}) _⦋0⦌}
      (h : colourClass hV v (0 : Fin 1) = colourClass hV w (0 : Fin 1)) :
      Nonempty (hoObj v ≅ hoObj w) := nonempty_iso_of_colourClass hV fun a => by
    obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h
  have e (j) := key (v := ⟨O j, (vertex_mem_fibre_iff _ _ _).2 (hO' j).choose⟩) (w := T.app _ (F j))
    ((colourClass_eq_stepClass hV hη (hO' j) (hF j) _).trans (hTE (F j)).symm)
  have hvE : firstLabelClass X (toSkeleton (S.obj (𝟙_ _))) (U := steps.{u + 1} 1)
      (a := (0 : Fin 1)) rfl = colourClass hV (T.app _ E) (0 : Fin 1) := by
    rw [hTE, hE]
    exact (classAtLabel_eq_pullbackClass _ _).symm
  have i := key (hvE.symm.trans hv.symm)
  obtain ⟨ι, hι, hι'⟩ := exists_isFiberSum_of_isColimit (isCocomplete_qcoh W) hT L hcE e i
  refine ⟨J, V, fun j => eqToHom (hO j) ≫ ι j, fun j => ?_, hι'.of_iso (fun j =>
    eqToIso (hO j).symm) (Iso.refl _) (fun j => ?_) (IsHomLift.id ?_) fun j => by simp⟩
  · have := hι j
    infer_instance
  · exact IsHomLift.eqToHom_domain_lift_id (hO j).symm
      (IsHomLift.domain_eq (indexFunctor _) (𝟙 _) (ι j))
  · exact (congrArg nerveEquiv ((vertex_mem_fibre_iff _ _ _).1 v.2)).trans
      (nerveEquiv.apply_symm_apply _)

end SatakeTheory

end
