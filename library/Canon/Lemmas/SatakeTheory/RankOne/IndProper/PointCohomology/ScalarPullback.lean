import Canon.Lemmas.DerivedGeometry.FamilyPullback
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.PointComparisons
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.SatakeTheory.RankOne.IndProper.PointCohomology.StructurePullback

/-!
# Pullback of crystals carries scalars to scalars

In a comparison of D-modules with crystals pullback along a map of smooth schemes carries the
value of the structure sheaf to that of the structure sheaf, and the image of a constant times
the identity to the image of the same constant times the identity, both in the comparison and in
every compatible localisation of all complexes of D-modules.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Mustaţă, D-modules and singularities, Section 6.1 and Remark 6.6.

## Main results

* `SatakeTheory.PointCohomology.exists_scalarPullbackIso`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.PointCohomology

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry

section Fibre

variable {X Y S : SSet.{u}} {q : Y ⟶ S} {F G : X ⟶ Y}

/-- Maps into one fibre that are naturally equivalent over the base are naturally equivalent
there. -/
theorem lift_fibre (h : AreNaturallyEquivalentOver q F G)
    {s : S _⦋0⦌} (hF : F ≫ q = SSet.const s) (hG : G ≫ q = SSet.const s) :
    AreNaturallyEquivalent (Subcomplex.lift F (range_le_fibre q s F hF))
      (Subcomplex.lift G (range_le_fibre q s G hG)) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h.fibreMap (p := SSet.const s) (hF := hF) (hG := hG) s
  let j : X ⟶ (fibre (SSet.const s : X ⟶ S) s : SSet.{u}) :=
    Subcomplex.lift (𝟙 X) (range_le_fibre _ s (𝟙 X) (Category.id_comp _))
  refine ⟨j ▷ Δ[1] ≫ H, ?_, ?_, fun x => ?_⟩
  · refine (ι₀_comp_assoc j H).trans ?_
    rw [h₀, ← cancel_mono (fibre q s).ι, Category.assoc,
      Straightening.fibreMap_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.id_comp]
  · refine (ι₁_comp_assoc j H).trans ?_
    rw [h₁, ← cancel_mono (fibre q s).ι, Category.assoc,
      Straightening.fibreMap_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.id_comp]
  · rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact hH (j.app _ x)

end Fibre

/-- The nerve of a functor carries the edge of an arrow to that of its image. Stating this for
general categories keeps the unfolding of compositions cheap. -/
theorem nerveMap_app_edgeMk.{v, w} {C D : Type v} [Category.{w} C]
    [Category.{w} D] (G : C ⥤ D) {a b : C} (g : a ⟶ b) :
    (nerveMap G).app _ (nerve.edgeMk g).edge = ComposableArrows.mk₁ (G.map g) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

open Prestack

variable {k : Type u} [Field k] [CharZero k] [Algebra ℚ k]
  {P : ObjectProperty (Over (AlgebraicGeometry.Spec (CommRingCat.of k)))}
  {F : P.FullSubcategory ⥤ Prestack k}
  {Φ : crystalPairs F ⟶ moduleFamily k} {Λ : ∀ X, (dModuleOver X).toSSet ⟶ DModTensor (F.obj X)}

omit [CharZero k] [Algebra ℚ k] in
/-- The chains of complexes on one scheme lie over the point `{*, 1}`. -/
theorem single_operatorToNFin (X : P.FullSubcategory) :
    nerveMap (DModuleTuple.single X) ≫ operatorToNFin (DModuleTuple.proj (P := P)) =
      SSet.const (NFin.pt.{u + 1} 1) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

variable (X : P.FullSubcategory)
  {L : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ DMod (F.obj X)}

/-- In a compatible localisation the structure sheaf is its value in the comparison, compatibly
with the constants. -/
theorem exists_scalarIso_localization (hΛ : IsCrystalPointComparison F Φ Λ)
    (hL : IsCompatibleLocalization (Λ X) L) {K : CochainComplex (DModule X.obj) ℤ}
    (hK : Nonempty (((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ≅ (structureKFlat X.obj).obj)) :
    ∃ (t : (dModuleOver X : SSet.{u + 1}) _⦋0⦌)
      (N : (DMod (F.obj X) : SSet.{u + 1}) _⦋0⦌)
      (α : (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)).obj K ≅ SSet.hoObj N),
      t.1 = ComposableArrows.mk₀ (DModuleTuple.singleObj X (structureKFlat X.obj)) ∧
      N.1 = (Λ X).app _ t ∧
      ∀ c : k, ∃ (e : (dModuleOver X : SSet.{u + 1}) _⦋1⦌) (eN : Edge N N),
        e.1 = ComposableArrows.mk₁ (scalarMap X (structureKFlat X.obj) c) ∧
        eN.edge.1 = (Λ X).app _ e ∧
        (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)).map (c • 𝟙 K) ≫ α.hom =
          α.hom ≫ HomotopyCategory.homMk eN.toTruncated := by
  obtain ⟨-, s, i, ⟨φ⟩, hs, hnat⟩ := hL
  have := quasicategory_dgAlgebra k
  have : InnerFibration (qcohProj (deRham (F.obj X))) := hnat.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DMod (F.obj X) : SSet.{u + 1}) :=
    inferInstanceAs (Quasicategory (QCoh (deRham (F.obj X)) : SSet.{u + 1}))
  let ι := (isQuasicoherentDModule X.obj).ι.mapHomologicalComplex (ComplexShape.up ℤ)
  have hΛp : (s ≫ Λ X) ≫ qcohProj (deRham (F.obj X)) = SSet.const (NFin.pt.{u + 1} 1) := by
    rw [Category.assoc]
    refine (congrArg (s ≫ ·) (hΛ.proj X)).trans ?_
    rw [← Category.assoc, hs, single_operatorToNFin]
  have hLp : (nerveMap i ≫ L ≫ (DMod (F.obj X)).ι) ≫ qcohProj (deRham (F.obj X)) =
      SSet.const (NFin.pt.{u + 1} 1) := by
    rw [Category.assoc, Category.assoc, InfinityCat.fibre_ι_comp, comp_const, comp_const]
  let Λ' : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
      (DMod (F.obj X) : SSet.{u + 1}) :=
    Subcomplex.lift (s ≫ Λ X) (range_le_fibre _ _ _ hΛp)
  have hL' : Subcomplex.lift (nerveMap i ≫ L ≫ (DMod (F.obj X)).ι) (range_le_fibre _ _ _ hLp) =
      nerveMap i ≫ L :=
    (cancel_mono (DMod (F.obj X)).ι).1 ((Subcomplex.lift_ι _ _).trans (Category.assoc _ _ _).symm)
  have heq : AreNaturallyEquivalent (nerveMap i ≫ L) Λ' := hL' ▸ lift_fibre hnat hLp hΛp
  obtain ⟨η⟩ := heq.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp] at η
  let O := structureKFlat X.obj
  let H := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)
  let t : (dModuleOver X : SSet.{u + 1}) _⦋0⦌ := s.app _ (nerveEquiv.symm O)
  have hs' : ∀ {n : ℕ} (a : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory) _⦋n⦌),
      (s.app _ a).1 = (nerveMap (DModuleTuple.single X)).app _ a := fun a =>
    congrArg (fun f : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) ⟶
      nerve (DModuleTuple P) => f.app _ a) hs
  obtain ⟨eK⟩ := hK
  have : ι.Faithful := inferInstance
  have : ι.Full := inferInstance
  let β : K ≅ i.obj O := ι.preimageIso (eK ≪≫ (φ.app O).symm)
  let N : (DMod (F.obj X) : SSet.{u + 1}) _⦋0⦌ := Λ'.app _ (nerveEquiv.symm O)
  let η₀ : i ⋙ H ≅ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map Λ') :=
    eqToIso (congrArg (· ⋙ mapHomotopyCategory ((truncation 2).map L))
      (nerveToHo_comp_nerveMap i).symm) ≪≫ Functor.isoWhiskerLeft nerveToHo η
  let α : H.obj K ≅ SSet.hoObj N := H.mapIso β ≪≫ η₀.app O
  refine ⟨t, N, α, (hs' _).trans (ComposableArrows.ext₀ rfl), rfl, fun c => ?_⟩
  let e₀ : O ⟶ O := ObjectProperty.homMk (c • 𝟙 O.obj)
  refine ⟨s.app _ (nerve.edgeMk e₀).edge, (nerve.edgeMk e₀).map Λ', ?_, rfl, ?_⟩
  · exact (hs' _).trans (nerveMap_app_edgeMk _ e₀)
  · have hi : i.map e₀ = c • 𝟙 (i.obj O) := ι.map_injective (by
      refine (cancel_mono (φ.hom.app O)).1 ((φ.hom.naturality e₀).trans ?_)
      change φ.hom.app O ≫ (c • 𝟙 O.obj) = ι.map (c • 𝟙 (i.obj O)) ≫ φ.hom.app O
      ext1 n
      simp [ι]
      exact ((Linear.smul_comp _ _ _ c _ _).trans (congrArg (c • ·) (Category.id_comp _))).symm)
    have hβ : (c • 𝟙 K) ≫ β.hom = β.hom ≫ i.map e₀ := by
      rw [hi]
      ext1 n
      simp
    change H.map (c • 𝟙 K) ≫ H.map β.hom ≫ η₀.hom.app O =
      (H.map β.hom ≫ η₀.hom.app O) ≫ _
    rw [← Functor.map_comp_assoc, hβ, Functor.map_comp_assoc]
    exact (congrArg (H.map β.hom ≫ ·) (η₀.hom.naturality e₀)).trans (Category.assoc _ _ _).symm

/-- **Pullback of crystals carries scalars to scalars.** -/
theorem exists_scalarPullbackIso (hP : ∀ X, P X → Smooth X.hom)
    (hΛ : IsCrystalPointComparison F Φ Λ) {X X₀ : P.FullSubcategory} (f : X ⟶ X₀)
    {L : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ DMod (F.obj X)}
    (hL : IsCompatibleLocalization (Λ X) L)
    {L₀ : nerve (CochainComplex (DModule X₀.obj) ℤ) ⟶ DMod (F.obj X₀)}
    (hL₀ : IsCompatibleLocalization (Λ X₀) L₀) {K : CochainComplex (DModule X.obj) ℤ}
    (hK : Nonempty (((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ≅
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (structureModule X.obj)))
    {K₀ : CochainComplex (DModule X₀.obj) ℤ}
    (hK₀ : Nonempty (((isQuasicoherentDModule X₀.obj).ι.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K₀ ≅
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (structureModule X₀.obj))) :
    let H := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)
    let H₀ := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L₀)
    let G := (qcohHo.map (deRhamMap (F.map f)).op).toFunctor
    ∃ θ : G.obj (H₀.obj K₀) ≅ H.obj K, ∀ c : k,
      G.map (H₀.map (c • 𝟙 K₀)) ≫ θ.hom = θ.hom ≫ H.map (c • 𝟙 K) := by
  intro H H₀ G
  obtain ⟨t, N, α, ht, hN, hc⟩ := exists_scalarIso_localization X hΛ hL hK
  obtain ⟨t₀, N₀, α₀, ht₀, hN₀, hc₀⟩ := exists_scalarIso_localization X₀ hΛ hL₀ hK₀
  obtain ⟨u, hu, huc⟩ := exists_structureMap hP f
  obtain ⟨θ, hθ, hθc⟩ := hΛ.toIsFamilyOver.exists_pullbackIso f
    (A := DModuleTuple.singleObj X₀ (structureKFlat X₀.obj))
    (B := DModuleTuple.singleObj X (structureKFlat X.obj)) rfl rfl u
    (hu.trans ((Category.id_comp (X := ((op X₀, InfinityCat.FinPtd.of.{u + 1} 1) : _ × _)) _).trans
      (Category.comp_id _)).symm) huc t₀ ht₀ t ht
    hN₀ hN
  have hu₂ : ((DModuleTuple.proj (P := P)).map u).2 =
      𝟙 (InfinityCat.FinPtd.of.{u + 1} 1) := congrArg Prod.snd hu
  have hidx : ∀ i, u.1.index i = some 0 := fun i =>
    (congrFun hu₂ i).trans (congrArg some (Fin.fin_one_eq_zero i))
  let θ' : G.obj (SSet.hoObj N₀) ⟶ SSet.hoObj N := θ
  have hθ' : IsIso θ' := hθ
  refine ⟨G.mapIso α₀ ≪≫ asIso θ' ≪≫ α.symm, fun c => ?_⟩
  obtain ⟨e, eN, he, heN, hα⟩ := hc c
  obtain ⟨e₀, eN₀, he₀, heN₀, hα₀⟩ := hc₀ c
  have hsq : G.map (HomotopyCategory.homMk eN₀.toTruncated) ≫ θ' =
      θ' ≫ HomotopyCategory.homMk eN.toTruncated :=
    hθc _ _ (singleMap_scalar_comp u hidx c) e₀ e he₀ he eN₀ eN heN₀ heN
  have h₁ : G.map (H₀.map (c • 𝟙 K₀)) ≫ G.map α₀.hom =
      G.map α₀.hom ≫ G.map (HomotopyCategory.homMk eN₀.toTruncated) :=
    (G.map_comp _ _).symm.trans ((congrArg G.map hα₀).trans (G.map_comp _ _))
  have h₂ : HomotopyCategory.homMk eN.toTruncated ≫ α.inv = α.inv ≫ H.map (c • 𝟙 K) :=
    (Iso.eq_inv_comp α).2 (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ α.inv) hα.symm)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) α.hom_inv_id).trans (Category.comp_id _))))
  change G.map (H₀.map (c • 𝟙 K₀)) ≫ G.map α₀.hom ≫ θ' ≫ α.inv =
    (G.map α₀.hom ≫ θ' ≫ α.inv) ≫ H.map (c • 𝟙 K)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ' ≫ α.inv) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (G.map α₀.hom ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ α.inv) hsq).trans
    ((Category.assoc _ _ _).trans ((congrArg (θ' ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

end SatakeTheory.RankOne.PointCohomology

end
