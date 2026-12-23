import Canon.Lemmas.MainEquivalence.Action.Proofs.ExteriorFunctors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PulledIntegral
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.EmbeddedFunctors
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PlainMapColours

/-!
# From crystals at a point of the curve to pullbacks

The skyscraper crystal at a point of the curve has a map to the structure sheaf.  So the exterior
products of half-twisted crystals with it go to the pullbacks of these crystals.  Functors with
labels make this map invertible at the point.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main results

* `SatakeTheory.MainEquivalence.PointEmbedding.exists_toPullback`
-/

universe w w' u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
  InfinityCat.Operators
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Functors of two variables** that see only an image of the first variable invert the arrows
whose images are invertible. -/
theorem isIso_map₂_map {A B C C' D : SSet.{u}} {hA : IsStableCategory A} {hC : IsStableCategory C}
    {hD : IsStableCategory D} {f : A ⟶ B} {g : C ⟶ C'} {R : B ⊗ C' ⟶ D} {T : A ⊗ C ⟶ D}
    (h : AreNaturallyEquivalent T ((f ⊗ₘ g) ≫ R)) {a a' : StableHomotopy hA} {v : a ⟶ a'}
    (hv : IsIso ((mapHo f).map v)) (M : StableHomotopy hC) :
    IsIso (((StableHomotopy.map₂ hA hC hD T).map v).app M) := by
  obtain ⟨i⟩ := StableHomotopy.nonempty_map₂_iso (hA := hA) (hC := hC) (hD := hD) h
  have e : hoPair A C ⋙ mapHo ((f ⊗ₘ g) ≫ R) =
      ((mapHo f).prod (mapHo g) ⋙ hoPair B C') ⋙ mapHo R := by
    rw [mapHo_comp, ← Functor.assoc, ← prod_comp_hoPair]
  have h₁ : IsIso ((hoPair A C ⋙ mapHo ((f ⊗ₘ g) ≫ R)).map (Prod.mkHom v (𝟙 M))) := by
    have : IsIso (((mapHo f).prod (mapHo g)).map (Prod.mkHom v (𝟙 M))) :=
      (isIso_prod_iff _ _).2 ⟨hv, ((mapHo g).mapIso (Iso.refl M)).isIso_hom⟩
    rw [e]
    exact inferInstanceAs (IsIso ((hoPair B C' ⋙ mapHo R).map
      (((mapHo f).prod (mapHo g)).map (Prod.mkHom v (𝟙 M)))))
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight i
    ((CategoryTheory.evaluation _ _).obj M)) v).2 h₁

/-- **Exterior products with a fixed object** map to the second factor, naturally, for each map from
the object to one with trivial exterior products. -/
theorem exists_natTrans_exterior {A C D : SSet.{u}} {P : Set (D _⦋0⦌)} {hA : IsStableCategory A}
    {hC : IsStableCategory C} {hP : IsStableCategory (InfinityCat.fullSubcomplex D P : SSet.{u})}
    {T : D ⊗ D ⟶ D} {p : A ⟶ D} {f : C ⟶ InfinityCat.fullSubcomplex D P}
    {b : A ⊗ C ⟶ InfinityCat.fullSubcomplex D P}
    (hb : b ≫ (InfinityCat.fullSubcomplex D P).ι =
      lift (fst _ _ ≫ p) (snd _ _ ≫ f ≫ (InfinityCat.fullSubcomplex D P).ι) ≫ T)
    (hT : ∀ v w : C ⟶ D, AreNaturallyEquivalent (lift v w ≫ T) (lift w v ≫ T)) {a a' : A _⦋0⦌}
    {e : (InfinityCat.fullSubcomplex D P : SSet.{u}) ⟶ InfinityCat.fullSubcomplex D P}
    (he : e ≫ (InfinityCat.fullSubcomplex D P).ι =
      lift (InfinityCat.fullSubcomplex D P).ι (SSet.const (p.app _ a)) ≫ T)
    (ha' : ∀ w : C ⟶ D, AreNaturallyEquivalent (lift (SSet.const (p.app _ a')) w ≫ T) w)
    (v : (hoObj a : StableHomotopy hA) ⟶ hoObj a') :
    ∃ ε : StableHomotopy.map hC hP f ⋙ StableHomotopy.map hP hP e ⟶ StableHomotopy.map hC hP f,
      ∀ {𝒮 : Type w} [Category.{w'} 𝒮] (G : StableHomotopy hP ⥤ 𝒮) (M),
        IsIso (G.map (((StableHomotopy.map₂ hA hC hP b).map v).app M)) →
          IsIso (G.map (ε.app M)) := by
  have h : AreNaturallyEquivalent (f ≫ e) (lift (SSet.const a) (𝟙 C) ≫ b) := by
    refine areNaturallyEquivalent_of_comp_ι ?_
    rw [lift_const_id_comp hb, Category.assoc, he, comp_lift_assoc, SSet.comp_const]
    exact hT _ _
  have h' : AreNaturallyEquivalent (lift (SSet.const a') (𝟙 C) ≫ b) f := by
    refine areNaturallyEquivalent_of_comp_ι ?_
    rw [lift_const_id_comp hb]
    exact ha' _
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := hP) h
  obtain ⟨i'⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := hP) h'
  rw [← StableHomotopy.map₂_obj (hA := hA)] at i i'
  rw [← StableHomotopy.map_comp]
  refine ⟨i.hom ≫ (StableHomotopy.map₂ hA hC hP b).map v ≫ i'.hom, fun G M _ => ?_⟩
  rw [NatTrans.comp_app, NatTrans.comp_app, G.map_comp, G.map_comp]
  infer_instance

attribute [local instance] quasicategory_dgAlgebra

/-- Arrows of sheaves that are invertible after pullback. -/
theorem isIso_colourPullback_map_iff {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
    (φ : Y ⟶ Z) {M N : StableHomotopy (isStableCategory_qcoh Z)} {f : M ⟶ N} :
    IsIso ((colourPullback φ).map
      ((toColours (isCoCartesianFamily_moduleFamilyProj k) Z).map f)) ↔
        IsIso ((sheafPullback φ).map f) :=
  (NatIso.isIso_map_iff (Tori.hoToColoursSquare (isCoCartesianFamily_moduleFamilyProj k) φ)
    f).symm.trans
      (isIso_iff_of_reflects_iso _ (toColours (isCoCartesianFamily_moduleFamilyProj k) Y))

/-- **Skyscraper crystals go to the structure sheaf**, by an arrow that is invertible at the
point. -/
theorem PointEmbedding.exists_toStructureSheaf {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {B : ClassicalPrestack k}
    {L : StackLine B} {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)} (E : PointEmbedding L z) :
    ∃ v : (hoObj E.crystal : StableHomotopy (isStableCategory_qcoh _)) ⟶
        hoObj (structureSheaf _), IsIso ((sheafPullback z).map v) := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let O := structureSheaf (tuplesDeRham X (Labels.{u} 0))
  obtain ⟨κ⟩ : Nonempty ((colourPullback z).obj ((toColours hm _).obj (hoObj O)) ≅ 𝟙_ _) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (sheafClass_pullback_structureSheaf z)
  obtain ⟨w, hw⟩ := (E.isUniversalArrowTo_unit _).2 κ.inv
  obtain ⟨v, rfl⟩ := (toColours hm _).map_surjective w
  have := isIso_of_isUniversalArrowTo_point (hm := hm) (isUniversallyLeftAdjointable_toTuples X z)
    (leftFibrations_toTuples X z) E.isUniversalArrowTo_unit
  exact ⟨v, (isIso_colourPullback_map_iff z).1 (IsIso.of_isIso_fac_left hw)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k Hd η)
  {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}

include hH hη

/-- **Functors with labels see crystals on the curve at a point**: they invert, at the point, the
exterior products with arrows of crystals that are invertible there. -/
theorem isIso_sheafPullback_exterior {T}
    (hT : (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham).IsTensorProduct T)
    {b : (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (hb : b ≫ (halfTwistedProd L _).ι =
      lift (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} 0)))
        (snd _ _ ≫ halfTwistedFst L _ ≫ (halfTwistedProd L _).ι) ≫ T)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
      QCoh (localSystemsWithTuples X BG (Labels.{u} 0))} (hc : IsLabelledFunctor hS.1 hG c c₁)
    {s : localSystems X BG ⟶ localSystemsWithTuples X BG (Labels.{u} 0)}
    (hs : s ≫ forgetTuple X BG _ = 𝟙 _) (hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z)
    {A A' : StableHomotopy (isStableCategory_qcoh _)} {v : A ⟶ A'}
    (hv : IsIso ((sheafPullback z).map v)) (M : HoHalfTwisted L) :
    IsIso ((sheafPullback s).map ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_qcoh _) c₁).map (((StableHomotopy.map₂ (isStableCategory_qcoh _)
        (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L _) b).map v).app
          M))) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hU := isUnitalAt_satakeFamily_of_hasUnitValues (χ := χ) (hχ := hχ) hH hη
    hS.hasSatakeValues.hasUnitValues
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (localSystemsWithTuples X BG (Labels.{u} 0)))
  obtain ⟨T₂, hT₂⟩ := Operators.exists_tensorProduct (qcohMonoidal hm (localSystems X BG))
  have := quasicategory_qcoh (localSystems X BG)
  have e : (fst (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) (halfTwisted L :
      SSet.{u + 1}) ≫ underlyingPullback (prod.snd (localSystems X BG) _)) ≫ underlyingPullback s =
        fst _ _ ≫ underlyingPullback z ≫ underlyingPullback (toPoint _) := by
    rw [Category.assoc]
    exact congrArg (_ ≫ ·) ((Prestack.underlyingPullback_comp _ _).symm.trans
      ((congrArg underlyingPullback hs').trans (Prestack.underlyingPullback_comp _ _)))
  have e' : (snd (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) (halfTwisted L :
      SSet.{u + 1}) ≫ c ≫ underlyingPullback (forgetTuple X BG (Labels.{u} 0))) ≫
        underlyingPullback s = snd _ _ ≫ c := by
    rw [Category.assoc, Category.assoc, ← Prestack.underlyingPullback_comp, hs,
      Prestack.underlyingPullback_id, Category.comp_id]
  have h₁ : AreNaturallyEquivalent (b ≫ c₁ ≫ underlyingPullback s)
      ((underlyingPullback z ≫ underlyingPullback (toPoint _) ⊗ₘ c) ≫ T₂) :=
    (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _) (congrArg (· ≫ T₂)
      ((congrArg₂ lift e e').trans (lift_fst_comp_snd_comp _ _)))).mp
      (((hc.areNaturallyEquivalent_exterior hS.2.1 hU hL hA hT hb
        hT').comp_right (underlyingPullback s)).trans (areNaturallyEquivalent_lift_comp_tensor
          (C := qcohMonoidal hm (localSystemsWithTuples X BG (Labels.{u} 0)))
          (D := qcohMonoidal hm (localSystems X BG)) (isSymMonFunctor_pullback hm s) hT' hT₂ _
            _).symm)
  have h₂ : IsIso ((mapHo (underlyingPullback z ≫ underlyingPullback
      (toPoint (localSystems X BG)))).map v) := by
    rw [mapHo_comp]
    exact ((sheafPullback (toPoint (localSystems X BG))).mapIso (@asIso _ _ _ _ _ hv)).isIso_hom
  have h := isIso_map₂_map (hA := isStableCategory_qcoh _) (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) h₁ h₂ M
  rw [StableHomotopy.map₂_comp (hD := isStableCategory_halfTwistedProd L _),
    StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h
  exact h

/-- **Crystals at a point of the curve go to the pullbacks** of the crystals, by an arrow that
functors with labels make invertible at the point. -/
theorem PointEmbedding.exists_toPullback (E : PointEmbedding L z) :
    ∃ ε : E.functor ⟶ hoHalfTwistedFst L (pointsStack X (Labels.{u} 0)),
      ∀ {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
        {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
          QCoh (localSystemsWithTuples X BG (Labels.{u} 0))}, IsLabelledFunctor hS.1 hG c c₁ →
        ∀ {s : localSystems X BG ⟶ localSystemsWithTuples X BG (Labels.{u} 0)},
          s ≫ forgetTuple X BG _ = 𝟙 _ → s ≫ prod.snd _ _ = toPoint _ ≫ z → ∀ T,
            IsIso ((colourPullback s).map
              ((toColours (isCoCartesianFamily_moduleFamilyProj k) _).map
                ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
                  (isStableCategory_qcoh _) c₁).map (ε.app T)))) := by
  have hQ := isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0))
  have hC := isStableCategory_halfTwisted L
  have hD := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0))
  obtain ⟨v, hv⟩ := E.exists_toStructureSheaf
  obtain ⟨b, hb, -⟩ := exists_exteriorPairs E.isTensorProduct
  obtain ⟨ε, hε⟩ := exists_natTrans_exterior (hA := hQ) (hC := hC) (hP := hD) hb
    (areNaturallyEquivalent_tensor_comm E.isTensorProduct) E.product_comp
      (areNaturallyEquivalent_unit_tensor E.isTensorProduct
        (sheafClass_pullback_structureSheaf _)) v
  refine ⟨ε, fun {c c₁} hc {s} hs hs' T => (isIso_colourPullback_map_iff s).2 ?_⟩
  let G := StableHomotopy.map hD (isStableCategory_qcoh _) c₁ ⋙ sheafPullback s
  exact hε G T
    (isIso_sheafPullback_exterior (hS := hS) hH hη E.isTensorProduct hb hc hs hs' hv T)

end SatakeTheory.MainEquivalence

end
