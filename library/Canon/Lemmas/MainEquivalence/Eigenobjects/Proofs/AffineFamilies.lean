import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourProved
import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledPairs
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.FiniteCrystals
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.NoCodirection
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles

/-!
# Families of local systems do not vary along the curve

A functor with labels takes a family of local systems over an affine scheme to a half-twisted
crystal on bundles, on which the functions on the family act.  The values of representations at
this crystal are exterior products before the functor is applied, so they are finite along the curve
over the functions on the family.  Therefore they do not vary along the curve.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_isLabelledPair_pushforward`: families over affine schemes.
* `SatakeTheory.MainEquivalence.isFiniteAlong_of_isLabelledPair`: values are finite along the curve.
* `SatakeTheory.MainEquivalence.hasNoCodirectionFor_of_isLabelledPair`: they do not vary along it.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite MonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  LanglandsStatement ClassicalLanglands LanglandsTheory SatakeTheory.CoarseFunctor SatakeTheory.Tori
  SatakeTheory.ModuleFibre MainEquivalence
open CartesianMonoidalCategory (fst snd lift)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Pushforward

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ} {W Z : Prestack k}
  {ρ : prod W (tuplesDeRham X (Labels.{u} m)) ⟶ spreadPrestack X BG (Labels.{u} m)}
  {P₀ : StableHomotopy (isStableCategory_qcoh W) ⥤ StableHomotopy (isStableCategory_halfTwisted L)}
  {P₁ : StableHomotopy (isStableCategory_qcoh (prod W (tuplesDeRham X (Labels.{u} m)))) ⥤
    StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m)))}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Direct images along maps from affine schemes**, followed by a functor with labels, are
functors with labels. -/
theorem exists_isLabelledPair_pushforward [P₁.Additive] (hP : IsLabelledPair hS hG ρ P₀ P₁)
    (hW : IsPerfectArtinStack W) {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (hz : IsStronglyInitial z)
    {σ : Z ⟶ W} {r : StableHomotopy (isStableCategory_qcoh Z) ⥤
      StableHomotopy (isStableCategory_qcoh W)} (adj : hoPull σ ⊣ r) :
    ∃ (Q : StableHomotopy (isStableCategory_qcoh (prod Z (tuplesDeRham X (Labels.{u} m)))) ⥤
        StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))))
      (_ : Q.Additive), IsLabelledPair hS hG (prod.map σ (𝟙 _) ≫ ρ) (r ⋙ P₀) Q := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hσ : IsAffineMorphism (Hom.points σ) := (isAffineMorphism_pathReplacement_iff σ).1
    (Prestack.isAffineMorphism_pathReplacement_proj σ (isEquivalence_toAnimated k) hW.1.2.1
      ⟨z.1.1, (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) Z).isStronglyInitial_app hz⟩)
  obtain ⟨Q, ⟨a⟩, -⟩ := exists_cocontinuous_pushforward_of_perfect_fibres
    (prod.map σ (𝟙 (tuplesDeRham X (Labels.{u} m))))
    (hasPerfectFibres_of_isAffineMorphism (isAffineMorphism_prodMap hσ))
    (isStableCategory_qcoh _).quasicategory (isStableCategory_qcoh _).quasicategory
  have adj₁ : hoPull (prod.map σ (𝟙 (tuplesDeRham X (Labels.{u} m)))) ⊣
    StableHomotopy.map _ _ Q.hom := a.homotopyCategoryAdjunction
  have := adj₁.right_adjoint_additive
  exact ⟨_ ⋙ P₁, inferInstance, hP.pushforward (isPerfectArtinStack_of_isStronglyInitial hz) hW hσ
    adj adj₁⟩

end Pushforward

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {W : Prestack k} {P₀ : StableHomotopy (isStableCategory_qcoh W) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}

section

variable {m : ℕ} {ρ : prod W (tuplesDeRham X (Labels.{u} m)) ⟶ spreadPrestack X BG (Labels.{u} m)}
  {P₁ : StableHomotopy (isStableCategory_qcoh (prod W (tuplesDeRham X (Labels.{u} m)))) ⥤
    StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m)))}
  (hP : IsLabelledPair hS.1 hG ρ P₀ P₁)
  {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (hb : IsColourValue hS.1 hG b) (j : Labels.{u} m) (V V' : sheafColours BG) [ExactPairing V V']
  {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
  (hO : sheafClass O = pullbackClass (Tori.entryValue X BG j) (toSkeleton V))

include hH hη hP hb V' hO in
/-- **A functor with labels** keeps inverse images from the tuples of points, also after the tensor
product with the restriction of a dualisable colour.  It takes the tensor products of inverse images
from the first factor with this restriction to the values of the colour. -/
theorem exists_functor_of_isLabelledPair [P₁.Additive] :
    ∃ (G : StableHomotopy (isStableCategory_qcoh (prod W (tuplesDeRham X (Labels.{u} m)))) ⥤
        StableHomotopy (isStableCategory_qcoh
          ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham)) (_ : G.Additive),
      (∃ c, Nonempty (hoPull (prod.snd W _) ⋙ G ≅
        hoPull (Tori.tuplePart (squareRootGerbe L) _) ⋙ tensorClass
          (pullbackClass (bundlePart X (squareRootGerbe L) _) c))) ∧
      (∃ d, Nonempty (hoPull (prod.snd W _) ⋙ tensorClass (pullbackClass ρ (sheafClass O)) ⋙ G ≅
        hoPull (Tori.tuplePart (squareRootGerbe L) _) ⋙ tensorClass d)) ∧
      Nonempty (hoPull (prod.fst W _) ⋙ tensorClass (pullbackClass ρ (sheafClass O)) ⋙ G ≅
        P₀ ⋙ StableHomotopy.map _ _
          ((lift (SSet.const O) (𝟙 _) ≫ b) ≫ (halfTwistedProd L _).ι)) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hL' := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hG hL' hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hH hS hχ hG hL' hA)
  let D := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))
  let J := StableHomotopy.map D (isStableCategory_qcoh
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham) (halfTwistedProd L _).ι
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (rootedTuples L (m + 1)).deRham)
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (prod W (tuplesDeRham X (Labels.{u} m))))
  obtain ⟨E, hE, -⟩ := exists_exteriorPairs (L := L) (ι := Labels.{u} m) hT
  obtain ⟨i⟩ := hP.exterior hT hT' hE
  obtain ⟨α⟩ := nonempty_snd_comp_iso hT' hT hE i
  have h : sheafClass ((halfTwistedFst L (pointsStack X (Labels.{u} m)) ≫
      (halfTwistedProd L _).ι).app _ (P₀.obj (unitObject W)).as.as) =
        pullbackClass (bundlePart X (squareRootGerbe L) _)
          (sheafClass ((halfTwisted L).ι.app _ (P₀.obj (unitObject W)).as.as)) := by
    rw [halfTwistedFst_ι, pullbackClass_sheafClass]
    rfl
  rw [h] at α
  -- the action of the colour
  obtain ⟨a, ha⟩ := exists_isSheafAction hS.1 hG hL' hA O
  obtain ⟨E', hE'⟩ := exists_exteriorFamily hT (fst (QCoh (tuplesDeRham X (Labels.{u} m)) :
    SSet.{u + 1}) (halfTwisted L : SSet.{u + 1}))
      (snd _ _ ≫ lift (SSet.const O) (𝟙 (halfTwisted L : SSet.{u + 1})) ≫ b)
  replace hE' := hE'.trans (congrArg (fun w => lift _ w ≫ T) (Category.assoc _ _ _))
  obtain ⟨κ⟩ := StableHomotopy.nonempty_map₂_iso (hA := isStableCategory_qcoh _)
    (hC := isStableCategory_halfTwisted L) (hD := D)
    (areNaturallyEquivalent_exterior_action (hS := hS.1) hS.2.1 hU hL' hA hT hE ha
      (hb.isAction O) hE')
  rw [StableHomotopy.map₂_comp (hD := D)] at κ
  obtain ⟨β⟩ := nonempty_snd_comp_iso hT' hT hE' (Functor.whiskeringComp i κ)
  obtain ⟨γ⟩ := nonempty_fst_comp_iso hT' hT hE' (Functor.whiskeringComp i κ)
  obtain ⟨e⟩ := hP.action j V V' hO ha
  have δ : tensorClass (pullbackClass ρ (sheafClass O)) ⋙ P₁ ⋙ J ≅
    (P₁ ⋙ StableHomotopy.map D D a) ⋙ J := Functor.isoWhiskerRight e J
  have hι : SSet.PreservesSmallColimits.{u} (halfTwistedProd L (pointsStack X (Labels.{u} m))).ι :=
    preservesSmallColimits_negatedSheaves_ι (prodNegCentre (k := .of k) L _)
      (prodNegCentre_mul_self L _)
  have hJ : J.Additive := by
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := D)
      (hD := isStableCategory_qcoh _) hι
    infer_instance
  exact ⟨P₁ ⋙ J, inferInstance, ⟨_, ⟨α⟩⟩, ⟨_, ⟨Functor.isoWhiskerLeft _ δ ≪≫ β⟩⟩,
    ⟨Functor.isoWhiskerLeft _ δ ≪≫ γ⟩⟩

end

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {ρ : prod W (tuplesDeRham X (Labels.{u} 0)) ⟶ spreadPrestack X BG (Labels.{u} 0)}
  {P₁ : StableHomotopy (isStableCategory_qcoh (prod W (tuplesDeRham X (Labels.{u} 0)))) ⥤
    StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0)))}
  [P₁.Additive] (hP : IsLabelledPair hS.1 hG ρ P₀ P₁)
  {w : (dgPoints W : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS.1 hG b) {A : Type u} [CommRing A] [Algebra k A]
  {N : StableHomotopy (isStableCategory_halfTwisted L)} (θ : P₀.obj (unitObject W) ≅ N)

include hH hη hP hw hb

/-- **The crystals of representations at a family of local systems are finite along the curve**,
over the functions on the family. -/
theorem isFiniteAlong_of_isLabelledPair {V : FDComod.{u, u} k Hd} {c : SheafClasses BG}
    (hV : IsRepresentationClass η (degreeZero V) c)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c)
    {β : A →ₐ[k] End ((valuesAlong b O).obj N)} (hβ : ∀ f : End (unitObject W), ∃ a,
      β a = (valuesAlong b O).map (θ.inv ≫ P₀.map f ≫ θ.hom)) :
    Joint.IsFiniteAlong β (openTuples X (Labels.{u} 0)) := by
  obtain ⟨h, V₀, V₁, ⟨_⟩, rfl, h'⟩ := mem_bundleClasses_of_isRepresentationClass hη hV
  obtain ⟨G, _, ⟨c, ⟨i₁⟩⟩, ⟨d, ⟨i₂⟩⟩, ⟨i₃⟩⟩ := exists_functor_of_isLabelledPair hH hη (hS := hS)
    hP hb ⟨0⟩ V₀ V₁ hO
  let F := colourPullback (ρ ≫ Tori.entryValue X BG ⟨0⟩)
  have hF (V : sheafColours BG) : toSkeleton (F.obj V) = pullbackClass _ (toSkeleton V) :=
    toSkeleton_colourPullback _ V
  let _ : ExactPairing (F.obj V₀) (F.obj V₁) := Functor.Monoidal.mapExactPairing F V₀ V₁
  rw [hO, pullbackClass_pullbackClass, ← hF] at i₂ i₃
  exact isFiniteAlong_of_exterior (B := squareRootGerbe L) hw
    (hF _ ▸ pullbackClass_mem_connectiveClasses _ h)
    (hF _ ▸ pullbackClass_mem_connectiveClasses _ h') i₁ i₂ i₃ ((valuesAlong b O).mapIso θ)
      fun f => (hβ f).imp fun a ha => by
        rw [ha, Functor.map_comp, Functor.map_comp]
        rfl

/-- **The crystals of representations at a family of local systems do not vary along the curve.** -/
theorem hasNoCodirectionFor_of_isLabelledPair [IsNoetherianRing A]
    {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)} (hα : ∀ f : End (unitObject W), ∃ a,
      α a = (ofHalfTwisted L).map (θ.inv ≫ P₀.map f ≫ θ.hom)) : HasNoCodirectionFor η b α :=
  hasNoCodirectionFor_of_isFiniteAlong hH fun hV _ hO _ hβ =>
    isFiniteAlong_of_isLabelledPair hH hη (hS := hS) hP hw hb θ hV hO fun f =>
      (hα f).imp fun a ha => hβ a _ ha.symm

end SatakeTheory.MainEquivalence

end
