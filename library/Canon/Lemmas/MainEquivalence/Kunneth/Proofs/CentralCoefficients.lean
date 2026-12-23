import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.CentreColours
import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.MainEquivalence.Centre.DeterminantLine
import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.KernelPoints
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.KernelValues
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.HalfTwistedCoefficients
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProductBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.CentralSign

/-!
# Coefficients and the centre

The centre of a prestack acts on the crystals, and on a tensor product through both factors.  So the
coefficients of half-twisted crystals in one factor of a product commute with the centre of the
other factor.

## Main results

* `SatakeTheory.MainEquivalence.exists_colourCentre`: the centre acts on tensor products.
* `SatakeTheory.MainEquivalence.map_crystalCentre_of_isMapsAlong`: coefficients commute with it.
* `SatakeTheory.MainEquivalence.map_centralAction_rootTimes`,
  `SatakeTheory.MainEquivalence.map_centralAction_timesRoot`: the two factors of a product of groups.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry LanglandsSpectral LanglandsStatement LanglandsTheory.Hecke AlgebraicGeometry
  LanglandsSpectral.RankOne ClassicalLanglands TensorProduct
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap prodLift)
open SatakeTheory.CoarseFunctor
open _root_.MainEquivalence.VacuumUnique (IsMapsAlong)

attribute [local instance] HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

namespace SatakeTheory.MainEquivalence

section Colours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y : ClassicalPrestack k}

/-- **The centre acts on tensor products** through both factors. -/
theorem exists_colourCentre (z : Y.baseCenter) :
    have := quasicategory_qcoh Y.deRham
    ∃ c : ∀ A : ColoursQCoh hm Y.deRham, A ⟶ A, (∀ {A B} (f : A ⟶ B), f ≫ c B = c A ≫ f) ∧
      (∀ A B, c (A ⊗ B) = c A ⊗ₘ c B) ∧ ∀ N, (CoarseFunctor.toColours hm Y.deRham).map
        ((Y.hoCentre z).app N) = c ((CoarseFunctor.toColours hm Y.deRham).obj N) := by
  have := quasicategory_qcoh Y.deRham
  let t := sectionsCentre (moduleFamilyProj k) (dgPoints.algebra Y.deRham)
    (centrePoints (MonoidHom.id Y.baseCenter)) (lift_basePoint_centrePoints _)
    (centrePoints_algebra _) z
  have ht := sectionsIndex_map_centre (moduleFamilyProj k) (dgPoints.algebra Y.deRham)
    (centrePoints (MonoidHom.id Y.baseCenter)) (lift_basePoint_centrePoints _)
    (centrePoints_algebra _) z
  refine ⟨transHom (P := sectionsIndex (moduleFamilyProj k) (dgPoints.algebra Y.deRham)) t ht,
    fun f => Subtype.ext (t.naturality f.1), fun A B => transHom_tensorColour
      (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y.deRham)) t ht A B, fun N => ?_⟩
  exact Subtype.ext (toSheafColours_map_hoCentre (MonoidHom.id Y.baseCenter) z N)

variable {T Z : ClassicalPrestack k} {ζ : T.baseCenter} {γ : Y.baseCenter}
  {p : T.toBasedCategory ⥤ᵇ Y.toBasedCategory} (hp : ∀ P, p.map (ζ.1.app P) = γ.1.app (p.obj P))
  {s : T.toBasedCategory ⥤ᵇ Z.toBasedCategory} (hs : ∀ P, s.map (ζ.1.app P) = 𝟙 (s.obj P))

include hp hs in
omit [Quasicategory (DGAlgebra k)] in
/-- Tensor products of pullbacks with a sheaf on which an element of the centre acts trivially. -/
theorem map_hoCentre_of_isTensorWith {ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    {Ψ : (QCoh Y.deRham : SSet.{u + 1}) ⟶ QCoh T.deRham}
    (hΨ : IsTensorWith ((underlyingPullback (deRhamMap s)).app _ ε)
      (underlyingPullback (deRhamMap p)) Ψ) (M : StableHomotopy (isStableCategory_qcoh Y.deRham)) :
    have := quasicategory_qcoh Y.deRham
    have := quasicategory_qcoh T.deRham
    (StableHomotopy.map _ (isStableCategory_qcoh T.deRham) Ψ).map ((Y.hoCentre γ).app M) =
      (T.hoCentre ζ).app ((StableHomotopy.map _ (isStableCategory_qcoh T.deRham) Ψ).obj M) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh Y.deRham
  have := quasicategory_qcoh T.deRham
  have := quasicategory_qcoh Z.deRham
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨c, hc, hc₂, hcT⟩ := exists_colourCentre hm ζ
  obtain ⟨i⟩ := nonempty_toColours_iso_of_isTensorWith hm hΨ
  let K := CoarseFunctor.toColours hm T.deRham
  let j := (toColoursPull hm (deRhamMap p)).app M
  have h₁ : (pullbackColourMap hm (deRhamMap p)).map
      ((CoarseFunctor.toColours hm Y.deRham).map ((Y.hoCentre γ).app M)) = c _ := by
    refine (cancel_epi j.hom).1 (Eq.trans ?_ (hc j.hom).symm)
    refine ((toColoursPull hm (deRhamMap p)).hom.naturality ((Y.hoCentre γ).app M)).symm.trans ?_
    refine congrArg (· ≫ j.hom) (Eq.trans ?_ (hcT ((hoPull (deRhamMap p)).obj M)))
    exact congrArg K.map (LanglandsTheory.sheafPullback_map_hoCentre_app p ζ γ hp M)
  have h₂ : c ((sheafToColours hm T.deRham).obj
      (hoObj ((underlyingPullback (deRhamMap s)).app _ ε))) = 𝟙 _ := by
    refine (hcT _).symm.trans ((congrArg K.map ?_).trans (K.map_id _))
    refine (LanglandsTheory.sheafPullback_map_hoCentre_app s ζ 1 (fun P => hs P)
      (hoObj ε)).symm.trans ?_
    rw [map_one]
    exact CategoryTheory.Functor.map_id _ _
  refine K.map_injective ((cancel_mono (i.hom.app M)).1 ?_)
  refine (i.hom.naturality ((Y.hoCentre γ).app M)).trans ?_
  refine Eq.trans ?_ ((hc (i.hom.app M)).trans (congrArg (· ≫ i.hom.app M) (hcT _).symm))
  refine congrArg (i.hom.app M ≫ ·) ?_
  refine Eq.trans ?_ (hc₂ _ _).symm
  rw [h₂, tensorHom_id]
  exact congrArg (· ▷ _) h₁

end Colours

section General

variable {k : Type u} [Field k] [CharZero k] {X Y Z T : ClassicalPrestack k} {L : StackLine X}
  {L₀ : StackLine Y}

/-- **Coefficients and the centre.** -/
theorem map_crystalCentre_of_isMapsAlong {ζ : T.baseCenter} {β : lineStabiliser L}
    {β₀ : lineStabiliser L₀} {p : T.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    (hp : ∀ P, p.map (ζ.1.app P) = (rootCentre L β).1.app (p.obj P))
    {s : T.toBasedCategory ⥤ᵇ Z.toBasedCategory} (hs : ∀ P, s.map (ζ.1.app P) = 𝟙 (s.obj P))
    {t : T.toBasedCategory ⥤ᵇ (squareRootGerbe L₀).toBasedCategory}
    (ht : ∀ P, t.map (ζ.1.app P) = (rootCentre L₀ β₀).1.app (t.obj P))
    {ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌} {κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted L}
    (hκ : IsMapsAlong (deRhamMap p) ((underlyingPullback (deRhamMap s)).app _ ε)
      ((halfTwisted L₀).ι ≫ underlyingPullback (deRhamMap t)) (κ ≫ (halfTwisted L).ι))
    (N : StableHomotopy (isStableCategory_halfTwisted L₀)) :
    (StableHomotopy.map _ (isStableCategory_halfTwisted L) κ).map ((crystalCentre L₀ β₀).app N) =
      (crystalCentre L β).app ((StableHomotopy.map _ _ κ).obj N) := by
  have := quasicategory_qcoh (squareRootGerbe L).deRham
  have := quasicategory_qcoh (squareRootGerbe L₀).deRham
  have := quasicategory_qcoh T.deRham
  obtain ⟨Ψ, hΨ, hc⟩ := hκ
  have H := exists_bijective_map_of_isRightAdjointOn (isStableCategory_halfTwisted L₀)
    (isStableCategory_qcoh (squareRootGerbe L).deRham) (isStableCategory_qcoh T.deRham) hc
  rw [StableHomotopy.map_comp (hD := isStableCategory_halfTwisted L) κ (halfTwisted L).ι,
    StableHomotopy.map_comp (hD := isStableCategory_qcoh (squareRootGerbe L₀).deRham)
      (halfTwisted L₀).ι (underlyingPullback (deRhamMap t))] at H
  obtain ⟨e, he⟩ := H
  refine (ofHalfTwisted L).map_injective ((he _ N).1 ?_)
  refine (e.naturality ((crystalCentre L₀ β₀).app N)).trans ?_
  have h₁ : (ofHalfTwisted L₀ ⋙ hoPull (deRhamMap t)).map ((crystalCentre L₀ β₀).app N) =
      (T.hoCentre ζ).app _ :=
    (congrArg (hoPull (deRhamMap t)).map (map_crystalCentre_app β₀ N)).trans
      (LanglandsTheory.sheafPullback_map_hoCentre_app t ζ _ ht _)
  refine (congrArg (e.app N ≫ ·) h₁).trans (((T.hoCentre ζ).naturality (e.app N)).trans ?_)
  exact congrArg (· ≫ e.app N) ((map_hoCentre_of_isTensorWith hp hs hΨ _).symm.trans
    (congrArg (StableHomotopy.map _ _ Ψ).map (map_crystalCentre_app β _).symm))

end General

section Gerbes

variable {k : Type u} [Field k] {X Y W : ClassicalPrestack k} {L : StackLine X} {M : StackLine Y}
  {L₀ : StackLine W} {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))

/-- The centres of the factors act on products of roots. -/
theorem exteriorRoots_map_prodCentre {β : lineStabiliser L} {γ : lineStabiliser M}
    {β₀ : lineStabiliser L₀}
    (h : ∀ P, F.map ((prodCentre β.1 γ.1).1.app P) = β₀.1.1.app (F.obj P))
    (P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj) :
    (exteriorRoots φ).map ((prodCentre (rootCentre L β) (rootCentre M γ)).1.app P) =
      (rootCentre L₀ β₀).1.app ((exteriorRoots φ).obj P) := by
  refine SquareRootPoint.Hom.ext (h (rootPoints L M P)) (AddMonoidHom.ext fun z => ?_)
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul x y => rfl
  | add u v hu hv =>
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hu hv).trans (map_add _ _ _).symm)

end Gerbes

section Bundles

open scoped MonObj

open CartesianMonoidalCategory LanglandsTheory.BunPicard in
/-- Central points act on induced bundles through their images. -/
theorem bunStackMap_map_centralHom_comp {k : CommRingCat.{u}} {X F G G' : Over (Spec k)} [GrpObj G]
    [GrpObj G'] {j : F ⟶ G} (hj : SchemeTorsor.IsCentralPoint j) {π : G ⟶ G'} [IsMonHom π]
    [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
    (hj' : SchemeTorsor.IsCentralPoint (j ≫ π)) (z : 𝟙_ (Over (Spec k)) ⟶ F) (A : BunPoint X G) :
    (bunStackMap X π).map (centralHom hj z A) = centralHom hj' z ((bunStackMap X π).obj A) := by
  refine BunPoint.Hom.ext rfl (congrArg SchemeTorsor.MapOver.hom (eq_inducedMapOver (π := π)
    (centralHom hj z A).torsor (θ := (centralHom hj' z ((bunStackMap X π).obj A)).torsor) ?_).symm)
  change _ ≫ lift (𝟙 _) ((inducedAlong π A.torsor).proj ≫ toUnit _ ≫ z ≫ j ≫ π) ≫
    (inducedAlong π A.torsor).act =
      (lift (𝟙 _) (A.torsor.proj ≫ toUnit _ ≫ z ≫ j) ≫ A.torsor.act) ≫ _
  rw [Category.assoc, act_toInducedAlong, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc,
    lift_snd_assoc, toInducedAlong_proj_assoc, Category.id_comp, Category.comp_id]
  simp only [Category.assoc]

variable {k : Type u} [Field k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [Algebra.FiniteType k (H₁ ⊗[k] H₂)] {X : Over (Spec (CommRingCat.of k))}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} (hL₁ : IsDetLine L₁)
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))} (hL₂ : IsDetLine L₂)
  {L : StackLine (bunStack X (hopfGroup k (H₁ ⊗[k] H₂)))} (hL : IsDetLine L)
  {F : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).toBasedCategory ⥤ᵇ
    (bunStack X (hopfGroup k (H₁ ⊗[k] H₂))).toBasedCategory}
  (hF : Nonempty (F.comp (bundlePair H₁ H₂ X) ⟶ BasedFunctor.id _))
  (φ : StackLine.Iso ((L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _)))
    (L.pullback F))
  {S : Over (Spec (CommRingCat.of k))} [GrpObj S] {j : S ⟶ hopfGroup k (H₁ ⊗[k] H₂)} [IsMonHom j]
  (hj : SchemeTorsor.IsCentralPoint j) (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ S)
  {Z : ClassicalPrestack k} {ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}

include hF

omit [CharZero k] [Algebra.FiniteType k (H₁ ⊗[k] H₂)] in
/-- Central points of a product of groups act on the bundle of a pair through both factors. -/
theorem map_prodCentre_bunCentre
    (P : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).obj) :
    F.map ((prodCentre (bunCentre (isCentralPoint_comp_includeLeft hj) z)
      (bunCentre (isCentralPoint_comp_includeRight hj) z)).1.app P) =
        (bunCentre hj z).1.app (F.obj P) := by
  obtain ⟨ν⟩ := hF
  let c := prodCentre (bunCentre (X := X) (isCentralPoint_comp_includeLeft hj) z)
    (bunCentre (X := X) (isCentralPoint_comp_includeRight hj) z)
  let n : (bundlePair H₁ H₂ X).obj (F.obj P) ⟶ P := ν.toNatTrans.app P
  have : IsIso n := isIso_transformation_app ν P
  refine ((isPointEquivalence_bundlePair (H₁ := H₁) (H₂ := H₂) X).1 _ _).1 ((cancel_mono n).1 ?_)
  refine (ν.toNatTrans.naturality (c.1.app P)).trans ((c.1.naturality n).trans ?_)
  refine congrArg (· ≫ n) (ClassicalPrestack.FiberProductPoint.Hom.ext ?_ ?_)
  · exact (bunStackMap_map_centralHom_comp hj (isCentralPoint_comp_includeLeft hj) z _).symm
  · exact (bunStackMap_map_centralHom_comp hj (isCentralPoint_comp_includeRight hj) z _).symm

/-- **The coefficient in the first factor of a product and the centre of the second.** -/
theorem map_centralAction_rootTimes
    (hz : z ≫ j ≫ isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂) = 1)
    {ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe L₁).toBasedCategory}
    {κ : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L₂}
    (hκ : IsMapsAlong (deRhamMap (prodSnd Z (squareRootGerbe L₂)))
      ((underlyingPullback (deRhamMap (prodFst Z (squareRootGerbe L₂)))).app _ ε)
      ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (rootTimes φ ρ))) (κ ≫ (halfTwisted L₂).ι))
    (N : StableHomotopy (isStableCategory_halfTwisted L)) :
    (StableHomotopy.map _ (isStableCategory_halfTwisted L₂) κ).map
        ((centralAction hj (fun z => bunCentre_mem_lineStabiliser hj z hL) z).app N) =
      (centralAction (isCentralPoint_comp_includeRight hj)
        (fun z => bunCentre_mem_lineStabiliser _ z hL₂) z).app
          ((StableHomotopy.map _ _ κ).obj N) := by
  have h₁ : bunCentre (X := X) (isCentralPoint_comp_includeLeft hj) z = 1 :=
    (bunCentre_eq_of_comp_eq _ (isCentralPoint_comp_includeLeft hj) (z' := 1)
      (hz.trans (MonObj.one_comp _).symm)).trans (map_one _)
  let β : lineStabiliser L₂ := ⟨_, bunCentre_mem_lineStabiliser
    (isCentralPoint_comp_includeRight hj) z hL₂⟩
  refine map_crystalCentre_of_isMapsAlong (ζ := prodCentre 1 (rootCentre L₂ β)) (fun _ => rfl)
    (fun _ => rfl) (fun P => ?_) hκ N
  have e : (timesMap ρ (squareRootGerbe L₂)).map ((prodCentre 1 (rootCentre L₂ β)).1.app P) =
      (prodCentre (rootCentre L₁ 1) (rootCentre L₂ β)).1.app _ := by
    rw [map_one]
    exact ClassicalPrestack.FiberProductPoint.Hom.ext (ρ.map_id _) rfl
  exact (congrArg (exteriorRoots φ).map e).trans (exteriorRoots_map_prodCentre φ (fun Q =>
    (congrArg (fun c => F.map ((prodCentre c β.1).1.app Q)) h₁.symm).trans
      (map_prodCentre_bunCentre hF hj z Q)) _)

/-- **The coefficient in the second factor of a product and the centre of the first.** -/
theorem map_centralAction_timesRoot
    (hz : z ≫ j ≫ isogenyHom (FDComod.includeRightBialgHom k H₁ H₂) = 1)
    {ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe L₂).toBasedCategory}
    {κ : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L₁}
    (hκ : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L₁) Z))
      ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe L₁) Z))).app _ ε)
      ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (timesRoot φ ρ))) (κ ≫ (halfTwisted L₁).ι))
    (N : StableHomotopy (isStableCategory_halfTwisted L)) :
    (StableHomotopy.map _ (isStableCategory_halfTwisted L₁) κ).map
        ((centralAction hj (fun z => bunCentre_mem_lineStabiliser hj z hL) z).app N) =
      (centralAction (isCentralPoint_comp_includeLeft hj)
        (fun z => bunCentre_mem_lineStabiliser _ z hL₁) z).app
          ((StableHomotopy.map _ _ κ).obj N) := by
  have h₂ : bunCentre (X := X) (isCentralPoint_comp_includeRight hj) z = 1 :=
    (bunCentre_eq_of_comp_eq _ (isCentralPoint_comp_includeRight hj) (z' := 1)
      (hz.trans (MonObj.one_comp _).symm)).trans (map_one _)
  let β : lineStabiliser L₁ := ⟨_, bunCentre_mem_lineStabiliser
    (isCentralPoint_comp_includeLeft hj) z hL₁⟩
  refine map_crystalCentre_of_isMapsAlong (ζ := prodCentre (rootCentre L₁ β) 1) (fun _ => rfl)
    (fun _ => rfl) (fun P => ?_) hκ N
  have e : (prodLift (prodFst (squareRootGerbe L₁) Z)
      ((prodSnd (squareRootGerbe L₁) Z).comp ρ)).map ((prodCentre (rootCentre L₁ β) 1).1.app P) =
        (prodCentre (rootCentre L₁ β) (rootCentre L₂ 1)).1.app _ := by
    rw [map_one]
    exact ClassicalPrestack.FiberProductPoint.Hom.ext rfl (ρ.map_id _)
  exact (congrArg (exteriorRoots φ).map e).trans (exteriorRoots_map_prodCentre φ (fun Q =>
    (congrArg (fun c => F.map ((prodCentre β.1 c).1.app Q)) h₂.symm).trans
      (map_prodCentre_bunCentre hF hj z Q)) _)

end Bundles

end SatakeTheory.MainEquivalence

end
