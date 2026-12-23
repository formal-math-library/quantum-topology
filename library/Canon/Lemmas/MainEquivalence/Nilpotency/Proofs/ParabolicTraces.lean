import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.Deformations.PulledSections
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.FamilyMaps
import Canon.Lemmas.MainEquivalence.NilpotentCone.AttractorTraces
import Canon.Lemmas.MainEquivalence.NilpotentCone.WeightExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback

/-!
# Traces of sections with positive weights

Let a family of local systems of `G` come from local systems of the attractor `P` of a one-parameter
group.  If a section of an associated sheaf dies in the quotients of weights less than one, then it
comes from a subobject with positive weights.  So its composites with natural maps with coefficients
have trace zero.

## Main results

* `SatakeTheory.MainEquivalence.coefficientTrace_sheaves_eq_zero`: sections with positive weights.
* `SatakeTheory.MainEquivalence.coefficientTrace_restrictVector_eq_zero`: sections that die in the
  quotients.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite SSet InfinityCat AlgebraicGeometry HopfAlgebra
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.Tori
  LanglandsSpectral.RankOne PositiveGradedBialgebra SatakeTheory.CoarseFunctor SatakeTheory.Parabolic
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

section Families

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {BG Z S E O O₀ : Prestack k} {f : Z ⟶ BG} {σ : S ⟶ localSystems X BG}
  {ρ : E ⟶ localSystems X Z} {v : E ⟶ S} (hv : v ≫ σ = ρ ≫ localSystemsMap X f)

include hv

/-- The families of local systems of a commutative square. -/
theorem prodMap_comp_eq :
    prod.map v (𝟙 _) ≫ prod.map σ (𝟙 _) ≫ universalMap X BG =
      (prod.map ρ (𝟙 _) ≫ universalMap X Z) ≫ f :=
  (familyOfMap_comp v σ).symm.trans ((congrArg familyOfMap hv).trans
    (familyOfMap_localSystemsMap ρ f))

/-- The families of local systems of a deformation. -/
theorem prodMap_deformation {ι : O₀ ⟶ O} {D : O ⟶ localSystems X Z} {u : O₀ ⟶ E}
    (hu : u ≫ ρ = ι ≫ D) :
    prod.map (u ≫ v) (𝟙 (schemeDeRham X)) ≫ prod.map σ (𝟙 _) ≫ universalMap X BG =
      prod.map ι (𝟙 _) ≫ prod.map (D ≫ localSystemsMap X f) (𝟙 _) ≫ universalMap X BG :=
  (familyOfMap_comp (u ≫ v) σ).symm.trans ((congrArg familyOfMap ((Category.assoc _ _ _).trans
    ((congrArg (u ≫ ·) hv).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu).trans
      (Category.assoc _ _ _)))))).trans (familyOfMap_comp ι _))

end Families

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

section

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

/-- Pullback of sheaves preserves zero. -/
theorem preservesZeroMorphisms_pullbackColourMap {Y Z : Prestack k} (q : Y ⟶ Z) :
    (pullbackColourMap hm q).PreservesZeroMorphisms := by
  let := commShiftPullback hm q
  have := isTriangulated_pullbackColourMap hm q
  infer_instance

end

attribute [local instance] preadditiveColours

/-- The restriction of zero. -/
theorem restrictVector_zero {T Y Z : Prestack k} {q : T ⟶ Y} {g : Y ⟶ Z} {g' : T ⟶ Z}
    (h : q ≫ g = g') {M : ColoursQCoh hm Z} :
    restrictVector (colourPullbacks hm) (O := M) h 0 = 0 := by
  have := preservesZeroMorphisms_pullbackColourMap hm q
  have h : ((colourPullbacks hm).map q).map (0 : 𝟙_ (ColoursQCoh hm Y) ⟶
    ((colourPullbacks hm).map g).obj M) = 0 := (pullbackColourMap hm q).map_zero _ _
  rw [restrictVector, h, Limits.zero_comp, Limits.comp_zero]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {X₀ : Type u}
  [AddCommGroup X₀] {φ : H →ₐc[k] AddMonoidAlgebra k X₀} {l : X₀ →+ ℤ} {Z : Prestack k}
  {η' : classifyingPoints k (ParabolicFunctions φ l) ⟶ Z.obj}
  {G' : (TrivialTorsors.sections k (ParabolicFunctions φ l) : SSet.{u + 1}) ⟶
    (QCohTensor Z : SSet.{u + 1})} (hG' : IsRealisation η' G')

/-- **Sections with positive weights have trace zero** after natural maps with coefficients. -/
theorem coefficientTrace_sheaves_eq_zero {N V : FDComod.{u, u} k (ParabolicFunctions φ l)}
    (hN : weightsGE (parabolicCocharacter φ l) N 1 = ⊤) {O O₀ : Prestack k} {ι : O₀ ⟶ O}
    {D : O ⟶ Z} {L : ColoursQCoh hm O₀}
    (κ : (colourPullbacks hm).map ι ⟶ (colourPullbacks hm).map ι ⋙ tensorRight L)
    (s : 𝟙_ _ ⟶ (hG'.sheaves ⋙ (colourPullbacks hm).map D ⋙ (colourPullbacks hm).map ι).obj N)
    (t : N ⊗ V ⟶ V) (Y : ColoursQCoh hm O₀)
    [ExactPairing ((hG'.sheaves ⋙ (colourPullbacks hm).map D ⋙ (colourPullbacks hm).map ι).obj V)
      Y] : coefficientTrace Y (sectionMap s t ≫ κ.app _) = 0 := by
  have := monoidalPreadditiveColours hm O₀
  let := preadditiveColours hm Z
  have : hG'.sheaves.Additive := additive_repColours hG'.isSymMon hG'.isEquivalence
  have (A B : Prestack k) (q : A ⟶ B) : ((colourPullbacks hm).map q).PreservesZeroMorphisms :=
    preservesZeroMorphisms_pullbackColourMap hm q
  let W := hG'.sheaves ⋙ (colourPullbacks hm).map D ⋙ (colourPullbacks hm).map ι
  have : W.PreservesZeroMorphisms := ⟨fun A B =>
    (congrArg (fun f => ((colourPullbacks hm).map ι).map (((colourPullbacks hm).map D).map f))
      (hG'.sheaves.map_zero A B)).trans ((congrArg ((colourPullbacks hm).map ι).map
        (((colourPullbacks hm).map D).map_zero _ _)).trans
          (((colourPullbacks hm).map ι).map_zero _ _))⟩
  let x : W ⟶ W ⋙ tensorRight L :=
    Functor.whiskerLeft (hG'.sheaves ⋙ (colourPullbacks hm).map D) κ
  exact coefficientTrace_eq_zero_of_weights x hN s t Y

/-- **Sections that die in the quotients of weights less than one** have trace zero after natural
maps with coefficients. -/
theorem coefficientTrace_restrictVector_eq_zero {X : Over (Spec (CommRingCat.of k))}
    {BG S E O O₀ : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor BG : SSet.{u + 1})}
    (hG : IsRealisation η G) {f : Z ⟶ BG}
    (hf : IsInducedClassifyingMap
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)) η' η f)
    {σ : S ⟶ localSystems X BG} {ρ : E ⟶ localSystems X Z} {v : E ⟶ S}
    (hv : v ≫ σ = ρ ≫ localSystemsMap X f) {A : FDComod.{u, u} k H}
    (s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map σ (𝟙 _) ≫ universalMap X BG)).obj
      (hG.sheaves.obj A))
    (h : ∀ {M : FDComod.{u, u} k (ParabolicFunctions φ l)}
      (_ : weightsGE (parabolicCocharacter φ l) M 1 = ⊥)
      (χ : (pullbackColourMap hm f).obj (hG.sheaves.obj A) ⟶ hG'.sheaves.obj M),
      (restrictVector (colourPullbacks hm) (prodMap_comp_eq hv) s ≫
        ((colourPullbacks hm).comp rfl).inv.app _) ≫
          (pullbackColourMap hm (prod.map ρ (𝟙 _) ≫ universalMap X Z)).map χ = 0)
    {ι : O₀ ⟶ O} {D : O ⟶ localSystems X Z} {u : O₀ ⟶ E} (hu : u ≫ ρ = ι ≫ D)
    {L : ColoursQCoh hm (prod O₀ (schemeDeRham X))}
    (κ : pullbackColourMap hm (prod.map ι (𝟙 (schemeDeRham X))) ⟶
      pullbackColourMap hm (prod.map ι (𝟙 _)) ⋙ tensorRight L)
    {V : FDComod.{u, u} k H} (t : A ⊗ V ⟶ V) (Y : ColoursQCoh hm (prod O₀ (schemeDeRham X)))
    [hY : ExactPairing ((hG.sheaves ⋙ pullbackColourMap hm (prod.map (D ≫ localSystemsMap X f)
      (𝟙 _) ≫ universalMap X BG) ⋙ pullbackColourMap hm (prod.map ι (𝟙 _))).obj V) Y] :
    coefficientTrace Y (sectionMap (W := hG.sheaves ⋙ pullbackColourMap hm (prod.map
      (D ≫ localSystemsMap X f) (𝟙 _) ≫ universalMap X BG) ⋙ pullbackColourMap hm
        (prod.map ι (𝟙 (schemeDeRham X))))
      (restrictVector (colourPullbacks hm) (prodMap_deformation hv hu) s ≫
        ((colourPullbacks hm).comp rfl).inv.app _) t ≫ κ.app _) = 0 := by
  obtain ⟨π, hπ⟩ : ∃ π : H →ₐc[k] ParabolicFunctions φ l, IsInducedClassifyingMap π η' η f :=
    ⟨_, hf⟩
  obtain ⟨e, he⟩ := hG.exists_sheaves_iso hπ hG'
  obtain ⟨N, M, i, p, w, hS, hN, hM⟩ := exists_shortExact_weightsGE (m := 1)
    (V := (restrictRep π).obj A) fun f v hv => act_mem_weightsGE f hv
  have hd : (prod.map D (𝟙 (schemeDeRham X)) ≫ universalMap X Z) ≫ f =
      prod.map (D ≫ localSystemsMap X f) (𝟙 _) ≫ universalMap X BG :=
    (familyOfMap_localSystemsMap D f).symm
  have hu' : prod.map u (𝟙 (schemeDeRham X)) ≫ prod.map ρ (𝟙 _) ≫ universalMap X Z =
      prod.map ι (𝟙 _) ≫ prod.map D (𝟙 _) ≫ universalMap X Z :=
    (familyOfMap_comp u _).symm.trans ((congrArg familyOfMap hu).trans (familyOfMap_comp ι D))
  let e' : hG.sheaves ⋙ (colourPullbacks hm).map f ≅ restrictRep π ⋙ hG'.sheaves := e
  have he' : NatTrans.IsMonoidal e'.hom := he
  let _ : ExactPairing ((hG.sheaves ⋙ (colourPullbacks hm).map (prod.map (D ≫ localSystemsMap X f)
    (𝟙 (schemeDeRham X)) ≫ universalMap X BG) ⋙ (colourPullbacks hm).map
      (prod.map ι (𝟙 (schemeDeRham X)))).obj V) Y := hY
  refine coefficientTrace_eq_zero_of_lift (colourPullbacks hm) hd e' (prodMap_comp_eq hv) hu' ?_
    (prodMap_deformation hv hu) s (i := i) (p := p) ?_ ?_ t κ ?_ Y
  · exact (prod.map_map _ _ _ _).trans (congrArg _ (Category.comp_id _))
  · exact (congrArg (restrictVector (colourPullbacks hm) hu')
      (h hM (e.hom.app _ ≫ hG'.sheaves.map p))).trans (restrictVector_zero hm hu')
  · let _ : Limits.HasZeroMorphisms (sheafColours (prod O₀ (schemeDeRham X))) :=
      Preadditive.preadditiveHasZeroMorphisms (C := ColoursQCoh hm _)
    intro z hz
    exact hG'.exists_comp_eq hS _ hz
  · intro s' t' Y _
    exact coefficientTrace_sheaves_eq_zero hm hG' hN κ s' t' Y

end SatakeTheory.MainEquivalence

end
