import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FullSheaves
import Canon.Lemmas.MainEquivalence.HighestParts.DegreeParts
import Canon.Lemmas.MainEquivalence.HighestParts.Projections
import Canon.Lemmas.MainEquivalence.HighestParts.RestrictedParts
import Canon.Lemmas.MainEquivalence.LeviWeights.HighestSummands
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.HighestWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ProjectedWords

/-!
# Words of a group and words of the highest parts

Words of graded representations of a group restrict to the local systems of a Levi subgroup and
project to the words of the highest parts.  This commutes with all maps of words and with products
with values at a point.  For labels of one degree each the cone of the projection is built from
sheaves of smaller weights.

## Main definition and results

* `SatakeTheory.MainEquivalence.HasDegree`: words of labels of one degree each.
* `SatakeTheory.MainEquivalence.exists_wordProjection`: the projections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor _root_.MainEquivalence
  ClassicalLanglands HopfAlgebra Functor.OplaxMonoidal FDComod WithConv

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H B : Type u} [CommRing H] [HopfAlgebra k H] [CommRing B]
  [HopfAlgebra k B]

theorem comp_graphHom_id (j : H →ₐc[k] B) : j.comp (graphHom (.id k H) 1) = graphHom j 1 :=
  bialgHom_ext_ofDegree fun w a => by
    change j (graphHom (.id k H) 1 (ofDegree k H w a)) = _
    rw [graphHom_one_ofDegree, graphHom_one_ofDegree]
    rfl

variable [CharZero k]

/-- Sheaves of graded representations restrict to those of the restrictions. -/
theorem exists_gradedSheaves_iso {BG BM : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    {ηM : classifyingPoints k B ⟶ BM.obj} {b : BM ⟶ BG} {j : H →ₐc[k] B}
    (hb : IsInducedClassifyingMap j ηM η b) {G G' : _} (hG : IsRealisation η G)
    (hG' : IsRealisation ηM G') :
    ∃ e : (corestrict (graphHom (.id k H) 1).toCoalgHom ⋙ hG.sheaves) ⋙ colourPullback b ≅
      corestrict (graphHom j 1).toCoalgHom ⋙ hG'.sheaves, NatTrans.IsMonoidal e.hom := by
  obtain ⟨e, he⟩ := hG.exists_sheaves_iso hb hG'
  have hc : ∃ c : corestrict (graphHom (.id k H) 1).toCoalgHom ⋙ restrictRep j ≅
      corestrict (graphHom j 1).toCoalgHom, NatTrans.IsMonoidal c.hom :=
    comp_graphHom_id j ▸ ⟨corestrictComp _ _, inferInstance⟩
  obtain ⟨c, hc⟩ := hc
  let F := corestrict (graphHom (.id k H) 1).toCoalgHom
  exact ⟨Functor.associator F hG.sheaves (colourPullback b) ≪≫ Functor.isoWhiskerLeft F e ≪≫
    (Functor.associator F (restrictRep j) hG'.sheaves).symm ≪≫
      Functor.isoWhiskerRight c hG'.sheaves, inferInstanceAs (NatTrans.IsMonoidal
      ((Functor.associator F hG.sheaves (colourPullback b)).hom ≫ Functor.whiskerLeft F e.hom ≫
        (Functor.associator F (restrictRep j) hG'.sheaves).inv ≫
          Functor.whiskerRight c.hom hG'.sheaves))⟩

variable {X : Over (Spec (CommRingCat.of k))}  {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ}

/-- A word of graded representations of one degree each, with the sum `d`. -/
def HasDegree {x : point k ⟶ schemeDeRham X}
    (a : LabelWord x (levelRepresentations ψ).FullSubcategory) (d : ℤ) : Prop :=
  ∃ (b : ℤ) (c : Fin a.length → ℤ), HasWeight (degreeCocharacter k H) b a.labels.1.obj ∧
    (∀ j, HasWeight (degreeCocharacter k H) (c j) (a.labels.2 j).obj) ∧ b + ∑ j, c j = d

variable [IsAlgClosed k] [IsProper X.hom] [Algebra.FiniteType k B]
  [ConnectedSpace (PrimeSpectrum B)] {j : H →ₐc[k] B} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **The projection of a word to the highest parts**, with a representation of opposite weight. -/
theorem trW_map_highestParts (hB : IsReductive k B) (hζ : IsCentralCocharacter ζ)
    (hj : ζ.comp j = ψ) (x : point k ⟶ schemeDeRham X) {BM : Prestack k}
    {ηM : classifyingPoints k B ⟶ BM.obj} {G' : _} (hG' : IsRealisation ηM G')
    (D₀ : HighestPart ψ j) {p : (levelRepresentations ψ).ι ⋙
      corestrict (graphHom j 1).toCoalgHom ⟶ D₀.functor} (hp : D₀.incl ≫ p = 𝟙 _)
    {a : LabelWord x (levelRepresentations ψ).FullSubcategory} {w : ℤ} {K : FDComod.{u, u} k B}
    (hK : HasWeight ζ (-w) K) (ha : HasDegree a w) :
    (ObjectProperty.localizingClosure.{u} fun E : StableHomotopy
      (isStableCategory_qcoh (localSystems X BM)) => ∃ d < 0, IsWeightColour X ηM ζ d E).trW
        ((ofSheafColours _).map ((colourPullback (evaluationAt x BM)).obj (hG'.sheaves.obj K) ◁
          (labelWords x hG'.sheaves (𝟭 _) a.length).map (Prod.mkHom (Prod.mkHom
            (p.app a.labels.1) fun j => p.app (a.labels.2 j)) (𝟙 a.crystal)))) := by
  obtain ⟨b, c, hb, hc, rfl⟩ := ha
  have hp' (V) : D₀.incl.app V ≫ p.app V = 𝟙 _ := NatTrans.congr_app hp V
  have key := trW_map_labelWords hB hG' hζ (b := -(b + ∑ j, c j) + b) (a := c) (by ring)
    (i := K ◁ D₀.incl.app a.labels.1) (p := K ◁ p.app a.labels.1) (by
      rw [← whiskerLeft_comp, hp', whiskerLeft_id])
    (hK.tensor (D₀.hasWeight_functor hj hb))
    (fun d hd => hK.weightSpace_tensorObj_le (fun d hd => D₀.weightSpace_le_range_incl hj hb hd) hd)
    (i' := fun j => D₀.incl.app (a.labels.2 j)) (p' := fun j => p.app (a.labels.2 j))
    (funext fun j => hp' _) (fun j => D₀.hasWeight_functor hj (hc j))
    (fun j d hd => D₀.weightSpace_le_range_incl hj (hc j) hd) x a.crystal
  refine (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk
    ((ofSheafColours _).mapIso (multiplyWord x hG'.sheaves (𝟭 _) K _ _ _))
      ((ofSheafColours _).mapIso (multiplyWord x hG'.sheaves (𝟭 _) K _ _ _)) ?_)).2 key
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg (ofSheafColours _).map
    (multiplyWord_naturality x hG'.sheaves (𝟭 _) K _ _ _).symm).trans (Functor.map_comp _ _ _))

variable {BG BM : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj} {b : BM ⟶ BG} {G G' : _}

/-- **Labels project to their highest parts**, after restriction to a Levi subgroup. -/
theorem exists_labelProjection (hB : IsReductive k B) (hζ : IsCentralCocharacter ζ)
    (hj : ζ.comp j = ψ) (h : ∀ n ξ, Commute (toConv (weightFunctional ψ n))
      (toConv (ξ ∘ₗ j.toCoalgHom.toLinearMap))) (x : point k ⟶ schemeDeRham X)
    (hb : IsInducedClassifyingMap j ηM η b) (hG : IsRealisation η G) (hG' : IsRealisation ηM G')
    (D₀ : HighestPart ψ j) :
    ∃ τ : ((levelRepresentations ψ).ι ⋙ corestrict (graphHom (.id k H) 1).toCoalgHom ⋙
        hG.sheaves) ⋙ colourPullback b ⟶ D₀.functor ⋙ hG'.sheaves, NatTrans.IsMonoidal τ ∧
      (∀ (a : LabelWord x _) {w : ℤ} {K : FDComod.{u, u} k B}, HasWeight ζ (-w) K → HasDegree a w →
        (ObjectProperty.localizingClosure.{u} fun E : StableHomotopy
          (isStableCategory_qcoh (localSystems X BM)) => ∃ d < 0, IsWeightColour X ηM ζ d E).trW
            ((ofSheafColours _).map
              ((colourPullback (evaluationAt x BM)).obj (hG'.sheaves.obj K) ◁
                projectWord x τ a.labels.1 a.labels.2 a.crystal))) ∧
      ∀ (W) {n : ℤ} {U : FDComod.{u, u} k B}, HasWeight (degreeCocharacter k H) n W.obj →
        HasWeight ζ n U → ∀ f : _ ⟶ hG'.sheaves.obj U, ∃ f', f = τ.app W ≫ f' := by
  obtain ⟨e, he⟩ := exists_gradedSheaves_iso hb hG hG'
  obtain ⟨p, hp, hp'⟩ := D₀.exists_projection h
  let R := (levelRepresentations ψ).ι
  let F := corestrict (graphHom (.id k H) 1).toCoalgHom ⋙ hG.sheaves
  let F' := corestrict (graphHom j 1).toCoalgHom
  let e' : (R ⋙ F) ⋙ colourPullback b ≅ (R ⋙ F') ⋙ hG'.sheaves :=
    Functor.associator R F (colourPullback b) ≪≫ Functor.isoWhiskerLeft R e ≪≫
      (Functor.associator R F' hG'.sheaves).symm
  have he' : NatTrans.IsMonoidal e'.hom := inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator R F (colourPullback b)).hom ≫ Functor.whiskerLeft R e.hom ≫
      (Functor.associator R F' hG'.sheaves).inv))
  refine ⟨e'.hom ≫ Functor.whiskerRight p hG'.sheaves, inferInstance, fun a w K hK ha => ?_,
    fun W n U hW hU f => ?_⟩
  · have h₁ : projectWord x (e'.hom ≫ Functor.whiskerRight p hG'.sheaves) a.labels.1 a.labels.2
        a.crystal = ((restrictWord x b _ (𝟭 _) a.labels.1 a.labels.2 a.crystal).hom ≫
          transformWord x e'.hom a.labels.1 a.labels.2 a.crystal) ≫
            transformWord x (Functor.whiskerRight p hG'.sheaves) a.labels.1 a.labels.2 a.crystal :=
      (congrArg (_ ≫ ·) (transformWord_comp x e'.hom _ _ _ _)).trans (Category.assoc _ _ _).symm
    rw [h₁, whiskerLeft_comp, Functor.map_comp]
    have h₂ := trW_map_highestParts hB hζ hj x hG' D₀ hp' hK ha
    rw [← transformWord_whiskerRight] at h₂
    exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 h₂
  · have := hG'.full_sheaves
    obtain ⟨g, hg⟩ := hG'.sheaves.map_surjective (e'.inv.app W ≫ f)
    have hg' := (D₀.hasWeight_functor hj hW).comp_comp_eq (i := D₀.incl.app W) (p := p.app W)
      (NatTrans.congr_app hp' W) (D₀.weightSpace_le_range_incl hj hW le_rfl) hU g
    refine ⟨hG'.sheaves.map (D₀.incl.app W ≫ g), ?_⟩
    rw [NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc, ← Functor.map_comp, hg', hg,
      Iso.hom_inv_id_app_assoc]

variable {Λ A : Type u} [AddCommGroup Λ] [CommRing A] [HopfAlgebra k A]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A}

/-- **Words of a group project to the words of the highest parts**, after restriction to a Levi
subgroup. -/
theorem exists_wordProjection (hB : IsReductive k B) (hD : IsLeviDatum φ l π ι ρ ζ)
    (x : point k ⟶ schemeDeRham X) (hb : IsInducedClassifyingMap (ι.comp π) ηM η b)
    (hG : IsRealisation η G) (hG' : IsRealisation ηM G')
    (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (ι.comp π)) :
    let V := (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)).ι ⋙
      corestrict (graphHom (.id k H) 1).toCoalgHom ⋙ hG.sheaves
    let V' := D₀.functor ⋙ hG'.sheaves
    let q := colourPullback (localSystemsMap X b)
    ∃ (τ : V ⋙ colourPullback b ⟶ V') (Φ : ∀ a : LabelWord x _, q.obj (a.sheaf V) ⟶ a.sheaf V'),
      (∀ {a a'} (i : a ⟶ a'), q.map (LabelWord.Hom.value (V := V) i) ≫ Φ a' =
        Φ a ≫ LabelWord.Hom.value (V := V') i) ∧
      (∀ L a, q.map (multiplyWord x V (𝟭 _) L _ _ _).hom ≫ Φ ((LabelWord.mul L).obj a) =
        δ q _ _ ≫ (eqToHom (colourPullback_obj_comm (localSystemsMap_comp_evaluationAt x b) _) ≫
          (colourPullback (evaluationAt x BM)).map (τ.app L) ⊗ₘ Φ a) ≫
            (multiplyWord x V' (𝟭 _) L _ _ _).hom) ∧
      (∀ (a) {w : ℤ} {K : FDComod.{u, u} k B}, HasWeight ζ (-w) K → HasDegree a w →
        (ObjectProperty.localizingClosure.{u} fun E : StableHomotopy
          (isStableCategory_qcoh (localSystems X BM)) => ∃ d < 0, IsWeightColour X ηM ζ d E).trW
            ((ofSheafColours _).map
              ((colourPullback (evaluationAt x BM)).obj (hG'.sheaves.obj K) ◁ Φ a))) ∧
      ∀ (W) {n : ℤ} {U : FDComod.{u, u} k B}, HasWeight (degreeCocharacter k H) n W.obj →
        HasWeight ζ n U → ∀ f : (V ⋙ colourPullback b).obj W ⟶ hG'.sheaves.obj U,
          ∃ f', f = τ.app W ≫ f' := by
  obtain ⟨τ, hτ, h₃, h₄⟩ := exists_labelProjection hB hD.isCentralCocharacter hD.comp_comp_eq
    hD.commute_weightFunctional x hb hG hG' D₀
  exact ⟨τ, fun a => projectWord x τ a.labels.1 a.labels.2 a.crystal,
    fun i => value_comp_projectWord τ i,
    fun L a => multiplyWord_comp_projectWord x τ L a.labels.1 a.labels.2 a.crystal, h₃, h₄⟩

end SatakeTheory.MainEquivalence

end
