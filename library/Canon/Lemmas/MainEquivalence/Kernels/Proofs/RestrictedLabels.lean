import Canon.Lemmas.CategoryTheory.Monoidal.BraidedFunctorLift
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ExteriorCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LabelFunctor
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairedValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedCouniversal
import Canon.MainEquivalence.LeviLevel

/-!
# Labels for a subgroup

Let `φ : H → H'` be a homomorphism of Hopf algebras, for example of the functions on a group to
those on a subgroup.  The representations of `H` have values for local systems with the group of
`H'`, namely the values of their restrictions.

## Main result

* `SatakeTheory.MainEquivalence.exists_labelFunctor_iso`: their values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Values

variable {𝒜 ℬ 𝒞 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Category* 𝒟]
  [MonoidalCategory 𝒜] [MonoidalCategory ℬ] [MonoidalCategory 𝒞] [MonoidalCategory 𝒟]
  [BraidedCategory 𝒞] [BraidedCategory 𝒟]

/-- The comparison of a braided functor with products is monoidal. -/
theorem isMonoidal_μNatIso (P : 𝒞 ⥤ 𝒟) [P.Braided] :
    NatTrans.IsMonoidal (Functor.Monoidal.μNatIso P).hom where
  unit := by
    show ((λ_ _).inv ≫ (ε P ⊗ₘ ε P)) ≫ μ P _ _ = ε P ≫ P.map (λ_ _).inv
    rw [Functor.Monoidal.map_leftUnitor_inv, tensorHom_def', leftUnitor_inv_naturality_assoc,
      Category.assoc, Category.assoc]
  tensor X Y := (Category.assoc _ _ _).trans
    (tensorμ_comp_μ_tensorHom_μ_comp_μ P X.1 X.2 Y.1 Y.2)

/-- A braided functor applied to the products of the values of two monoidal functors. -/
theorem isMonoidal_tensorValuesIso (P : 𝒞 ⥤ 𝒟) [P.Braided] {F : 𝒜 ⥤ 𝒞} {G : ℬ ⥤ 𝒞} {F' : 𝒜 ⥤ 𝒟}
    {G' : ℬ ⥤ 𝒟} [F.Monoidal] [G.Monoidal] [F'.Monoidal] [G'.Monoidal] (i : F ⋙ P ≅ F')
    (j : G ⋙ P ≅ G') [NatTrans.IsMonoidal i.hom] [NatTrans.IsMonoidal j.hom] :
    NatTrans.IsMonoidal (Joint.tensorValuesIso P i j).hom := by
  have := isMonoidal_μNatIso P
  have : NatTrans.IsMonoidal (F₁ := F.prod G ⋙ P.prod P) (NatIso.prod i j).hom :=
    ⟨Prod.ext (NatTrans.IsMonoidal.unit (τ := i.hom)) (NatTrans.IsMonoidal.unit (τ := j.hom)),
      fun X Y => Prod.ext (NatTrans.IsMonoidal.tensor (τ := i.hom) X.1 Y.1)
        (NatTrans.IsMonoidal.tensor (τ := j.hom) X.2 Y.2)⟩
  have h : (Joint.tensorValuesIso P i j).hom =
      (Functor.associator (F.prod G) (MonoidalCategory.tensor 𝒞) P).hom ≫
        Functor.whiskerLeft (F.prod G) (Functor.Monoidal.μNatIso P).inv ≫
          (Functor.associator (F.prod G) (P.prod P) (MonoidalCategory.tensor 𝒟)).inv ≫
            Functor.whiskerRight (show F.prod G ⋙ P.prod P ⟶ F'.prod G' from
              (NatIso.prod i j).hom) (MonoidalCategory.tensor 𝒟) := by
    ext X
    simp [Joint.tensorValuesIso]
  rw [h]
  infer_instance

end Values

section Squares

variable {𝒜 𝒜' ℬ ℬ' 𝒞 𝒞' 𝒟 : Type*} [Category* 𝒜] [Category* 𝒜'] [Category* ℬ] [Category* ℬ']
  [Category* 𝒞] [Category* 𝒞'] [Category* 𝒟] [MonoidalCategory 𝒜] [MonoidalCategory 𝒜']
  [MonoidalCategory ℬ] [MonoidalCategory ℬ'] [MonoidalCategory 𝒞] [MonoidalCategory 𝒞']
  [MonoidalCategory 𝒟] {F : 𝒜 ⥤ ℬ} {F' : 𝒜' ⥤ ℬ'} {G G₁ : ℬ ⥤ 𝒞} {G' : ℬ' ⥤ 𝒞'} {R : 𝒜 ⥤ 𝒜'}
  {S : ℬ ⥤ ℬ'} {T : 𝒞 ⥤ 𝒞'} {Q : ℬ' ⥤ 𝒟} {P : 𝒟 ⥤ 𝒞'} [F.Monoidal] [F'.Monoidal] [G.Monoidal]
  [G₁.Monoidal] [G'.Monoidal] [R.Monoidal] [S.Monoidal] [Q.Monoidal] [P.Monoidal]

/-- Two squares of monoidal functors. -/
theorem exists_monoidal_iso_of_squares [T.Monoidal] (e : F ⋙ S ≅ R ⋙ F') [NatTrans.IsMonoidal e.hom]
    (a : G ⋙ T ≅ S ⋙ G') [NatTrans.IsMonoidal a.hom] :
    ∃ i : (F ⋙ G) ⋙ T ≅ R ⋙ F' ⋙ G', NatTrans.IsMonoidal i.hom ∧
      ∀ U, i.hom.app U = a.hom.app (F.obj U) ≫ G'.map (e.hom.app U) :=
  ⟨Functor.associator F G T ≪≫ Functor.isoWhiskerLeft F a ≪≫ (Functor.associator F S G').symm ≪≫
    Functor.isoWhiskerRight e G' ≪≫ Functor.associator R F' G',
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator F G T).hom ≫
      Functor.whiskerLeft F a.hom ≫ (Functor.associator F S G').inv ≫
        Functor.whiskerRight e.hom G' ≫ (Functor.associator R F' G').hom)), fun U => by simp⟩

/-- Products of values of two monoidal functors, where the second values are kept as objects of the
essential image. -/
theorem exists_toEssImage_iso [BraidedCategory 𝒞] [BraidedCategory 𝒞'] [SymmetricCategory 𝒟]
    [T.Braided] [(F' ⋙ Q).essImage.IsMonoidal] (e : F ⋙ S ≅ R ⋙ F') [NatTrans.IsMonoidal e.hom]
    (a : G ⋙ T ≅ S ⋙ G') [NatTrans.IsMonoidal a.hom] (b : G₁ ⋙ T ≅ S ⋙ Q ⋙ P)
    [NatTrans.IsMonoidal b.hom] :
    ∃ (_ : (R.prod (R ⋙ (F' ⋙ Q).toEssImage)).Monoidal)
      (θ : ((F ⋙ G).prod (F ⋙ G₁) ⋙ MonoidalCategory.tensor _) ⋙ T ≅
        R.prod (R ⋙ (F' ⋙ Q).toEssImage) ⋙ (F' ⋙ G').prod (ObjectProperty.ι _ ⋙ P) ⋙
          MonoidalCategory.tensor _), NatTrans.IsMonoidal θ.hom ∧ ∀ U U', θ.hom.app (U, U') =
            δ T _ _ ≫ ((a.hom.app (F.obj U) ≫ G'.map (e.hom.app U)) ⊗ₘ
              (b.hom.app (F.obj U') ≫ P.map (Q.map (e.hom.app U')))) := by
  let V := F' ⋙ Q
  let : V.toEssImage.Monoidal := BraidedFunctor.liftMonoidal V _
  let c : V ≅ V.toEssImage ⋙ ObjectProperty.ι _ := Iso.refl _
  have hc : NatTrans.IsMonoidal c.hom :=
    ⟨(Category.comp_id _).trans (Category.id_comp _).symm, fun U U' => by
      show μ V U U' ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ V U U'
      simp⟩
  obtain ⟨i, _, hi⟩ := exists_monoidal_iso_of_squares e a
  obtain ⟨j, _, hj⟩ := exists_monoidal_iso_of_squares e b
  let d : R ⋙ F' ⋙ Q ⋙ P ≅ (R ⋙ V.toEssImage) ⋙ ObjectProperty.ι _ ⋙ P :=
    Functor.isoWhiskerLeft R ((Functor.associator _ _ P).symm ≪≫ Functor.isoWhiskerRight c P ≪≫
      Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm
  have hd : NatTrans.IsMonoidal d.hom := inferInstanceAs (NatTrans.IsMonoidal
    (Functor.whiskerLeft R ((Functor.associator F' Q P).inv ≫ Functor.whiskerRight c.hom P ≫
      (Functor.associator _ _ P).hom) ≫ (Functor.associator _ _ _).inv))
  have hd' (U) : d.hom.app U = 𝟙 _ := by simp [d, c, V]
  have : NatTrans.IsMonoidal (j ≪≫ d).hom := inferInstanceAs (NatTrans.IsMonoidal (j.hom ≫ d.hom))
  have := isMonoidal_tensorValuesIso T i (j ≪≫ d)
  let f := Functor.associator (R.prod (R ⋙ V.toEssImage))
    ((F' ⋙ G').prod (ObjectProperty.ι _ ⋙ P)) (MonoidalCategory.tensor _)
  exact ⟨inferInstance, Joint.tensorValuesIso T i (j ≪≫ d) ≪≫ f,
    NatTrans.IsMonoidal.comp (Joint.tensorValuesIso T i (j ≪≫ d)).hom f.hom,
    fun U U' => by simp [f, Joint.tensorValuesIso, hi, hj, hd']⟩

end Squares

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {H H' : Type u}
  [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {φ : H →ₐc[k] H'}
  {B B' S T : Prestack k} {η : classifyingPoints k H ⟶ B.obj} {η' : classifyingPoints k H' ⟶ B'.obj}
  {G : _} {G' : _} (hG : IsRealisation η G) (hG' : IsRealisation η' G') {v : B' ⟶ B}
  (x : point k ⟶ schemeDeRham X) (σ : S ⟶ localSystems X B')

variable {x σ}

/-- **Labels for a subgroup** have the values of the restricted representations. -/
theorem exists_labelFunctor_iso (e : hG.sheaves ⋙ colourPullback v ≅ restrictRep φ ⋙ hG'.sheaves)
    (he : NatTrans.IsMonoidal e.hom) {τ τ' : T ⟶ localSystems X B}
    {w : prod (localSystems X B') S ⟶ T} (h : w ≫ τ = prod.fst _ _ ≫ localSystemsMap X v)
    (h' : w ≫ τ' = prod.snd _ _ ≫ σ ≫ localSystemsMap X v) :
    ∃ (_ : (labelFunctor φ hG' x σ).Monoidal) (θ : valueLabels x hG.sheaves τ τ' ⋙
      colourPullback w ≅ labelFunctor φ hG' x σ ⋙ pointLabels x hG'.sheaves σ),
      NatTrans.IsMonoidal θ.hom ∧ ∀ U U', ∃ h₁ h₂, θ.hom.app (U, U') = δ (colourPullback w) _ _ ≫
          ((eqToHom h₁ ≫ (colourPullback (prod.fst _ _ ≫ evaluationAt x B')).map (e.hom.app U)) ⊗ₘ
            (eqToHom h₂ ≫ (colourPullback (prod.snd _ _)).map
              ((colourPullback (σ ≫ evaluationAt x B')).map (e.hom.app U')))) := by
  have hw : w ≫ τ ≫ evaluationAt x B = (prod.fst _ _ ≫ evaluationAt x B') ≫ v := by
    rw [← Category.assoc, h, Category.assoc, Category.assoc,
      _root_.MainEquivalence.localSystemsMap_comp_evaluationAt]
  have hw' : w ≫ τ' ≫ evaluationAt x B = prod.snd _ _ ≫ (σ ≫ evaluationAt x B') ≫ v := by
    rw [← Category.assoc, h', Category.assoc, Category.assoc, Category.assoc,
      _root_.MainEquivalence.localSystemsMap_comp_evaluationAt]
  obtain ⟨a, _, ha⟩ := exists_colourPullback_square hw
  obtain ⟨b, _, hb⟩ := exists_colourPullback_square hw'
  obtain ⟨c, _, hc⟩ := exists_colourPullback_comp (σ ≫ evaluationAt x B') v
  let P := colourPullback (prod.snd (localSystems X B') S)
  let d := b ≪≫ Functor.isoWhiskerRight c.symm P ≪≫ Functor.associator _ _ _
  have hd : NatTrans.IsMonoidal d.hom := inferInstanceAs (NatTrans.IsMonoidal
    (b.hom ≫ Functor.whiskerRight c.inv P ≫ (Functor.associator _ _ _).hom))
  have hd' (A) : ∃ h, d.hom.app A = eqToHom h := by
    obtain ⟨p, hp⟩ := hc A
    have hp' : c.inv.app A = eqToHom p.symm := by
      rw [← cancel_epi (c.hom.app A), Iso.hom_inv_id_app, hp, eqToHom_trans, eqToHom_refl]
    exact ⟨(colourPullback_obj_eq hw' A).trans (congrArg P.obj p.symm), by
      simp [d, hb, hp', eqToHom_map]⟩
  obtain ⟨m, θ, hθ, hθ'⟩ := exists_toEssImage_iso e a d
  refine ⟨m, θ, hθ, fun U U' => ?_⟩
  obtain ⟨p, hp⟩ := hd' (hG.sheaves.obj U')
  exact ⟨colourPullback_obj_eq hw _, p, (hθ' U U').trans (by rw [ha, hp]; rfl)⟩

end SatakeTheory.MainEquivalence

end
