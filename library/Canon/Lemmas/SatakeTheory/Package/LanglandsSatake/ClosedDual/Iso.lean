import Canon.Lemmas.Algebra.Homology.DerivedCategory.ContravariantDescent
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.TransferData
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedDualAction
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedDualSetting
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.EmbeddingHomComparison
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ClosedDual.TensorHom

/-!
# Duality and the embedding image, from one quasi-isomorphism

For a closed immersion `g : X ⟶ Y` a quasi-isomorphism `D_{Y←X} ⊗ I_X ⟶ Hom(D_{Y←X}, g⁻¹I_Y)`
gives `g_* D_X ≅ D_Y g_*` on bounded complexes with coherent, and so with holonomic, cohomology.
The general statement is made for an arbitrary closed embedding of spaces and complexes equal to
the two behind the dualities.

## Main results

* `LanglandsSatake.nonempty_op_comp_embeddingImage_iso`: for an arbitrary closed embedding.
* `LanglandsSatake.nonempty_duality_embeddingImage_transfer`: for D-modules.
* `LanglandsSatake.nonempty_holDual_holPush_of_quasiIso`: for holonomic complexes.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  SheafOfModules ClassicalLanglands SatakePackage.ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open SatakePackage

open RelativeBimodule

attribute [local instance] sectionsAlgebra

attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

section Congr

/-- A quasi-isomorphism between complexes equal to two others gives one between those. The
sheaves of rings are only assumed equal, since the spaces beneath them can be spelled in two
ways. -/
theorem exists_quasiIso_of_heq {Z Z' : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    {R' : Sheaf (Opens.grothendieckTopology Z') RingCat.{u}}
    {S J : CochainComplex (SheafOfModules.{u} R) ℤ}
    {S' J' : HomologicalComplex (SheafOfModules.{u} R') (ComplexShape.up ℤ)}
    (hZ : Z = Z') (hR : HEq R R') (hS : HEq S S') (hJ : HEq J J') (b : S ⟶ J) [QuasiIso b] :
    ∃ b' : S' ⟶ J', QuasiIso b' := by
  subst hZ; cases hR; cases hS; cases hJ; exact ⟨b, inferInstance⟩

end Congr

section Comp

/-- Naturally isomorphic composites of additive functors carry a complex to K-injective complexes
together. -/
theorem isKInjective_map_map_of_comp_iso {A C : Type*} [Category A] [Category C] [Preadditive A]
    [Preadditive C] {Y X : TopCat.{u}} {R₁ : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {R₂ : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (F : A ⥤ SheafOfModules.{u} R₁)
    {G : SheafOfModules.{u} R₁ ⥤ SheafOfModules.{u} R₂}
    {G' : SheafOfModules.{u} R₂ ⥤ SheafOfModules.{u} R₁} (adj : G' ⊣ G) [PreservesFiniteLimits G']
    [PreservesFiniteColimits G'] (L : A ⥤ C) (R : C ⥤ SheafOfModules.{u} R₂) [F.Additive]
    [G.Additive] [L.Additive] [R.Additive] (e : L ⋙ R ≅ F ⋙ G) (I : CochainComplex A ℤ)
    [CochainComplex.IsKInjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)] :
    CochainComplex.IsKInjective ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
  have : G'.Additive := adj.left_adjoint_additive
  have : CochainComplex.IsKInjective (((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    adj.isKInjective_map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  exact CochainComplex.isKInjective_of_iso
    ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app I).symm

end Comp

section Lift

/-- An isomorphism exchanging `F` with two contravariant functors on a subcategory restricts to
the functors induced on full subcategories inside it. -/
theorem nonempty_comp_iso_op_comp_of_lift {H H' B B' C C' : Type*} [Category H] [Category H']
    [Category B] [Category B'] [Category C] [Category C'] {ι : H ⥤ C} {ι' : H' ⥤ C'}
    (hι' : ι'.FullyFaithful)
    {D : Hᵒᵖ ⥤ H} {D' : H'ᵒᵖ ⥤ H'} {P : H ⥤ H'} {F G : C ⥤ C'} {d : Cᵒᵖ ⥤ C} {d' : C'ᵒᵖ ⥤ C'}
    (j : H ⥤ B) {κ : B ⥤ C} (hj : j ⋙ κ = ι) (hD : D ⋙ ι = ι.op ⋙ d)
    (hD' : D' ⋙ ι' = ι'.op ⋙ d') (eP : P ⋙ ι' ≅ ι ⋙ F) (j' : H ⥤ B') {κ' : B' ⥤ C}
    (hj' : j' ⋙ κ' = ι) (eM : κ' ⋙ F ≅ κ' ⋙ G)
    (e : κ.op ⋙ d ⋙ G ≅ κ.op ⋙ G.op ⋙ d') : Nonempty (D ⋙ P ≅ P.op ⋙ D') := by
  subst hj
  let eι : (j ⋙ κ) ⋙ F ≅ (j ⋙ κ) ⋙ G := Functor.isoWhiskerRight (eqToIso hj'.symm) F ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft j' eM ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso hj') G
  exact ⟨(hι'.whiskeringRight _).preimageIso (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft D (eP ≪≫ eι) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso hD) G ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (Functor.opComp j κ) d) G ≪≫
    Functor.associator _ _ _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft j.op e ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.opComp j κ).symm (G.op ⋙ d') ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((Functor.opComp (j ⋙ κ) G).symm ≪≫ NatIso.op eι ≪≫
      NatIso.op eP ≪≫ Functor.opComp P ι') d' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P.op (eqToIso hD').symm ≪≫
    (Functor.associator _ _ _).symm)⟩

end Lift

section Descent

/-- **A natural quasi-isomorphism of contravariant functors of complexes identifies the functors of
derived categories**: `Φ` computes `d` and `Ω` computes `D`, and the exact functor `G ≅ N ∘ T` takes
`Φ` to `Ω` through `Ψ`, where `T ∘ Φ ⟶ Ψ` is a quasi-isomorphism at the complexes of a class. -/
theorem nonempty_op_comp_iso_of_comparison {X Y : TopCat.{u}}
    {A S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    [HasDerivedCategory.{w} (SheafOfModules.{u} A)] [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
    {Φ : Opposite.{u + 2} (CochainComplex (SheafOfModules.{u} A) ℤ) ⥤
      CochainComplex (SheafOfModules.{u} A) ℤ}
    {Ψ : Opposite.{u + 2} (CochainComplex (SheafOfModules.{u} A) ℤ) ⥤
      CochainComplex (SheafOfModules.{u} S) ℤ}
    {Ω : Opposite.{u + 2} (CochainComplex (SheafOfModules.{u} R) ℤ) ⥤
      CochainComplex (SheafOfModules.{u} R) ℤ}
    {T : SheafOfModules.{u} A ⥤ SheafOfModules.{u} S}
    {N : SheafOfModules.{u} S ⥤ SheafOfModules.{u} R}
    {G : SheafOfModules.{u} A ⥤ SheafOfModules.{u} R} [T.Additive] [N.Additive] [G.Additive]
    [T.PreservesZeroMorphisms] [N.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] [PreservesFiniteLimits N]
    [PreservesFiniteColimits N] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i : T ⋙ N ≅ G) (τ : Φ ⋙ T.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ Ψ)
    (σ : Ψ ⋙ N.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).op ⋙ Ω)
    (hσ : ∀ L, IsIso (σ.app L))
    (hΦ : ∀ {K L : CochainComplex (SheafOfModules.{u} A) ℤ} (g : K ⟶ L), QuasiIso g →
      QuasiIso (Φ.map g.op))
    (hΩ : ∀ {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (g : K ⟶ L), QuasiIso g →
      QuasiIso (Ω.map g.op))
    {d : (DerivedCategory (SheafOfModules.{u} A))ᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u} A)}
    {D : (DerivedCategory (SheafOfModules.{u} R))ᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u} R)}
    (e₁ : DerivedCategory.Q.op ⋙ d ≅ Φ ⋙ DerivedCategory.Q)
    (e₂ : DerivedCategory.Q.op ⋙ D ≅ Ω ⋙ DerivedCategory.Q)
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} A))) [P.IsClosedUnderIsomorphisms]
    (hP : ∀ L, P (DerivedCategory.Q.obj L) → QuasiIso (τ.app (op L))) :
    Nonempty (P.ι.op ⋙ d ⋙ G.mapDerivedCategory ≅ P.ι.op ⋙ G.mapDerivedCategory.op ⋙ D) := by
  let F₁ := (Φ ⋙ T.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
    N.mapHomologicalComplex (ComplexShape.up ℤ)
  let F₂ := (G.mapHomologicalComplex (ComplexShape.up ℤ)).op ⋙ Ω
  have hF : (HomologicalComplex.quasiIso (SheafOfModules.{u} A)
      (ComplexShape.up ℤ)).op.IsInvertedBy (F₁ ⋙ DerivedCategory.Q) := fun K L g hg => by
    have : QuasiIso (Φ.map g) := hΦ g.unop hg
    have := HomologicalComplex.quasiIso_map_of_preservesHomology (Φ.map g) T
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      (HomologicalComplex.quasiIso_map_of_preservesHomology
        ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map (Φ.map g)) N)
  have hG : (HomologicalComplex.quasiIso (SheafOfModules.{u} A)
      (ComplexShape.up ℤ)).op.IsInvertedBy (F₂ ⋙ DerivedCategory.Q) :=
    DerivedCategory.isInvertedBy_op_comp_Q _ _ fun K L g _ =>
      hΩ _ (HomologicalComplex.quasiIso_map_of_preservesHomology g G)
  have : IsIso σ := NatIso.isIso_of_isIso_app _
  refine DerivedCategory.nonempty_iso_of_le_quasiIsoLocus hF hG
    (Functor.whiskerRight τ (N.mapHomologicalComplex (ComplexShape.up ℤ)) ≫ σ)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (G.mapDerivedCategoryFactors ≪≫
        Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso i (ComplexShape.up ℤ)).symm
          DerivedCategory.Q) ≪≫ (Functor.associator _ _ _).symm)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ((Functor.opComp _ _).symm ≪≫
        (NatIso.op G.mapDerivedCategoryFactors).symm ≪≫ Functor.opComp _ _) D ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₂ ≪≫ (Functor.associator _ _ _).symm)
    P (DerivedCategory.le_quasiIsoLocus_whiskerRight_comp N τ σ hF hG P hP)

end Descent

section KInjective

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {K : Type u} [CommRing K]
  {α : CentralConstants K R} {γ : CentralConstants K A}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
  (hT : T.HasConstants (α.pullback f) γ)
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : R ⟶ E}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE] in
/-- The restriction of a complex K-injective for the first action is K-injective for the first
action. -/
theorem isKInjective_restrictScalars_map_biRestriction (hf : Topology.IsClosedEmbedding f)
    (hflat : T.IsStalkFlat) (hAnn : ∀ N, IsAnnihilated (T.sheafTensorOnSheaves.obj N))
    (I : CochainComplex (SheafOfModules.{u} E) ℤ)
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)] :
    CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
  let adj := T.embeddingAdjunction hf hAnn
  obtain ⟨h₁, h₂⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  have : T.embeddingRestriction.Additive := adj.right_adjoint_additive
  exact isKInjective_map_map_of_comp_iso (SheafOfModules.restrictScalars φ) adj
    (biRestriction hT h hφ hπ) (SheafOfModules.restrictScalars (pairFirst γ (α.pullback f)))
    (biRestrictionIso hT h hφ hπ) I

end KInjective

section Embedding

/-- **The embedding image commutes with two dualities** computed by complexes `I₁` and `I` with two
actions, at the complexes built locally from free modules and modules vanishing there, given a
quasi-isomorphism `b : T ⊗ I₁ ⟶ Hom(T, f⁻¹I)`. -/
theorem nonempty_op_comp_embeddingImage_iso {X Y : TopCat.{u}} {f : X ⟶ Y}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {K : Type u} [CommRing K]
    {α : CentralConstants K R} {γ : CentralConstants K A}
    {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
    (hT : T.HasConstants (α.pullback f) γ)
    {Q₁ : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E₁ : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {φ₁ π₁ : A.obj ⟶ Q₁} {toE₁ : Q₁ ⟶ E₁.obj} {φ' π' : A ⟶ E₁}
    (h₁ : IsTensorPair γ.toRingHom γ.toRingHom φ₁ π₁)
    (hφ₁ : φ'.hom = φ₁ ≫ toE₁) (hπ₁ : π'.hom = π₁ ≫ toE₁)
    {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : R ⟶ E}
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
    (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀)
    (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
    [HasDerivedCategory.{w} (SheafOfModules.{u} A)] [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
    [PreservesFiniteLimits T.embeddingImage] [PreservesFiniteColimits T.embeddingImage]
    (hf : Topology.IsClosedEmbedding f) (hflat : T.IsStalkFlat)
    (hAnn : ∀ N, IsAnnihilated (T.sheafTensorOnSheaves.obj N))
    (I₁ : CochainComplex (SheafOfModules.{u} E₁) ℤ) (I : CochainComplex (SheafOfModules.{u} E) ℤ)
    [hI₁ : CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ').mapHomologicalComplex (ComplexShape.up ℤ)).obj I₁)]
    [hI : CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
    (b : ((secondTensor hT h₁ hφ₁ hπ₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj I₁ ⟶
      ((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    [hb : QuasiIso b]
    {d : (DerivedCategory (SheafOfModules.{u} A))ᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u} A)}
    {D : (DerivedCategory (SheafOfModules.{u} R))ᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u} R)}
    (e₁ : DerivedCategory.Q.op ⋙ d ≅
      SheafHomComplex.functor (fun U => h₁.map_mul_comm hφ₁ hπ₁ U.unop) I₁ ⋙ DerivedCategory.Q)
    (e : DerivedCategory.Q.op ⋙ D ≅
      SheafHomComplex.functor (fun U => h.map_mul_comm hφ hπ U.unop) I ⋙ DerivedCategory.Q)
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} A))) [P.IsClosedUnderIsomorphisms]
    (hP : ∀ L, P (DerivedCategory.Q.obj L) → ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      ∀ P' : ObjectProperty (DerivedCategory (SheafOfModules.{u} A)),
        P'.IsClosedUnderIsomorphisms → P'.IsStableUnderRetracts → P'.IsTriangulated →
          (∀ N, (∀ x ∈ U, IsZero ((stalkAb A x).obj N)) →
            P' ((DerivedCategory.singleFunctor _ 0).obj N)) →
          P' ((DerivedCategory.singleFunctor _ 0).obj (freeOn A U)) →
            P' (DerivedCategory.Q.obj L)) :
    Nonempty (P.ι.op ⋙ d ⋙ T.embeddingImage.mapDerivedCategory ≅
      P.ι.op ⋙ T.embeddingImage.mapDerivedCategory.op ⋙ D) := by
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  have hN := preservesFiniteLimits_colimits_inverseImagePushforward R hf
  have := hN.1
  have := hN.2
  have := isKInjective_restrictScalars_map_biRestriction @hT h hφ hπ hf hflat hAnn I
  exact nonempty_op_comp_iso_of_comparison (T := T.sheafTensorOnSheaves)
    (N := inverseImagePushforward f R) (G := T.embeddingImage) (Iso.refl _)
    (tensorHomComparison @hT h₁ hφ₁ hπ₁ I₁ ≫ SheafHomComplex.postcomp
      (pairFirst_mul_pairSecond γ (α.pullback f)) b)
    (imageRestrictionComparison hT h hφ hπ hf hAnn I)
    (isIso_imageRestrictionComparison_app @hT h hφ hπ hf hAnn I)
    (quasiIso_functor_map _ I₁) (quasiIso_functor_map _ I)
    e₁ e P fun L hL => quasiIso_tensorHomPostcomp_of_locus @hT h₁ hφ₁ hπ₁ b L (hP L hL)

end Embedding

section Transfer

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (g : X ⟶ Y) [IsClosedImmersion g.left]
  [PreservesFiniteLimits (transferBimoduleLeft g).embeddingImage]
  [PreservesFiniteColimits (transferBimoduleLeft g).embeddingImage]

/-- **The embedding image along a closed immersion commutes with the dualities on bounded coherent
complexes**, given a quasi-isomorphism of the complexes behind them. -/
theorem nonempty_duality_embeddingImage_transfer
    (b : transferDualityResolution g ⟶ embeddingDualityResolution g) [hb : QuasiIso b] :
    Nonempty ((DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).ι.op ⋙ duality X ⋙
        (transferBimoduleLeft g).embeddingImage.mapDerivedCategory ≅
      (DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).ι.op ⋙
        (transferBimoduleLeft g).embeddingImage.mapDerivedCategory.op ⋙ duality Y) := by
  have hX := isKInjective_firstFactor X (dualityResolution X)
  have hY := isKInjective_firstFactor Y (dualityResolution Y)
  refine Exists.elim (exists_quasiIso_of_heq ?_ ?_ ?_ ?_ b) fun b' hb' =>
    nonempty_op_comp_embeddingImage_iso
      (@hasConstants_transferBimoduleLeft _ _ _ _ _ _ _ g)
      (isTensorPair_biOperators X) (toE₁ := toBiOperatorSheaf X) (φ' := firstFactor X)
      (π' := secondFactor X) rfl rfl
      (isTensorPair_biOperators Y) (toE := toBiOperatorSheaf Y) (φ := firstFactor Y)
      (π := secondFactor Y) rfl rfl g.left.isClosedEmbedding
      (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g)
      (isAnnihilated_sheafTensor_transferBimoduleLeft g) (dualityResolution X) (dualityResolution Y)
      (hI₁ := by refine isKInjective_obj_congr hX ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl)
      (hI := by refine isKInjective_obj_congr hY ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl)
      b' (hb := hb') (dualityQIso X) (dualityQIso Y) _ exists_opens_mem_of_boundedCoherent
  · rfl
  · rfl
  · exact obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl
  · exact obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl

end Transfer

section Holonomic

open ProperComparison

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **`g_* D_X ≅ D_Y g_*` on holonomic complexes** along a closed immersion, given a
quasi-isomorphism of the complexes behind them. -/
theorem nonempty_holDual_holPush_of_quasiIso (P : HolonomicPreservation.{w} k)
    {X Y : SmoothVariety k} (g : X ⟶ Y) [IsClosedImmersion (toSchemeHom g)]
    (b : transferDualityResolution g.hom ⟶ embeddingDualityResolution g.hom) [hb : QuasiIso b] :
    Nonempty (P.holDual X ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual Y) := by
  have : IsClosedImmersion g.hom.left := inferInstanceAs (IsClosedImmersion (toSchemeHom g))
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g.hom
  obtain ⟨h₁, h₂⟩ :=
    hflat.preservesFiniteLimits_colimits_embeddingImage g.hom.left.isClosedEmbedding
  obtain ⟨e⟩ := nonempty_duality_embeddingImage_transfer g.hom b
  have hm : holonomicComplexes X.obj ≤ DerivedCategory.TStructure.t.minus := fun _ h => h.1.2
  have hc : holonomicComplexes X.obj ≤
      DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X.obj)) :=
    fun _ h => ⟨h.1, fun n => (h.2 n).1⟩
  exact nonempty_comp_iso_op_comp_of_lift (D := P.holDual X) (D' := P.holDual Y)
    (P := P.holPush g) (ι := (holonomicComplexes X.obj).ι) (F := directImage g.hom)
    (G := (transferBimoduleLeft g.hom).embeddingImage.mapDerivedCategory)
    (holonomicComplexes Y.obj).fullyFaithfulι (ObjectProperty.ιOfLE hc)
    (κ := (DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X.obj))).ι) rfl rfl rfl
    (ObjectProperty.liftCompιIso _ _ _) (ObjectProperty.ιOfLE hm)
    (κ' := DerivedCategory.TStructure.t.minus.ι) rfl
    (directImageIsoEmbeddingImage g.hom g.hom.left.isClosedEmbedding hflat) e

end Holonomic

end SatakePackage.LanglandsSatake

end
