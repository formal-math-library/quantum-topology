import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Colimit
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TargetBaseChange
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TransformExists
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorCalculus

/-!
# Restriction of Hecke functors

Let `T'` be a prestack over the prestack `T` of tuples of points.  The restriction to `T'` of the
values of the Hecke functors of a family of kernels depends only on the inverse images of the
kernels to the gerbe of roots over `T'`: if these factor through a functor `θ` of the parameter,
so does the restricted Hecke functor.

## Main results

* `SatakeTheory.exists_factor_of_isHeckeTransform`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry SSet InfinityCat

noncomputable section

namespace SatakeTheory

section Adjoint

variable {C D : SSet.QCat.{u}} {L : C ⟶ D} {G : D ⟶ C}

/-- **A left adjoint between full subcomplexes** is the restriction of a left adjoint that
respects them. -/
theorem areNaturallyEquivalent_of_restricted_adjunction (adj : InfinityCat.Adjunction L G)
    {A : C.obj.Subcomplex} {B : D.obj.Subcomplex} {P : Set (C.obj _⦋0⦌)} {Q : Set (D.obj _⦋0⦌)}
    (hA : A = InfinityCat.fullSubcomplex _ P) (hB : B = InfinityCat.fullSubcomplex _ Q)
    (hL : Subcomplex.range (A.ι ≫ L.hom) ≤ B) {hA' : Quasicategory (A : SSet.{u})}
    {hB' : Quasicategory (B : SSet.{u})} {l : (⟨A, hA'⟩ : SSet.QCat.{u}) ⟶ ⟨B, hB'⟩}
    {R : (B : SSet.{u}) ⟶ A} (hR : R ≫ A.ι = B.ι ≫ G.hom)
    (adj' : InfinityCat.Adjunction l (ObjectProperty.homMk R)) :
    AreNaturallyEquivalent (l.hom ≫ B.ι) (A.ι ≫ L.hom) := by
  subst hA hB
  have hP : ∀ x ∈ P, L.hom.app _ x ∈ Q := fun M hM => (vertex_mem_fullSubcomplex_iff _).1
    (hL (Opposite.op ⦋0⦌) ⟨⟨M, (vertex_mem_fullSubcomplex_iff _).2 hM⟩, rfl⟩)
  have hQ : ∀ y ∈ Q, G.hom.app _ y ∈ P := fun M hM => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hR (Opposite.op ⦋0⦌))
      ⟨M, (vertex_mem_fullSubcomplex_iff _).2 hM⟩
    exact (vertex_mem_fullSubcomplex_iff _).1
      (Eq.mp (congrArg (· ∈ (InfinityCat.fullSubcomplex _ P).obj _) h) (R.app _ _).2)
  obtain rfl : R = (fullQCatMap G hQ).hom :=
    (cancel_mono (InfinityCat.fullSubcomplex _ P).ι).1 (hR.trans (fullQCatMap_ι _ hQ).symm)
  have e := (adj'.areNaturallyEquivalent_of_rightAdjoint (adj.restrict hP hQ)).comp_right
    (InfinityCat.fullSubcomplex _ Q).ι
  exact (congrArg (AreNaturallyEquivalent (l.hom ≫ _)) (fullQCatMap_ι L hP)).mp e

attribute [local instance] TwoCells.homCategoryQCat

/-- **Left adjoints that commute** with two functors do so up to a natural equivalence. -/
theorem exists_areNaturallyEquivalent_of_leftAdjointsCommute {C D C' D' : SSet.{u}} {G : D ⟶ C}
    {G' : D' ⟶ C'} {a : C ⟶ C'} {b : D ⟶ D'} (h : LeftAdjointsCommute G G' a b) :
    Quasicategory D' ∧ ∃ (hC : Quasicategory C) (hD : Quasicategory D)
      (L : (⟨C, hC⟩ : SSet.QCat.{u}) ⟶ ⟨D, hD⟩) (L' : C' ⟶ D'),
      Nonempty (InfinityCat.Adjunction L (ObjectProperty.homMk G)) ∧
        AreNaturallyEquivalent (a ≫ L') (L.hom ≫ b) := by
  obtain ⟨hC, hD, hC', hD', w, L, L', adj, adj', hi⟩ := h
  obtain ⟨δ, δ₀, δ₁, hδ⟩ := TwoCells.exists_twoCell_eq ((Bicategory.mateEquiv adj adj').symm
    (eqToIso (ObjectProperty.hom_ext _ w)).hom)
  exact ⟨hD', hC, hD, L, L'.hom, (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj⟩, δ,
    δ₀, δ₁, @TwoCells.isInvertibleTransformation_of_isIso_twoCell _ _ _ _ δ δ₀ δ₁
      ((congrArg (fun m => IsIso m) hδ).mpr hi)⟩

end Adjoint

/-- Pullbacks of D-modules compose. -/
theorem dmodPullback_comp {k : Type u} [CommRing k] [Algebra ℚ k] {A B C : ClassicalPrestack k}
    (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    ClassicalPrestack.dmodPullback (F.comp G) =
      ClassicalPrestack.dmodPullback G ≫ ClassicalPrestack.dmodPullback F :=
  Prestack.underlyingPullback_comp (ClassicalPrestack.deRhamMap F) (ClassicalPrestack.deRhamMap G)

variable {k : Type u} [Field k] [CharZero k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSeparated X.hom] {ι : Type u} [Fintype ι] {L : StackLine (bunStack X G)}
  {H : ClassicalPrestack k} {ρ : StackLine H}
  {r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory} {T T' : ClassicalPrestack k}
  {g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory}
  {φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X G ι))}

/-- **The restriction of a Hecke functor** to a prestack over the tuples of points factors through
every functor of the kernels through which their inverse images factor. -/
theorem exists_factor_of_isHeckeTransform (hU : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ)))
    (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory) {V V' D : SSet.{u + 1}} {θ : V ⟶ V'}
    {ε : V' ⟶ (Prestack.QCoh (heckeGerbe L ρ r (t.comp g)).deRham : SSet.{u + 1})}
    {M : V ⊗ D ⟶ halfTwisted ρ} (hM : AreNaturallyEquivalent (M ≫ (halfTwisted ρ).ι ≫
      ClassicalPrestack.dmodPullback (heckeGerbeLocal L ρ r (t.comp g))) (fst V D ≫ θ ≫ ε))
    {F : D ⟶ halfTwistedProd L T} {N : V ⊗ D ⟶ halfTwistedProd L T}
    {x : V ⊗ D ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1})}
    {pr : Fin 2 → ((V ⊗ D) ⊗ Δ[1] ⟶
      (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1}))}
    {u : (V ⊗ D) ⊗ Δ[1] ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1})}
    (h : IsHeckeTransform L ρ r g φ M (snd V D ≫ F) N x pr u) :
    ∃ HU : V' ⊗ D ⟶ (Prestack.QCoh ((squareRootGerbe L).prod T').deRham : SSet.{u + 1}),
      AreNaturallyEquivalent (N ≫ (halfTwistedProd L T).ι ≫
        ClassicalPrestack.dmodPullback (rootGerbeBaseChange L t)) ((θ ▷ D) ≫ HU) := by
  have hU' := isUniversallyLeftAdjointable_heckeGerbeTarget_comp L ρ r g t φ hU
  obtain ⟨hC, hB, l, adj, P, s, γ, η, ht, hγ₀, hγ₁, hγ, -, -⟩ := h
  obtain ⟨hD', hC₁, hD₁, L₀, L₁, ⟨adj₀⟩, h₂⟩ := exists_areNaturallyEquivalent_of_leftAdjointsCommute
    (leftAdjointsCommute_heckeGerbeTarget L ρ r g t φ hU hU')
  obtain ⟨hC₂, hD₂, -, hl⟩ := leftAdjointRestricts_heckeGerbeTarget L ρ r g φ hU
  let a := ClassicalPrestack.dmodPullback (heckeGerbeBaseChange L ρ r g t)
  let b := ClassicalPrestack.dmodPullback (rootGerbeBaseChange L t)
  -- the value is the left adjoint at the tensor product, and this commutes with restriction
  have e₁ : AreNaturallyEquivalent ((P ≫ (heckeTwisted L ρ r g).ι ≫ a) ≫ L₁)
      (N ≫ (halfTwistedProd L T).ι ≫ b) := by
    have h₁ := areNaturallyEquivalent_of_restricted_adjunction adj₀ rfl rfl (hl L₀ adj₀)
      (Subcomplex.lift_ι _ _) adj
    have h₂ : AreNaturallyEquivalent (a ≫ L₁) (L₀.hom ≫ b) := h₂
    have h₃ : AreNaturallyEquivalent (P ≫ l.hom) N := ⟨γ, hγ₀, hγ₁, hγ⟩
    have h₄ := h₂.comp_left (P ≫ (heckeTwisted L ρ r g).ι)
    have h₅ := (h₁.comp_left P).comp_right b
    have h₆ := h₃.comp_right ((halfTwistedProd L T).ι ≫ b)
    simp only [Category.assoc] at h₄ h₅ h₆ ⊢
    exact h₄.trans (h₅.symm.trans h₆)
  -- the restricted tensor product
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := Prestack.isSymmetricMonoidal_qcohProj hm (heckeGerbe L ρ r (t.comp g)).deRham
  obtain ⟨x₁, pr₁, c, s₁, hc₁⟩ := exists_isPointwiseTensorOf
    (Prestack.qcohProj (heckeGerbe L ρ r (t.comp g)).deRham)
    ![snd V' D ≫ F ≫ (halfTwistedProd L T).ι ≫ b ≫
      ClassicalPrestack.dmodPullback (heckeGerbeSource L ρ r (t.comp g)), fst V' D ≫ ε]
  have ha : a ≫ (underlying (Prestack.qcohProj (heckeGerbe L ρ r (t.comp g)).deRham)).ι =
      (underlying (Prestack.qcohProj (heckeGerbe L ρ r g).deRham)).ι ≫ Prestack.pullback
        (ClassicalPrestack.deRhamMap (heckeGerbeBaseChange L ρ r g t)) :=
    InfinityCat.underlyingMap_ι _ _
  have h₁ := ht.map (Prestack.isSymMonFunctor_pullback hm
    (ClassicalPrestack.deRhamMap (heckeGerbeBaseChange L ρ r g t)))
    (a' := fun i => heckeFactors L ρ r g M (snd V D ≫ F) i ≫ a)
    (b' := P ≫ (heckeTwisted L ρ r g).ι ≫ a) (fun i => by rw [Category.assoc, ha])
    (by simp only [Category.assoc, ha])
  have h₂ := hc₁.comp_left (θ ▷ D)
  have hs : ClassicalPrestack.dmodPullback (heckeGerbeSource L ρ r g) ≫ a =
      b ≫ ClassicalPrestack.dmodPullback (heckeGerbeSource L ρ r (t.comp g)) :=
    (dmodPullback_comp _ _).symm.trans (dmodPullback_comp _ _)
  have hr : ClassicalPrestack.dmodPullback (heckeGerbeLocal L ρ r g) ≫ a =
      ClassicalPrestack.dmodPullback (heckeGerbeLocal L ρ r (t.comp g)) :=
    (dmodPullback_comp _ _).symm
  refine ⟨c ≫ L₁, e₁.symm.trans ?_⟩
  rw [← Category.assoc]
  refine (h₁.areNaturallyEquivalent h₂ fun i => ?_).comp_right L₁
  fin_cases i
  · change AreNaturallyEquivalent (((snd V D ≫ F) ≫ (halfTwistedProd L T).ι ≫
      ClassicalPrestack.dmodPullback (heckeGerbeSource L ρ r g)) ≫ a) ((θ ▷ D) ≫ snd V' D ≫ F ≫
        (halfTwistedProd L T).ι ≫ b ≫ ClassicalPrestack.dmodPullback (heckeGerbeSource L ρ r _))
    rw [whiskerRight_snd_assoc, ← hs]
    simp only [Category.assoc]
    exact areNaturallyEquivalent_refl _
  · change AreNaturallyEquivalent ((M ≫ (halfTwisted ρ).ι ≫
      ClassicalPrestack.dmodPullback (heckeGerbeLocal L ρ r g)) ≫ a) ((θ ▷ D) ≫ fst V' D ≫ ε)
    rw [whiskerRight_fst_assoc, Category.assoc, Category.assoc, hr]
    exact hM

end SatakeTheory
