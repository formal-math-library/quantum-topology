import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CentralTypes
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopKernel
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CharacterCoefficients
import Canon.Lemmas.MainEquivalence.VacuumCharacter.Proofs.PushedCharacters

/-!
# Hecke functors of central weights and coefficients of torus bundles

A coweight that is orthogonal to the roots is a cocharacter with values in the centre. The push of a
torus bundle along it and a section of a line with one zero is another torus bundle. The Hecke
functor at the zero of the representation of this weight takes the coefficient of one of the bundles
to that of the other.

## Main results

* `MainEquivalence.exists_contraction_of_central`: central cocharacters contract a Borel subgroup
  trivially.
* `SatakeTheory.MainEquivalence.IsCharacterCoefficient.satakeAt`: the coefficient of the push.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CartesianMonoidalCategory ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsTheory LanglandsTheory.BunPicard LanglandsSpectral LanglandsStatement MonoidalCategory SSet
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.RanTuples (Labels)
open PositiveGradedBialgebra SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

/-- A cocharacter that is orthogonal to the roots contracts a Borel subgroup trivially. -/
theorem exists_contraction_of_central {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H)
    {P : BorelTorus k H Λ} {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {κ : Λ →+ ℤ} (hκ : ∀ α ∈ P.positiveRoots, κ α = 0)
    {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _)
    (hcκ : c'.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k κ)) :
    ∃ c : Contraction P.borelGroup, c.act = snd _ _ ∧ c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k κ).comp P.torusRestriction) ∧
        c.IsCompatible c' (groupMap r) := by
  have h : fixedIdeal (innerAction P.torusRestriction) κ = ⊥ := by
    refine Ideal.span_eq_bot.2 fun b ⟨x, hx, hb⟩ => ?_
    rcases lt_or_gt_of_ne hx with hx | hx
    · exact (attractorIdeal_torusRestriction hH P fun α hα => (hκ α hα).ge).le
        (Ideal.subset_span ⟨x, hx, hb⟩)
    · exact (attractorIdeal_torusRestriction hH P (l := -κ) fun α hα => by simp [hκ α hα]).le
        (Ideal.subset_span ⟨x, neg_neg_of_pos hx, hb⟩)
  let c : Contraction P.borelGroup :=
    attractorContraction (eq_bot_mono (attractorIdeal_le_fixedIdeal _ κ) h)
  have hs : c.act = snd _ _ := contractionAct_eq_snd h
  have hc : c.cocharacter =
    groupMap ((AddMonoidAlgebra.mapDomainBialgHom k κ).comp P.torusRestriction) := rfl
  have h₁ : P.torusInclusion ≫ groupMap r = 𝟙 _ := BorelTorus.torusInclusion_borelProjection hr
  have h₀ : groupMap ((AddMonoidAlgebra.mapDomainBialgHom k κ).comp P.torusRestriction) =
      groupMap (AddMonoidAlgebra.mapDomainBialgHom k κ) ≫ P.torusInclusion :=
    (congrArg algHomEquivSpec (AlgHom.ext fun _ => rfl)).trans (algHomEquivSpec_comp
      (AddMonoidAlgebra.mapDomainBialgHom k κ : AddMonoidAlgebra k Λ →ₐ[k] AddMonoidAlgebra k ℤ)
      (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ))
  have h₂ : c.cocharacter ≫ groupMap r = c'.cocharacter := by
    rw [hc, hcκ, h₀, Category.assoc, h₁, Category.comp_id]
  have h₃ : c.act ≫ groupMap r = (lineMonoid k ◁ groupMap r) ≫ c'.act := by
    rw [hs, hc', whiskerLeft_snd]
  exact ⟨c, hs, hc, ⟨h₂, h₃⟩⟩

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **Hecke functors of central weights** take the coefficient of one torus bundle to that of
another one. -/
theorem IsCharacterCoefficient.satakeAt {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X P.toBorelTorus.ambientGroup)} (hH : IsReductive k H)
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)] {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {χ : RatioFamily.{u, u + 1} L}
    {hχ : IsDetRatio χ} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG a) (O : RepresentationSheaf X η) {κ : Λ →+ ℤ}
    (hκ : ∀ α ∈ P.positiveRoots, κ α = 0) {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.toBorelTorus.productHom)
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    {c' : Contraction P.toBorelTorus.torusGroup} (hc' : c'.act = snd _ _)
    (hcκ : c'.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k κ))
    {F F' : SchemeTorsor P.toBorelTorus.torusGroup X}
    {K : StableHomotopy (isStableCategory_halfTwisted L) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k k))}
    (h : IsCharacterCoefficient hinj hr i F K)
    (p : TypePush c' (constantType F') (constantType F)) {y : testScheme (CommAlgCat.of k k) ⟶ X}
    (hp : p.sec.HasZeros fun _ : Fin 1 => y)
    (hw : ∀ hM, IsSimpleOfWeightAt P.toBorelTorus ((S ≫ (automorphicFamily k H X).ι).app _
      ((fromSpreadSheaves X BG 0).app _ O.1).1) hM y (-κ)) :
    IsCharacterCoefficient hinj hr i F' (satakeAt η a (fun _ => y) O ⋙ K) := by
  obtain ⟨⟨χ₁, hχ₁⟩, h⟩ := h
  obtain ⟨c, hc₀, hc, hcc⟩ := exists_contraction_of_central hH hr hκ hc' hcκ
  obtain ⟨χ₂, hχ₂, hp₂⟩ := hχ₁.exists_isPullbackFunction hH hinj hr hcc hc₀ p
  obtain ⟨b₁, hs₁, hb₁⟩ := exists_isFreeAtlas_smooth hH i hr F
  obtain ⟨b₂, hs₂, hb₂⟩ := exists_isFreeAtlas_smooth hH i hr F'
  have : Algebra.Smooth k
    ((squareRootGerbe L).p.obj ((characterDatum hinj hr i χ₁).point.obj b₁)) := hs₁
  have : Algebra.Smooth k
    ((squareRootGerbe L).p.obj ((characterDatum hinj hr i χ₂).point.obj b₂)) := hs₂
  have : Algebra.FinitePresentation k H := .of_finiteType.1 inferInstance
  obtain ⟨θ⟩ := nonempty_canonicalSquareRoot X
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨A⟩ := nonempty_adjointForm hH
  obtain ⟨e₁⟩ := h χ₁ hχ₁ b₁ hb₁
  obtain ⟨e⟩ := nonempty_actionAtPoint_coefficient_iso_of_neg hH hHd hdual hη hS ha
    (x := fun _ => y) 𝒜 A (leftFibrations_chains hH).1 O hw hκ hr hc₀ hc hc' hcc p hp i
    (ψ := fun E => lineValue χ₂ ((constantTypeFunctor hinj hr F').obj E))
    (fun m => map_lineValue χ₂ ((constantTypeFunctor hinj hr F').map m))
    (ψ' := fun E => lineValue χ₁ ((constantTypeFunctor hinj hr F).obj E))
    (fun m => map_lineValue χ₁ ((constantTypeFunctor hinj hr F).map m)) hp₂ hb₂ hb₁
  obtain ⟨h₂, h₃⟩ :=
    isCharacterCoefficient_coefficient (hinj := hinj) (hr := hr) (i := i) hH hχ₂ hb₂
  refine ⟨h₂, fun χ₃ hχ₃ b₃ _ hb₃ => ?_⟩
  obtain ⟨e₃⟩ := h₃ χ₃ hχ₃ b₃ hb₃
  have e₀ := Functor.isoWhiskerLeft (SatakeTheory.MainEquivalence.satakeAt η a (fun _ => y) O) e₁
  exact ⟨e₃ ≪≫ e.symm ≪≫ e₀⟩

end SatakeTheory.MainEquivalence

end
