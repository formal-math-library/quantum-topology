import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TwistedSection
import Canon.Lemmas.LanglandsStatement.RestrictionSquares
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.VacuumKernel
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TwistedPullback
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ClassTransform

/-!
# Characters of the values of colours

A module of a family has a value at all colours with further labels: it is given these labels, and
the right adjoint of the action of colours on a fixed module is applied.  Let the modules be the
sheaves on a stack `W`, with further labels the sheaves on `W × D`.  If a part of the colours acts
by pullback from `D` and a twist by an invertible sheaf on `W × D`, then the part of the value is
the transform along `W × D` by the inverse class.  For local systems these are the parts for
families of characters of a torus.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.ColourEmbedding.isTransform_fibreValue`: parts of values are transforms.
* `SatakeTheory.ColourEmbedding.isTransform_fibreValue_character`: the parts for characters.
* `SatakeTheory.Tori.IsTransform.nonempty_iso_classTransform`: transforms on homotopy categories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement DerivedGeometry DerivedGeometry.Prestack
  InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.ColourEmbedding

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {W D : Prestack k}
  {E R : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}} [InnerFibration q]
  {r : R ⟶ nerve FactorisationOperad.{u + 1}} [InnerFibration r] {col : E ⟶ R}
  (Y : ColourEmbedding q r col) {s : (nerve PlainOperator.{u + 1}) _⦋0⦌}
  (d : (fibre (nerveMap LabelledOperator.proj) s : SSet.{u + 1}) _⦋0⦌)

/-- **The parts of the values of colours** are transforms, if the colours act on the fixed module
by pullback and an invertible twist. -/
theorem isTransform_fibreValue
    [hC : Quasicategory (fibre (pullback.snd r (nerveMap LabelledOperator.colours))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{u + 1})]
    {L : underlyingQCat (qcohMonoidal hq D) ⟶ ⟨_, hC⟩}
    {P : ⟨_, hC⟩ ⟶ underlyingQCat (qcohMonoidal hq D)} (adj : InfinityCat.Adjunction L P)
    {j : (QCoh W : SSet.{u + 1}) ⟶ fibre q s}
    {M : (QCoh (prod W D) : SSet.{u + 1}) ⟶
      fibre (pullback.snd q (nerveMap LabelledOperator.relabel))
        ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)} (hM : IsEquivalence M)
    (h₀ : AreNaturallyEquivalent (j ≫ SectionFamily.pairValue d Y.restrict Y.restrict_comp)
      (underlyingPullback (prod.fst W D) ≫ M))
    {T : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
      (QCoh (prod W D) : SSet.{u + 1})} (hT : (qcohMonoidal hq (prod W D)).IsTensorProduct T)
    {N N' : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌} (hN : sheafClass N * sheafClass N' = 1)
    (h₁ : AreNaturallyEquivalent (L.hom ≫ fibreMap Y.orbit Y.orbit_comp _)
      ((Tori.twistedPullback hq (prod.snd W D) T N).hom ≫ M)) :
    Tori.IsTransform hq (prod.fst W D) (sheafClass N')
      (j ≫ fibreMap Y.map Y.map_proj s ≫ SectionFamily.fibreValue d ≫ P.hom) := by
  have := quasicategory_qcoh D
  have := quasicategory_qcoh (prod W D)
  have : InnerFibration (pullback.snd r (nerveMap LabelledOperator.colours)) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have : InnerFibration (pullback.snd q (nerveMap LabelledOperator.relabel)) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  obtain ⟨a⟩ := Y.isOver.exists_fibreAdjunction
    ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)
  obtain ⟨b⟩ := adj.nonempty_comp a
  obtain ⟨e⟩ := sheafClass_mul_eq_one_iff.1 hN
  let tN := lift (𝟙 (QCoh (prod W D) : SSet.{u + 1})) (SSet.const N) ≫ T
  let tN' := lift (𝟙 (QCoh (prod W D) : SSet.{u + 1})) (SSet.const N') ≫ T
  have hE : IsEquivalence tN :=
    LanglandsSpectral.RankOne.isEquivalence_tensor_const (C := qcohMonoidal hq (prod W D)) hT e
  obtain ⟨G, ⟨adjG⟩, hG⟩ := exists_rightAdjoint_square (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) b
    (ΦC := 𝟙 _) (ΦD := ObjectProperty.homMk (tN ≫ M))
    (isEquivalence_of_isIso (𝟙 (QCoh D : SSet.{u + 1}))) (hE.comp hM) h₁.symm
  refine ⟨G, adjG, T, hT, N', rfl, ?_⟩
  let A := fibreMap Y.adjoint Y.isOver.2.1 ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)
  have h₂ : AreNaturallyEquivalent G.hom ((tN ≫ M) ≫ A ≫ P.hom) := hG
  have h₃ : AreNaturallyEquivalent (tN' ≫ tN) (𝟙 _) :=
    LanglandsSpectral.RK1.areNaturallyEquivalent_tensor_of_mul_eq_one hq
      ((mul_comm _ _).trans hN) hT
  have h₄ := (h₂.comp_left tN').trans ((h₃.comp_right (M ≫ A ≫ P.hom)))
  rw [← Category.assoc (fibreMap Y.map _ s), fibreMap_map_fibreValue, Category.assoc,
    ← Category.assoc j]
  exact (h₀.comp_right (A ≫ P.hom)).trans (h₄.symm.comp_left (underlyingPullback (prod.fst W D)))

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) {B : Prestack k} {J : Type u}

/-- **The parts of the values of colours for characters** are the transforms of the inverse
characters. -/
theorem isTransform_fibreValue_character
    [hC : Quasicategory (fibre (pullback.snd r (nerveMap LabelledOperator.colours))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{u + 1})]
    {j : (QCoh (localSystems X B) : SSet.{u + 1}) ⟶ fibre q s}
    {M : (QCoh (localSystemsWithTuples X B J) : SSet.{u + 1}) ⟶
      fibre (pullback.snd q (nerveMap LabelledOperator.relabel))
        ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)} (hM : IsEquivalence M)
    (h₀ : AreNaturallyEquivalent (j ≫ SectionFamily.pairValue d Y.restrict Y.restrict_comp)
      (underlyingPullback (forgetTuple X B J) ≫ M))
    {E' : (QCoh (spreadPrestack X B J) : SSet.{u + 1}) ⟶
      fibre (pullback.snd r (nerveMap LabelledOperator.colours))
        ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)}
    (h₁ : AreNaturallyEquivalent (underlyingPullback (restrictToTuple X B J) ≫ M)
      (E' ≫ fibreMap Y.orbit Y.orbit_comp _))
    {T : (QCoh (spreadPrestack X B J) : SSet.{u + 1}) ⊗ (QCoh (spreadPrestack X B J) :
      SSet.{u + 1}) ⟶ (QCoh (spreadPrestack X B J) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (spreadPrestack X B J)).IsTensorProduct T)
    {O : (QCoh (spreadPrestack X B J) : SSet.{u + 1}) _⦋0⦌}
    {c : (SheafClasses (spreadPrestack X B J))ˣ} (hO : sheafClass O = c)
    {P : ⟨_, hC⟩ ⟶ underlyingQCat (qcohMonoidal hq (tuplesDeRham X J))}
    (adj : InfinityCat.Adjunction (Tori.twistedPullback hq (spreadProj X B J) T O ≫
      (ObjectProperty.homMk E' : underlyingQCat (qcohMonoidal hq (spreadPrestack X B J)) ⟶
        ⟨_, hC⟩)) P) :
    Tori.IsTransform hq (prod.fst (localSystems X B) (tuplesDeRham X J))
      (Units.map (pullbackClass (restrictToTuple X B J)) c)⁻¹.val
      (j ≫ fibreMap Y.map Y.map_proj s ≫ SectionFamily.fibreValue d ≫ P.hom) := by
  have := hM.2.1
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (localSystemsWithTuples X B J))
  let c' := Units.map (pullbackClass (restrictToTuple X B J)) c
  obtain ⟨N, hN⟩ := exists_sheafClass_eq c'.val
  obtain ⟨N', hN'⟩ := exists_sheafClass_eq c'⁻¹.val
  have hs : restrictToTuple X B J ≫ spreadProj X B J =
      prod.snd (localSystems X B) (tuplesDeRham X J) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (restrictToTuple_spreadProj X B J))
  have e := Tori.areNaturallyEquivalent_twistedPullback_comp hq (f := spreadProj X B J) hT
    (restrictToTuple X B J) hT' (O := O) (N := N) (hN.trans (congrArg (pullbackClass _) hO.symm))
  rw [hs] at e
  refine hN' ▸ Y.isTransform_fibreValue hq d adj hM h₀ hT'
    ((congrArg₂ (· * ·) hN hN').trans c'.mul_inv) ?_
  exact ((h₁.symm.comp_left (Tori.twistedPullback hq (spreadProj X B J) T O).hom)).trans
    (e.comp_right M)

end SatakeTheory.ColourEmbedding

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {W D : Prestack k}

/-- **Transforms on homotopy categories** are given by any right adjoint of the pullback. -/
theorem IsTransform.nonempty_iso_classTransform {c : SheafClasses (prod W D)}
    {Φ : (QCoh W : SSet.{u + 1}) ⟶ (QCoh D : SSet.{u + 1})}
    (h : IsTransform hq (prod.fst W D) c Φ)
    {R : qcohHo.obj (op (prod W D)) ⥤ qcohHo.obj (op D)} (A : sheafPullback (prod.snd W D) ⊣ R) :
    Nonempty ((hoFunctor.map Φ).toFunctor ≅ classTransform c R) := by
  have := quasicategory_qcoh W
  have := quasicategory_qcoh D
  obtain ⟨S, adj, T, hT, K, rfl, e⟩ := h
  obtain ⟨i⟩ := e.nonempty_iso_hoFunctor
  obtain ⟨τ⟩ := nonempty_twist_iso_tensorClass hq hT K
  let b : sheafPullback (prod.snd W D) ⊣ (hoFunctor.map S.hom).toFunctor :=
    adj.homotopyCategoryAdjunction
  refine ⟨i ≪≫ eqToIso ?_ ≪≫ Functor.isoWhiskerLeft (sheafPullback (prod.fst W D))
    (Functor.isoWhiskerRight τ _ ≪≫ Functor.isoWhiskerLeft _ (b.rightAdjointUniq A))⟩
  rw [hoFunctor.map_comp, hoFunctor.map_comp]
  rfl

end SatakeTheory.Tori

end
