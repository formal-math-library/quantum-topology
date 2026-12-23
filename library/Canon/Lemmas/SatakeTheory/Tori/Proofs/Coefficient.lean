import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TwistedSection
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.LanglandsStatement.RestrictionSquares
import Canon.Lemmas.LanglandsStatement.RightAdjointOn
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TwistedPullback
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitValues

/-!
# Global sections as values of colours

A family whose modules are the sheaves on a perfect stack is embedded in the sections of colours.
If a colour of sheaves on a prestack `D` acts by their pullback to the product with `D`, the
universal sheaf on `D` for a module has the global sections of this module as its fibre at a point.
So a map into this family sends a functor to global sections as soon as some equivalence of the
modules does that is compatible with the action of these colours.  On local systems the colours are
those of the trivial character on tuples of points.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.areNaturallyEquivalent_pushforward_point`
* `SatakeTheory.areNaturallyEquivalent_restrictToTuple`
* `SatakeTheory.ColourEmbedding.areNaturallyEquivalent_fibreValue_point`
* `SatakeTheory.ColourEmbedding.isRightAdjointOn_of_fibreValues`
* `SatakeTheory.ColourEmbedding.isRightAdjointOn_of_restriction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement DerivedGeometry DerivedGeometry.Prestack
  InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {W D : Prestack k} (hW : IsPerfectArtinStack W)
  (x : point k ⟶ D)
  {S : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq (point k))}
  (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
    (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq (toPoint W))) S)

include hW adjS in
/-- **The pushforward of a constant family of sheaves** to `D` has their global sections as its
fibre at a point. -/
theorem areNaturallyEquivalent_pushforward_point
    {G : underlyingQCat (qcohMonoidal hq (prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) G) :
    AreNaturallyEquivalent (underlyingPullback (prod.fst W D) ≫ G.hom ≫ underlyingPullback x)
      S.hom := by
  have hQ : ∀ U : Prestack k, Quasicategory (QCoh U : SSet.{u + 1}) := quasicategory_qcoh
  have := hQ W
  have := hQ (point k)
  have := hQ (prod W (point k))
  let p := Prestack.prod.fst W (point k)
  obtain ⟨G', adj', -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW (point k)
  have h := (areNaturallyEquivalent_pullback_prodSnd hq hW x adj adj').comp_left
    (underlyingPullback (prod.fst W D))
  rw [← Category.assoc _ (underlyingPullback _) G'.hom, ← underlyingPullback_comp,
    Prestack.prod.map_fst, Category.comp_id] at h
  let j : W ⟶ prod W (point k) := Prestack.prod.lift (𝟙 W) (toPoint W)
  have hpj : p ≫ j = 𝟙 _ := Prestack.prod.hom_ext
    (by rw [Category.assoc, Prestack.prod.lift_fst, Category.comp_id, Category.id_comp])
    (toPoint_ext _ _)
  have : IsIso (underlyingPullback p) := ⟨underlyingPullback j,
    by rw [← underlyingPullback_comp, Prestack.prod.lift_fst, underlyingPullback_id],
    by rw [← underlyingPullback_comp, hpj, underlyingPullback_id]⟩
  obtain ⟨S', ⟨adjS'⟩, hS'⟩ := exists_rightAdjoint_square
    (underlyingFunctor (C := qcohMonoidal hq (point k)) (D := qcohMonoidal hq W)
      (isSymMonFunctor_pullback hq (toPoint W))) adj' (ΦC := 𝟙 _)
    (ΦD := ObjectProperty.homMk (underlyingPullback p))
    (isEquivalence_of_isIso (𝟙 (QCoh (point k) : SSet.{u + 1})))
    (isEquivalence_of_isIso (underlyingPullback p)) (by
      change AreNaturallyEquivalent (underlyingPullback (toPoint W) ≫ underlyingPullback p)
        (𝟙 _ ≫ underlyingPullback (prod.snd W (point k)))
      rw [Category.id_comp, ← underlyingPullback_comp,
        toPoint_ext (p ≫ toPoint W) (prod.snd W (point k))]
      exact areNaturallyEquivalent_refl _)
  have hS'' : AreNaturallyEquivalent (S'.hom ≫ 𝟙 _) (underlyingPullback p ≫ G'.hom) := hS'
  rw [Category.comp_id] at hS''
  exact h.trans (hS''.symm.trans
    (adjS'.areNaturallyEquivalent_right adjS (areNaturallyEquivalent_refl _)))

/-- **Crystals on tuples of points as colours** restrict to their pullbacks on local systems with a
tuple. -/
theorem areNaturallyEquivalent_restrictToTuple
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {B : Prestack k} {ι : Type u}
    {T : (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) ⊗ (QCoh (spreadPrestack X B ι) :
      SSet.{u + 1}) ⟶ (QCoh (spreadPrestack X B ι) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (spreadPrestack X B ι)).IsTensorProduct T)
    {O : (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1) :
    AreNaturallyEquivalent ((Tori.twistedPullback hq (spreadProj X B ι) T O).hom ≫
        underlyingPullback (restrictToTuple X B ι))
      (underlyingPullback (prod.snd (localSystems X B) (tuplesDeRham X ι))) := by
  have := quasicategory_qcoh (localSystemsWithTuples X B ι)
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (localSystemsWithTuples X B ι))
  obtain ⟨O', hO'⟩ := exists_sheafClass_eq (1 : SheafClasses (localSystemsWithTuples X B ι))
  have h := Tori.areNaturallyEquivalent_twistedPullback_comp hq (f := spreadProj X B ι) hT
    (restrictToTuple X B ι) hT' (O := O) (N := O')
    (hO'.trans ((congrArg (pullbackClass _) hO).trans (map_one _)).symm)
  rw [show restrictToTuple X B ι ≫ spreadProj X B ι =
      prod.snd (localSystems X B) (tuplesDeRham X ι) from
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (restrictToTuple_spreadProj X B ι))] at h
  exact h.trans ((LanglandsSpectral.RK1.areNaturallyEquivalent_tensor_of_eq_one hq hO'
    hT').comp_left (underlyingPullback (prod.snd (localSystems X B) (tuplesDeRham X ι))))

namespace ColourEmbedding

variable {E R : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}} [InnerFibration q]
  {r : R ⟶ nerve FactorisationOperad.{u + 1}} [InnerFibration r] {col : E ⟶ R}
  (Y : ColourEmbedding q r col) {s : (nerve PlainOperator.{u + 1}) _⦋0⦌}
  (d : (fibre (nerveMap LabelledOperator.proj) s : SSet.{u + 1}) _⦋0⦌)

include hW adjS in
/-- **The universal sheaf on `D` for a module** has its global sections as the fibre at a point. -/
theorem areNaturallyEquivalent_fibreValue_point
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
    (h₁ : AreNaturallyEquivalent (L.hom ≫ fibreMap Y.orbit Y.orbit_comp _)
      (underlyingPullback (prod.snd W D) ≫ M)) :
    AreNaturallyEquivalent (j ≫ fibreMap Y.map Y.map_proj s ≫ SectionFamily.fibreValue d ≫ P.hom ≫
      underlyingPullback x) S.hom := by
  have := quasicategory_qcoh (point k)
  obtain ⟨G, ⟨adjG⟩, h⟩ := Y.exists_rightAdjoint_fibreValue d adj (κ := underlyingFunctor
    (C := qcohMonoidal hq D) (D := qcohMonoidal hq (prod W D))
    (isSymMonFunctor_pullback hq (prod.snd W D))) hM h₀ h₁
  have h' := h.comp_right (underlyingPullback x)
  simp only [Category.assoc] at h'
  exact h'.trans (areNaturallyEquivalent_pushforward_point hq hW x adjS adjG)

variable {A : SSet.{u + 1}} {qA : A ⟶ nerve PlainOperator.{u + 1}} [InnerFibration qA]
  {colA : A ⟶ R} (YA : ColourEmbedding qA r colA)

include hW x adjS in
/-- **A map of families sends a functor to global sections** if these correspond under another
equivalence of the modules, one that is compatible with the action of colours. -/
theorem isRightAdjointOn_of_fibreValues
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
    (h₁ : AreNaturallyEquivalent (L.hom ≫ fibreMap Y.orbit Y.orbit_comp _)
      (underlyingPullback (prod.snd W D) ≫ M))
    {N : SSet.{u + 1}} {i : N ⟶ fibre qA s} {e : (QCoh W : SSet.{u + 1}) ⟶ N}
    (he : IsEquivalence e)
    {T : (fibre (pullback.snd q (nerveMap LabelledOperator.relabel))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{u + 1}) ⟶
        fibre (pullback.snd qA (nerveMap LabelledOperator.relabel)) _} (hT : IsEquivalence T)
    (hT₀ : AreNaturallyEquivalent
      ((e ≫ i) ≫ SectionFamily.pairValue d YA.restrict YA.restrict_comp)
      ((j ≫ SectionFamily.pairValue d Y.restrict Y.restrict_comp) ≫ T))
    (hT₁ : AreNaturallyEquivalent (L.hom ≫ fibreMap YA.orbit YA.orbit_comp _)
      ((L.hom ≫ fibreMap Y.orbit Y.orbit_comp _) ≫ T))
    {coeff : N ⟶ QCoh (point k)} (hcoeff : AreNaturallyEquivalent (e ≫ coeff) S.hom)
    {Φ : A ⟶ E} (hΦ : Φ ≫ q = qA)
    (hY : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ Y.map) YA.map)
    {c : N ⟶ QCoh W} (hc : AreNaturallyEquivalent (i ≫ fibreMap Φ hΦ s) (c ≫ j)) :
    IsRightAdjointOn (underlyingPullback (toPoint W)) c coeff := by
  have := quasicategory_qcoh (point k)
  refine (isRightAdjointOn_iff adjS c coeff).2 (he.cancel_left (hcoeff.trans ?_))
  have h := Y.areNaturallyEquivalent_fibreValue_point hq hW x adjS d adj hM h₀ h₁
  have h' := (YA.areNaturallyEquivalent_comp_fibreValue Y d adj hT hT₀ hT₁ hΦ hY hc).comp_right
    (underlyingPullback x)
  exact h.symm.trans (h'.symm.trans (h.comp_left (e ≫ c)))

open Tori LanglandsSpectral AlgebraicGeometry in
/-- **A map of families sends the coefficient to global sections** on local systems, if colours act
there through the restriction to tuples of points and the transform of a torus takes the trivial
character to the values of colours in the other family. -/
theorem isRightAdjointOn_of_restriction {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
    (hW : IsPerfectArtinStack (localSystems X B)) {ι : Type u} (x : point k ⟶ tuplesDeRham X ι)
    {S : underlyingQCat (qcohMonoidal hq (localSystems X B)) ⟶
      underlyingQCat (qcohMonoidal hq (point k))}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
      (D := qcohMonoidal hq (localSystems X B))
      (isSymMonFunctor_pullback hq (toPoint (localSystems X B)))) S)
    {T : (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) ⊗ (QCoh (spreadPrestack X B ι) :
      SSet.{u + 1}) ⟶ (QCoh (spreadPrestack X B ι) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (spreadPrestack X B ι)).IsTensorProduct T)
    {O : (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    {F : (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) ⟶
      fibre (pullback.snd r (nerveMap LabelledOperator.colours))
        ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)} (hF : IsEquivalence F)
    {P : ⟨_, hF.2.1⟩ ⟶ underlyingQCat (qcohMonoidal hq (tuplesDeRham X ι))}
    (adj : InfinityCat.Adjunction (twistedPullback hq (spreadProj X B ι) T O ≫
      (ObjectProperty.homMk F : underlyingQCat (qcohMonoidal hq (spreadPrestack X B ι)) ⟶
        ⟨_, hF.2.1⟩)) P)
    {j : (QCoh (localSystems X B) : SSet.{u + 1}) ⟶ fibre q s}
    {M : (QCoh (localSystemsWithTuples X B ι) : SSet.{u + 1}) ⟶
      fibre (pullback.snd q (nerveMap LabelledOperator.relabel))
        ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)} (hM : IsEquivalence M)
    (h₀ : AreNaturallyEquivalent (j ≫ SectionFamily.pairValue d Y.restrict Y.restrict_comp)
      (underlyingPullback (forgetTuple X B ι) ≫ M))
    (h₁ : AreNaturallyEquivalent (underlyingPullback (restrictToTuple X B ι) ≫ M)
      (F ≫ fibreMap Y.orbit Y.orbit_comp _))
    {N : SSet.{u + 1}} {i : N ⟶ fibre qA s} {e : (QCoh (localSystems X B) : SSet.{u + 1}) ⟶ N}
    (he : IsEquivalence e)
    {D : (fibre (pullback.snd q (nerveMap LabelledOperator.relabel))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{u + 1}) ⟶
        fibre (pullback.snd qA (nerveMap LabelledOperator.relabel)) _} (hD : IsEquivalence D)
    (hD₀ : AreNaturallyEquivalent
      ((e ≫ i) ≫ SectionFamily.pairValue d YA.restrict YA.restrict_comp)
      ((j ≫ SectionFamily.pairValue d Y.restrict Y.restrict_comp) ≫ D))
    (hD₁ : AreNaturallyEquivalent
      ((twistedPullback hq (spreadProj X B ι) T O).hom ≫ F ≫ fibreMap YA.orbit YA.orbit_comp _)
      (((twistedPullback hq (spreadProj X B ι) T O).hom ≫ F ≫
        fibreMap Y.orbit Y.orbit_comp _) ≫ D))
    {coeff : N ⟶ QCoh (point k)} (hcoeff : AreNaturallyEquivalent (e ≫ coeff) S.hom)
    {Φ : A ⟶ E} (hΦ : Φ ≫ q = qA)
    (hY : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ Y.map) YA.map)
    {c : N ⟶ QCoh (localSystems X B)}
    (hc : AreNaturallyEquivalent (i ≫ fibreMap Φ hΦ s) (c ≫ j)) :
    IsRightAdjointOn (underlyingPullback (toPoint (localSystems X B))) c coeff := by
  have := hF.2.1
  have := hM.1
  have := hM.2.1
  refine Y.isRightAdjointOn_of_fibreValues (D := tuplesDeRham X ι) hq hW x adjS d YA adj hM h₀ ?_
    he hD hD₀ hD₁ hcoeff hΦ hY hc
  exact (h₁.comp_left (twistedPullback hq (spreadProj X B ι) T O).hom).symm.trans
    ((areNaturallyEquivalent_restrictToTuple hq hT hO).comp_right M)

end ColourEmbedding

end SatakeTheory

end
