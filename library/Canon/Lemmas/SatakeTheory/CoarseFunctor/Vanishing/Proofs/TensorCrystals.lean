import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.BundleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.StableProduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BaseTensorAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ConstantTensors
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedProducts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedTensors

/-!
# Values of colours with a crystal on the tuples of points

The value on half-twisted crystals of the tensor product of a colour with a crystal on the tuples of
points is the tensor product of the value of the colour with this crystal.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tensorCrystal`: tensor products of half-twisted crystals with a
  crystal on the tuples.
* `SatakeTheory.CoarseFunctor.IsColourValue.areNaturallyEquivalent_tensor`: the values.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.Tori
  InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}

/-- **Half-twisted crystals have tensor products with crystals on the tuples of points.** -/
theorem exists_tensorCrystal {B : ClassicalPrestack k} (L : StackLine B) {ι : Type u} {T}
    (hT : (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T)
    (N : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X ι), e ≫ (halfTwistedProd L _).ι =
      lift (halfTwistedProd L _).ι (SSet.const
        ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι)).app _ N)) ≫ T := by
  refine ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ fun v =>
    (vertex_mem_fullSubcomplex_iff _).1 (mem_halfTwistedProd_tuplePart v.2 N ?_)),
      Subcomplex.lift_ι _ _⟩
  rw [sheafClass_lift_tensor hT, const_app_zero, pullbackClass_sheafClass]
  rfl

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}

/-- **Values of tensor products with crystals on the tuples of points.** -/
theorem IsColourValue.areNaturallyEquivalent_tensor (hI : IsIdentityOnTuples S)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsColourValue hS hG b) {T} (hT : (qcohMonoidal hm
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham).IsTensorProduct T)
    {N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {e : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (he : e ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
      ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m))).app _ N)) ≫ T)
    {O O' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O' = pullbackClass (spreadProj X BG _) (sheafClass N) * sheafClass O) :
    AreNaturallyEquivalent ((lift (SSet.const O') (𝟙 _) ≫ b))
      ((lift (SSet.const O) (𝟙 (halfTwisted L : SSet.{u + 1})) ≫ b) ≫ e) := by
  let K : SSet.{u + 1} := halfTwisted L
  have ht : IsTensorOfSheaves ![(SSet.const N : K ⟶ _) ≫
      underlyingPullback (spreadProj X BG (Labels.{u} m)), SSet.const O] (SSet.const O') := by
    rw [SSet.const_comp]
    exact isTensorOfSheaves_const (hO.trans (congrArg (· * _) (pullbackClass_sheafClass _ N)))
  let M := lift (SSet.const O) (𝟙 K) ≫ b
  let N' : K ⟶ _ := SSet.const N ≫ underlyingPullback (actingTuple L id)
  have hN : N' = SSet.const ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) _)).app _ N) :=
    (SSet.const_comp N _).trans (congrArg (fun f => SSet.const ((underlyingPullback f).app _ N))
      (actingTuple_eq_tuplePart L m))
  have h₀ : (M ≫ e) ≫ (halfTwistedProd L _).ι = lift (M ≫ (halfTwistedProd L _).ι) N' ≫ T :=
    (Category.assoc _ _ _).trans ((congrArg (M ≫ ·) he).trans ((comp_lift_assoc _ _ _ _).trans
      (congrArg (lift (M ≫ (halfTwistedProd L _).ι) · ≫ T) ((SSet.comp_const _ _).trans hN.symm))))
  obtain ⟨_, _, _, hu⟩ := exists_isPointwiseTensorOf_pair (C := qcohMonoidal hm _) hT
    ((congrArg (AreNaturallyEquivalent _) h₀).mpr
      (areNaturallyEquivalent_tensor_comm (C := qcohMonoidal hm _) hT N'
        (M ≫ (halfTwistedProd L _).ι)))
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))).quasicategory
  have h₁ := (hb.isAction O).tensor_base (N' := M ≫ e) hS hI hG hL hA ht
    (carries_halfTwistedFst hG hA (relabelModule _ Fin.elim0)) hu
  exact (isEquivalence_crystalsToFibre hG (m + 1)).cancel_right
    ((hb.isAction O').unique hG hL hA h₁)

end SatakeTheory.CoarseFunctor

end
