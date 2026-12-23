import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PointClass
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TensorCrystals

/-!
# Values of colours and the skyscraper sheaf at a point

The value of a colour on a half-twisted crystal on the stack of bundles is a half-twisted crystal on
the bundles with a tuple of points.  After tensoring with the skyscraper sheaf at a fixed tuple it
is the exterior product of this sheaf with the restriction of the value to that tuple.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.isPullback_slice`: the part of a product over a point.
* `SatakeTheory.CoarseFunctor.IsColourValue.sheafClass_tensor`: tensor products with crystals.
* `SatakeTheory.CoarseFunctor.IsColourValue.sheafClass_skyscraper`: the statement.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.Tori
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **The part of a product over a point** of the second factor is the first factor. -/
theorem isPullback_slice {k : Type u} [CommRing k] {B D T : Prestack k} {a : T ⟶ B} {b : T ⟶ D}
    (h : IsIso (prod.lift a b)) {x : point k ⟶ D} {s : B ⟶ T} (ha : s ≫ a = 𝟙 B)
    (hb : s ≫ b = toPoint B ≫ x) :
    IsPullback (toPoint B).hom.left s.hom.left x.hom.left b.hom.left := by
  have h₁ : IsPullback a.hom.left b.hom.left B.proj D.proj :=
    .of_iso_pullback ⟨(Hom.points_proj a).trans (Hom.points_proj b).symm⟩
      ((ObjectProperty.ι _ ⋙ Over.forget _).mapIso (asIso (prod.lift a b)))
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have e₁ : s.hom.left ≫ a.hom.left = 𝟙 _ := congrArg (fun f => f.hom.left) ha
  have e₂ : x.hom.left ≫ D.proj = 𝟙 _ := Hom.points_proj x
  refine (IsPullback.of_right ?_ (congrArg (fun f => f.hom.left) hb) h₁).flip
  rw [e₁, e₂]
  exact .id_horiz B.proj

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}

/-- **Values of tensor products with a crystal on the tuples of points.** -/
theorem IsColourValue.sheafClass_tensor (hI : IsIdentityOnTuples S)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsColourValue hS hG b) {d : SheafClasses (tuplesDeRham X (Labels.{u} m))}
    {O O' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O' = pullbackClass (spreadProj X BG _) d * sheafClass O)
    (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    sheafClass (b.app _ (O', F)).1 =
      pullbackClass (Tori.tuplePart (squareRootGerbe L) _) d * sheafClass (b.app _ (O, F)).1 := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨D, rfl⟩ := exists_sheafClass_eq d
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham)
  obtain ⟨e, he⟩ := exists_tensorCrystal L hT D
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))).quasicategory
  have := quasicategory_qcoh ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham
  have h := (hb.areNaturallyEquivalent_tensor hI hL hA hT he hO).comp_right (halfTwistedProd L _).ι
  have h₁ := sheafClass_eq_iff.2 (nonempty_hoObj_iso_of_areNaturallyEquivalent h F)
  have h₂ : sheafClass (e.app _ (b.app _ (O, F))).1 = sheafClass (b.app _ (O, F)).1 *
      pullbackClass (Tori.tuplePart (squareRootGerbe L) _) (sheafClass D) := by
    refine (congrArg (fun f => sheafClass (f.app _ (b.app _ (O, F)))) he).trans
      ((sheafClass_lift_tensor hT _ _ _).trans ?_)
    rw [const_app_zero, pullbackClass_sheafClass]
    rfl
  exact (congrArg (fun z => sheafClass (b.app _ (z, F)).1) (const_app_zero O' F).symm).trans
    (h₁.trans ((congrArg (fun z => sheafClass (e.app _ (b.app _ (z, F))).1)
      (const_app_zero O F)).trans (h₂.trans (mul_comm _ _))))

/-- **Values of colours with a skyscraper sheaf**: they depend on the value at the point. -/
theorem IsColourValue.sheafClass_skyscraper (hI : IsIdentityOnTuples S)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsColourValue hS hG b) {x : point k ⟶ tuplesDeRham X (Labels.{u} m)}
    {s : (squareRootGerbe L).deRham ⟶
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham}
    (hs : s ≫ bundlePart X (squareRootGerbe L) (Labels.{u} m) = 𝟙 _)
    (hs' : s ≫ Tori.tuplePart (squareRootGerbe L) (Labels.{u} m) = toPoint _ ≫ x)
    {d : SheafClasses (tuplesDeRham X (Labels.{u} m))}
    (hd : ∀ {Y T : Prestack k} {y : Y ⟶ point k} {i : Y ⟶ T} {q : T ⟶ tuplesDeRham X _},
      IsPullback y.hom.left i.hom.left x.hom.left q.hom.left →
        ∀ {n n' : SheafClasses T}, pullbackClass i n = pullbackClass i n' →
          n * pullbackClass q d = n' * pullbackClass q d)
    {O O' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O' = pullbackClass (spreadProj X BG _) d * sheafClass O)
    {F F' : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    (hF : sheafClass F'.1 = pullbackClass s (sheafClass (b.app _ (O, F)).1)) :
    sheafClass (b.app _ (O', F)).1 =
      pullbackClass (Tori.tuplePart (squareRootGerbe L) _) d *
        pullbackClass (bundlePart X (squareRootGerbe L) _) (sheafClass F'.1) := by
  have := quasicategory_dgAlgebra k
  refine (hb.sheafClass_tensor hI hL hA hO F).trans ((mul_comm _ _).trans ((hd
    (isPullback_slice (isIso_lift_bundlePart X (squareRootGerbe L) _) hs hs') ?_).trans
      (mul_comm _ _)))
  rw [← hF, pullbackClass_pullbackClass, hs, pullbackClass_sheafClass,
    Prestack.underlyingPullback_id]
  rfl

end SatakeTheory.CoarseFunctor

end
