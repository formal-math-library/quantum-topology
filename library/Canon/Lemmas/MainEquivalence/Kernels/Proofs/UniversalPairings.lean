import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartArrows
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.TensorTwist
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CrystalRestriction
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ParameterPairings

/-!
# Pairings that are direct images with compact support

Let `W` be a crystal on `T`, and let the product of the exponential of a function on `O` with a
crystal `N` on `T × Z` map to `W ⊗ N` by an arrow universal to pullback along `c : O ⟶ T`, with
parameters in `Z`.  Then the pairing of `N` with `W` is the direct image with compact support of the
twist of `N` on `O × Z`.  If `O × Z` and `Z` have initial points, this is a statement on complexes
of modules over the operators.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.exists_isUniversalArrowTo`: crystals.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_pairing`: complexes.
* `SatakeTheory.MainEquivalence.lineValue_prodFst_functionMap`: the function.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral LanglandsStatement Opposite
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh QCoh)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

/-- The value of a function on the first factor at a point of a product. -/
theorem lineValue_prodFst_functionMap {k : Type u} [Field k] {A : CommAlgCat.{u} k} (a : A)
    {Z : ClassicalPrestack k} (v : ((ofFunctor (coyoneda.obj (op A))).prod Z).obj) :
    lineValue ((prodFst _ Z).comp (functionMap a)) v = v.fst.2.hom a :=
  lineValue_eq _ rfl

variable {k : Type u} [Field k] [CharZero k] {T O Z : ClassicalPrestack k}
  {c : O.toBasedCategory ⥤ᵇ T.toBasedCategory} {W : sheafColours T.deRham}
  {Ψ : sheafColours (T.prod Z).deRham ⥤ sheafColours Z.deRham}
  (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd T Z))
    ((colourPullback (deRhamMap (prodFst T Z))).obj W) Ψ)

include hΨ

/-- **A universal arrow to a product with a kernel** gives one to the value of the functor of the
kernel. -/
theorem HasKernel.exists_isUniversalArrowTo {M : sheafColours (O.prod Z).deRham}
    {N : sheafColours (T.prod Z).deRham} {ζ : M ⟶ (colourPullback (deRhamMap (timesMap c Z))).obj
      ((colourPullback (deRhamMap (prodFst T Z))).obj W ⊗ N)}
    (hζ : (colourPullback (deRhamMap (timesMap c Z))).IsUniversalArrowTo ζ) :
    ∃ ξ : M ⟶ (colourPullback (deRhamMap (prodSnd O Z))).obj (Ψ.obj N),
      (colourPullback (deRhamMap (prodSnd O Z))).IsUniversalArrowTo ξ := by
  obtain ⟨κ, hκ⟩ := hΨ
  let G := colourPullback (deRhamMap (prodSnd T Z))
  let K := (colourPullback (deRhamMap (prodFst T Z))).obj W
  obtain ⟨e⟩ := nonempty_colourPullback_comp_iso (timesMap c Z) (prodSnd T Z)
  have w : 𝟙 (T.prod Z).deRham ≫ 𝟙 _ = 𝟙 _ := Category.comp_id _
  have hN : N = (colourPullback (𝟙 (T.prod Z).deRham)).obj N :=
    (colourPullback_obj_eq_self w N).symm.trans (colourPullback_obj_comp w N)
  let i : K ⊗ N ≅ (colourPullback (𝟙 (T.prod Z).deRham)).obj N ⊗ K :=
    β_ K N ≪≫ whiskerRightIso (eqToIso hN) K
  have hκ' : G.IsUniversalArrowTo (i.hom ≫ κ.app N) :=
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2 (hκ N)
  exact ⟨_, (Functor.IsUniversalArrowTo.comp_iso_iff e _).2
    ((Functor.IsUniversalArrowTo.comp_iff hζ _).2 hκ')⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)

include he in
/-- **Pairings with a crystal** that are direct images with compact support of twists, on affine
schemes. -/
theorem exists_isUniversalArrowTo_pairing (G : O.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory)
    {Φ : StableHomotopy (isStableCategory_qcoh (T.prod Z).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh Z.deRham)}
    (i : Φ ⋙ toSheafColours _ ≅ toSheafColours _ ⋙ Ψ) {v : (O.prod Z).obj} {z : Z.obj}
    [Algebra.Smooth k ((O.prod Z).p.obj v)] [Algebra.Smooth k (Z.p.obj z)] (hv : Limits.IsInitial v)
    (hz : Limits.IsInitial z) (g : z ⟶ (prodSnd O Z).obj v) {φ : Z.p.obj z ⟶ (O.prod Z).p.obj v}
    [Z.p.IsHomLift φ g] (N : StableHomotopy (isStableCategory_qcoh (T.prod Z).deRham))
    (h : ∃ ζ : lineColour ((prodFst O Z).comp G) e ⊗
          (colourPullback (deRhamMap (timesMap c Z))).obj ((toSheafColours _).obj N) ⟶
        (colourPullback (deRhamMap (timesMap c Z))).obj
          ((colourPullback (deRhamMap (prodFst T Z))).obj W ⊗ (toSheafColours _).obj N),
      (colourPullback (deRhamMap (timesMap c Z))).IsUniversalArrowTo ζ) :
    ∃ η : (exponentialTwist (lineValue ((prodFst O Z).comp G) v)).obj
        ((chartComplex v).obj ((hoPull (deRhamMap (timesMap c Z))).obj N)) ⟶
          (derivedPullback φ.hom).obj ((chartComplex z).obj (Φ.obj N)),
      (derivedPullback φ.hom).IsUniversalArrowTo η := by
  refine h.elim fun ζ hζ => (hΨ.exists_isUniversalArrowTo hζ).elim fun ξ hξ => ?_
  let C := deRhamMap (timesMap c Z)
  let L : sheafColours (O.prod Z).deRham := lineColour ((prodFst O Z).comp G) e
  let τ : StableHomotopy (isStableCategory_qcoh (O.prod Z).deRham) ⥤
    sheafColours (O.prod Z).deRham := toSheafColours _
  have : τ.IsEquivalence := isEquivalence_toSheafColours _
  let M := τ.objPreimage (L ⊗ τ.obj ((hoPull C).obj N))
  let j : τ.obj M ≅ L ⊗ τ.obj ((hoPull C).obj N) := τ.objObjPreimageIso _
  let a : τ.obj ((hoPull C).obj N) ≅ (colourPullback C).obj ((toSheafColours _).obj N) :=
    (toSheafColoursIso C).app N
  refine (nonempty_tensorTwist_obj_iso he ((prodFst O Z).comp G) v j).elim fun b => ?_
  exact Functor.IsUniversalArrowTo.exists_of_iso_of_iso b.symm (Iso.refl _)
    (exists_isUniversalArrowTo_chartComplex (prodSnd O Z) hv hz g
      (Functor.IsUniversalArrowTo.exists_of_iso_of_iso (j ≪≫ whiskerLeftIso L a) (i.app N).symm
        ⟨ξ, hξ⟩))

end SatakeTheory.MainEquivalence

end
