import Canon.Lemmas.InfinityCat.Operators.Proofs.PresentableFromDualisables
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IntegralTransform.SliceDetection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductPushforward

/-!
# Sheaves on a product with a perfect stack

Let `Y` be a perfect Artin stack and `D` a prestack with a presentable category of sheaves.
Tensor products of pullbacks of sheaves from `D` and of dualisable generators from `Y` detect zero
objects on `Y × D`, and pushforward to `D` preserves small colimits, so the sheaves on the product
form a presentable infinity-category although those on `D` need no compact generators.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Proposition 3.24.

## Main results

* `DerivedGeometry.Prestack.exists_isPresentable_qcoh_prod`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **Sheaves on a product with a perfect Artin stack form a presentable infinity-category** as
soon as those on the other factor do. -/
theorem exists_isPresentable_qcoh_prod {Y D : Prestack k} (hY : IsPerfectArtinStack Y)
    {hD₀ : Quasicategory (QCoh D : SSet.{u + 1})}
    (hD : InfinityCat.IsPresentable.{u} (QCoh D : SSet.{u + 1})) :
    ∃ h : Quasicategory (QCoh (Prestack.prod Y D) : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (QCoh (Prestack.prod Y D) : SSet.{u + 1}) h := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let W := Prestack.fibreProduct (toPoint D) (toPoint Y)
  have hW₀ : Quasicategory (QCoh W : SSet.{u + 1}) := (isStableCategory_qcoh W).quasicategory
  have hP₀ : Quasicategory (QCoh (Prestack.prod Y D) : SSet.{u + 1}) :=
    (isStableCategory_qcoh (Prestack.prod Y D)).quasicategory
  have hsm := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isSymmetricMonoidal_modProj R
  have hpres := exists_isPresentable_moduleCategory (k := k)
  have hst := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isStableCategory_moduleCategory R
  have hmod := fun (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) => isCompatibleWithColimitsOfShape_modProj R K hK
  have hadj := exists_adjunction_baseChange (k := k)
  have hpt := isPerfectArtinStack_pointPrestack k
  obtain ⟨ι, n, hn, hndet⟩ := hY.exists_dualisable_detecting hq hsm hpres hst hmod hadj
  obtain ⟨G, adj, hG⟩ := exists_cocontinuous_pushforward_fst hq (toPoint Y) hY hpt (toPoint D)
    (leftFibrations_dgPointsMap _ D.property)
  have : Limits.HasZeroObject (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq D))) :=
    (isStableCategory_qcoh D).exists_zero.elim fun _ hz => ⟨⟨_, isZero_objColour hz⟩⟩
  let _ : Limits.HasZeroMorphisms
      (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq D))) :=
    Limits.HasZeroObject.zeroMorphismsOfZeroObject
  let Q := colourPullback hq (fibreProduct.snd (toPoint D) (toPoint Y))
  have hW : InfinityCat.IsPresentable.{u} (QCoh W : SSet.{u + 1}) :=
    isPresentable_of_dualisables (A := qcohMonoidal hq D) (W := qcohMonoidal hq W)
      (isSymMonFunctor_pullback hq (fibreProduct.fst (toPoint D) (toPoint Y)))
      (isStableCategory_qcoh D) (isStableCategory_qcoh W)
      (qcoh_stable_cocomplete hq.1 hpres hst hadj W).2.1
      (fun _ hT => preservesColimitsInEachVariable_qcoh hq hsm hpres hst hmod hadj W hT)
      hD adj hG (fun j => Q.obj (n j))
      (fun j => by
        obtain ⟨d, ⟨_⟩⟩ := hn j
        exact ⟨Q.obj d, ⟨Functor.Monoidal.mapExactPairing Q (n j) d⟩⟩)
      (fun Z hZ => fibreProduct.isZero_of_exterior_products_leftFibration hq (toPoint Y) hY hpt
        (toPoint D) (leftFibrations_dgPointsMap _ D.property) id n hn
        (fun Z' hZ' => (Limits.IsZero.iff_id_eq_zero Z').2 ((hZ' Z').elim _ _)) hndet Z hZ)
  obtain ⟨c, hc, -⟩ := exists_iso_prod_fibreProduct Y D
  have : IsIso (underlyingPullback c) := ⟨underlyingPullback (inv c),
    by rw [← underlyingPullback_comp, IsIso.inv_hom_id, underlyingPullback_id],
    by rw [← underlyingPullback_comp, IsIso.hom_inv_id, underlyingPullback_id]⟩
  exact ⟨hP₀, (isEquivalence_of_isIso_map (underlyingPullback c)).isPresentable_iff.1 hW⟩

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
