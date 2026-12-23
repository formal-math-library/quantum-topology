import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SmoothSupport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps

/-!
# Isomorphisms of sheaves are seen at geometric points

A sheaf on the de Rham prestack of a prestack in groupoids is zero if its inverse images at the
points over algebraically closed fields are zero.  So maps that are isomorphisms at these points are
isomorphisms.

## Main results

* `SatakeTheory.MainEquivalence.isZero_of_fieldPoints`: detection of zero crystals.
* `SatakeTheory.MainEquivalence.isIso_of_fieldPoints`: detection of isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.OneLabel SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k}
  (hW : ∀ a : W.obj, IsReduced (W.p.obj a) →
    ∃ x : W.obj, Algebra.FiniteType k (W.p.obj x) ∧ Nonempty (x ⟶ a))

include hW

/-- A crystal is zero if its inverse images at geometric points are zero. -/
theorem isZero_of_fieldPoints {C : Crystals W}
    (hC : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (x : (affineBase (.of k K)).toBasedCategory ⥤ᵇ W.toBasedCategory),
        IsZero ((crystalPullback x).obj C)) : IsZero C := by
  refine isZero_of_smoothPoints hW fun a _ _ => ?_
  let K := AlgebraicClosure (FractionRing (W.p.obj a))
  have hK : Function.Injective (algebraMap (W.p.obj a) K) := by
    rw [IsScalarTower.algebraMap_eq (W.p.obj a) (FractionRing (W.p.obj a)) K]
    exact (algebraMap (FractionRing (W.p.obj a)) K).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨b, m, h, h', hb⟩ := exists_hom_of_map (a := a) (P := fun {R} g => Nontrivial R ∧
    Function.Injective g.hom ∧ ∀ x : (affineBase R).toBasedCategory ⥤ᵇ W.toBasedCategory,
      IsZero ((crystalPullback x).obj C))
    (g := CommAlgCat.ofHom (IsScalarTower.toAlgHom k (W.p.obj a) K)) ⟨inferInstance, hK, hC K⟩
  exact ⟨b, m, h, h', hb _⟩

/-- **Isomorphisms of sheaves are seen at geometric points.** -/
theorem isIso_of_fieldPoints {M N : sheafColours W.deRham} {f : M ⟶ N}
    (hf : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (x : (affineBase (.of k K)).toBasedCategory ⥤ᵇ W.toBasedCategory),
        IsIso ((colourPullback (deRhamMap x)).map f)) : IsIso f := by
  have := isEquivalence_toSheafColours W.deRham
  let e := (toSheafColours W.deRham).objObjPreimageIso M
  let e' := (toSheafColours W.deRham).objObjPreimageIso N
  obtain ⟨g, hg⟩ := (toSheafColours W.deRham).map_surjective (e.hom ≫ f ≫ e'.inv)
  have hg' : IsIso g := by
    obtain ⟨C, i, δ, hT⟩ := distinguished_cocone_triangle
      (C := StableHomotopy (isStableCategory_qcoh W.deRham)) g
    refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_fieldPoints hW fun K _ _ _ x => ?_)
    have h : IsIso ((crystalPullback x).map g) := by
      have := isEquivalence_toSheafColours (affineBase (.of k K)).deRham
      refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (toSheafColours _) ?_ _
      rw [← colourPullback_map_toSheafColours, hg, Functor.map_comp, Functor.map_comp]
      exact IsIso.comp_isIso' ((colourPullback _).mapIso e).isIso_hom
        (IsIso.comp_isIso' (hf K x) ((colourPullback _).mapIso e'.symm).isIso_hom)
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
      (hD := isStableCategory_qcoh _)
      (Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap x))
    exact (Triangle.isZero₃_iff_isIso₁ _ ((hoPull (deRhamMap x)).map_distinguished _ hT)).2 h
  have h : f = e.inv ≫ (toSheafColours W.deRham).map g ≫ e'.hom := by simp [hg]
  rw [h]
  infer_instance

end SatakeTheory.MainEquivalence

end
