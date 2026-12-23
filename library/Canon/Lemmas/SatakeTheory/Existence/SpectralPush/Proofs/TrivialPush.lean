import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MiddlePush
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.TrivialBundles

/-!
# Push-forward along the trivial bundles

Let `Y` be the classifying stack of an affine group.  Over every tuple of colours pullback of
sheaves along the trivial bundles, from the space of tuples with a point of `Y` for each class of
labels, has a right adjoint.  So every sheaf on the tuples has a final arrow from one that is pulled
back.

## Main results

* `SatakeTheory.exists_adjunction_trivialBundles`
* `SatakeTheory.exists_isFinalFrom_trivialBundles`
* `SatakeTheory.exists_isHomUniversal_ofPoint`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open DerivedGeometry.Prestack (dgPoints.algebra leftFibrations_dgPointsAlgebra Hom.points
  IsPointwiseEquivalence)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] {Y : Prestack k} {η : classifyingPoints k H ⟶ Y.obj}
  {π : Prestack.point k ⟶ Y} (hη : IsClassifyingStack k H η) (hπ : IsTrivialTorsorPoint k H η π)

section

variable {Z L : SSet.{u + 1}} {t : Z ⟶ (operationTuples X).left} {b : L ⟶ (spectralSpace X Y).left}
  {f : L ⟶ Z} (sq : IsPullback b f (spectralSpace X Y).hom t)
  {ω : Z ⟶ nerve FactorisationOperation.{u + 1}} (hω : t ≫ (operationTuples X).hom ≫ fst _ _ = ω)
  {a : Z ⟶ animatedAlgebras k} (ha : t ≫ operationTuples.toAlgebras X = a)
  (hZ : leftFibrations (lift ω a)) {ω' : L ⟶ nerve FactorisationOperation.{u + 1}}
  (hω' : f ≫ ω = ω') {a' : L ⟶ animatedAlgebras k} (ha' : f ≫ a = a')
  (hL : leftFibrations (lift ω' a')) {s : Z ⟶ L} (hs : s ≫ f = 𝟙 _)
  (hsb : s ≫ b = t ≫ spectralSpace.ofPoint X π) (hsω : s ≫ ω' = ω) (hsa : s ≫ a' = a)

include hη hπ sq hω ha hZ hω' ha' hL hs hsb

/-- **Push-forward along the trivial bundles** over every tuple of colours. -/
theorem exists_adjunction_trivialBundles (v : (nerve FactorisationOperad.{u + 1}) _⦋0⦌)
    [hP : Quasicategory (fibre (sheafFamily.proj ω' a') v : SSet.{u + 1})]
    [hQ : Quasicategory (fibre (sheafFamily.proj ω a) v : SSet.{u + 1})] :
    ∃ R, Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
      (fibreMap (sheafFamily.pullback s hsω hsa) (sheafFamily.pullback_proj s hsω hsa) v) :
        (⟨_, hP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hQ⟩) R) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleFamily k
  have := innerFibration_moduleFamilyProj k
  refine exists_adjunction_fibreMap_dgPointsOverMap (g := s) hsω hsa hL hZ v
    (hP := ‹_›) (hQ := ‹_›) fun r => ?_
  obtain ⟨Q, l, g, hl, hg, hu, hlg⟩ := exists_trivialBundles_factor hη hπ sq hω ha hZ hω' ha' hL
    hs hsb hsω hsa (LanglandsTheory.Sections.positionOperation v r)
  obtain ⟨-, G, adj, -⟩ := exists_pushforward_of_hasCompactUnits g
    (Prestack.leftFibrations_dgPointsMap g hg) hu
  refine LanglandsTheory.Sections.exists_rightAdjoint_of_model adj _ (ΦC := 𝟙 _)
    (ΦD := ObjectProperty.homMk (Prestack.underlyingPullback l))
    (@isEquivalence_of_isIso _ _ (𝟙 _) _ (ObjectProperty.FullSubcategory.property _))
    (Prestack.isEquivalence_underlying_pullback_of_fibrewise l hl) ?_
  rw [← hlg, Prestack.underlyingPullback_comp]
  exact areNaturallyEquivalent_refl _

/-- **Final arrows along the trivial bundles** exist to all sheaves on the tuples. -/
theorem exists_isFinalFrom_trivialBundles
    (y : ((truncation 2).obj (sheafFamily ω a)).HomotopyCategory) :
    ∃ (x : ((truncation 2).obj (sheafFamily ω' a')).HomotopyCategory)
      (c : (mapHomotopyCategory ((truncation 2).map (sheafFamily.pullback s hsω hsa))).obj x ⟶ y),
      IsFinalFrom (indexFunctor (sheafFamily.proj ω' a')) (indexFunctor (sheafFamily.proj ω a))
        (mapHomotopyCategory ((truncation 2).map (sheafFamily.pullback s hsω hsa)))
        ((indexFunctor (sheafFamily.proj ω a)).obj y) c := by
  let v : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm ((indexFunctor (sheafFamily.proj ω a)).obj y)
  have := innerFibration_sheafFamily_proj hZ
  have := innerFibration_sheafFamily_proj hL
  have := quasicategory_fibre (sheafFamily.proj ω a) v
  have := quasicategory_fibre (sheafFamily.proj ω' a') v
  obtain ⟨R, ⟨adj⟩⟩ := exists_adjunction_trivialBundles hη hπ sq hω ha hZ hω' ha' hL hs hsb hsω hsa
    v
  exact exists_isFinalFrom_of_adjunction (sheafFamily.pullback_proj s hsω hsa) adj
    (nerveEquiv.apply_symm_apply _).symm

end

include hη hπ in
/-- **Universal arrows along the trivial bundles** exist to all sheaves on the tuples of points,
over every tuple of colours. -/
theorem exists_isHomUniversal_ofPoint (v : (nerve FactorisationOperad.{u + 1}) _⦋0⦌)
    (y : (fibre (sheafFamily.proj (operationTuples.toOperation X)
      (operationTuples.toAlgebras X)) v : SSet.{u + 1}) _⦋0⦌) :
    let F := sheafFamily.pullback (ω := spectralSpace.toOperation X Y)
      (a := spectralSpace.toAlgebras X Y) (spectralSpace.ofPoint X π) rfl rfl
    ∃ (x : (fibre (sheafFamily.proj (spectralSpace.toOperation X Y)
        (spectralSpace.toAlgebras X Y)) v : SSet.{u + 1}) _⦋0⦌)
      (c : Edge ((fibreMap F (sheafFamily.pullback_proj _ _ _) v).app _ x) y),
        IsHomUniversal (fibreMap F (sheafFamily.pullback_proj _ _ _) v) c := by
  intro F
  have hZ : leftFibrations (lift (operationTuples.toOperation X)
      (operationTuples.toAlgebras X)) := by
    rw [CartesianMonoidalCategory.hom_ext (lift _ _) (operationTuples X).hom (lift_fst _ _)
      (lift_snd _ _)]
    exact (isDiscreteLeftFibration_operationTuples X).leftFibrations
  have hL : leftFibrations (lift (spectralSpace.toOperation X Y)
      (spectralSpace.toAlgebras X Y)) := by
    rw [spectralSpace.toOperation, spectralSpace.toAlgebras, ← comp_lift]
    exact leftHornInclusions.rlp.comp_mem _ _ (leftFibrations_spectralSpace X Y) hZ
  have := innerFibration_sheafFamily_proj hZ
  have := innerFibration_sheafFamily_proj hL
  have := quasicategory_fibre (sheafFamily.proj (operationTuples.toOperation X)
    (operationTuples.toAlgebras X)) v
  have := quasicategory_fibre (sheafFamily.proj (spectralSpace.toOperation X Y)
    (spectralSpace.toAlgebras X Y)) v
  obtain ⟨R, ⟨adj⟩⟩ := exists_adjunction_trivialBundles (X := X) hη hπ (b := 𝟙 _)
    (f := (spectralSpace X Y).hom) (t := 𝟙 _) (.of_horiz_isIso ⟨by simp⟩) (Category.id_comp _)
    (Category.id_comp _) hZ (ω' := spectralSpace.toOperation X Y) rfl
    (a' := spectralSpace.toAlgebras X Y) rfl hL (s := spectralSpace.ofPoint X π) rfl
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl rfl v
  exact ⟨_, _, adj.isHomUniversal_counit y⟩

end SatakeTheory

end
