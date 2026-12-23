import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddlePushes
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.FibreFinal
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.SpectralUnits

/-!
# Push-forward from the middle spaces

Let `W` be a perfect stack, as the classifying stack of a reductive group.  The points of the middle
space over one operation have compact units over the chains of modifications.  So push-forward of
quasi-coherent sheaves from them exists, is computed on affine points, preserves small colimits and
satisfies the projection formula, and every sheaf on a middle space is the target of a final arrow
from one that is pulled back from the local Hecke spaces.

## Main results

* `SatakeTheory.exists_pushforward_of_hasCompactUnits`: push-forward along maps of prestacks.
* `SatakeTheory.hasCompactUnits_middleSpace`
* `SatakeTheory.exists_isFinalFrom_fromChains`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.FamilySheaves DerivedGeometry
open LanglandsStatement ClassicalLanglands LanglandsSpectral LanglandsTheory AlgebraicGeometry
open DerivedGeometry.Prestack (dgPoints.algebra leftFibrations_dgPointsAlgebra)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

section Pushforward

open InfinityCat.LocalComma InfinityCat.MarkedPair in
/-- Pointwise extensions of sections, in terms of the two components of a family. -/
theorem exists_isPointwiseFinal_of_components {M S K L : SSet.{u}} [Quasicategory S]
    {p : M ⟶ S ⊗ NFin.{u}} {v : K ⟶ S} {z : L ⟶ K} (h : HasPointwisePushforward p v z) {a : M ⟶ S}
    {n : M ⟶ NFin.{u}} (ha : p ≫ fst _ _ = a) (hn : p ≫ snd _ _ = n)
    (d : (sectionsOver ((InfinityCat.fibre n (NFin.pt.{u} 1)).ι ≫ a) (z ≫ v)) _⦋0⦌) :
    ∃ t : (restrictionComma ((InfinityCat.fibre n (NFin.pt.{u} 1)).ι ≫ a) v z d) _⦋0⦌,
      IsPointwiseFinal ((toComma _ v z d).app _ t) := by
  subst ha hn
  exact h d

variable [Quasicategory (DGAlgebra k)] {U V : Prestack k}

/-- **Push-forward of quasi-coherent sheaves** along maps of prestacks with compact units. -/
theorem exists_pushforward_of_hasCompactUnits (φ : U ⟶ V)
    (hφ : leftFibrations (Prestack.dgPointsMap φ))
    (h : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra V)
      (Prestack.dgPointsMap φ)) :
    Prestack.HasPointwisePushforward φ ∧
      ∃ (G : underlyingQCat (sheaves (isModuleFamily_moduleFamilyProj k).family
            (dgPoints.algebra U)) ⟶
          underlyingQCat (sheaves (isModuleFamily_moduleFamilyProj k).family
            (dgPoints.algebra V)))
        (adj : InfinityCat.Adjunction (pullbackFunctor (isModuleFamily_moduleFamilyProj k).family
          (Prestack.dgPointsMap φ) (Prestack.dgPointsMap_algebra φ)) G),
        SSet.PreservesSmallColimits.{u} G.hom ∧ SatisfiesProjectionFormula
          (isSymmetricMonoidalFunctor_pullback (isModuleFamily_moduleFamilyProj k).family
            (Prestack.dgPointsMap φ) (Prestack.dgPointsMap_algebra φ)) adj := by
  have hv := leftFibrations_dgPointsAlgebra V
  have := hv.innerFibration
  have : Quasicategory (Prestack.dgPoints V : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (dgPoints.algebra V)
  have key := h.exists_pushforward (unitGenerates_moduleFamily k) (hasPushouts_dgAlgebra k) hv hφ
  have gen : ∀ w (hw : Prestack.dgPointsMap φ ≫ dgPoints.algebra V = w),
      ∃ (G : underlyingQCat (sheaves (isModuleFamily_moduleFamilyProj k).family w) ⟶
          underlyingQCat (sheaves (isModuleFamily_moduleFamilyProj k).family
            (dgPoints.algebra V)))
        (adj : InfinityCat.Adjunction (pullbackFunctor (isModuleFamily_moduleFamilyProj k).family
          (Prestack.dgPointsMap φ) hw) G),
        SSet.PreservesSmallColimits.{u} G.hom ∧ SatisfiesProjectionFormula
          (isSymmetricMonoidalFunctor_pullback (isModuleFamily_moduleFamilyProj k).family
            (Prestack.dgPointsMap φ) hw) adj := by
    rintro _ rfl
    exact key.2
  exact ⟨exists_isPointwiseFinal_of_components key.1 (lift_fst _ _) (lift_snd _ _), gen _ _⟩

end Pushforward

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {W : Prestack k}

/-- **The middle spaces have compact units** over the local Hecke spaces, for one operation. -/
theorem hasCompactUnits_middleSpace [Quasicategory (DGAlgebra k)]
    (hW : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra W)) (ρ : FactorisationOperation.{u + 1}) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k)
      (dgPoints.algebra (operationPrestack (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X) (leftFibrations_localPoints hL) ρ))
      (Prestack.dgPointsMap (operationPrestackMap
        (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl
        (leftFibrations_localPoints hL) (leftFibrations_middleSpace W hL) ρ)) := by
  let P := operationPrestack (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) (leftFibrations_localPoints hL) ρ
  let a : (Prestack.dgPoints P : SSet.{u + 1}) ⟶ (automorphicPoints k H X).left :=
    ((Prestack.dgPoints P).ι ≫ fst _ _) ≫ Limits.pullback.snd _ _
  have e := automorphicPoints.toTuples_hom k H X
  have sq := ((Prestack.isPullback_dgPointsMap (operationPrestackMap
      (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl
      (leftFibrations_localPoints hL) (leftFibrations_middleSpace W hL) ρ)).paste_horiz
    (isPullback_operationPointsMap rfl ρ)).paste_horiz
      (IsPullback.of_hasPullback (spectralSpace X W).hom (automorphicPoints.toTuples k H X))
  have ha : a ≫ automorphicPoints.toOperation k H X = SSet.const (nerveEquiv.symm ρ) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) Limits.pullback.condition.symm).trans
      ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)))
  obtain ⟨l, hl⟩ := exists_isLabelling (X := X) (t := a ≫ automorphicPoints.toTuples k H X)
    (((Category.assoc _ _ _).trans (congrArg (a ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ fst _ _) e)))).trans ha)
  refine hl.hasCompactUnits_spectralSpace hW (leftFibrations_dgPointsAlgebra P) ?_ sq
  exact (Prestack.isPullback_dgPoints P).w.symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (a ≫ · ≫ snd _ _) e).symm.trans (Category.assoc _ _ _).symm))

/-- The sheaves on a left fibred space of points are an inner fibration over the operators. -/
theorem innerFibration_sheafFamily_proj {Z : SSet.{u + 1}}
    {ω : Z ⟶ nerve FactorisationOperation.{u + 1}} {a : Z ⟶ animatedAlgebras k}
    (hZ : leftFibrations (lift ω a)) : InnerFibration (sheafFamily.proj ω a) := by
  have := quasicategory_dgAlgebra k
  exact innerFibration_proj_of_leftFibration _ _ (leftFibrations_dgLift hZ)
    (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)

include hL in
/-- **Final arrows from the local Hecke spaces** exist to all sheaves on the middle spaces. -/
theorem exists_isFinalFrom_fromChains (hW : W.IsPerfectArtinStack)
    (y : ((truncation 2).obj (middleSheaves k H (spectralSpace X W))).HomotopyCategory) :
    ∃ (a : ((truncation 2).obj (localHeckeSheaves k H X)).HomotopyCategory)
      (c : (mapHomotopyCategory ((truncation 2).map
        (middleSheaves.fromChains k H (spectralSpace X W)))).obj a ⟶ y),
      IsFinalFrom (indexFunctor (sheafFamily.proj _ _))
        (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))
        (mapHomotopyCategory ((truncation 2).map
          (middleSheaves.fromChains k H (spectralSpace X W))))
        ((indexFunctor (middleSheaves.proj k H (spectralSpace X W))).obj y) c := by
  let σ₀ : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm ((indexFunctor (middleSheaves.proj k H (spectralSpace X W))).obj y)
  have := quasicategory_dgAlgebra k
  have := innerFibration_sheafFamily_proj (leftFibrations_localPoints hL)
  have := innerFibration_sheafFamily_proj (leftFibrations_middleSpace W hL)
  have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) σ₀
  have := quasicategory_fibre (middleSheaves.proj k H (spectralSpace X W)) σ₀
  obtain ⟨R, ⟨adj⟩⟩ := exists_adjunction_fibreMap_dgPointsOverMap
    (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl (leftFibrations_localPoints hL)
    (leftFibrations_middleSpace W hL) σ₀ (hP := ‹_›) (hQ := ‹_›) fun r => by
      obtain ⟨-, G, adj, -⟩ := exists_pushforward_of_hasCompactUnits _
        (Prestack.leftFibrations_dgPointsMap _ (leftFibrations_operationPrestackMap rfl rfl
          (leftFibrations_localPoints hL) (leftFibrations_middleSpace W hL)
            (leftFibrations_toChains k H X W) _))
        (hasCompactUnits_middleSpace hL (hasCompactUnits_of_isPerfectArtinStack hW) _)
      exact ⟨G, ⟨adj⟩⟩
  exact exists_isFinalFrom_of_adjunction (middleSheaves.fromChains_proj k H _) adj
    (nerveEquiv.apply_symm_apply _).symm

end SatakeTheory

end
