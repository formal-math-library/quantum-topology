import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.SatakeMap
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.SpectralMap
import Canon.Lemmas.SatakeTheory.Existence.Duals.CommutativeRigid
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.FixedSquares
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.SumBounds
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ClassifiedFunctor
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TrivialCoaisle
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.MemberFunctors

/-!
# Satake values from a functor of one label

Let `F` be a linear monoidal functor from the representations of a connected reductive group to
half-twisted crystals on the local Hecke spaces, which keeps units and is fully faithful on maps
from the unit.  If the values have perverse joins and the right weights, there is a map with the
values of a Satake functor.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.exists_hasSatakeValues_of_functor`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  {F : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  {hP : HasTuples (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}

/-- **The map with the values of a Satake functor** for a functor of one label. -/
theorem exists_hasSatakeValues_of_functor (hH : HopfAlgebra.IsReductive k H)
    (hA : HopfAlgebra.IsReductive k A) (hd : IsDualClassifyingStack P Pd η)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))) [PreservesFiniteCoproducts F.toFiber]
    (hF𝒬 : ∀ V, halfTwisted k H X (F.toFunctor.obj V))
    (hFl : ∀ V (c : k), F.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
    (h𝒞F : ∀ {d : FactorisationColour.{u + 1}}, d.cluster = ⊥ →
      F.valueJoins (localStrata hL hH hq).realisation (single d) ≤ trivialCoaisle hL hH (single d))
    (hF : F.KeepsUnitsIn (halfTwisted k H X) hP) (hF' : F.KeepsUnitsFirst hP)
    (hF₁ : ∀ {W : FDComod.{u, u} k A} (g : F.toFunctor.obj (𝟙_ (FDComod k A)) ⟶ F.toFunctor.obj W),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) g →
          ∃! f : 𝟙_ (FDComod k A) ⟶ W, F.toFunctor.map f = g)
    (hF₂ : ∀ {d : FactorisationColour.{u + 1}}, d.cluster = ⊥ → ∀ {m : ℕ} {f : steps m ⟶ single d}
      {J}, F.IsValueJoin (fun _ => 𝟙_ _) f
          (((localStrata hL hH hq).realisation.incl (single d)).obj J) →
        ∀ {N}, halfTwisted k H X (((localStrata hL hH hq).realisation.incl (single d)).obj N) →
          trivialCoaisle hL hH (single d) N → ∀ φ : J ⟶ N⟦(-1 : ℤ)⟧, φ = 0)
    (hF₃ : ∀ {c : FactorisationColour.{u + 1}} {m : ℕ} {f : steps m ⟶ single c} {J},
      F.IsValueJoin (fun _ => 𝟙_ _) f (((localStrata hL hH hq).realisation.incl (single c)).obj J) →
        ∀ {i j : c.Label}, c.cluster i j → i ≠ j →
          ∀ {G}, halfTwisted k H X (((localStrata hL hH hq).realisation.incl (single c)).obj G) →
            trivialCoaisle hL hH (single c) G →
              IsSupportedOnDiagonal (fun {Y Z} => sheafTransport hq (Y := Y) (Z := Z))
                (X := single c) (a := (0 : Fin 1)) i j G → ∀ φ : J ⟶ G, φ = 0)
    (hperv : ∀ {n : ℕ} {U : Fin (n + 1) → FDComod.{u, u} k A} {M : (localHeckeSheaves k H X) _⦋0⦌},
      F.IsValueJoin U (joinSteps n 1) (HomotopyCategory.mk M) →
        ∀ hM, IsShiftedPerverse (n := n) M hM)
    (hsimple : ∀ {V : FDComod.{u, u} k A} {μ : Module.Dual ℤ Λ} {M}, Simple V →
      Pd.IsHighestWeight V μ → F.toFunctor.obj V = HomotopyCategory.mk M →
        ∀ hM x, IsSimpleOfWeightAt P M hM x μ.toAddMonoidHom)
    (hdelta : ∀ {V : FDComod.{u, u} k A} {M}, Module.finrank k V = 1 →
      (∀ v, V.coact v = v ⊗ₜ[k] 1) → F.toFunctor.obj V = HomotopyCategory.mk M →
        ∀ hM x, IsDeltaAtUnit P M hM x) :
    ∃ (S : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
        (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))))
      (T : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})),
      S.toFunctor = F.toFunctor ∧ S.IsExchanged ∧ S.IsFullyFaithful ∧ S.IsRigid ∧
        OneLabelFunctor.HasRigidJoins.{u} S (localStrata hL hH hq).realisation
          (halfTwisted k H X) ∧ HasSatakeValues P Pd η T ∧
        ∀ {V v}, IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v →
          ∃ i : S.toFunctor.obj V ≅
              (mapHo (T ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v),
            (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
              (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom := by
  have hη := hd.2.2.2
  have : IsDomain A :=
    have : Algebra.Smooth k A := hA.1
    HopfAlgebra.isDomain_of_connectedSpace k A
  have (Y : FactorisationOperad.{u + 1}) : ((halfTwisted k H X).inverseImage
      ((localStrata hL hH hq).realisation.incl Y)).IsTriangulated := isTriangulated_halfTwisted hH Y
  obtain ⟨S, hSF, hSe, hSf, hSR, hSr⟩ := OneLabelFunctor.exists_isExchanged_of_mem
    (M := (localStrata hL hH hq).realisation) hA.isActSemisimple (isTupleClass_halfTwisted hH) hF𝒬
    (isStrataClass_halfTwisted hH hq) (keepsColimits_sheafTransport hq (localLabelledSpace hL hH)
      (hasAdjointablePush_of_reductive hH)) (isCoaisle_trivialCoaisle hq)
    trivialCoaisle_of_isColimit h𝒞F hF hF' hF₁ hF₂ hF₃ fun hff hR V hV c hc =>
      have ⟨μ, hμ, _⟩ := ((representationsOfReductiveGroups_proved k A _ hA Pd).2.1 V hV).2.1
      hc.exists_apply_tmul_self hH hF𝒬 (F.hasPositionBound hH hA hperv hsimple)
        (hperv (F.isValueJoin_obj fun _ => V)) (fun _ _ => (hsimple hV hμ rfl _ _).2.1)
        hA.isActSemisimple hff hR
  obtain ⟨r, hre, hr₀, hrl, hr⟩ := exists_spectralFunctor X hη
  have : PreservesFiniteCoproducts (OneLabelFunctor.toFiber
    (P := indexFunctor (spaceSheaves.proj (spectralSpace X W))) r) := hr₀
  let _ : RightRigidCategory (FDComod.{u, u} k A) :=
    { rightDual := fun M => (FDComod.nonempty_hasRightDual M).some }
  have : PreservesFiniteCoproducts S.toFiber := by
    clear hSe hSr hSf hSR
    cases S
    cases F
    cases hSF
    assumption
  obtain ⟨Φ, hΦ, hk, hc, hv, ht⟩ := exists_spectralMap hH hA hη hL hq hr hSe hre (hSF ▸ hFl) hrl
    (hSF ▸ hF𝒬) hSr
  obtain ⟨T, hT, hT'⟩ := exists_hasSatakeValues_of_values hH hA hd hr hΦ hk hc ht hv (hSF ▸ hF𝒬)
    (fun h => hperv ((OneLabelFunctor.isValueJoin_congr hSF).1 h))
    (fun hV hμ h => hsimple hV hμ (hSF ▸ h)) fun hV hV' h => hdelta hV hV' (hSF ▸ h)
  exact ⟨S, T, hSF, hSe, hSf, hSR, hSr, hT, hT'⟩

end SatakeTheory

end
