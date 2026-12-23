import Canon.Lemmas.SatakeTheory.Existence.Invariants.OneSummand
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.InvariantArrows

/-!
# Maps into coproducts of sheaves on the middle space

Pullback of sheaves from the local Hecke space over one label to the middle space has a right
adjoint that preserves coproducts.  So maps from pulled back sheaves to a coproduct are maps to one
summand if there is only one map from them to each of the others.

## Main results

* `SatakeTheory.existsUnique_fromChains_summand`: maps into a coproduct with one effective summand.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {W : Prestack k}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

include hL in
/-- **Maps from sheaves on the local Hecke spaces over one label into a coproduct with one effective
summand** are maps into that summand. -/
theorem existsUnique_fromChains_summand (hW : IsPerfectArtinStack W) {Λ : Type u} {l₀ : Λ}
    {A : Λ → ((truncation 2).obj (middleSheaves k H (spectralSpace X W))).HomotopyCategory}
    {K : ((truncation 2).obj (middleSheaves k H (spectralSpace X W))).HomotopyCategory}
    {i : ∀ l, A l ⟶ K}
    (hi : IsFiberSum (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (steps 1) i)
    (hl : ∀ l, (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift
      (𝟙 (steps 1)) (i l))
    (h₀ : ∀ l, l ≠ l₀ → ∀ b (d d' : (mapHomotopyCategory ((truncation 2).map
        (middleSheaves.fromChains k H (spectralSpace X W)))).obj b ⟶ A l),
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) d →
        (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) d' →
          d = d') {b}
    {d : (mapHomotopyCategory ((truncation 2).map
      (middleSheaves.fromChains k H (spectralSpace X W)))).obj b ⟶ K}
    (hd : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) d) :
    ∃! d₀ : (mapHomotopyCategory ((truncation 2).map
        (middleSheaves.fromChains k H (spectralSpace X W)))).obj b ⟶ A l₀,
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) d₀ ∧
        d₀ ≫ i l₀ = d := by
  have := quasicategory_dgAlgebra k
  have hA := leftFibrations_localPoints hL
  have hM := leftFibrations_middleSpace W hL
  have := innerFibration_sheafFamily_proj hM
  have := fun V : Prestack k => (isStableCategory_qcoh V).quasicategory
  let V := spectralSpace X W
  let φ := operationPrestackMap (g := middleSpace.toChains k H V) rfl rfl hA hM oneLabelOperation
  obtain ⟨R, adj, hR⟩ : ∃ (R : (⟨_, (Prestack.isStableCategory_qcoh _).quasicategory⟩ :
        SSet.QCat.{u + 1}) ⟶ ⟨_, (Prestack.isStableCategory_qcoh _).quasicategory⟩)
      (_ : InfinityCat.Adjunction (ObjectProperty.homMk (Prestack.underlyingPullback φ)) R),
      SSet.PreservesSmallColimits.{u} R.hom := by
    obtain ⟨-, R, adj, hR, -⟩ := exists_pushforward_of_hasCompactUnits φ
      (Prestack.leftFibrations_dgPointsMap _ (leftFibrations_operationPrestackMap rfl rfl hA hM
        (leftFibrations_toChains k H X W) oneLabelOperation))
      (hasCompactUnits_middleSpace hL (hasCompactUnits_of_isPerfectArtinStack hW) _)
    exact ⟨R, adj, hR⟩
  let R' : ((truncation 2).obj (Prestack.QCoh (operationPrestack _ _ hM
      oneLabelOperation) : SSet.{u + 1})).HomotopyCategory ⥤
    ((truncation 2).obj (Prestack.QCoh (operationPrestack _ _ hA
      oneLabelOperation) : SSet.{u + 1})).HomotopyCategory := (hoFunctor.map R.hom).toFunctor
  have hP : PreservesColimitsOfShape (Discrete Λ) R' :=
    DiscreteDiagram.preservesCoproducts R.hom (isCocomplete_qcoh _)
      (fun S _ => (preservesSmallColimits_iff _).1 hR _ fun _ => ‹Small.{u} S›) Λ
  let E := colourFiber hM eq_oneLabelPosition
  have := isEquivalence_colourFiber hM eq_oneLabelPosition
  let a : mapHomotopyCategory ((truncation 2).map (Prestack.underlyingPullback φ)) ⊣ R' :=
    adj.homotopyCategoryAdjunction
  let : Preadditive ((truncation 2).obj (Prestack.QCoh (operationPrestack _ _ hA
      oneLabelOperation) : SSet.{u + 1})).HomotopyCategory :=
    hoPreadditive (isStableCategory_qcoh _)
  let L := mapHomotopyCategory ((truncation 2).map (Prestack.underlyingPullback φ)) ⋙ E
  let adj' : L ⊣ E.inv ⋙ R' := a.comp E.asEquivalence.toAdjunction
  have hb : ∀ u, (mapHomotopyCategory ((truncation 2).map (middleSheaves.fromChains k H V))).obj
      (HomotopyCategory.mk ((colourObjects hA eq_oneLabelPosition).app (op ⦋0⦌) u).1) =
        (L.obj (HomotopyCategory.mk u)).1 := fun u =>
    congrArg (HomotopyCategory.mk (V := (truncation 2).obj (middleSheaves k H V)))
      (fromChains_colourObjects hA hM u)
  have key := existsUnique_hom_summand adj' hi hl (l₀ := l₀) fun l hll c => by
    obtain ⟨u, rfl⟩ := HomotopyCategory.mk_surjective c
    have h := h₀ l hll (HomotopyCategory.mk
      ((colourObjects hA eq_oneLabelPosition).app (op ⦋0⦌) u).1)
    rw [hb u] at h
    exact h
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
  obtain ⟨u, rfl⟩ := exists_eq_colourObjects hA eq_oneLabelPosition (u := b) (by
    exact (congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
      (middleSheaves.fromChains_proj k H V) _) b)).symm.trans
        (IsHomLift.domain_eq (indexFunctor (middleSheaves.proj k H V)) (𝟙 (steps 1)) d))
  have h := key (HomotopyCategory.mk u)
  rw [← hb u] at h
  exact h d hd

end SatakeTheory

end
