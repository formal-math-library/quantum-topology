import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.TensorColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationAdjoint

/-!
# The right adjoint of the tensor product with a fixed colour

Sheaves on the spread prestack of the classifying stack of a connected reductive group have compact
generators.  So the exterior product with a fixed sheaf has a right adjoint, and the tensor product
with a fixed colour has one over all sets of labels.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.6.

## Main results

* `SatakeTheory.CoarseFunctor.HasCompactGenerators.exists_adjunction`: right adjoints out of compactly
  generated categories.
* `SatakeTheory.CoarseFunctor.exists_adjunction_tensorSheaf`: the right adjoint of the tensor product
  of a pullback with a fixed sheaf.
* `SatakeTheory.CoarseFunctor.exists_adjunction_isTensorWithColour`: that of the tensor product with a
  fixed colour.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet LanglandsTheory
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel)

noncomputable section

namespace SatakeTheory

namespace CoarseFunctor

/-- **A functor that preserves small colimits has a right adjoint** if its source has compact
generators. -/
theorem HasCompactGenerators.exists_adjunction [UnivLE.{w, u}] {C D : SSet.QCat.{u}}
    {hC : IsStableCategory C.obj} (h : HasCompactGenerators.{w} (StableHomotopy hC))
    (hcC : SSet.IsCocomplete.{w} C.obj) {hD : IsStableCategory D.obj}
    (hD' : LocallySmall.{w} (StableHomotopy hD)) (F : C ⟶ D)
    (hF : SSet.PreservesSmallColimits.{w} F.hom) :
    ∃ G : D ⟶ C, Nonempty (InfinityCat.Adjunction F G) := by
  have := C.property
  have := D.property
  have := h.1
  obtain ⟨ι, G, hG, hdet⟩ := h.2
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hC) hcC
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hC) (hD := hD) hcC hF
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hD) hF
  have hL : (StableHomotopy.map hC hD F.hom).IsLeftAdjoint :=
    Triangulated.isLeftAdjoint_of_compact_generators G hG hdet
  have : (Truncated.mapHomotopyCategory ((truncation 2).map F.hom)).IsLeftAdjoint := hL
  have hF' := (preservesSmallColimits_iff F.hom).1 hF
  exact exists_adjunction_of_isLeftAdjoint F
    (fun n => hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance)
    fun n => hF' _ fun _ => inferInstance

section Spread

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {W : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ W.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
  (hL : Prestack.IsPerfectArtinStack (localSystems X W))

include hη hH hL

/-- **The tensor product of a pullback with a fixed sheaf** has a right adjoint. -/
theorem exists_adjunction_tensorSheaf {J K : Type u} [Fintype J] [Nonempty J] [Fintype K]
    [Nonempty K] (f : spreadPrestack X W K ⟶ spreadPrestack X W J)
    (B : (Prestack.QCoh (spreadPrestack X W K) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (N : (⟨_, (isStableCategory_qcoh (spreadPrestack X W J)).quasicategory⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨_, (isStableCategory_qcoh (spreadPrestack X W K)).quasicategory⟩) (G : _ ⟶ _),
      IsTensorOfSheaves ![Prestack.underlyingPullback f, SSet.const B] N.hom ∧
        Nonempty (InfinityCat.Adjunction N G) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have h (K : Type u) [Fintype K] [Nonempty K] :=
    (hasCompactGenerators_spread hm hη hH hL (J := K)).of_colours
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hm (spreadPrestack X W K))
  have hN := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_underlyingPullback_field f)
      ((preservesColimitsInEachVariable_qcoh_of_field hm _ hT).1 B)
  obtain ⟨G, hG⟩ := (h J).exists_adjunction
    (C := ⟨_, (isStableCategory_qcoh (spreadPrestack X W J)).quasicategory⟩)
    (D := ⟨_, (isStableCategory_qcoh (spreadPrestack X W K)).quasicategory⟩)
    (isCocomplete_qcoh _) (h K).1 (ObjectProperty.homMk _) hN
  refine ⟨_, G, ?_, hG⟩
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT (P := underlyingPullback f)
    (Q := SSet.const B) (areNaturallyEquivalent_refl _)
  exact ht.isTensorOfSheaves

open NewLabels in
/-- **The tensor product with a fixed colour has a right adjoint** over the sets of labels. -/
theorem exists_adjunction_isTensorWithColour {Q : NewLabels.{u + 1} 0}
    {B : (QCoh (spreadPrestack X W (Labels.{u} Q.card)) : SSet.{u + 1}) _⦋0⦌} {v T}
    (h : IsTensorWithColour (representationFamily.proj X W) (Q := Q)
      ((fromSpreadSheaves X W Q.card).app _ B) v T) :
    ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _) (G : (⟨_, h₂⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h₁⟩)
      (adj : InfinityCat.Adjunction (ObjectProperty.homMk T) G),
        adj.IsOver (pullback.snd _ _) (pullback.snd _ _) := by
  have hr := isCoCartesianFibration_representationFamily X W
  have hM := hr.of_isPullback (IsPullback.of_hasPullback _ (nerveMap colour.{u + 1}))
  have hN := hr.of_isPullback (IsPullback.of_hasPullback _
    (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour)))
  have := hM.1
  have := hN.1
  have h₁ := quasicategory_of_innerFibration (pullback.snd (representationFamily.proj X W)
    (nerveMap colour.{u + 1}))
  have h₂ := quasicategory_of_innerFibration (pullback.snd (representationFamily.proj X W)
    (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour)))
  obtain ⟨G, adj, hadj⟩ := exists_adjunction_isOver_of_fibres (M := ⟨_, h₁⟩) (N := ⟨_, h₂⟩)
    (r := pullback.snd _ _) (ρ := 𝟙 _) (ObjectProperty.homMk T) (Category.comp_id _) h.comp_snd
    (h.comp_snd ▸ isIsofibration_of_isCoCartesianFibration hM) hM hN
    (fun e he => h.isCoCartesianEdge_app hr (splitsFibre_keepColour X W) he) fun s => by
      obtain ⟨J, rfl⟩ := nerveEquiv.symm.surjective s
      obtain ⟨E, hE, hE'⟩ := exists_coloursOver_of_spreadSheaves X W colour (d := J) rfl
      obtain ⟨F, hF, hF'⟩ := exists_coloursOver_of_spreadSheaves X W
        (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour) (d := J) rfl
      obtain ⟨N, G, hN, ⟨a⟩⟩ := exists_adjunction_tensorSheaf hη hH hL
        (spreadDiagonal X W fun i : Labels.{u} J.card =>
          (ULift.up (leftLabel J.card Q.card i.down) : Labels.{u} (J.card + Q.card + 1)))
        ((underlyingPullback (spreadDiagonal X W fun i : Labels.{u} Q.card =>
          (ULift.up (rightLabel J.card Q.card i.down) : Labels.{u} (J.card + Q.card + 1)))).app _ B)
      obtain ⟨G', ⟨a'⟩⟩ := exists_rightAdjoint_of_square (C := ⟨_, hE.2.1⟩) (D := ⟨_, hF.2.1⟩)
        (g := ObjectProperty.homMk (InfinityCat.fibreMap T h.comp_snd _)) hE hF
          (h.areNaturallyEquivalent_sheaves hE' hF' hN) a
      refine ⟨hE.2.1, hF.2.1, G', a', fun y => isInvertibleEdge_of_edge_eq (f := Edge.id _)
        (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp _ _) _)
          _).symm) (isInvertibleEdge_id (nerveEquiv.symm J))⟩
      exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve (NewLabels.{u + 1} 0)).map θ.op
        (nerveEquiv.symm J)) (Subsingleton.elim _ _)
  exact ⟨h₁, h₂, G, adj, h.comp_snd ▸ hadj⟩

end Spread

end CoarseFunctor

end SatakeTheory

end
