import Canon.Lemmas.LanglandsStatement.Proofs.SpectralLocalisationDiagonals
import Canon.Lemmas.LanglandsStatement.Proofs.TuplesAdjointable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalStrata
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.StrataExtensions
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Parts of sheaves on diagonals

Let `B_{X^J}` be the spread prestack of a prestack `B` over the tuples of points of a curve `X`.
The restriction of a sheaf to the diagonal of a surjection `J → K` is exact for the t-structures
whose connective parts consist of the sheaves that are connective on all strata.  Its part of a
family of colours, a crystal on `X^K`, is the value of a functor with a left adjoint that keeps
connectivity on the strata.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_spreadDiagonal_equiv`: names of labels.
* `SatakeTheory.CoarseFunctor.exists_adjunction_spreadDiagonal`: push-forward from a diagonal.
* `SatakeTheory.CoarseFunctor.exact_spreadDiagonal`: restriction to a diagonal is exact.
* `SatakeTheory.CoarseFunctor.exists_adjunction_part`: the parts.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral Triangulated SatakeTheory.Tori
  MonoidalCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- Tensoring with a class comes from a functor that preserves small colimits. -/
theorem exists_tensorClass_eq_map {Y : Prestack k} (c : SheafClasses Y) :
    ∃ T : (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}), SSet.PreservesSmallColimits.{u} T ∧
      tensorClass c = StableHomotopy.map (isStableCategory_qcoh Y) (isStableCategory_qcoh Y) T := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  exact ⟨_, (preservesColimitsInEachVariable_qcoh_of_field hq Y (Operators.exists_tensorProduct
    (qcohMonoidal hq Y)).choose_spec).1 (exists_sheafClass_eq c).choose, rfl⟩

section Relabelling

variable (X : Over (Spec (CommRingCat.of k))) {B : Prestack k} {J K K' : Type u} [Fintype K]
  [Fintype K']

/-- Maps from families of colours to the restriction to a diagonal do not depend on the names of the
labels. -/
theorem subsingleton_hom_spreadDiagonal_equiv (e : K' ≃ K) (f : J → K') {v : K → SheafClasses B}
    {Z : qcohHo.obj (op (spreadPrestack X B J))} {N : qcohHo.obj (op (tuplesDeRham X K))}
    (h : Subsingleton ((spreadFunctor X (v ∘ e)).obj ((sheafPullback
      (tuplesDiagonal X e.symm)).obj N) ⟶ (sheafPullback (spreadDiagonal X B f)).obj Z)) :
    Subsingleton ((spreadFunctor X v).obj N ⟶
      (sheafPullback (spreadDiagonal X B (e ∘ f))).obj Z) := by
  classical
  let g := spreadDiagonal X B e.symm
  have h₁ : sheafPullback g ⋙ sheafPullback (spreadDiagonal X B e) = 𝟭 _ :=
    (sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback
      ((spreadDiagonal_comp X B e.symm e).symm.trans ((congrArg _ (funext e.apply_symm_apply)).trans
        (spreadDiagonal_id X B)))).trans (sheafPullback_id _))
  have : (sheafPullback g).Faithful := Functor.Faithful.of_comp_eq h₁
  have h₂ : sheafPullback (spreadDiagonal X B (e ∘ f)) ⋙ sheafPullback g =
      sheafPullback (spreadDiagonal X B f) :=
    (sheafPullback_comp _ _).symm.trans (congrArg sheafPullback
      ((spreadDiagonal_comp X B (e ∘ f) e.symm).symm.trans
        (congrArg _ (funext fun i => e.symm_apply_apply (f i)))))
  obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso
    (show g ≫ spreadProj X B K = spreadProj X B K' ≫ tuplesDiagonal X e.symm from
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        (isPullback_spreadDiagonal X B e.symm.surjective).w)) (spreadClass X v)
  have hc : pullbackClass g (spreadClass X v) = spreadClass X (v ∘ e) :=
    (pullbackClass_spreadDiagonal_spreadClass X e.symm v).trans (congrArg (spreadClass X)
      (funext fun c => by
        rw [show (Finset.univ.filter fun i => e.symm i = c) = {e c} by
          ext; simp [Equiv.symm_apply_eq], Finset.prod_singleton]
        rfl))
  rw [← h₂] at h
  rw [hc] at θ
  exact ⟨fun a b => (sheafPullback g).map_injective
    (((θ.app N).homFromEquiv.subsingleton_congr.2 h).elim _ _)⟩

end Relabelling

variable (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (B : Prestack k) {J K : Type u}
  [Finite J] [Nonempty J] [Finite K] {f : J → K}

/-- Restriction to a diagonal has a left adjoint. -/
theorem exists_adjunction_spreadDiagonal (hf : Function.Surjective f) :
    ∃ l : (QCoh (spreadPrestack X B K) : SSet.{u + 1}) ⟶
        (QCoh (spreadPrestack X B J) : SSet.{u + 1}), SSet.PreservesSmallColimits.{u} l ∧
      Nonempty (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _) l ⊣
        StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
          (underlyingPullback (spreadDiagonal X B f))) := by
  have : Nonempty K := ‹Nonempty J›.map f
  have hJ := (isStableCategory_qcoh (spreadPrestack X B J)).quasicategory
  have hK := (isStableCategory_qcoh (spreadPrestack X B K)).quasicategory
  let I : SurjectionIndex.{u} := ULift.up ⟨J⟩
  let I' : SurjectionIndex.{u} := ULift.up ⟨K⟩
  let φ : I ⟶ I' := ULift.up ⟨f, hf⟩
  obtain ⟨l, ⟨adj⟩⟩ := (isUniversallyLeftAdjointable_spreadDiagonal X B
    (fun f => isUniversallyLeftAdjointable_tuplesDiagonal X f)
      φ).exists_adjunction_underlyingPullback hK hJ
  exact ⟨l.hom, fun _ _ _ _ hc => adj.mapsToColimit hc, ⟨adj.homotopyCategoryAdjunction⟩⟩

variable {X B} in
omit [Finite K] in
/-- **Restriction to a diagonal is exact** for the t-structures by strata. -/
theorem exact_spreadDiagonal (hf : Function.Surjective f)
    {t : TStructure (StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J)))}
    {t' : TStructure (StableHomotopy (isStableCategory_qcoh (spreadPrestack X B K)))}
    (ht : ∀ Z, t.le 0 Z ↔ strataConnective (spreadProj X B J) Z)
    (ht' : ∀ Z, t'.le 0 Z ↔ strataConnective (spreadProj X B K) Z) :
    let D := StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
      (underlyingPullback (spreadDiagonal X B f))
    (∀ Z, t.le 0 Z → t'.le 0 (D.obj Z)) ∧ ∀ Z, t.ge 0 Z → t'.ge 0 (D.obj Z) := by
  have := Finite.of_surjective f hf
  have := Fintype.ofFinite J
  have hJ := isStableCategory_qcoh (spreadPrestack X B J)
  have hK := isStableCategory_qcoh (spreadPrestack X B K)
  obtain ⟨l, -, ⟨adj⟩⟩ := exists_adjunction_spreadDiagonal X B hf
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1} (hC := hJ) (hD := hK)
    (preservesSmallColimits_underlyingPullback_field (spreadDiagonal X B f))
  let D := StableHomotopy.map hJ hK (underlyingPullback (spreadDiagonal X B f))
  have h₁ (Z) (hZ : t.IsGE Z 1) : t'.IsGE (D.obj Z) 1 := by
    refine (t'.isGE_iff_orthogonal 0 1 rfl _).2 fun W g hW => ?_
    have h : t.IsLE ((StableHomotopy.map hK hJ l).obj W) 0 := ⟨(ht _).2 <|
      strataConnective_spreadProj_iff.2 fun L g hg => by
        have := Finite.of_surjective g hg
        exact connectiveHo_stratum_of_isUniversalArrowTo hf (adj.isUniversalArrowTo_unit W)
          (fun L _ h hh => strataConnective_spreadProj_iff.1 ((ht' W).1 hW.le) h hh) L g hg⟩
    exact (adj.homEquiv W Z).symm.injective ((t.zero _ 0 1).trans (t.zero _ 0 1).symm)
  refine ⟨fun Z hZ => (ht' _).2 (strataConnective.of_comp_tuplesDiagonal hf
    (((ht Z).1 hZ).pullback (spreadDiagonal X B f) (ObjectProperty.hom_ext _
      (Over.OverMorphism.ext (isPullback_spreadDiagonal X B hf).w)))), fun Z hZ => ?_⟩
  have : t.IsGE Z 0 := ⟨hZ⟩
  have : t'.IsGE ((shiftFunctor _ (-1 : ℤ) ⋙ D).obj Z) 1 := h₁ _ (t.isGE_shift Z 0 (-1) 1)
  have : t'.IsGE ((D.obj Z)⟦(-1 : ℤ)⟧) 1 := t'.isGE_of_iso ((D.commShiftIso (-1 : ℤ)).app Z) 1
  exact (t'.isGE_of_shift (D.obj Z) 0 (-1) 1).ge

variable {X B} in
/-- **The part of a sheaf on a diagonal of a family of colours** is a functor with a left adjoint,
which sends connective crystals to sheaves that are connective on all strata. -/
theorem exists_adjunction_part [SmoothOfRelativeDimension 1 X.hom] (hf : Function.Surjective f)
    {c : SheafClasses (spreadPrestack X B K)} (hc : c ∈ dualisableClasses _)
    (hc' : c ∈ connectiveClasses _)
    {S : qcohHo.obj (op (spreadPrestack X B K)) ⥤ qcohHo.obj (op (tuplesDeRham X K))}
    (adj : sheafPullback (spreadProj X B K) ⊣ S)
    (hS : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) S) :
    ∃ (F : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X K)) ⥤
        StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J)))
      (G : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J)) ⥤
        StableHomotopy (isStableCategory_qcoh (tuplesDeRham X K))) (_ : F ⊣ G)
      (_ : G.CommShift ℤ), G.IsTriangulated ∧
        (∀ I : Type u, PreservesColimitsOfShape (Discrete I) G) ∧
        (∀ N, connectiveHo _ N → strataConnective (spreadProj X B J) (F.obj N)) ∧
        ∀ N Z, Subsingleton (N ⟶ G.obj Z) ↔
          Subsingleton ((sheafPullback (spreadProj X B K) ⋙ tensorClass c).obj N ⟶
            (sheafPullback (spreadDiagonal X B f)).obj Z) := by
  obtain ⟨T, hT, eT⟩ := exists_tensorClass_eq_map c
  obtain ⟨c', ⟨adjT⟩⟩ := exists_adjunction_tensorClass hc
  obtain ⟨l, hl, ⟨adjD⟩⟩ := exists_adjunction_spreadDiagonal X B hf
  let P := underlyingPullback (spreadProj X B K)
  have hP : SSet.PreservesSmallColimits.{u} P := preservesSmallColimits_underlyingPullback_field _
  have hE := isStableCategory_qcoh (tuplesDeRham X K)
  have hC := isStableCategory_qcoh (spreadPrestack X B J)
  obtain ⟨i, hi⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1} (hC := hE) (hD := hC)
    (PresentableObj.preservesSmallColimits_comp hP
      (PresentableObj.preservesSmallColimits_comp hT hl))
  let D := underlyingPullback (spreadDiagonal X B f)
  have hD : SSet.PreservesSmallColimits.{u} D := preservesSmallColimits_underlyingPullback_field _
  let F : StableHomotopy hE ⥤ StableHomotopy hC := StableHomotopy.map hE hC (P ≫ T ≫ l)
  let G : StableHomotopy hC ⥤ StableHomotopy hE :=
    sheafPullback (spreadDiagonal X B f) ⋙ tensorClass c' ⋙ S
  have hK := isStableCategory_qcoh (spreadPrestack X B K)
  have e : (sheafPullback (spreadProj X B K) ⋙ tensorClass c) ⋙ StableHomotopy.map hK hC l = F := by
    rw [eT]
    exact ((StableHomotopy.map_comp (hD := hK) P (T ≫ l)).trans
      (congrArg (StableHomotopy.map hE hK P ⋙ ·) (StableHomotopy.map_comp (hD := hK) T l))).symm
  let a : F ⊣ G := ((adj.comp adjT).comp adjD).ofNatIsoLeft (eqToIso e)
  let _ := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  have := hS
  have := preservesCoproducts_tensorClass c'
  refine ⟨F, G, a, inferInstance, a.isTriangulated_rightAdjoint, fun I => ?_, fun N hN => ?_,
    fun N Z => ?_⟩
  · have := hC.quasicategory
    have := hK.quasicategory
    have : PreservesColimitsOfShape (Discrete I) (sheafPullback (spreadDiagonal X B f)) :=
      DiscreteDiagram.preservesCoproducts.{u, u + 1} _ (isCocomplete_qcoh _)
        (fun S _ => (preservesSmallColimits_iff _).1 hD _ fun _ => ‹Small.{u} S›) I
    exact inferInstanceAs (PreservesColimitsOfShape (Discrete I)
      (sheafPullback (spreadDiagonal X B f) ⋙ tensorClass c' ⋙ S))
  · have h₀ : connectiveHo _ ((sheafPullback (spreadProj X B K) ⋙ tensorClass c).obj N) :=
      connectiveHo_tensorClass hc' (connectiveHo_pullback _ hN)
    have := Fintype.ofFinite J
    refine (congrArg (fun F : StableHomotopy hE ⥤ StableHomotopy hC =>
      strataConnective (spreadProj X B J) (F.obj N)) e).mp
        (strataConnective_spreadProj_iff.2 fun L g hg => ?_)
    have := Finite.of_surjective g hg
    exact connectiveHo_stratum_of_isUniversalArrowTo hf (adjD.isUniversalArrowTo_unit _)
      (fun _ _ _ _ => connectiveHo_pullback _ h₀) L g hg
  · exact ((adj.comp adjT).homEquiv N _).symm.subsingleton_congr

end SatakeTheory.CoarseFunctor

end
