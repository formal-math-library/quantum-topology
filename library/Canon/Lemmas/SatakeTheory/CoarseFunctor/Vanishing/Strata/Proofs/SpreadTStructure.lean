import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.CoveredTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.StrataDetection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.TupleSeparation

/-!
# The t-structure by strata

Let `B` be a stack whose invariants split off and whose sheaves split into weights, as the
classifying stack of a reductive group, and `X` a smooth proper curve.  The sheaves on the spread
prestack `B_{X^J}` that are connective on all strata of the tuples of points are the connective part
of a t-structure.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tStructure_strata`: the statement.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral Triangulated SatakeTheory.Tori
  MonoidalCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A class of objects that is cut out by functors to groups that preserve coproducts is closed
under coproducts. -/
theorem isClosedUnderColimitsOfShape_of_isZero {C I K : Type*} [Category* C]
    {F : I → C ⥤ AddCommGrpCat} [∀ i, PreservesColimitsOfShape (Discrete K) (F i)]
    {P : ObjectProperty C} (hP : ∀ X, P X ↔ ∀ i, IsZero ((F i).obj X)) :
    P.IsClosedUnderColimitsOfShape (Discrete K) :=
  ⟨fun _ ⟨p⟩ => (hP _).2 fun i => (IsZero.iff_id_eq_zero _).2
    ((isColimitOfPreserves (F i) p.isColimit).hom_ext fun j =>
      ((hP _).1 (p.prop_diag_obj j) i).eq_of_src _ _)⟩

/-- There is one morphism from an object in degrees at most zero to one in degrees at least one. -/
theorem subsingleton_hom {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C) {M N : C}
    (hM : t.le 0 M) (hN : t.ge 1 N) : Subsingleton (M ⟶ N) :=
  ⟨fun f g => (t.zero' f hM hN).trans (t.zero' g hM hN).symm⟩

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {J : Type u} [Finite J] [Nonempty J]

/-- **The t-structure by strata** on sheaves with tuples of points: its connective part consists of
the sheaves that are connective on all strata, and the other half is read on the diagonals. -/
theorem exists_tStructure_strata (hB : IsDerivedStack B.obj) (hI : SplitsInvariants B)
    (w : point k ⟶ localSystems X B) {L : Type u} {c : L → SheafClasses B} {l₀ : L} (h₀ : c l₀ = 1)
    (hc : HasWeights B c) (hc₀ : ∀ l, c l ∈ connectiveClasses B) (hc' : ∀ l, c l ∈ codualClasses B)
    (hp : ∀ (K : Type u) [Finite K] [Nonempty K], ∃ S, Nonempty
      (sheafPullback (spreadProj X B K) ⊣ S) ∧ ∀ I : Type u,
        PreservesColimitsOfShape (Discrete I) S) :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J))),
      (∀ Z, t.le 0 Z ↔ strataConnective (spreadProj X B J) Z) ∧
      (∀ Z, t.ge 1 Z ↔ ∀ (K : Type u) [Finite K] (f : J → K), Function.Surjective f →
        IsOrthogonalToConnective ((sheafPullback (spreadDiagonal X B f)).obj Z)) ∧
      (t.ge 0).IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ)) ∧
      ∀ Z, (∀ d, t.ge d Z) → IsZero Z := by
  have := fun r : Setoid J => Fintype.ofFinite (Quotient r)
  have := fun r : Setoid J => (inferInstance : Nonempty J).map (Quotient.mk r)
  have := Fintype.ofFinite J
  have hC := isStableCategory_qcoh (spreadPrestack X B J)
  have := hC.quasicategory
  have : HasCoproducts.{u} (StableHomotopy hC) := DiscreteDiagram.hasCoproducts.{u, u + 1}
    (C := (QCoh (spreadPrestack X B J) : SSet.{u + 1})) (isCocomplete_qcoh _)
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  choose t T h ht hg hh using fun r : Setoid J => exists_tStructure_tuples X (Quotient r)
  choose S a hS using fun r : Setoid J => hp (Quotient r)
  have hv (r : Setoid J) (m : Quotient r → L) :
      spreadClass X (c ∘ m) ∈ dualisableClasses (spreadPrestack X B (Quotient r)) :=
    spreadClass_mem_dualisableClasses X fun i => by
      obtain ⟨o, o', h, -, e⟩ := hc' (m i)
      exact ⟨o, o', h, e⟩
  have hv' (r : Setoid J) (m : Quotient r → L) :
      spreadClass X (c ∘ m) ∈ connectiveClasses (spreadPrestack X B (Quotient r)) :=
    Submonoid.prod_mem _ fun i _ => pullbackClass_mem_connectiveClasses _ (hc₀ (m i))
  let I := Σ r : Setoid J, (Quotient r → L)
  choose F G b s hG hG' hF hZ using fun i : I => exists_adjunction_part (f := Quotient.mk i.1)
    Quotient.mk_surjective (hv i.1 i.2) (hv' i.1 i.2) (a i.1).some (hS i.1)
  have := fun (i : I) j => (hh i.1 j).1
  have := fun (i : I) j => (hh i.1 j).2
  have := hG
  have := fun i => hG' i (ULift.{u} ℕ)
  have hzero (Z : qcohHo.obj (op (spreadPrestack X B J)))
      (hZ₁ : strataConnective (spreadProj X B J) Z) (hZ₂ : ∀ i : I, (t i.1).ge 1 ((G i).obj Z)) :
      IsZero Z := by
    have h₁ (K : Type u) [Finite K] (f : J → K) (hf : Function.Surjective f) :=
      strataConnective_spreadProj_iff.1 hZ₁ f hf
    refine isZero_of_connective_strata X hB hI w hc hc' h₁ fun K _ f hf l N hN => ?_
    let e := Setoid.quotientKerEquivOfSurjective f hf
    let i : I := ⟨Setoid.ker f, l ∘ e⟩
    exact subsingleton_hom_spreadDiagonal_equiv X e (Quotient.mk (Setoid.ker f)) ((hZ i _ Z).1
      (subsingleton_hom (t i.1) ((ht i.1 _).2 (connectiveHo_pullback _ hN)) (hZ₂ i)))
  let A : ObjectProperty (StableHomotopy hC) := strataConnective (spreadProj X B J)
  have hA (Z : StableHomotopy hC) (hZ : A Z) : A (Z⟦(1 : ℤ)⟧) := strataConnective_shift hZ
  have hL (i : I) (N) (hN : (t i.1).le 0 N) : A ((F i).obj N) := hF i N ((ht i.1 N).1 hN)
  have : A.IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_strataConnective
  have : A.IsTriangulatedClosed₂ := isTriangulatedClosed₂_strataConnective
  have : ∀ K : Type u, A.IsClosedUnderColimitsOfShape (Discrete K) :=
    isClosedUnderColimitsOfShape_strataConnective
  obtain ⟨t', ht', hg'⟩ := exists_tStructure_of_adjunctions.{u} (fun i : I => t i.1) b
    (h := fun i => h i.1) (fun i => hg i.1) (A := A) hA hL hzero
  refine ⟨t', ht', fun Z => ⟨fun h₁ K _ f hf N hN => ?_, fun h₁ => (hg' Z).2 fun i => ?_⟩, ?_,
    fun Z h₁ => ?_⟩
  · obtain ⟨l, -, ⟨adj⟩⟩ := exists_adjunction_spreadDiagonal X B hf
    have h₂ : t'.le 0 ((StableHomotopy.map (isStableCategory_qcoh _) hC l).obj N) :=
      (ht' _).2 <| strataConnective_spreadProj_iff.2 fun L g hg => by
        have := Finite.of_surjective g hg
        exact connectiveHo_stratum_of_isUniversalArrowTo hf (adj.isUniversalArrowTo_unit N)
          (fun _ _ _ _ => connectiveHo_pullback _ hN) L g hg
    exact (adj.homEquiv N Z).subsingleton_congr.1 (subsingleton_hom t' h₂ h₁)
  · refine (((t i.1).isGE_iff_orthogonal 0 1 rfl _).2 fun N x hN => ?_).ge
    have := (hZ i N Z).2 (h₁ (Quotient i.1) (Quotient.mk i.1) Quotient.mk_surjective _
      (connectiveHo_tensorClass (hv' i.1 i.2) (connectiveHo_pullback _ ((ht i.1 N).1 hN.le))))
    exact Subsingleton.elim _ _
  · have h₁ : (t'.ge 1).IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ)) :=
      isClosedUnderColimitsOfShape_of_isZero (F := fun p : Σ i : I, T i.1 => G p.1 ⋙ h p.1.1 p.2)
        fun Z => (hg' Z).trans ⟨fun H p => (hg p.1.1 _).1 (H p.1) p.2,
          fun H i => (hg i.1 _).2 fun j => H ⟨i, j⟩⟩
    rw [← t'.shift_ge (-1) 1 0 (by lia)]
    exact inferInstanceAs
      (((t'.ge 1).inverseImage (shiftFunctor _ (-1))).IsClosedUnderColimitsOfShape _)
  · have h₂ (i : I) : IsZero ((G i).obj Z) :=
      isZero_tuples_of_forall_shift X (Quotient i.1) fun n N hN => by
        have h₂ : (t i.1).ge 1 ((shiftFunctor _ n ⋙ G i).obj Z) :=
          (hg' _).1 (t'.ge_shift (n + 1) n 1 rfl Z (h₁ _)) i
        exact subsingleton_hom (t i.1) ((ht i.1 N).2 hN)
          (((t i.1).ge 1).prop_of_iso (((G i).commShiftIso n).app Z) h₂)
    refine isZero_of_distinctFunctor X (c := c) h₀
      (fun K _ G' => isZero_of_distinctWeights X hB hc) fun l N => ?_
    let e := Setoid.quotientKerEquivOfSurjective (id : J → J) Function.surjective_id
    let i : I := ⟨Setoid.ker id, l ∘ e⟩
    have h₃ := subsingleton_hom_spreadDiagonal_equiv X e (Quotient.mk (Setoid.ker id)) (v := c ∘ l)
      (Z := Z) (N := N) ((hZ i _ Z).1 ⟨(h₂ i).eq_of_tgt⟩)
    have e' : sheafPullback (spreadDiagonal X B (e ∘ Quotient.mk (Setoid.ker id))) = 𝟭 _ :=
      (congrArg sheafPullback (spreadDiagonal_id X B)).trans (sheafPullback_id _)
    exact (congrArg (fun F : _ ⥤ _ => Subsingleton (_ ⟶ F.obj Z)) e').mp h₃

end SatakeTheory.CoarseFunctor

end
