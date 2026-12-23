import Canon.Lemmas.MainEquivalence.TStructure.Degrees
import Canon.Lemmas.MainEquivalence.TStructure.LeftExact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LocalSystemsBound

/-!
# Functors to sheaves on local systems that are left exact up to a shift

Let `c` be a functor with a left adjoint to the sheaves on the stack of local systems, which carries
functors `Φ` to the products with the values of representations at the points of the curve.  If it
kills the part of negative degrees of `Φ F` for all `F` of degrees at least zero, then it is left
exact up to one shift, and its left adjoint is right exact up to this shift.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Theorem 2.1.2.

## Main results

* `SatakeTheory.MainEquivalence.exists_bound_of_truncLT`
-/

universe u

open CategoryTheory Limits Simplicial AlgebraicGeometry SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
  ClassicalLanglands SatakeTheory.Tori SatakeTheory.CoarseFunctor Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Functors that are left exact up to one shift.**  Let `c` have a left adjoint and carry the
functors `Φ x` to the products with the values of representations at `x`, and let it kill the part
of negative degrees of `Φ x F` for every `F` of degrees at least zero.  Then `c` lowers degrees by a
bounded number, and its left adjoint raises them by at most this number. -/
theorem exists_bound_of_truncLT (hG : HopfAlgebra.IsReductive k (A := H))
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG))
    {C : SSet.{u + 1}} {hC : IsStableCategory C} (hCc : SSet.IsCocomplete.{u} C)
    {c : C ⟶ QCoh (localSystems X BG)} (hc : SSet.PreservesSmallColimits.{u} c)
    [hr : (StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c).IsRightAdjoint]
    {t : TStructure (StableHomotopy hC)} (ht : ∀ A, factorsFiniteSums.{u} _ A → ∃ n, t.IsLE A n)
    [(t.ge 0).IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ))]
    {J : (Prestack.point k ⟶ schemeDeRham X) → Type*}
    {Φ : ∀ x, J x → StableHomotopy hC ⥤ StableHomotopy hC}
    (hΦ : ∀ x j F, t.ge 0 F → IsZero
      ((StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c).obj
        ((t.truncLT 0).obj ((Φ x j).obj F))))
    (h : ∀ F (x) (V : FDComod.{u, u} k H) (w : SheafClasses BG),
      IsRepresentationClass η (degreeZero V) w → ∃ j, Nonempty
        ((StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c).obj ((Φ x j).obj F) ≅
          (tensorClass (pullbackClass (evaluationAt x BG) w)).obj
            ((StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c).obj F))) :
    ∃ n : ℤ, (∀ F, t.ge 0 F →
        T.ge (-n) ((StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c).obj F)) ∧
      ∀ E, T.le 0 E → t.le n
        ((StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c).leftAdjoint.obj
          E) := by
  let R := StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c
  let adj := CategoryTheory.Adjunction.ofIsRightAdjoint R
  have := hC.quasicategory
  have : Quasicategory (QCoh (localSystems X BG) : SSet.{u + 1}) :=
    (isStableCategory_qcoh (localSystems X BG)).quasicategory
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  let : R.leftAdjoint.CommShift ℤ := adj.leftAdjointCommShift ℤ
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hC) hCc
  have := FurtherTheory.StableHomotopy.hasCoproducts
    (hC := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_qcoh _)
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _ hCc fun S hS =>
      (preservesSmallColimits_iff _).1 hc _ fun _ => hS
  obtain ⟨n, hn⟩ := T.exists_forall_ge (F := R) (P := t.ge 0) fun F hF => by
    refine (isEventuallyCoconnective_iff hT).1
      (isEventuallyCoconnective_of_evaluations hG hη fun x K hK => ?_)
    obtain ⟨b, hb⟩ := ht (R.leftAdjoint.obj K) (Triangulated.factorsFiniteSums_obj adj hK)
    refine ⟨b, fun V w hw i hi => ?_⟩
    obtain ⟨j, ⟨e⟩⟩ := h F x V w hw
    have hz (f : (R.leftAdjoint.obj K)⟦i⟧ ⟶ (Φ x j).obj F) : f = 0 := by
      have : t.IsLE ((R.leftAdjoint.obj K)⟦i⟧) (-1) :=
        have := t.isLE_shift (R.leftAdjoint.obj K) b i (b - i) (by lia)
        t.isLE_of_le _ (b - i) (-1) (by lia)
      have : Subsingleton ((R.leftAdjoint.obj K)⟦i⟧ ⟶ (t.truncLT 0).obj ((Φ x j).obj F)) :=
        ((((R.leftAdjoint.commShiftIso i).app K).homFromEquiv.symm.trans
          (adj.homEquiv _ _)).subsingleton_congr).2 ⟨(hΦ x j F hF).eq_of_tgt⟩
      rw [← t.liftTruncLT_ι f (-1) 0 rfl, Subsingleton.elim (t.liftTruncLT f (-1) 0 rfl) 0,
        zero_comp]
    have : Subsingleton ((R.leftAdjoint.obj K)⟦i⟧ ⟶ (Φ x j).obj F) :=
      ⟨fun f g => (hz f).trans (hz g).symm⟩
    exact (((((R.leftAdjoint.commShiftIso i).app K).homFromEquiv (Z := (Φ x j).obj F)).symm.trans
      (adj.homEquiv _ _)).trans e.homToEquiv).subsingleton_congr.1 this
  have hn' : ∀ F, t.ge 0 F → T.ge (-(-n)) (R.obj F) := by simpa using hn
  exact ⟨-n, hn', fun E hE => by simpa using TStructure.le_leftAdjoint T t adj hn' hE⟩

end SatakeTheory.MainEquivalence

end
