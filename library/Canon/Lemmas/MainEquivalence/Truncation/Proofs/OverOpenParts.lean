import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.OpenPushforward
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunPresentable
import Canon.Lemmas.MainEquivalence.Crystals.OpenParts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.OpenPush

/-!
# Crystals over open parts

No crystals live over a part of a prestack without points over fields.  Over an open part of a
prestack whose points over reduced algebras come from points over algebras of finite type, crystals
on the prestack of points with an element of a functor extend.  The gerbes of square roots of lines
on the stack of bundles are such prestacks.

## Main results

* `SatakeTheory.MainEquivalence.zeroOver_of_forall_isField`: parts without points over fields.
* `SatakeTheory.MainEquivalence.exists_rightAdjoint_elementsPrestack`: extension of crystals.
* `SatakeTheory.MainEquivalence.exists_finiteType_squareRootGerbe`: points over reduced algebras.
-/

universe u

open AlgebraicGeometry CategoryTheory SSet InfinityCat ClassicalLanglands DerivedGeometry
  DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh valueTuple valueTuple_eq_pointValue)
open LanglandsStatement
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- **No crystals live over a part without points over fields.** -/
theorem zeroOver_of_forall_isField {U : ObjectProperty X.obj}
    (hU : ∀ {a b : X.obj}, (a ⟶ b) → U a → U b) (h : ∀ x, IsField (X.p.obj x) → ¬ U x)
    (N : StableHomotopy (isStableCategory_qcoh X.deRham)) : ZeroOver {a | U a} N := by
  intro y hy n a
  have h₀ : Subsingleton (X.p.obj (classicalPointAt y)) := by
    by_contra hn
    have := not_subsingleton_iff_nontrivial.1 hn
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (X.p.obj (classicalPointAt y))
    obtain ⟨b, φ, e, -⟩ := X.exists_lift_iso (classicalPointAt y)
      (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m) : _ ⟶ CommAlgCat.of k (_ ⧸ m))
    exact h b ((CommAlgCat.algEquivOfIso e).symm.toMulEquiv.isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm)) (hU φ hy)
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((Prestack.dgPoints.algebra (deRham X)).app _ y)
  rw [obj_classicalPointAt hR.symm] at h₀
  have := @LanglandsTheory.homologyVanishes_of_subsingleton_reducedComponents k _ _ R h₀
  have e := valueTuple_eq_pointValue hR.symm N.as.as
  exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n) e).mpr
    (fun a => this _ n) a

/-- **Crystals extend from the part over an open part**: for points with an element of a functor,
restriction to those over an open part has a fully faithful right adjoint. -/
theorem exists_rightAdjoint_elementsPrestack {U : ObjectProperty X.obj} (hU : X.IsOpenPart U)
    (hX : ∀ a : X.obj, IsReduced (X.p.obj a) →
      ∃ x : X.obj, Algebra.FiniteType k (X.p.obj x) ∧ Nonempty (x ⟶ a)) (F : X.obj ⥤ Type u)
    (h : ∀ {a b : (elementsPrestack X F).obj}, (a ⟶ b) → U ((elementsProj X F).obj a) →
      U ((elementsProj X F).obj b)) :
    ∃ (ρ : StableHomotopy (isStableCategory_qcoh (restrictPoints (elementsPrestack X F)
          (fun a => U ((elementsProj X F).obj a)) h).deRham) ⥤
        StableHomotopy (isStableCategory_qcoh (elementsPrestack X F).deRham))
      (_ : StableHomotopy.map _ _ (Prestack.underlyingPullback (deRhamMap
        (restrictPointsι (elementsPrestack X F) _ h))) ⊣ ρ), ρ.Full ∧ ρ.Faithful := by
  have := mono_dgPointsMap_restrictPointsι (X := elementsPrestack X F)
    (fun a => U ((elementsProj X F).obj a)) h
  have hc := hU.cutOut hX
  refine exists_rightAdjoint_of_cutOut (restrictPointsι (elementsPrestack X F) _ h)
    (S := (elementsProj X F).obj ⁻¹' avoiding X {a | U a}) (O := {a | U ((elementsProj X F).obj a)})
    (fun a ha => ?_) (range_dgPointsMap_restrictPointsι (X := elementsPrestack X F) _ h)
  obtain ⟨t, ht⟩ := hc ((elementsProj X F).obj a) ha
  exact ⟨t, fun b φ hb => ht _ ((elementsProj X F).map φ) hb⟩

/-- **Points of the gerbe of square roots over reduced algebras** come from points over algebras of
finite type. -/
theorem exists_finiteType_squareRootGerbe {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
    {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
    (L : StackLine (bunStack C ((Spec (.of H)).asOver (Spec (.of k)))))
    (a : (squareRootGerbe L).obj) :
    ∃ x : (squareRootGerbe L).obj, Algebra.FiniteType k ((squareRootGerbe L).p.obj x) ∧
      Nonempty (x ⟶ a) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨x, φ, hx, -⟩ := SquareRootPoint.exists_descended (L := L) a
    (BunG.exists_descend_bunStack C hG a.point)
  exact ⟨x, hx, ⟨φ⟩⟩

end SatakeTheory.MainEquivalence
