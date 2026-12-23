import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValuesAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsValues
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection

/-!
# Langlands functors and representations at a point

Let a colour be given by a sheaf on the classifying stack.  Its values at a point of the curve are a
functor from the half-twisted crystals on the stack of bundles to themselves.  A Langlands functor
carries it to the tensor product with the value of the sheaf at local systems at this point.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_map_actionAtPoint_iso`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet ClassicalLanglands LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Equal classes of values of functors give isomorphic objects. -/
theorem nonempty_map_map_iso_tensorClass {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {C : SSet.{u + 1}} (hC : IsStableCategory C) {c : C ⟶ QCoh Y} {Φ : C ⟶ C}
    {w : SheafClasses Y} {F : C _⦋0⦌}
    (h : sheafClass (c.app _ (Φ.app _ F)) = w * sheafClass (c.app _ F)) :
    Nonempty ((StableHomotopy.map hC (isStableCategory_qcoh Y) c).obj
        ((StableHomotopy.map hC hC Φ).obj (hoObj F)) ≅
      (tensorClass w).obj ((StableHomotopy.map hC (isStableCategory_qcoh Y) c).obj (hoObj F))) := by
  obtain ⟨i⟩ := nonempty_tensorClass_obj_iso (h.trans (mul_comm _ _))
  exact ⟨i.symm⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Langlands functors and representations at a point.** -/
theorem exists_map_actionAtPoint_iso (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P Pd η S) {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : HasLanglandsLaws η S coeff c) :
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ),
      ∀ {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
        {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
          (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))},
        IsColourValue hS.1 hG' b → ∀ {p : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
        {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)},
        deRhamMap (withConstant p (squareRootGerbe L)) ≫
          Tori.tuplePart (squareRootGerbe L) (Labels.{u} 0) = toPoint _ ≫ z →
        ∀ {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
          {w : SheafClasses BG}, sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) w →
          ∀ F : StableHomotopy (isStableCategory_halfTwisted L), Nonempty
            ((StableHomotopy.map (isStableCategory_halfTwisted L)
                (isStableCategory_qcoh (localSystems X BG)) c).obj ((StableHomotopy.map
                  (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
                    (actionAtPoint b p O)).obj F) ≅
              (tensorClass (pullbackClass (evaluationAt (z ≫ entryPoint X ⟨0⟩) BG) w)).obj
                ((StableHomotopy.map (isStableCategory_halfTwisted L)
                  (isStableCategory_qcoh (localSystems X BG)) c).obj F)) := by
  obtain ⟨χ, hχ, h⟩ := exists_sheafClass_map_value hG hGd hη hS hc
  refine ⟨χ, hχ, fun {hG' b} hb {p z} hz {O w} hO F => ?_⟩
  let A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌ := F.as.as
  have e : sheafClass ((actionAtPoint b p O).app _ A).1 =
      pullbackClass (deRhamMap (withConstant p (squareRootGerbe L)))
        (sheafClass (b.app _ (O, A)).1) := by
    rw [pullbackClass_sheafClass]
    exact congrArg (fun o => sheafClass ((atConstant L p).app _ (b.app _ (o, A))).1)
      (InfinityCat.const_app_zero O A)
  have hs : deRhamMap (withConstant p (squareRootGerbe L)) ≫ bundlePart X _ _ = 𝟙 _ :=
    LanglandsTheory.deRhamMap_comp_eq (withConstant p _) (ClassicalPrestack.fiberProductFst _ _)
  have h' := h hb hs hz e
  rw [hO, pullbackClass_atPoint_entryValue] at h'
  exact nonempty_map_map_iso_tensorClass _ h'

end SatakeTheory.CoarseFunctor

end
