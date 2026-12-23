import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UnitKernelMaps

/-!
# Endomorphisms of the unit kernel

The unit kernel lives on the trivial modifications, where it is the structure sheaf.  So its
endomorphisms are functions on bundles with roots and points, which are locally constant.

## Main result

* `MainEquivalence.IsActionKernelClass.exists_algEquiv_end`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands SSet LanglandsStatement DerivedGeometry
  SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh sheafClass)

noncomputable section

namespace MainEquivalence

/-- Endomorphisms of an object on which a linear functor is fully faithful are those of its
value. -/
theorem nonempty_algEquiv_end_of_bijective {k C D : Type*} [CommRing k] [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k]
    {M : C} {N : D} (i : F.obj M ≅ N) (h : Function.Bijective (F.map : (M ⟶ M) → _)) :
    Nonempty (End M ≃ₐ[k] End N) :=
  have h₁ := F.coe_mapLinearMap k (X := M) (Y := M)
  ⟨.ofBijective (.ofLinearMap ((Linear.homCongr k i i).toLinearMap ∘ₗ F.mapLinearMap k)
    (by simp [Linear.homCongr_apply, h₁]) (by simp [Linear.homCongr_apply, h₁]))
      ((Linear.homCongr k i i).bijective.comp h)⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)} {η : classifyingPoints k Hd ⟶ BG.obj}
  (hS : IsSatakeMap P Pd η S) {n s : ℕ} {e : Fin (n + 1) → Fin s}

include hL hH hS in
/-- **The endomorphisms of the unit kernel** are the families of scalars on a set. -/
theorem IsActionKernelClass.exists_algEquiv_end
    {M : StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
    (hM : IsActionKernelClass S hG e 1 (sheafClass M.as.as)) :
    ∃ B : Type (u + 1), Nonempty (End M ≃ₐ[k] (B → k)) := by
  obtain ⟨i⟩ : Nonempty ((hoPull (deRhamMap (colouredSection L n e))).obj M ≅ unitObject _) :=
    Prestack.sheafClass_eq_iff.1 ((Prestack.pullbackClass_sheafClass _ _).symm.trans
      ((hM.unit_tuple hL hH hS).1.trans (Prestack.sheafClass_structureSheaf _).symm))
  obtain ⟨φ⟩ := nonempty_algEquiv_end_of_bijective (k := k) _ i
    (bijective_hoPullback_colouredSection χ hχ hG n e (hM.zeroOver_unit hL hH hS)
      (hM.negatedCrystals hL) (hM.negatedCrystals hL))
  have := (isPointEquivalence_pairEnds L n e).isEquivalence_hoPull
  let E := hoPull (deRhamMap (pairEnds L n e))
  obtain ⟨ψ⟩ := nonempty_algEquiv_end_of_bijective (k := k) E (eqToIso (hoPull_obj_unitObject _))
    ⟨E.map_injective, E.map_surjective⟩
  obtain ⟨J, b, hb, h⟩ := exists_tupleCharts (X := X) (ULift.{u} (Fin s))
  obtain ⟨B, ⟨ω⟩⟩ := exists_algEquiv_functions
    ((hasSmoothCharts_squareRootGerbe hH L).prod ⟨J, b, fun i => (hb i).1, h⟩)
  exact ⟨B, ⟨φ.trans (ψ.symm.trans ω)⟩⟩

end MainEquivalence

end
