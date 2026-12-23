import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CoevaluationCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.GysinDerivations
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LineCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.UnitJoins
import Canon.Lemmas.MainEquivalence.Deformations.ReachedCommutators

/-!
# A map of Hecke colours from the unit with a derivation that reaches the Lie algebra

The class of the relative determinants at the adjoint representation, joined after its dual, gives
a map of Hecke colours from the unit.  Its commutators with the values of representations come from
a natural derivation, and this derivation reaches all commutators of the Lie algebra: the class does
not commute with irreducible representations on which a commutator acts.

## Main result

* `SatakeTheory.MainEquivalence.exists_derivation_of_coevaluation`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat MonoidalCategory LanglandsSpectral SatakeTheory.Tori
  SatakeTheory.CoarseFunctor Simplicial LanglandsTheory HopfAlgebra ClassicalLanglands
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- Components of a natural map at a retract. -/
theorem map_comp_app_of_retraction {C D : Type*} [Category* C] [Category* D] {S : C ⥤ D} {F : C ⥤ C}
    (ρ : S ⟶ F ⋙ S) {a b : C} {i : a ⟶ b} {s : b ⟶ a} (h : i ≫ s = 𝟙 a) :
    S.map i ≫ ρ.app b ≫ S.map (F.map s) = ρ.app a := by
  have h₁ := ρ.naturality i
  rw [reassoc_of% h₁, ← S.map_comp, ← F.map_comp, h, F.map_id, S.map_id, Category.comp_id]

attribute [local instance] additiveColours quasicategory_dgAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Braided] [V.Additive] [V.Full]
  (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  [∀ n, Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))]
  {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {ℓ H' : sheafColours (point k)}
  {τ : 𝟙_ _ ⟶ T} {σ : T ⟶ (constantColour _).obj ℓ}
  {h₀ : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H'} {s : ℓ ⟶ H'}
  (hτ : IsDiagonalClass τ σ h₀ s)
  (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((unitObject (point k))⟦(2 : ℤ)⟧)))
  (h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1)

include hG hGd hdual hη hS hV hτ hℓ in
/-- **A map of Hecke colours from the unit**, the class of the relative determinants joined after a
dual, whose natural derivation reaches the commutators of the Lie algebra. -/
theorem exists_derivation_of_coevaluation [InnerFibration (automorphicFamily.proj k H X)]
    (hR : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    (hP : HasTuples (indexFunctor (representationFamily.proj X BG)))
    (hQ : HasTuples (indexFunctor (automorphicFamily.proj k H X)))
    {h' : AreJointlySurjective (id : Fin 1 → Fin 1) id} :
    ∃ (Q M : FDComod.{u, u} k Hd) (w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q)
      (D : sheafColours (spreadPrestack X BG (Labels.{u} 0)))
      (_ : ExactPairing D ((labelValues X V).obj M))
      (ρ : colourImage (spreadReading X BG) hΦ 0 ⟶
        tensorRight ((constantColour _).obj ℓ) ⋙ colourImage _ hΦ 0)
      (j : D ⊗ (labelValues X V).obj M ⊗ (constantColour _).obj ℓ ⟶
        (labelValues X V).obj Q ⊗ (constantColour _).obj ℓ)
      (d : ∀ U, (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⟶
        (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⊗
          (atLabel (⟨0⟩ : Labels.{u} 1)).obj
            ((labelValues X V).obj Q ⊗ (constantColour _).obj ℓ)),
      (∀ ξ ξ' : PointDerivation k Hd, w.Reaches ⁅ξ, ξ'⁆) ∧
      (∀ A, IsStepClassMap hR hG hΦ (ρ.app A)) ∧
      (∀ U, IsGysinOperator τ σ ((labelValues X V).map (w.app U) ≫ δ (labelValues X V) U Q)
        (d U)) ∧
      ∀ U, IsCommutator hΦ ((labelValues X V).obj U) h (((colourImage _ hΦ 0).map (η_ D _) ≫
        (joinAction hΦ h' hP hQ).act D (ρ.app _)) ≫ (colourImage _ hΦ 0).map j)
          (atUnit (fun _ => 0) (d U)) := by
  have (n : ℕ) : (colourImage (spreadReading X BG) hΦ n).Additive :=
    additive_colourImage hG hS.1 hΦ
  obtain ⟨θ⟩ := _root_.MainEquivalence.nonempty_canonicalSquareRoot X
  let S₀ := colourImage (spreadReading X BG) hΦ 0
  have hU {A B : sheafColours (spreadPrestack X BG (Labels.{u} 0))} {r q : S₀.obj A ⟶ S₀.obj B}
      (e : (joinAction hΦ h' hP hQ).act (𝟙_ _) r = (joinAction hΦ h' hP hQ).act (𝟙_ _) q) :
      r = q := by
    obtain ⟨E⟩ := SheafPair.nonempty (spreadReading X BG) hP A (𝟙_ _)
    obtain ⟨E'⟩ := SheafPair.nonempty (spreadReading X BG) hP B (𝟙_ _)
    exact eq_of_isMap_unit θ hG hGd hdual hη hS hΦ (isActed_act hP hQ _ r E E')
      (e ▸ isActed_act hP hQ _ q E E')
  let E := labelValues X V
  let M₀ : FDComod.{u, u} k Hd := adjointComodule k Hd
  obtain ⟨ρ, hρ, hρ'⟩ := exists_not_isCommutator hR hG hGd hdual hη hS hΦ hV hℓ h
  obtain ⟨M₁, ⟨_⟩, -⟩ := exists_exactPairing_of_isRepresentationClass hη M₀
  have := BraidedCategory.exactPairing_swap M₀ M₁
  have : ExactPairing (E.obj M₁) (E.obj M₀) := Functor.Monoidal.mapExactPairing E M₁ M₀
  let κ : S₀.obj (𝟙_ _) ⟶ S₀.obj (E.obj M₁ ⊗ E.obj M₀ ⊗ (constantColour _).obj ℓ) :=
    S₀.map (η_ (E.obj M₁) (E.obj M₀)) ≫
      (joinAction hΦ h' hP hQ).act (E.obj M₁) (ρ.app (E.obj M₀))
  let j : E.obj M₁ ⊗ E.obj M₀ ⊗ (constantColour _).obj ℓ ≅
      E.obj (M₁ ⊗ M₀) ⊗ (constantColour _).obj ℓ :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.μIso E M₁ M₀) _
  obtain ⟨p, w, d, hw, hd, h₁⟩ := exists_gysinDerivation θ hG hGd hdual hη hS hΦ hV hτ hℓ h
    (κ ≫ S₀.map j.hom)
  refine ⟨M₁ ⊗ M₀, M₀, w, E.obj M₁, inferInstance, ρ, j.hom ≫ E.map p ▷ _, d,
    NaturalDerivation.reaches_lie_of_forall_simple hGd fun M _ i _ hM h₂ => ?_, hρ, hw,
    fun U => ?_⟩
  · obtain ⟨s, hs⟩ := SatakeCategory.exists_retraction_of_isActSemisimple
      (hGd.isActSemisimple M₀) i
    have h₃ := (h₁ M h₂).map_comp_map_zero hP (𝟙 _) j.inv
    have h₄ : S₀.map (𝟙 _) ≫ (κ ≫ S₀.map j.hom) ≫ S₀.map j.inv = κ := by simp
    have h₅ := (IsCommutator.of_coevaluation hP hQ hU (h₄ ▸ h₃)).map_comp_map_zero hP (E.map i)
      (E.map s ▷ _)
    exact hρ' M hM (map_comp_app_of_retraction ρ ((E.map_comp i s).symm.trans
      ((congrArg E.map hs).trans (E.map_id M))) ▸ h₅)
  · have h₂ := hd U
    rw [Category.assoc, ← S₀.map_comp] at h₂
    exact h₂

end SatakeTheory.MainEquivalence
