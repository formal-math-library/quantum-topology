import Canon.Lemmas.MainEquivalence.Deformations.DerivationOperators
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.DerivationClasses

/-!
# Operators from deformations of the identity

Let `f` be a map from a split first-order thickening to the local systems that is an equivalence on
the closed subspace.  If a natural derivation of representations gives the classes of the
representations along `f`, then the classes of all sheaves on the local systems are operators that
continue this derivation.

## Main results

* `SatakeTheory.MainEquivalence.SplitThickening.exists_continuesDerivation`
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
open AlgebraicGeometry LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
open SatakeTheory.Tori
open SSet (hoObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {A : Type*} [Category* A]
  [MonoidalCategory A] [BraidedCategory A] [Preadditive A] {W : Prestack k}
  {V : A ⥤ sheafColours W} [V.Monoidal] {Q : A} {w : NaturalDerivation (𝟭 A) Q}
  {T : sheafColours (localSystems X W)} {γ : (ColourProduct.pointValues X V).obj Q ⟶
    (LanglandsSpectral.colourPullback (forgetTuple X W PUnit)).obj T}

/-- **Deformations of the identity** that deform the representations by a natural derivation give
operators that continue this derivation. -/
theorem SplitThickening.exists_continuesDerivation {O : Prestack k} (D : SplitThickening hm O)
    {f : O ⟶ localSystems X W}
    [(pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).IsEquivalence]
    {κ : (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).obj T ⟶ D.triangle.degree} [IsIso κ]
    (hκ : ∀ U, D.GivesClassOver f κ (tuplesDeRham X PUnit)
      (withCoefficients (ColourProduct.pointValues X V) (w.app U) γ))
    (M : ColoursQCoh hm (localSystems X W)) : ∃ b : M ⟶ M ⊗ T, ContinuesDerivation V w γ b := by
  have := fun B A => D.isIso_projectionMap B A
  let := D.pushLax
  obtain ⟨E, hE⟩ := exists_naturalDerivation D.isDerivation
    (R := pullbackColourMap hm D.retraction) (pullbackColourMap hm f)
  have hE₁ {N : ColoursQCoh hm (localSystems X W)} {g : N ⟶ N ⊗ T}
      (hg : IsOperatorOn (fun U => withCoefficients (ColourProduct.pointValues X V) (w.app U) γ)
        g) : E.app N = withCoefficients _ g κ := by
    obtain ⟨m, M, η, hη, h⟩ := hg
    rw [withCoefficients, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
    exact (hE N).unique ((M.givesClassOver D f κ hκ).of_universal
      (isUniversallyLeftAdjointable_prodFst_tuplesDeRham X _) hη h)
  have hE₂ : ∀ U ∈ Set.range fun i : ℤ => (toColours _).obj
      ((hoObj (structureSheaf (localSystems X W)))⟦i⟧), E.app U = 0 := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨a⟩ := nonempty_pullback_shift_structureSheaf_iso (hm := hm) f i
    obtain ⟨b⟩ := nonempty_pullback_shift_structureSheaf_iso (hm := hm) D.retraction i
    have h : GivesClass D.triangle (pullbackColourMap hm D.retraction) (pullbackColourMap hm f) κ
      _ := givesClass_zero (b ≪≫ a.symm)
    refine (hE _).unique (Eq.mpr ?_ h)
    rw [GivesClass, withCoefficients, Functor.map_zero, Limits.zero_comp]
  have h (p : Preadditive (ColoursQCoh hm (localSystems X W))) (hp : p = preadditiveColours hm _) :
      ∃ b : M ⟶ M ⊗ T, ContinuesOperators (C := ColoursQCoh hm (localSystems X W))
        (Set.range fun i : ℤ => (toColours _).obj
          ((hoObj (structureSheaf (localSystems X W)))⟦i⟧)) (fun _ g => IsOperatorOn
            (fun U => withCoefficients (ColourProduct.pointValues X V) (w.app U) γ) g) b := by
    subst hp
    exact E.exists_continuesOperators κ hE₁ hE₂ M
  exact h _ (additiveColours_eq _)

end SatakeTheory.MainEquivalence

end
