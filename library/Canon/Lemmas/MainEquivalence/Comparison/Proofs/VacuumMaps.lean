import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.MainEquivalence.Action.Proofs.GlobalSections
import Canon.Lemmas.MainEquivalence.Action.Proofs.LinearLanglands
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.LanglandsDatum

/-!
# The vacuum object corepresents the vacuum coefficient

The vacuum coefficient of a half-twisted crystal is the space of global sections of its image under
a Langlands functor, so it is the space of maps from the vacuum object.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.nonempty_coeff_linearEquiv`: all maps, over the ground
  field.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry LanglandsSpectral
  LanglandsStatement ClassicalLanglands DerivedGeometry.Prestack SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- Adjunctions with a linear left adjoint are linear bijections. -/
theorem nonempty_hom_linearEquiv {k C D : Type*} [Ring k] [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.Additive] [F.Linear k] (X : C) (Y : D) : Nonempty ((X ⟶ G.obj Y) ≃ₗ[k] (F.obj X ⟶ Y)) :=
  ⟨{ (adj.homEquiv X Y).symm with
      map_add' f g := by simp [Adjunction.homEquiv_counit]
      map_smul' c f := by simp [Adjunction.homEquiv_counit] }⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)

include hG hGd in
/-- **The vacuum object corepresents the vacuum coefficient**, in all degrees. -/
theorem LanglandsDatum.nonempty_coeff_linearEquiv (D : LanglandsDatum X P Pd) (N : D.Crystals)
    (m d : ℤ) : Nonempty ((unitObject (point k) ⟶ ((StableHomotopy.map
      (isStableCategory_halfTwisted D.L) (isStableCategory_qcoh _) D.coeff).obj (N⟦m⟧))⟦d⟧) ≃ₗ[k]
        (D.vacuum ⟶ N⟦m + d⟧)) := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨Γ, hΓ, ⟨adj⟩, h⟩ := exists_areNaturallyEquivalent_sections
    (isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack) D.hasLanglandsLaws
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted D.L)
    (hD := isStableCategory_qcoh _) h
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh D.LS) (hD := isStableCategory_qcoh (point k)) hΓ
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh D.LS)] at i
  let c := StableHomotopy.map (isStableCategory_halfTwisted D.L) (isStableCategory_qcoh D.LS) D.c
  let s := StableHomotopy.map (isStableCategory_qcoh D.LS) (isStableCategory_qcoh (point k)) Γ
  have : D.e.Additive := D.adj.left_adjoint_additive
  have := linear_leftAdjoint_of_hasLanglandsLaws hG hGd D.isClassifyingStack D.isDetLine
    D.isSatakeMap D.hasLanglandsLaws D.adj
  obtain ⟨e₁⟩ := nonempty_hom_linearEquiv (k := k) D.adj D.unit (N⟦m + d⟧)
  obtain ⟨e₂⟩ := nonempty_hom_linearEquiv (k := k) (F := hoPull (toPoint D.LS)) adj
    (unitObject (point k)) (c.obj (N⟦m + d⟧))
  let j : ((StableHomotopy.map (isStableCategory_halfTwisted D.L) (isStableCategory_qcoh _)
      D.coeff).obj (N⟦m⟧))⟦d⟧ ≅ s.obj (c.obj (N⟦m + d⟧)) :=
    (shiftFunctor _ d).mapIso (i.app _) ≪≫ (s.commShiftIso d).symm.app _ ≪≫
      s.mapIso ((c.commShiftIso d).symm.app _ ≪≫
        c.mapIso ((shiftFunctorAdd D.Crystals m d).symm.app N))
  exact ⟨(Linear.homCongr k (Iso.refl _) j).trans (e₂.trans ((Linear.homCongr k
    (eqToIso (hoPull_obj_unitObject _)) (Iso.refl _)).trans e₁))⟩

end SatakeTheory.MainEquivalence
