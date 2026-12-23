import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.VacuumSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.IteratedMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TwoVariables

/-!
# Maps of half-twisted crystals that vanish over tuples of points

Half-twisted crystals have sheaves over the Ran space.  Over tuples of points these are right
adjoint to the values of colours on a half-twisted crystal `A`.  So a map of half-twisted crystals
gives the zero map of sheaves over tuples if it vanishes on the integrals of these values.  This
holds for iterates of the conjugate of a transformation `t` between endofunctors if the iterates of
`t` vanish on `A` and the integrals commute with `t`.

## Main results

* `SatakeTheory.CoarseFunctor.IsColourAdjoint.map_eq_zero`: maps that vanish over tuples.
* `SatakeTheory.CoarseFunctor.IsColourAdjoint.map_iterateMap_eq_zero`: iterates of conjugates.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- If universal arrows to the values of a functor `G` come from the values of a left adjoint of
`R`, and a morphism vanishes on their targets, then `R` and `G` turn it into zero. -/
theorem map_map_eq_zero_of_isUniversalArrowTo {C P Q : Type*} [Category* C] [Category* P]
    [Category* Q] [HasZeroMorphisms C] [HasZeroMorphisms P] [HasZeroMorphisms Q] {T : Q ⥤ P}
    {R : P ⥤ Q} (a : T ⊣ R) {G : C ⥤ P} [G.PreservesZeroMorphisms] {F F' : C} {ρ : F ⟶ F'}
    (h : ∀ K, ∃ (Y : C) (η : T.obj K ⟶ G.obj Y), G.IsUniversalArrowTo η ∧
      ∀ f : Y ⟶ F, f ≫ ρ = 0) : R.map (G.map ρ) = 0 := by
  have := a.isRightAdjoint
  obtain ⟨Y, η, hη, hY⟩ := h (R.obj (G.obj F))
  obtain ⟨f, hf⟩ := (hη F).2 (a.counit.app (G.obj F))
  have h₁ : a.counit.app (G.obj F) ≫ G.map ρ = 0 := by
    rw [← hf]
    simp [← Functor.map_comp, hY]
  rw [← Category.id_comp (R.map _), ← a.right_triangle_components, Category.assoc, ← R.map_comp, h₁,
    R.map_zero, comp_zero]

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
  {μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG)} {m : ℕ}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}

/-- **A map of half-twisted crystals that vanishes on the integrals** of the values of colours on
`A` gives the zero map of sheaves over the tuples of points. -/
theorem IsColourAdjoint.map_eq_zero (hμ : IsColourAdjoint hS hG A μ) (hb : IsColourValue hS hG b)
    {F F' : HoHalfTwisted L} {ρ : F ⟶ F'}
    (h : ∀ K : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} m))),
      ∃ (Y : HoHalfTwisted L) (η : ((StableHomotopy.map₂ (isStableCategory_qcoh _)
          (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L _) b).obj K).obj
            (hoObj A) ⟶ (hoHalfTwistedFst L _).obj Y),
        (hoHalfTwistedFst L _).IsUniversalArrowTo η ∧ ∀ f : Y ⟶ F, f ≫ ρ = 0) :
    (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
      (underlyingPullback (spreadRange X BG (Labels.{u} m)))).map
        ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ).map ρ) =
          0 := by
  obtain ⟨R, ⟨adj⟩, e⟩ := hμ m b hb
  have hQ := isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} m))
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L) (hD := hQ) e
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _),
    StableHomotopy.map_comp (hD := isStableCategory_halfTwistedProd L _)] at i
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwistedProd L _)
    (preservesSmallColimits_halfTwistedFst L (pointsStack X (Labels.{u} m)))
  have adj' : (StableHomotopy.map₂ hQ (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) b).flip.obj (hoObj A) ⊣
        StableHomotopy.map (isStableCategory_halfTwistedProd L _) hQ R := by
    rw [StableHomotopy.map₂_flip_obj]
    exact adj
  have h₀ := map_map_eq_zero_of_isUniversalArrowTo adj' (G := hoHalfTwistedFst L _) h
  exact (NatIso.naturality_2 i ρ).symm.trans (by rw [Functor.comp_map, h₀, zero_comp, comp_zero])

/-- **Iterates of the conjugate of a transformation** give the zero map of sheaves over the tuples
of points if the iterates of the transformation vanish on `A` and commute with integrals. -/
theorem IsColourAdjoint.map_iterateMap_eq_zero (hμ : IsColourAdjoint hS hG A μ)
    (hb : IsColourValue hS hG b) {P Q R R' : HoHalfTwisted L ⥤ HoHalfTwisted L} (adj : Q ⊣ R)
    (adj' : P ⊣ R') {t : P ⟶ Q}
    (hQ : CommutesWith (adj'.unit ≫ Functor.whiskerRight t R') Q) {y : HoHalfTwisted L}
    (hA : hoObj A = y) {n : ℕ} (hy : toIterate (adj'.unit ≫ Functor.whiskerRight t R') y n = 0)
    (h : ∀ K : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} m))),
      ∃ (J : HoHalfTwisted L ⥤ HoHalfTwisted L) (_ : J.PreservesZeroMorphisms)
        (η : ((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
          (isStableCategory_halfTwistedProd L _) b).obj K).obj (hoObj A) ⟶
            (hoHalfTwistedFst L _).obj (J.obj (hoObj A))),
        (hoHalfTwistedFst L _).IsUniversalArrowTo η ∧
          CommutesWith (adj'.unit ≫ Functor.whiskerRight t R') J) (F : HoHalfTwisted L) :
    (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
      (underlyingPullback (spreadRange X BG (Labels.{u} m)))).map
        ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ).map
          (iterateMap (conjugateEquiv adj adj' t) F n)) = 0 := by
  subst hA
  refine hμ.map_eq_zero hb fun K => ?_
  obtain ⟨J, _, η, hη, hJ⟩ := h K
  refine ⟨J.obj (hoObj A), η, hη, fun f => ?_⟩
  have e := comp_iterateMap_conjugateEquiv_eq_zero adj adj' hQ (g := 𝟙 (J.obj (hoObj A)))
    ((Category.id_comp _).trans (hJ.toIterate_obj_eq_zero hy)) f
  rwa [Category.id_comp] at e

end SatakeTheory.CoarseFunctor

end
