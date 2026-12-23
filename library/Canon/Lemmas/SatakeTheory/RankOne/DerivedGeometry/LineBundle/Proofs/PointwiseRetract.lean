import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.LineBundle.Proofs.PointwiseUnits

/-!
# Retracts of line bundles that are everything at the closed points

On a prestack covered by affine opens of finite type over an algebraically closed field, a retract
of a line bundle whose inclusion is invertible at every rational point is the whole line bundle.
So a line bundle split into weights has one weight as soon as it has one at every rational point.

## Main results

* `DerivedGeometry.PerfectStacks.isIso_of_retract_of_forall_point`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators InfinityFoundations

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

attribute [local instance] DivisionRing.toRatAlgebra

variable {X : Prestack k} (hY : IsSymmetricMonoidal (qcohProj X)) {κ : Type w}
  {y : κ → (dgPoints X : SSet.{u + 1}) _⦋0⦌}

/-- **A retract of a line bundle that is everything at the rational points is everything.** -/
theorem isIso_of_retract_of_forall_point (hy : ∀ i, IsAffineOpenPoint X (y i).1.1)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1 x))
    (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))
    {M N R : HomotopyQCoh X hY} (eM : M ⊗ N ≅ 𝟙_ _)
    (hM : ∀ z, IsRationalPoint z → Nonempty (𝟙_ _ ≅ (evaluationColours hY z).obj M))
    {i : R ⟶ M} {r : M ⟶ R} (hir : i ≫ r = 𝟙 R)
    (hi : ∀ (z : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (hS : (dgPoints.algebra X).app _ z = algebraVertex S), IsRationalPoint z →
      IsIso ((pointFunctor hY hS).map i)) :
    IsIso i := by
  have := quasicategory_dgAlgebra k
  have : IsIso (r ≫ i) := by
    refine isIso_of_forall_point_ne_zero hY hy hcov hft eM hM (r ≫ i) fun z S hS hz h => ?_
    let : Preadditive (hoFunctor.obj (moduleCategory S)) :=
      hoPreadditive (isStableCategory_moduleCategory S)
    let F := pointFunctor hY hS
    have := hi z S hS hz
    have h₁ : F.map r = inv (F.map i) :=
      (IsIso.eq_inv_of_hom_inv_id (by rw [← F.map_comp, hir, F.map_id]))
    rw [F.map_comp, h₁, IsIso.inv_hom_id] at h
    -- the value at a rational point is not zero
    obtain ⟨j⟩ := hM z hz
    obtain ⟨K, -, ⟨eK⟩, ⟨k₁⟩⟩ := exists_pointFunctor_iso hY hS
    have hU : 𝟙 (hoObj (unitObject S) : hoFunctor.obj (moduleCategory S)) = 0 :=
      (IsZero.iff_id_eq_zero _).1 (((IsZero.iff_id_eq_zero _).2 h).of_iso
        (k₁.symm ≪≫ K.mapIso j ≪≫ eK.app M))
    have hne : Nontrivial (S.1.zeroHomology) := by
      have e : algebraOf ((dgPoints.algebra X).app _ z) = S := (congrArg algebraOf hS).trans rfl
      subst e
      exact hz.2.injective.nontrivial
    refine zero_ne_one (α := S.1.zeroHomology) (bijective_scalarEnd_unitObject.1 ?_)
    change scalarEnd 0 _ = scalarEnd 1 _
    rw [← Category.id_comp (scalarEnd (0 : S.1.zeroHomology) _), hU, zero_comp,
      ← Category.id_comp (scalarEnd (1 : S.1.zeroHomology) _), hU, zero_comp]
  have h : r ≫ i = 𝟙 M := by
    have e : (r ≫ i) ≫ r ≫ i = (r ≫ i) ≫ 𝟙 M := by
      rw [Category.comp_id, Category.assoc, reassoc_of% hir]
    exact (cancel_epi _).1 e
  exact ⟨r, hir, h⟩

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
