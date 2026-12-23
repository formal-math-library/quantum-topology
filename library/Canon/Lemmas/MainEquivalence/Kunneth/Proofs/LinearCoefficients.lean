import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.HalfTwistedCoefficients

/-!
# Coefficients are linear

The maps from a sheaf along a morphism are a linear functor of half-twisted crystals.

## Main results

* `SatakeTheory.MainEquivalence.linear_of_injective_comp`: functors that corepresent maps.
* `SatakeTheory.MainEquivalence.linear_map_of_isMapsAlong`: maps from a sheaf.
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open _root_.MainEquivalence.VacuumUnique (IsMapsAlong)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A functor whose values corepresent maps of linear functors is linear. -/
theorem linear_of_injective_comp {k A C D : Type*} [Ring k] [Category* A] [Category* C]
    [Category* D] [Preadditive A] [Preadditive C] [Preadditive D] [Linear k A] [Linear k C]
    [Linear k D] {R : A ⥤ C} {F : C ⥤ D} {Q : A ⥤ D} [F.Linear k] [Q.Linear k] (ε : R ⋙ F ⟶ Q)
    (h : ∀ z, Function.Injective fun g : R.obj z ⟶ R.obj z => F.map g ≫ ε.app z) : R.Linear k :=
  (Functor.linear_iff k R).2 fun z r => h z ((ε.naturality _).trans (by simp))

attribute [local instance] preadditiveColours monoidalPreadditiveColours linearColours
  monoidalLinearColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- Tensor products of inverse images are linear. -/
theorem linear_map_of_isTensorWith {Y Z : Prestack k} {f : Z ⟶ Y}
    {x : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {Ψ : (QCoh Y : SSet.{u + 1}) ⟶ QCoh Z}
    (h : IsTensorWith x (underlyingPullback f) Ψ) :
    (StableHomotopy.map (isStableCategory_qcoh Y) (isStableCategory_qcoh Z) Ψ).Linear k := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨i⟩ := nonempty_toColours_iso_of_isTensorWith hm h
  have := linear_pullbackColourMap hm f
  exact linear_of_comp_iso i

variable {X Y : ClassicalPrestack k} {L₀ : StackLine X} {L : StackLine Y} {T : Prestack k}
  {p : T ⟶ (squareRootGerbe L).deRham} {t : T ⟶ (squareRootGerbe L₀).deRham}
  {y : (QCoh T : SSet.{u + 1}) _⦋0⦌} {κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted L}

/-- **Maps from a sheaf are linear.** -/
theorem linear_map_of_isMapsAlong
    (h : IsMapsAlong p y ((halfTwisted L₀).ι ≫ underlyingPullback t) (κ ≫ (halfTwisted L).ι)) :
    (StableHomotopy.map (isStableCategory_halfTwisted L₀) (isStableCategory_halfTwisted L)
      κ).Linear k := by
  obtain ⟨Ψ, hΨ, hκ⟩ := h
  obtain ⟨ε, hε⟩ := exists_bijective_map_of_isRightAdjointOn (isStableCategory_halfTwisted L₀)
    (isStableCategory_qcoh _) (isStableCategory_qcoh T) hκ
  have := linear_map_of_isTensorWith hΨ
  have : (StableHomotopy.map (isStableCategory_halfTwisted L₀) (isStableCategory_qcoh T)
      ((halfTwisted L₀).ι ≫ underlyingPullback t)).Linear k := by
    rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)]
    exact inferInstanceAs ((ofHalfTwisted L₀ ⋙ hoPull t).Linear k)
  have h := linear_of_injective_comp (k := k) ε fun z => (hε _ z).1
  rw [StableHomotopy.map_comp (hD := isStableCategory_halfTwisted L)] at h
  exact linear_of_comp_iso (G := ofHalfTwisted L) (Iso.refl _)

end SatakeTheory.MainEquivalence

end
