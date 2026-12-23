import Canon.Lemmas.MainEquivalence.DirectImage.HomotopicMaps
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.ParabolicTraces

/-!
# Restrictions along homotopic maps

Restriction of a vector of a sheaf from the base along two maps with values joined by an edge over
an identity gives the same vector.

## Main results

* `SatakeTheory.MainEquivalence.restrictVector_eq_of_edge`
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open Functor.LaxMonoidal (ε)

namespace SatakeTheory.MainEquivalence

section

variable {𝒮 : Type*} [Category* 𝒮] {𝒜 : 𝒮 → Type*} [∀ A, Category* (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {B T T' P : 𝒮}

/-- Restrictions along two retractions of a map with a faithful pullback agree. -/
theorem restrictVector_eq_of_retractions {a b : T ⟶ P} {c : P ⟶ T} [(F.map c).Faithful]
    (ha : c ≫ a = 𝟙 P) (hb : c ≫ b = 𝟙 P) {l : P ⟶ B} (h : b ≫ l = a ≫ l) {i j : T' ⟶ P}
    {H : T' ⟶ T} (hi : H ≫ a = i) (hj : H ≫ b = j) {g : T' ⟶ B} (w : i ≫ l = g) (w' : j ≫ l = g)
    {M : 𝒜 B} (s : 𝟙_ _ ⟶ (F.map l).obj M) : restrictVector F w s = restrictVector F w' s := by
  have w₁ : c ≫ a ≫ l = l := by rw [← Category.assoc, ha, Category.id_comp]
  have w₂ : H ≫ a ≫ l = g := by rw [← Category.assoc, hi, w]
  have hr : restrictVector F rfl s = restrictVector F h s := by
    refine (F.map c).map_injective ((cancel_mono ((F.comp w₁).hom.app M)).1
      ((cancel_epi (ε (F.map c))).1 ?_))
    exact (restrictVector_restrictVector F ha rfl w₁ (Category.id_comp _) s).trans
      (restrictVector_restrictVector F hb h w₁ (Category.id_comp _) s).symm
  exact (restrictVector_restrictVector F hi rfl w₂ w s).symm.trans ((congrArg
    (restrictVector F w₂) hr).trans (restrictVector_restrictVector F hj h w₂ w' s))

end

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {V P P' Z A : Prestack k} {π : P ⟶ V}
  (hπ : leftFibrations (Hom.points π)) {m : prod V A ⟶ Z}

include hπ

/-- **Restriction of vectors does not see homotopies.** -/
theorem restrictVector_eq_of_edge {h h' : P' ⟶ P} (w : h ≫ π = h' ≫ π) {x : P'.points _⦋0⦌}
    (hx : IsStronglyInitial x) (e : Edge ((Hom.points h).app _ x) ((Hom.points h').app _ x))
    {r : V.points _⦋0⦌} (he : (Hom.points π).app _ e.edge = V.points.σ 0 r) {g : prod P' A ⟶ Z}
    (hg : prod.map h (𝟙 A) ≫ prod.map π (𝟙 A) ≫ m = g)
    (hg' : prod.map h' (𝟙 A) ≫ prod.map π (𝟙 A) ≫ m = g) {M : ColoursQCoh hm Z}
    (s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map π (𝟙 A) ≫ m)).obj M) :
    restrictVector (colourPullbacks hm) hg s = restrictVector (colourPullbacks hm) hg' s := by
  obtain ⟨H, rfl, rfl⟩ := verticalPaths.exists_map π hπ w hx e he
  let c := prod.map (verticalPaths.refl π hπ) (𝟙 A)
  have hp {X Y W : Prestack k} (i : X ⟶ Y) (j : Y ⟶ W) :
      prod.map i (𝟙 A) ≫ prod.map j (𝟙 A) = prod.map (i ≫ j) (𝟙 A) :=
    (prod.map_map _ _ _ _).trans (congrArg _ (Category.comp_id _))
  have hc {i : verticalPaths π hπ ⟶ P} (hi : verticalPaths.refl π hπ ≫ i = 𝟙 P) :
      c ≫ prod.map i (𝟙 A) = 𝟙 _ :=
    (hp _ i).trans ((congrArg (prod.map · _) hi).trans (prod.map_id_id P A))
  have : ((colourPullbacks hm).map c).IsEquivalence := isEquivalence_pullbackColourMap hm c
    (isEquivalence_prodMap (verticalPaths.isEquivalence_refl π hπ) A)
  refine restrictVector_eq_of_retractions (colourPullbacks hm) (hc (verticalPaths.refl_start π hπ))
    (hc (verticalPaths.refl_finish π hπ)) ?_ (hp H _) (hp H _) hg hg' s
  rw [← Category.assoc, ← Category.assoc, hp, hp, verticalPaths.start_comp]

end SatakeTheory.MainEquivalence
