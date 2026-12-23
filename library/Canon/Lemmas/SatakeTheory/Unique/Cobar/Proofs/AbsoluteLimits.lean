import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.SatakeTheory.Existence.Strata.RightExact
import Canon.Lemmas.SatakeTheory.Unique.Cobar.HomotopyLimit
import Canon.Lemmas.SatakeTheory.Unique.Cobar.UniversalLocus

/-!
# Cones of exact maps and absolute limits

A cone of exact maps between stable infinity-categories is a limit at every object of the source as
soon as the objects at which it is an absolute limit, that is a limit kept by all maps, generate the
source as a thick subcategory.  No limits need to exist in the target.

## Main results

* `SatakeTheory.isFinalCone_of_generation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat Limits Pretriangulated
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- The natural transformation of a homotopy. -/
def StableHomotopy.natTrans {C D : SSet.{u}} {hC : IsStableCategory C} {hD : IsStableCategory D}
    {F G : C ⟶ D} (H : C ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = G) :
    map hC hD F ⟶ map hC hD G :=
  have := hD.quasicategory
  hoNatTrans H h₀ h₁

variable {K C E : SSet.{u}}

/-- Maps into a category of maps are right exact if they are so at every vertex. -/
theorem isRightExact_of_evalAt [Quasicategory C] [Quasicategory E] {F : C ⟶ (ihom K).obj E}
    (hF : ∀ k, SSet.IsRightExact (F ≫ SSet.evalAt E k)) : SSet.IsRightExact F :=
  (isRightExact_iff_isColimitCocone F).2 fun L _ h x hh =>
    isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hh.1) fun k => by
      rw [Category.assoc]
      exact (isRightExact_iff_isColimitCocone _).1 (hF k) L h x hh

/-- **A cone of exact maps is a limit if its absolute limits generate.** -/
theorem isFinalCone_of_generation (hC : IsStableCategory C) (hE : IsStableCategory E)
    {G : C ⟶ E} (hG : SSet.IsRightExact G) (H : K ⊗ (C ⊗ Δ[1]) ⟶ E) (H₀ : K ◁ ι₀ ≫ H = snd K C ≫ G)
    (H₁ : ∀ k, SSet.IsRightExact (lift (SSet.const k) (𝟙 C) ≫ K ◁ ι₁ ≫ H))
    (𝒢 : ObjectProperty (StableHomotopy hC))
    (h𝒢 : ∀ x, 𝒢 x → ∀ (n : ℤ) (z : C _⦋0⦌),
      HomotopyCategory.mk (V := (truncation 2).obj C) z = x⟦n⟧ → ∀ (D : SSet.{u}) [Quasicategory D]
        (T : E ⟶ D), IsFinalCone ((K ◁ lift (SSet.const z) (𝟙 Δ[1]) ≫ H) ≫ T)
          (T.app _ (G.app _ z)))
    (hgen : ∀ Q : ObjectProperty (StableHomotopy hC), Q.IsTriangulated →
      Q.IsStableUnderRetracts → 𝒢 ≤ Q → ∀ x, Q x) (y : C _⦋0⦌) :
    IsFinalCone (K ◁ lift (SSet.const y) (𝟙 Δ[1]) ≫ H) (G.app _ y) := by
  have := hC.quasicategory
  have := hE.quasicategory
  have ap₀ : ∀ {z : C _⦋0⦌}, ι₀ ≫ K ◁ lift (SSet.const z) (𝟙 Δ[1]) ≫ H =
      SSet.const (G.app _ z) := fun {z} => by
    have e : ι₀ ≫ K ◁ lift (SSet.const z) (𝟙 Δ[1]) = lift (𝟙 K) (SSet.const z) ≫ K ◁ ι₀ := rfl
    rw [← Category.assoc, e, Category.assoc, H₀, lift_snd_assoc, const_comp]
  have hc : ∀ (L : SSet.{u}) (D : SSet.{u}) [Quasicategory D],
      SSet.IsRightExact (constFunctor L D) := fun L D _ => isRightExact_of_evalAt fun k => by
    rw [show constFunctor L D ≫ SSet.evalAt D k = 𝟙 D by
      rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]]
    exact (isEquivalence_of_isIso (𝟙 D)).isRightExact
  have key : ∀ {D : SSet.{u}} (_ : IsStableCategory D) (T : E ⟶ D), SSet.IsRightExact T →
      IsHomotopyLimit ((K ◁ lift (SSet.const y) (𝟙 Δ[1]) ≫ H) ≫ T) (T.app _ (G.app _ y)) := by
    intro D hD T hT
    have := hD.quasicategory
    have hKD := isStableCategory_ihom K hD
    have := hKD.quasicategory
    let β : C ⊗ Δ[1] ⟶ (ihom K).obj D := MonoidalClosed.curry (H ≫ T)
    have β₀ : ι₀ ≫ β = (G ≫ T) ≫ constFunctor K D := MonoidalClosed.uncurry_injective (by
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
        ← Category.assoc, H₀, Category.assoc])
    have hU : SSet.IsRightExact (G ≫ T) := isRightExact_comp hG hT
    have hV : SSet.IsRightExact (ι₁ ≫ β) := isRightExact_of_evalAt fun k => by
      have e : (ι₁ ≫ β) ≫ SSet.evalAt D k = (lift (SSet.const k) (𝟙 C) ≫ K ◁ ι₁ ≫ H) ≫ T := by
        rw [comp_evalAt, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        simp only [Category.assoc]
      rw [e]
      exact isRightExact_comp (H₁ k) hT
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_of_isRightExact hC hD hU
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_of_isRightExact hD hKD (hc K D)
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_of_isRightExact hC hKD hV
    let b : StableHomotopy.map hC hD (G ≫ T) ⋙ StableHomotopy.map hD hKD (constFunctor K D) ⟶
        StableHomotopy.map hC hKD (ι₁ ≫ β) :=
      eqToHom (StableHomotopy.map_comp _ _).symm ≫ StableHomotopy.natTrans β β₀ rfl
    have hb : ∀ z : C _⦋0⦌, IsUniversalAt b (HomotopyCategory.mk (V := (truncation 2).obj C) z) ↔
        IsHomotopyLimit ((K ◁ lift (SSet.const z) (𝟙 Δ[1]) ≫ H) ≫ T) (T.app _ (G.app _ z)) := by
      intro z
      have hz : b.app (HomotopyCategory.mk (V := (truncation 2).obj C) z) =
          HomotopyCategory.homMk (MapEdge.component β β₀ rfl z).toTruncated := by
        refine (NatTrans.comp_app _ _ _).trans ((congrArg (· ≫ _) (eqToHom_app _ _)).trans ?_)
        exact Category.id_comp _
      refine Iff.trans ?_ (isHomotopyLimit_iff (MapEdge.component β β₀ rfl z) ?_).symm
      · refine forall_congr' fun a => ?_
        rw [hz]
        rfl
      · refine congrArg SSet.yonedaEquiv ((MonoidalClosed.curry_natural_left _ _).symm.trans ?_)
        rw [Category.assoc]
    have hall := hgen (shiftUniversal b) inferInstance inferInstance (fun x hx n => by
      obtain ⟨z, hz⟩ : ∃ z : C _⦋0⦌, HomotopyCategory.mk (V := (truncation 2).obj C) z =
          (shiftFunctor (StableHomotopy hC) n).obj x :=
        HomotopyCategory.mk_surjective (V := (truncation 2).obj C) _
      exact (congrArg (IsUniversalAt b) hz).mp ((hb z).2 (isHomotopyLimit_of_isFinalCone
        (h𝒢 x hx n z hz D T) (by rw [← Category.assoc, ap₀, const_comp]))))
      (HomotopyCategory.mk (V := (truncation 2).obj C) y) 0
    exact (hb y).1 (hall.of_retract (Retract.ofIso ((shiftFunctorZero _ ℤ).app _).symm))
  exact isFinalCone_of_isHomotopyLimit ap₀
    (key hE (𝟙 E) (isEquivalence_of_isIso (𝟙 E)).isRightExact)
    fun Z => key (isStableCategory_ihom Z hE) (constFunctor Z E) (hc Z E)

end SatakeTheory

end
