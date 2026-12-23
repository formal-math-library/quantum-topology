import Canon.MainEquivalence.FixedPart
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Sums of invariant parts

Let a finite group `Γ` act on all objects of a linear category `C`, and trivially on `Z`.  Finitely
many maps `X i ⟶ Z` present `Z` as the sum of the invariant parts of the `X i` if they do so after
functors that detect isomorphisms.  There it is enough to look at maps out of these objects.

## Main results

* `SatakeTheory.MainEquivalence.bijective_sum_of_restrictions`: maps to such a sum.
-/

open CategoryTheory Category Limits

namespace SatakeTheory.MainEquivalence

variable {k : Type*} [Field k] [CharZero k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [IsIdempotentComplete C] [HasFiniteBiproducts C] {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* CatCenter C) {I : Type*}

include k in
/-- **Maps to a sum of invariant parts** are families of invariant maps. -/
theorem bijective_sum_of_restrictions [Fintype I] {J : Type*} {D : J → Type*}
    [∀ j, Category* (D j)] [∀ j, Preadditive (D j)] (c : ∀ j, C ⥤ D j) [∀ j, (c j).Additive]
    (hc : ∀ {X Y : C} (f : X ⟶ Y), (∀ j, IsIso ((c j).map f)) → IsIso f) {X : I → C} {Z : C}
    (ψ : ∀ i, X i ⟶ Z) (hZ : ∀ z, (ρ z).app Z = 𝟙 Z)
    (h : ∀ j (L : D j) (h : ∀ i, (c j).obj (X i) ⟶ L),
      (∀ i z, (c j).map ((ρ z).app (X i)) ≫ h i = h i) →
        ∃! α : (c j).obj Z ⟶ L, ∀ i, (c j).map (ψ i) ≫ α = h i) (A : C) :
    Function.Bijective fun g : ∀ i, {g : A ⟶ X i // ∀ z, g ≫ (ρ z).app (X i) = g} =>
      ∑ i, (g i).1 ≫ ψ i := by
  let P (i : I) : C := (fixedPart k ρ).obj (X i)
  let ι (i : I) : P i ⟶ X i := (fixedPartι k ρ).app (X i)
  let π (i : I) : X i ⟶ P i := (fixedPartπ k ρ).app (X i)
  have hι (i : I) : ι i ≫ π i = 𝟙 (P i) := fixedPartι_π_app k ρ (X i)
  have hπρ (i : I) (z : Γ) : (ρ z).app (X i) ≫ π i = π i := by
    rw [← CatCenter.naturality, app_fixedPart, comp_id]
  have hιρ (i : I) (z : Γ) : ι i ≫ (ρ z).app (X i) = ι i := by
    rw [CatCenter.naturality, app_fixedPart, id_comp]
  have hπι (i : I) : π i ≫ ι i ≫ ψ i = ψ i := by
    have hp (N : C) := congrArg (fun t => NatTrans.app t N) (fixedPartπ_ι k ρ)
    have h := comp_fixedPartπ_ι k ρ (f := ψ i) fun z => by rw [hZ, comp_id]
    rw [← assoc]
    refine ((congrArg (· ≫ ψ i) (hp (X i))).trans ?_).trans h
    exact (CatCenter.naturality _ _).symm.trans (congrArg (ψ i ≫ ·) (hp Z).symm)
  have htot : ∑ i, biproduct.π P i ≫ biproduct.ι P i = 𝟙 (⨁ P) :=
    IsBilimit.total (biproduct.isBilimit P)
  let θ : ⨁ P ⟶ Z := biproduct.desc fun i => ι i ≫ ψ i
  have hθ (i : I) : biproduct.ι P i ≫ θ = ι i ≫ ψ i := biproduct.ι_desc ..
  have hψ (i : I) : (π i ≫ biproduct.ι P i) ≫ θ = ψ i := by rw [assoc, hθ, hπι]
  have : IsIso θ := hc θ fun j => isIso_of_coyoneda_map_bijective _ fun L => by
    have key (β : (c j).obj (⨁ P) ⟶ L) := h j L
      (fun i => (c j).map (π i ≫ biproduct.ι P i) ≫ β) fun i z => by
        rw [← Functor.map_comp_assoc, ← assoc, hπρ]
    refine ⟨fun α α' hα => ?_, fun β => ?_⟩
    · refine (key ((c j).map θ ≫ α)).unique (fun i => ?_) fun i => ?_
      · rw [← Functor.map_comp_assoc, hψ]
      · rw [show (c j).map θ ≫ α = (c j).map θ ≫ α' from hα, ← Functor.map_comp_assoc, hψ]
    · obtain ⟨α, hα, -⟩ := key β
      have hs (β : (c j).obj (⨁ P) ⟶ L) :
          β = ∑ i, (c j).map (biproduct.π P i) ≫ (c j).map (biproduct.ι P i) ≫ β := by
        simpa [Preadditive.sum_comp] using congrArg (fun t => (c j).map t ≫ β) htot.symm
      refine ⟨α, (hs _).trans ((Finset.sum_congr rfl fun i _ => ?_).trans (hs β).symm)⟩
      rw [← Functor.map_comp_assoc (c j) _ θ, hθ, Functor.map_comp_assoc, hα,
        ← Functor.map_comp_assoc (c j) (ι i), reassoc_of% hι i]
  have key (f : A ⟶ ⨁ P) : f ≫ θ = ∑ i, (f ≫ biproduct.π P i ≫ ι i) ≫ ψ i := by
    have e := congrArg (fun t => f ≫ t ≫ θ) htot
    simpa [Preadditive.sum_comp, Preadditive.comp_sum, hθ] using e.symm
  have hs (g : ∀ i, {g : A ⟶ X i // ∀ z, g ≫ (ρ z).app (X i) = g}) :
      biproduct.lift (fun i => (g i).1 ≫ π i) ≫ θ = ∑ i, (g i).1 ≫ ψ i := by
    rw [key]
    exact Finset.sum_congr rfl fun i _ => by rw [biproduct.lift_π_assoc, assoc, assoc, hπι]
  refine ⟨fun g g' h => funext fun i => Subtype.ext ?_, fun f => ?_⟩
  · have e := congrArg (· ≫ biproduct.π P i ≫ ι i)
      ((cancel_mono θ).1 ((hs g).trans (h.trans (hs g').symm)))
    simp only [biproduct.lift_π_assoc, assoc] at e
    rwa [comp_fixedPartπ_ι k ρ (g i).2, comp_fixedPartπ_ι k ρ (g' i).2] at e
  · refine ⟨fun i => ⟨(f ≫ inv θ) ≫ biproduct.π P i ≫ ι i, fun z => ?_⟩, (key _).symm.trans ?_⟩
    · simp only [assoc, hιρ]
    · rw [assoc, IsIso.inv_hom_id, comp_id]

end SatakeTheory.MainEquivalence
