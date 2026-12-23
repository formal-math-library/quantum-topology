import Canon.MainEquivalence.FixedPart
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Maps to a sum of couniversal parts

Let a finite group `Γ` act on all objects of a linear category `C`, and let finitely many functors
`S i` detect isomorphisms.  Let each of them have couniversal arrows `R ⟶ Z` such that maps to `R`
on the charts are families of maps to `Z` over `Γ`, and such that the other functors kill `R`.  Then
an object on which `Γ` acts trivially is a sum of parts, one for each functor, and maps to it are
families of invariant maps on the charts.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_map_of_couniversal_split`
-/

open CategoryTheory Category Limits

namespace SatakeTheory.MainEquivalence

variable {k : Type*} [Field k] [CharZero k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [IsIdempotentComplete C] [HasFiniteBiproducts C] {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* CatCenter C) {I : Type*}

include k in
/-- **Maps to an object on which the group acts trivially** are families of invariant maps. -/
theorem existsUnique_map_of_couniversal_split [Finite I] {D : I → Type*} [∀ i, Category* (D i)]
    [∀ i, Preadditive (D i)] (S : ∀ i, C ⥤ D i) [∀ i, (S i).Additive]
    (hS : ∀ {X Y : C} (f : X ⟶ Y), (∀ i, IsIso ((S i).map f)) → IsIso f)
    (hR : ∀ i (Z : D i), ∃ (R : C) (ε : (S i).obj R ⟶ Z),
      (∀ N, Function.Bijective fun f : N ⟶ R => (S i).map f ≫ ε) ∧
      (∀ V : D i, Function.Bijective fun (g : V ⟶ (S i).obj R) (z : Γ) =>
        g ≫ (S i).map ((ρ z).app R) ≫ ε) ∧
      ∀ j, j ≠ i → IsZero ((S j).obj R))
    {M N : C} (hN : ∀ z, (ρ z).app N = 𝟙 N) (h : ∀ i, (S i).obj M ⟶ (S i).obj N)
    (hh : ∀ i z, (S i).map ((ρ z).app M) ≫ h i = h i) :
    ∃! f : M ⟶ N, ∀ i, (S i).map f = h i := by
  classical
  choose R ε hε hV hz using fun i => hR i ((S i).obj N)
  choose v hv using fun i => (hε i N).2 (𝟙 _)
  choose u hu using fun i => (hε i M).2 (h i)
  dsimp only at hv hu
  have hvρ (i : I) (z : Γ) : v i ≫ (ρ z).app (R i) = v i := by
    rw [CatCenter.naturality, hN, id_comp]
  have huρ (i : I) (z : Γ) : u i ≫ (ρ z).app (R i) = u i := (hε i M).1 (by
    dsimp only
    rw [CatCenter.naturality, Functor.map_comp, assoc, hu, hh])
  -- the invariant parts
  let P (i : I) : C := (fixedPart k ρ).obj (R i)
  let ι (i : I) : P i ⟶ R i := (fixedPartι k ρ).app (R i)
  let π (i : I) : R i ⟶ P i := (fixedPartπ k ρ).app (R i)
  have hιπ (i : I) : ι i ≫ π i = 𝟙 (P i) := fixedPartι_π_app k ρ (R i)
  have hιρ (i : I) (z : Γ) : ι i ≫ (ρ z).app (R i) = ι i := by
    rw [CatCenter.naturality, app_fixedPart, id_comp]
  have hvι (i : I) : v i ≫ π i ≫ ι i = v i := comp_fixedPartπ_ι k ρ (hvρ i)
  have huι (i : I) : u i ≫ π i ≫ ι i = u i := comp_fixedPartπ_ι k ρ (huρ i)
  -- the part of `i` is `N` on the chart `i`
  have hw (i : I) : (S i).map (v i ≫ π i) ≫ (S i).map (ι i) ≫ ε i = 𝟙 _ ∧
      ((S i).map (ι i) ≫ ε i) ≫ (S i).map (v i ≫ π i) = 𝟙 _ := by
    have h₁ : (S i).map (v i ≫ π i) ≫ (S i).map (ι i) ≫ ε i = 𝟙 _ := by
      rw [← Functor.map_comp_assoc, assoc, hvι, hv]
    refine ⟨h₁, ?_⟩
    have h₂ : ((S i).map (ι i) ≫ ε i) ≫ (S i).map (v i) = (S i).map (ι i) := by
      refine (hV i _).1 (funext fun z => ?_)
      dsimp only
      rw [assoc, assoc, ← Functor.map_comp_assoc, hvρ, hv, comp_id, ← Functor.map_comp_assoc, hιρ]
    rw [Functor.map_comp, ← assoc, h₂, ← Functor.map_comp, hιπ, CategoryTheory.Functor.map_id]
  have hP (i j : I) (hij : j ≠ i) : IsZero ((S j).obj (P i)) := by
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← hιπ, Functor.map_comp,
      (hz i j hij).eq_zero_of_tgt ((S j).map (ι i)), zero_comp]
  have := Fintype.ofFinite I
  let w : N ⟶ ⨁ P := biproduct.lift fun i => v i ≫ π i
  have hS' : IsIso w := hS w fun j => by
    have key : (S j).map (biproduct.π P j ≫ biproduct.ι P j) = 𝟙 _ := by
      have h₀ : ∑ i, biproduct.π P i ≫ biproduct.ι P i = 𝟙 (⨁ P) :=
        IsBilimit.total (biproduct.isBilimit P)
      rw [← CategoryTheory.Functor.map_id, ← h₀, Functor.map_sum,
        Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => ?_]
      rw [Functor.map_comp, (hP i j hi.symm).eq_zero_of_tgt ((S j).map (biproduct.π P i)),
        zero_comp]
    have h₁ : w ≫ biproduct.π P j = v j ≫ π j := biproduct.lift_π ..
    have h₂ : (S j).map w = (S j).map (v j ≫ π j) ≫ (S j).map (biproduct.ι P j) := by
      rw [← comp_id ((S j).map w), ← key, ← Functor.map_comp, ← Functor.map_comp, ← assoc, h₁]
    refine ⟨(S j).map (biproduct.π P j) ≫ (S j).map (ι j) ≫ ε j, ?_, ?_⟩
    · rw [← Functor.map_comp_assoc, h₁, (hw j).1]
    · rw [h₂, assoc, ← assoc ((S j).map (ι j) ≫ ε j), (hw j).2, id_comp, ← Functor.map_comp, key]
  have hπ (i : I) : w ≫ biproduct.π P i = v i ≫ π i := biproduct.lift_π ..
  let f : M ⟶ N := biproduct.lift (fun i => u i ≫ π i) ≫ inv w
  have hf (i : I) : f ≫ v i = u i := by
    rw [← hvι, ← assoc (v i), ← hπ, assoc, assoc, IsIso.inv_hom_id_assoc, biproduct.lift_π_assoc,
      assoc, huι]
  refine ⟨f, fun i => ?_, fun g hg => ?_⟩
  · rw [← comp_id ((S i).map f), ← hv, ← Functor.map_comp_assoc, hf, hu]
  · have h₁ (i : I) : g ≫ v i = u i := (hε i M).1 (by
      dsimp only
      rw [Functor.map_comp, assoc, hv, comp_id, hg, hu])
    refine (cancel_mono w).1 (biproduct.hom_ext _ _ fun i => ?_)
    rw [assoc, hπ, assoc, hπ, ← assoc, h₁, ← assoc, hf]

end SatakeTheory.MainEquivalence
