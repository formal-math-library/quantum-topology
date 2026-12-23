import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.LinearFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.NoetherianGenerators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TelescopeHomology
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Telescopes along steps that are combinations of scalars

Let the steps of a sequence be combinations of scalars `t i` on the maps from a compact object `O`.
If each of these maps is killed by powers of all `t i`, it becomes zero after finitely many steps,
and there are no maps from `O` to the telescope of the sequence.

In a monoidal category, tensoring with a section `κ` of `E` and then multiplying gives steps of this
kind as soon as `κ` is a combination of sections of `E` with coefficients `t i`.

## Main results

* `MainEquivalence.exists_comp_map_stepTo_eq_zero`: maps that become zero.
* `MainEquivalence.comp_map_section_eq_sum`: tensoring with a section.
* `MainEquivalence.eq_zero_of_telescope`: maps to the telescope.
-/

universe w v v' u u'

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated Triangulated.CompactThick
open Functor.LaxMonoidal Functor.OplaxMonoidal
open SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

section Steps

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] {ι : Type*} [Fintype ι] {F : C ⥤ D} {W : ℕ → C} {s : ∀ n, W n ⟶ W (n + 1)}
  {O : D} {t : ι → End O} (ht : ∀ i j, Commute (t i) (t j))
  {q : ∀ n, ι → (F.obj (W n) ⟶ F.obj (W (n + 1)))}
  (hs : ∀ n (v : O ⟶ F.obj (W n)), v ≫ F.map (s n) = ∑ i, (t i : O ⟶ O) ≫ v ≫ q n i)

include ht hs

/-- A map killed by the powers `t i ^ m i` is zero after more steps than the sum of the `m i`. -/
theorem comp_map_stepTo_eq_zero {M n : ℕ} {m : ι → ℕ} (hm : ∑ i, m i ≤ M)
    (v : O ⟶ F.obj (W n)) (hv : ∀ i, (t i ^ m i : End O) ≫ v = 0) :
    v ≫ F.map (stepTo W s n (n + 1 + M)) = 0 := by
  classical
  induction M generalizing n m with
  | zero =>
    rw [add_zero, stepTo_succ W s n.lt_succ_self, stepTo_self, Category.comp_id, hs]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h := hv i
    rw [(Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hm)) i hi, pow_zero] at h
    have h' : v = 0 := (Category.id_comp v).symm.trans h
    simp [h']
  | succ M ih =>
    rw [stepTo_succ W s (by omega), F.map_comp, ← Category.assoc, hs, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases hi' : m i with _ | a
    · have h := hv i
      rw [hi', pow_zero] at h
      have h' : v = 0 := (Category.id_comp v).symm.trans h
      simp [h']
    · rw [show n + 1 + (M + 1) = n + 1 + 1 + M by omega]
      refine ih (m := Function.update m i a) ?_ _ fun j => ?_
      · rw [Finset.sum_update_of_mem hi]
        rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hi, hi'] at hm
        omega
      · have h : (t j ^ Function.update m i a j : End O) ≫ (t i : O ⟶ O) ≫ v = 0 := by
          rcases eq_or_ne j i with rfl | hj
          · rw [Function.update_self, ← Category.assoc]
            have := hv j
            rw [hi', pow_succ'] at this
            exact this
          · rw [Function.update_of_ne hj, ← Category.assoc]
            have h₁ : (t j ^ m j : End O) ≫ (t i : O ⟶ O) = (t i : O ⟶ O) ≫ (t j ^ m j : End O) :=
              ((ht i j).pow_right (m j)).eq
            rw [h₁, Category.assoc, hv, Limits.comp_zero]
        rw [reassoc_of% h]
        simp

/-- **Maps that powers of scalars kill** become zero along the sequence. -/
theorem exists_comp_map_stepTo_eq_zero
    (h : ∀ i n (v : O ⟶ F.obj (W n)), ∃ N : ℕ, (t i ^ N : End O) ≫ v = 0) {n : ℕ}
    (v : O ⟶ F.obj (W n)) : ∃ m, n ≤ m ∧ v ≫ F.map (stepTo W s n m) = 0 := by
  choose m hm using fun i => h i n v
  exact ⟨_, by omega, comp_map_stepTo_eq_zero ht hs le_rfl v hm⟩

end Steps

section Monoidal

/-- An endomorphism of the unit acts on the unit as itself. -/
theorem unitScalar_unit {D : Type*} [Category* D] [MonoidalCategory D] (a : End (𝟙_ D)) :
    unitScalar a (𝟙_ D) = a := by
  simpa using unitScalar_of_iso (Iso.refl (𝟙_ D)) a

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D] {ι : Type*}
  [Fintype ι] (G : C ⥤ D) [G.Monoidal]

/-- Endomorphisms of the unit commute. -/
theorem commute_end_unit {D : Type*} [Category* D] [MonoidalCategory D] (a b : End (𝟙_ D)) :
    Commute a b := by
  have h := comp_unitScalar a b
  rwa [unitScalar_unit] at h

/-- **Tensoring with a section** that is a combination of sections. -/
theorem comp_map_section_eq_sum (K : C) {E W W' : C} {κ : 𝟙_ C ⟶ E} (m : E ⊗ W ⟶ W')
    {t : ι → End (𝟙_ D)} {e : ι → (𝟙_ D ⟶ G.obj E)}
    (hκ : ε G ≫ G.map κ = ∑ i, (t i : 𝟙_ D ⟶ 𝟙_ D) ≫ e i) (v : 𝟙_ D ⟶ G.obj (K ⊗ W)) :
    v ≫ G.map (K ◁ ((λ_ W).inv ≫ κ ▷ W ≫ m)) = ∑ i, (t i : 𝟙_ D ⟶ 𝟙_ D) ≫ v ≫ δ G K W ≫
      G.obj K ◁ ((λ_ (G.obj W)).inv ≫ e i ▷ G.obj W ≫ μ G E W ≫ G.map m) ≫ μ G K W' := by
  have h₁ : G.map ((λ_ W).inv ≫ κ ▷ W ≫ m) =
      (λ_ (G.obj W)).inv ≫ (ε G ≫ G.map κ) ▷ G.obj W ≫ μ G E W ≫ G.map m := by simp
  have h₂ : v ≫ G.map (K ◁ ((λ_ W).inv ≫ κ ▷ W ≫ m)) =
      v ≫ δ G K W ≫ G.obj K ◁ G.map ((λ_ W).inv ≫ κ ▷ W ≫ m) ≫ μ G K W' := by simp
  have h₄ (i : ι) : (λ_ (G.obj W)).inv ≫ ((t i : 𝟙_ D ⟶ 𝟙_ D) ≫ e i) ▷ G.obj W =
      unitScalar (t i) _ ≫ (λ_ (G.obj W)).inv ≫ e i ▷ G.obj W := by
    simp [unitScalar]
  rw [h₂, h₁, hκ]
  simp only [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum, whiskerLeft_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reassoc_of% h₄ i, MonoidalCategory.whiskerLeft_comp, whiskerLeft_unitScalar, Category.assoc,
    ← Category.assoc (δ G K W), comp_unitScalar, Category.assoc, ← Category.assoc v,
    comp_unitScalar, unitScalar_unit, Category.assoc]

end Monoidal

section Telescope

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproducts.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F]

/-- **A compact object has no maps to a telescope** if its maps to the terms become zero. -/
theorem eq_zero_of_telescope {O : D} (hO : factorsFiniteSums.{w} D O) {W : ℕ → C}
    {s : ∀ n, W n ⟶ W (n + 1)} {T : C} {a : _ ⟶ T} {b : T ⟶ _}
    (hT : Triangle.mk (telescopeMap.{w} W s) a b ∈ distTriang C)
    (h : ∀ n (v : O ⟶ F.obj (W n)), ∃ m, n ≤ m ∧ v ≫ F.map (stepTo W s n m) = 0)
    (x : O ⟶ F.obj T) : x = 0 := by
  let K := preadditiveCoyoneda.obj (op O)
  have (Y : ULift.{w} ℕ → D) := Vanishing.preservesColimit_preadditiveCoyonedaObj (hO Y)
  have : PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) K :=
    have := preservesColimitsOfShape_of_discrete (J := ULift.{w} ℕ) (preadditiveCoyonedaObj O)
    inferInstanceAs (PreservesColimitsOfShape _
      (preadditiveCoyonedaObj O ⋙ forget₂ _ AddCommGrpCat.{v'}))
  obtain ⟨n, (y : O ⟶ F.obj (W n)), rfl⟩ := exists_map_telescope_eq hT (F ⋙ K) x
  obtain ⟨m, hm, h₀⟩ := h n y
  have h₁ := stepTo_ι_comp (a := a) (comp_distTriang_mor_zero₁₂ _ hT) hm
  change y ≫ F.map (Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩ ≫ a) = 0
  rw [← h₁, F.map_comp, reassoc_of% h₀, zero_comp]

end Telescope

end MainEquivalence

end
