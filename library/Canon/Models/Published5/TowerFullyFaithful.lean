import Canon.Published5.TowerBimodule.Monoidal
import Mathlib.Order.Filter.Finite

/-!
# The realisation by bimodules over a tower algebra is fully faithful

## Main results

* `Published5.towerRealization.faithful`: if tensoring with the objects of the sequence is faithful,
  then the realisation by bimodules is faithful on the objects with a frame.
* `Published5.towerRealization.full`: if the unit object is a direct summand of `Q`, then the
  realisation by bimodules for the constant sequence `Q` is full on the objects with a frame.
-/

namespace Published5

open CategoryTheory MonoidalCategory Filter

universe w v u

namespace Tower

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism `Z ⊗ h` from `(Z ⊗ Y) ⊗ U` to `(Z ⊗ Y) ⊗ V`. -/
def whisker (Z : C) {Y U V : C} (h : Y ⊗ U ⟶ Y ⊗ V) : (Z ⊗ Y) ⊗ U ⟶ (Z ⊗ Y) ⊗ V :=
  (α_ Z Y U).hom ≫ Z ◁ h ≫ (α_ Z Y V).inv

theorem whisker_comp_left (Z : C) {Y U V : C} (a : Y ⟶ Y) (h : Y ⊗ U ⟶ Y ⊗ V) :
    whisker Z (a ▷ U ≫ h) = (Z ◁ a) ▷ U ≫ whisker Z h := by
  simp [whisker]

theorem whisker_comp_right (Z : C) {Y U V : C} (h : Y ⊗ U ⟶ Y ⊗ V) (a : Y ⟶ Y) :
    whisker Z (h ≫ a ▷ V) = whisker Z h ≫ (Z ◁ a) ▷ V := by
  simp [whisker]

theorem whisker_whiskerLeft (Z Y : C) {U V : C} (g : U ⟶ V) :
    whisker Z (Y ◁ g) = (Z ⊗ Y) ◁ g := by
  simp [whisker]

theorem whisker_injective {Z Y U V : C} [(tensorLeft Z).Faithful] {g h : Y ⊗ U ⟶ Y ⊗ V}
    (e : whisker Z g = whisker Z h) : g = h :=
  (tensorLeft Z).map_injective (by simpa [whisker] using e)

theorem whiskerLeft_injective {X : ℕ → C} (hX : ∀ n, (tensorLeft (X n)).Faithful) {n : ℕ}
    {U V : C} {g h : U ⟶ V} (e : towerObj X n ◁ g = towerObj X n ◁ h) : g = h := by
  induction n with
  | zero =>
    replace e : 𝟙_ C ◁ g = 𝟙_ C ◁ h := e
    simpa using e
  | succ n ih =>
    have := hX n
    refine ih (whisker_injective (Z := X n) ?_)
    rw [whisker_whiskerLeft, whisker_whiskerLeft]
    exact e

section

variable {Q : C} (r : Retract (𝟙_ C) Q)

include r

theorem faithful_tensorLeft : (tensorLeft Q).Faithful where
  map_injective {Y Z f g} e := by
    have h (f : Y ⟶ Z) : f = (λ_ _).inv ≫ r.i ▷ _ ≫ Q ◁ f ≫ r.r ▷ _ ≫ (λ_ _).hom := by
      rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, r.retract]
      simp
    rw [h f, h g]
    exact congrArg (fun f => (λ_ _).inv ≫ r.i ▷ _ ≫ f ≫ r.r ▷ _ ≫ (λ_ _).hom) e

theorem exists_whisker_eq {Y U V : C} (h : (Q ⊗ Y) ⊗ U ⟶ (Q ⊗ Y) ⊗ V)
    (H : ∀ a : Q ⊗ (Q ⊗ Y) ⟶ Q ⊗ (Q ⊗ Y), a ▷ U ≫ whisker Q h = whisker Q h ≫ a ▷ V) :
    ∃ h', whisker Q h' = h := by
  let j (Y : C) : Y ⟶ Q ⊗ Y := (λ_ Y).inv ≫ r.i ▷ Y
  let q (Y : C) : Q ⊗ Y ⟶ Y := r.r ▷ Y ≫ (λ_ Y).hom
  have hjq (Y : C) : j Y ≫ q Y = 𝟙 Y := by
    simp only [j, q, Category.assoc]
    rw [← comp_whiskerRight_assoc, r.retract]
    simp
  have hj : j (Q ⊗ Y) ▷ U ≫ whisker Q h = h ≫ j (Q ⊗ Y) ▷ V := by
    simp only [j, whisker, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    simp
  refine ⟨j Y ▷ U ≫ h ≫ q Y ▷ V, ?_⟩
  calc whisker Q (j Y ▷ U ≫ h ≫ q Y ▷ V)
    _ = (Q ◁ j Y) ▷ U ≫ whisker Q h ≫ (Q ◁ q Y ≫ j (Q ⊗ Y)) ▷ V ≫ q (Q ⊗ Y) ▷ V := by
      rw [← comp_whiskerRight, Category.assoc, hjq, Category.comp_id]
      simp [whisker]
    _ = (Q ◁ (j Y ≫ q Y) ≫ j (Q ⊗ Y)) ▷ U ≫ whisker Q h ≫ q (Q ⊗ Y) ▷ V := by
      rw [← reassoc_of% H]
      simp
    _ = h := by
      rw [hjq, whiskerLeft_id, Category.id_comp, reassoc_of% hj, ← comp_whiskerRight, hjq,
        id_whiskerRight, Category.comp_id]

/-- Let the unit object be a direct summand of `Q`. If `Q ⊗ h` commutes with the endomorphisms of
`Q ⊗ P n`, then `h` comes from a morphism from `U` to `V`. -/
theorem exists_whiskerLeft_eq {U V : C} (n : ℕ)
    (h : towerObj (fun _ => Q) n ⊗ U ⟶ towerObj (fun _ => Q) n ⊗ V)
    (H : ∀ a : Q ⊗ towerObj (fun _ => Q) n ⟶ Q ⊗ towerObj (fun _ => Q) n,
      a ▷ U ≫ whisker Q h = whisker Q h ≫ a ▷ V) :
    ∃ g, towerObj (fun _ => Q) n ◁ g = h := by
  have := faithful_tensorLeft r
  induction n with
  | zero =>
    change 𝟙_ C ⊗ U ⟶ 𝟙_ C ⊗ V at h
    exact ⟨(λ_ U).inv ≫ h ≫ (λ_ V).hom, (id_whiskerLeft _).trans (by simp)⟩
  | succ n ih =>
    obtain ⟨h, rfl⟩ := exists_whisker_eq r h H
    obtain ⟨g, rfl⟩ := ih h fun a => whisker_injective (Z := Q) (by
      rw [whisker_comp_left, whisker_comp_right]
      exact H (Q ◁ a))
    exact ⟨g, (whisker_whiskerLeft _ _ _).symm⟩

end

end Tower

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : ℕ → C} {U V : C}

namespace Tower

theorem sum_whiskerHom {ι : Type} [Fintype ι] (Z : C) {Y : C} (v : ι → (Y ⟶ Y ⊗ V))
    (w : ι → (Y ⊗ U ⟶ Y)) : ∑ i, ((α_ Z Y U).hom ≫ Z ◁ w i) ≫ whiskerHom k Z Y V (v i) =
      whisker Z (∑ i, w i ≫ v i) := by
  simp [whisker, whiskerHom, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp]

theorem sum_whiskerHom_eq {ι : Type} [Fintype ι] (Z : C) {Y : C} {v : ι → (Y ⟶ Y ⊗ U)}
    {w : ι → (Y ⊗ U ⟶ Y)} (h : ∑ i, w i ≫ v i = 𝟙 _) :
    ∑ i, ((α_ Z Y U).hom ≫ Z ◁ w i) ≫ whiskerHom k Z Y U (v i) = 𝟙 _ := by
  rw [sum_whiskerHom, h, whisker, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

theorem exists_sum_homMap_eq {n : ℕ} {ι : Type} [Fintype ι]
    {v : ι → (towerObj X n ⟶ towerObj X n ⊗ U)} {w : ι → (towerObj X n ⊗ U ⟶ towerObj X n)}
    (h : ∑ i, w i ≫ v i = 𝟙 _) (N : ℕ) (hN : n ≤ N) :
    ∃ w : ι → (towerObj X N ⊗ U ⟶ towerObj X N), ∑ i, w i ≫ homMap k X U n N hN (v i) = 𝟙 _ := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨w, by simpa only [homMap_self]⟩
  | succ N hN ih =>
    obtain ⟨w, h⟩ := ih
    simp only [homMap_succ k X U _ _ hN]
    exact ⟨_, sum_whiskerHom_eq (X N) h⟩

end Tower

namespace towerBimodule

/-- A map of bimodules is determined by its values on the morphisms `v i` of a frame. -/
theorem apply_of {n : ℕ} {ι : Type} [Fintype ι] {v : ι → (towerObj X n ⟶ towerObj X n ⊗ U)}
    {w : ι → (towerObj X n ⊗ U ⟶ towerObj X n)} (h : ∑ i, w i ≫ v i = 𝟙 _)
    (φ : towerBimodule k X U ⟶ towerBimodule k X V) {u : ι → (towerObj X n ⟶ towerObj X n ⊗ V)}
    (hu : ∀ i, φ.hom (of k X U n (v i)) = of k X V n (u i))
    (f : towerObj X n ⟶ towerObj X n ⊗ U) :
    φ.hom (of k X U n f) = of k X V n (f ≫ ∑ i, w i ≫ u i) := by
  have h1 : f = ∑ i, (f ≫ w i) ≫ v i := by
    simp only [Category.assoc, ← Preadditive.comp_sum, h, Category.comp_id]
  have h2 : f ≫ ∑ i, w i ≫ u i = ∑ i, (f ≫ w i) ≫ u i := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
  rw [h2, map_sum]
  conv_lhs => rw [h1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← right_smul_of, ← right_smul_of, map_smul, hu]

theorem whiskerRight_comp_sum {n : ℕ} {ι : Type} [Fintype ι]
    {v : ι → (towerObj X n ⟶ towerObj X n ⊗ U)} {w : ι → (towerObj X n ⊗ U ⟶ towerObj X n)}
    (h : ∑ i, w i ≫ v i = 𝟙 _) (φ : towerBimodule k X U ⟶ towerBimodule k X V)
    {u : ι → (towerObj X n ⟶ towerObj X n ⊗ V)}
    (hu : ∀ i, φ.hom (of k X U n (v i)) = of k X V n (u i))
    (hX : ∀ m ≥ n, (tensorLeft (X m)).Faithful) (a : towerObj X n ⟶ towerObj X n) :
    a ▷ U ≫ ∑ i, w i ≫ u i = (∑ i, w i ≫ u i) ≫ a ▷ V := by
  have h1 (f : towerObj X n ⟶ towerObj X n ⊗ U) :
      f ≫ a ▷ U ≫ ∑ i, w i ≫ u i = f ≫ (∑ i, w i ≫ u i) ≫ a ▷ V := by
    refine injective_of (k := k) n hX ?_
    rw [← Category.assoc, ← apply_of h φ hu, ← left_smul_of, map_smul, apply_of h φ hu,
      left_smul_of, Category.assoc]
  have h2 (x : towerObj X n ⊗ U ⟶ towerObj X n ⊗ V) : x = ∑ i, w i ≫ v i ≫ x := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, h, Category.id_comp]
  rw [h2 (a ▷ U ≫ _), h2 (_ ≫ a ▷ V)]
  exact Finset.sum_congr rfl fun i _ => by rw [h1]

theorem exists_frame (hU : HasTowerFrame X U) (φ : towerBimodule k X U ⟶ towerBimodule k X V) :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (v : ι → (towerObj X n ⟶ towerObj X n ⊗ U))
      (w : ι → (towerObj X n ⊗ U ⟶ towerObj X n)) (u : ι → (towerObj X n ⟶ towerObj X n ⊗ V)),
        ∑ i, w i ≫ v i = 𝟙 _ ∧ ∀ i, φ.hom (of k X U n (v i)) = of k X V n (u i) := by
  obtain ⟨n, ι, _, v, w, h⟩ := hU
  obtain ⟨N, hu, hN⟩ := ((eventually_all.2 fun i => eventually (φ.hom (of k X U n (v i)))).and
    (eventually_ge_atTop n)).exists
  choose u hu using hu
  obtain ⟨w, h⟩ := Tower.exists_sum_homMap_eq (k := k) h N hN
  exact ⟨N, ι, _, _, w, u, h, fun i => by rw [of_homMap, hu]⟩

/-- Let the unit object be a direct summand of `Q`. Then, for an object `U` with a frame, each map
from the bimodule of `U` to that of `V` comes from a morphism from `U` to `V`. -/
theorem map_surjective {Q : C} (r : Retract (𝟙_ C) Q) (hU : HasTowerFrame (fun _ : ℕ => Q) U)
    (φ : towerBimodule k (fun _ => Q) U ⟶ towerBimodule k (fun _ => Q) V) : ∃ g, map g = φ := by
  obtain ⟨N, ι, _, v, w, u, h, hu⟩ := exists_frame hU φ
  obtain ⟨g, hg⟩ := Tower.exists_whiskerLeft_eq r N (∑ i, w i ≫ u i) fun a => by
    rw [← Tower.sum_whiskerHom (k := k)]
    exact whiskerRight_comp_sum (n := N + 1) (Tower.sum_whiskerHom_eq (k := k) Q h) φ (fun i =>
      (congrArg φ.hom (of_whiskerLeft N _)).trans ((hu i).trans (of_whiskerLeft N (u i)).symm))
        (fun _ _ => Tower.faithful_tensorLeft r) a
  refine ⟨g, hom_ext fun m f => ?_⟩
  obtain ⟨w', h'⟩ := Tower.exists_sum_homMap_eq (k := k) h (max m N) (le_max_right m N)
  rw [← of_homMap m _ (le_max_left m N)]
  refine (apply_of h' (map g) (u := fun i => Tower.homMap k _ V N _ (le_max_right m N) (u i))
    (fun i => ?_) _).trans (apply_of h' φ (fun i => ?_) _).symm
  · rw [of_homMap, of_homMap, map_of, hg, ← hu, apply_of h φ hu]
  · rw [of_homMap, of_homMap, hu]

theorem map_injective (hX : ∀ n, (tensorLeft (X n)).Faithful) (hU : HasTowerFrame X U)
    {g g' : U ⟶ V} (e : map (k := k) (X := X) g = map g') : g = g' := by
  obtain ⟨n, ι, _, v, w, h⟩ := hU
  have h1 (i : ι) : v i ≫ towerObj X n ◁ g = v i ≫ towerObj X n ◁ g' := by
    refine injective_of (k := k) n (fun m _ => hX m) ?_
    rw [← map_of, e, map_of]
  refine Tower.whiskerLeft_injective hX (n := n) ?_
  rw [← Category.id_comp (_ ◁ g), ← Category.id_comp (_ ◁ g'), ← h, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, Category.assoc, h1]

end towerBimodule

namespace towerRealization

/-- If tensoring with the objects of the sequence is faithful, then the realisation by bimodules is
faithful on the objects with a frame. -/
theorem faithful (hX : ∀ n, (tensorLeft (X n)).Faithful) :
    ((HasTowerFrame X).ι ⋙ towerRealization k X).Faithful where
  map_injective {U _ _ _} e := ObjectProperty.hom_ext _ (towerBimodule.map_injective hX U.2 e)

/-- If the unit object is a direct summand of `Q`, then the realisation by bimodules for the
constant sequence `Q` is full on the objects with a frame. -/
theorem full {Q : C} (r : Retract (𝟙_ C) Q) :
    ((HasTowerFrame fun _ : ℕ => Q).ι ⋙ towerRealization k fun _ => Q).Full where
  map_surjective {U _} φ :=
    have ⟨g, hg⟩ := towerBimodule.map_surjective r U.2 φ
    ⟨ObjectProperty.homMk g, hg⟩

end towerRealization

end Published5
