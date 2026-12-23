import Canon.Lemmas.Published5.StringNet.CollarValue
import Canon.Lemmas.Published5.StringNet.Squeeze

/-!
# Vertical strands on the collars of a surface

The legs of a boundary value on the boundary circles of a surface run straight down the collars.
Changes of the height on the collars only change the times and the ends of such strands.

## Main definitions

* `Published5.StringNet.Collars.fallingStrands`: vertical strands on the collars.

## Main results

* `Published5.StringNet.Collars.mapData_fallingStrands`: changes of the height.
* `Published5.StringNet.Collars.fallingStrands_agreeOutside`: strands with other times and ends.
-/

open CategoryTheory MonoidalCategory Set OrderDual
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe s v u

namespace Published5.StringNet.Collars

variable {C : Type u} {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] (c : Collars σ A) (V : A → CircleValue C)

/-- The vertical strands on the collars at the points of a boundary value, with given heights. -/
noncomputable def fallingStrands (η : ℝ ≃o ℝᵒᵈ) : List ((ℝ → S) × C) :=
  Finset.univ.toList.flatMap fun a => (V a).points.map fun x =>
    (c.map a ∘ (fallingStrand η x).1, x.2)

/-- The legs are such strands. -/
theorem legs_eq : c.legs V =
    c.fallingStrands V (straightFall (show (-1 : ℝ) < 1 / 4 by norm_num)) := by
  simp only [legs, fallingStrands, fallingStrand_straightFall]

variable [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- The strands after a change of the height. -/
theorem mapData_fallingStrands (f : ℝ ≃o ℝ) (η : ℝ ≃o ℝᵒᵈ) :
    mapData (c.shift f) (strands (c.fallingStrands V η)) =
      strands (c.fallingStrands V (η.trans f.dual)) := by
  rw [mapData_strands, fallingStrands, fallingStrands, List.map_flatMap]
  congr 2
  funext a
  rw [List.map_map]
  refine List.map_congr_left fun x _ => Prod.ext (funext fun t => ?_) rfl
  exact c.extend_map (fun _ => heightMap f) a ((fallingStrand η x).1 t)

variable {V} in
/-- The strands with other times, and with other ends outside what is seen. -/
theorem fallingStrands_occursOutside {η η' : ℝ ≃o ℝᵒᵈ} {K : Set S}
    (h0 : η 0 = η' 0 ∨ ∀ a y, y.2 ∈ uIcc (ofDual (η 0)) (ofDual (η' 0)) → c.map a y ∈ K)
    (h1 : η 1 = η' 1 ∨ ∀ a y, y.2 ∈ uIcc (ofDual (η 1)) (ofDual (η' 1)) → c.map a y ∈ K) :
    (strands (c.fallingStrands V η)).OccursOutside (strands (c.fallingStrands V η')) K := by
  refine strands_occursOutside fun p hp s t hs hst ht hn => ?_
  obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  refine ⟨_, List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hx⟩, rfl, η.trans η'.symm, fun t =>
    congrArg (fun y => c.map a (proj ⟨x.1, ofDual y⟩)) (η'.apply_symm_apply (η t)), ?_, ?_, ?_, ?_⟩
  · refine η'.le_symm_apply.2 (h0.elim (fun h => h ▸ η.monotone hs) fun h => ?_)
    by_contra hlt
    exact hn s ⟨le_rfl, hst⟩ (h a _ (Icc_subset_uIcc' ⟨(not_le.1 hlt).le, η.monotone hs⟩))
  · refine η'.symm_apply_le.2 (h1.elim (fun h => h ▸ η.monotone ht) fun h => ?_)
    by_contra hlt
    exact hn t ⟨hst, le_rfl⟩ (h a _ (Icc_subset_uIcc ⟨η.monotone ht, (not_le.1 hlt).le⟩))
  · rintro rfl
    refine η'.symm_apply_eq.2 (h0.resolve_right fun h => hn 0 ⟨le_rfl, hst⟩ (h a _ left_mem_uIcc))
  · rintro rfl
    refine η'.symm_apply_eq.2 (h1.resolve_right fun h => hn 1 ⟨hst, le_rfl⟩ (h a _ left_mem_uIcc))

/-- On one collar there are only its own strands. -/
theorem fallingStrands_agreeOutside (η : ℝ ≃o ℝᵒᵈ) (a : A) :
    (strands (c.fallingStrands V η)).AgreeOutside
      (mapData (c.map a) (strands ((V a).points.map (fallingStrand η)))) (range (c.map a))ᶜ := by
  rw [mapData_strands, List.map_map]
  refine ⟨strands_occursOutside fun p hp s t hs hst ht hn => ?_,
    strands_occursOutside_of_subset (fun p hp => ?_) _⟩
  swap
  · exact List.mem_flatMap.2 ⟨a, by simp, hp⟩
  obtain ⟨b, -, hp'⟩ := List.mem_flatMap.1 hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp'
  obtain ⟨y, hy⟩ := not_not.1 (hn s ⟨le_rfl, hst⟩)
  obtain ⟨rfl, -⟩ := c.eq_of_map_eq hy
  exact ⟨_, hp', rfl, .refl ℝ, fun _ => rfl, hs, ht, fun _ => rfl, fun _ => rfl⟩

end Published5.StringNet.Collars
