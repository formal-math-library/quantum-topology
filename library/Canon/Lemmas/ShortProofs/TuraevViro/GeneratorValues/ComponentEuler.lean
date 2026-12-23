/-
Euler characteristics of the components of a combinatorial map.
-/
import Canon.Lemmas.CombinatorialMap.Components
import Canon.Lemmas.CombinatorialMap.SurfaceClassification
import Canon.Lemmas.CombinatorialMap.SurfaceMoves

/-!
# Euler characteristics component by component

The Euler characteristic of a map is the sum of those of its components, and each of these is at
most two.

## Main results

* `componentEulerChar_le_two`: the bound.
* `sum_componentEulerChar`: the sum.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv CombinatorialMapB

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

/-- A component has Euler characteristic at most two. -/
theorem componentEulerChar_le_two (x : D) : M.componentEulerChar (M.component x) ≤ 2 := by
  obtain ⟨g, hg⟩ := exists_hasGenus (M.part {M.component x}) ⟨⟨x, rfl⟩⟩
    (connected_part_singleton _)
  have h := hg.2.2
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  rw [componentEulerChar]
  simp only [Set.mem_singleton_iff] at h
  omega

private theorem sum_ncard_image {X Y C : Type*} [Finite X] [Fintype C] {f : X → Y}
    (hf : Function.Surjective f) {p : X → C} (hp : ∀ a b, f a = f b → p a = p b) :
    Nat.card Y = ∑ c, (f '' {a | p a = c}).ncard := by
  have : Finite Y := Finite.of_surjective f hf
  have h : ∀ c, f '' {a | p a = c} = {y | p (Function.surjInv hf y) = c} := fun c => by
    ext y
    refine ⟨?_, fun e => ⟨_, e, Function.surjInv_eq hf y⟩⟩
    rintro ⟨a, ha, rfl⟩
    exact (hp _ _ (Function.surjInv_eq hf _)).trans ha
  simp only [h, ← Nat.card_coe_set_eq, Set.coe_ofPred]
  rw [← Nat.card_sigma]
  exact (Nat.card_congr (Equiv.sigmaFiberEquiv _)).symm

/-- The Euler characteristic is the sum over the components. -/
theorem sum_componentEulerChar [Fintype M.Component] :
    ∑ c, M.componentEulerChar c = (Nat.card V : ℤ) - Nat.card E + Nat.card F := by
  have he : ∀ a b, M.edge a = M.edge b → M.component a = M.component b := fun a b h => by
    rcases (M.edge_eq_iff a b).1 h with rfl | rfl
    exacts [rfl, (component_flip M a).symm]
  rw [sum_ncard_image M.vert_surjective (fun _ _ => component_eq_of_vert_eq),
    sum_ncard_image M.edge_surjective he,
    sum_ncard_image M.face_surjective fun _ _ => component_eq_of_face_eq]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rfl

end ShortProofs.TuraevViroExtended
