/-
The numbers of the coded colours.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodeColours
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.ListedEuler

/-!
# The Euler characteristics of the coded colours

A colour of a banded list is the space of a component of the sides, so its coded number decides
its Euler characteristic.

## Main results

* `LowDimensionalTopology.DiscDatum.eulerCharacteristic_colourSet_eq`: colours with the same coded number
  have the same Euler characteristic.
-/

open Set Topology AlgebraicTopology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces.Haken (componentList mem_of_mem_componentList)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

variable {D E : DiscDatum}

/-- A component of sides has increasing triangles without repetitions. -/
theorem componentList_sideList_spec (hR : IsTetrahedronList (bandedList D)) {r : List ℕ}
    (hr : r ∈ sideList (bandedList D)) :
    (∀ u ∈ (componentList (D.1.1, sideList (bandedList D)) r).2,
      u.Pairwise (· < ·) ∧ u.length = 3 ∧ ∀ w ∈ u, w ≤ D.1.1) ∧
      (componentList (D.1.1, sideList (bandedList D)) r).2.Nodup := by
  refine ⟨fun u hu => ?_, ?_⟩
  · obtain ⟨hinc, h3, hle, -⟩ := (mem_sideList_iff hR).1 (mem_of_mem_componentList hr hu)
    exact ⟨hinc, h3, hle⟩
  · obtain ⟨p, hp⟩ : ∃ p : List ℕ → Bool, (componentList (D.1.1, sideList (bandedList D)) r).2 =
        (sideList (bandedList D)).filter p := by
      show ∃ p, NormalSurfaces.Conjugacy.reached _ _ r = _
      rw [NormalSurfaces.Conjugacy.reached, ← Nat.succ_pred_eq_of_pos (List.length_pos_of_mem hr),
        Function.iterate_succ_apply']
      exact ⟨_, rfl⟩
    exact hp ▸ (nodup_sideList _).filter p

/-- A colour has the Euler characteristic of the space of its component. -/
theorem eulerCharacteristic_colourSet
    {a : Fin (colourComponents D).length} {r : List ℕ} (hr : r ∈ sideList (bandedList D))
    (ha : (colourComponents D)[a] = componentList (D.1.1, sideList (bandedList D)) r) :
    eulerCharacteristic (colourSet D a) =
      eulerCharacteristic (tetrahedraSpace (componentList (D.1.1, sideList (bandedList D)) r)) :=
  eulerCharacteristic_eq_of_homeomorph ((IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr (image_colourSet hr ha)))

/-- **Colours with the same coded number have the same Euler characteristic.** -/
theorem eulerCharacteristic_colourSet_eq (hR : IsTetrahedronList (bandedList D))
    (hS : IsTetrahedronList (bandedList E)) {a : Fin (colourComponents D).length}
    {b : Fin (colourComponents E).length}
    (h : listedEuler (colourComponents D)[a] = listedEuler (colourComponents E)[b]) :
    eulerCharacteristic (colourSet D a) = eulerCharacteristic (colourSet E b) := by
  obtain ⟨r, hr, ha⟩ := exists_colourComponent a
  obtain ⟨s, hs, hb⟩ := exists_colourComponent b
  have hr := mem_of_mem_componentStarts hr
  have hs := mem_of_mem_componentStarts hs
  obtain ⟨hK, hKn⟩ := componentList_sideList_spec hR hr
  obtain ⟨hL, hLn⟩ := componentList_sideList_spec hS hs
  rw [ha, hb] at h
  rw [eulerCharacteristic_colourSet hr ha, eulerCharacteristic_colourSet hs hb]
  exact (listedEuler_eq_iff hK hKn hL hLn).1 h

end LowDimensionalTopology.DiscDatum
