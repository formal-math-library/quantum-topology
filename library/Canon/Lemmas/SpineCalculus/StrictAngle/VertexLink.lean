/-
Connected normal surfaces without quadrilaterals are vertex links.
-/
import Canon.Lemmas.ThreeDIndex.CuspLinkSurface

/-!
# Connected normal surfaces without quadrilaterals

A closed normal surface without quadrilaterals has, across each face, the triangles at glued
vertices in matching numbers, so each of its components is one layer of triangles around a cusp.
A connected one is therefore a vertex link.

## Main results

* `SpineCalculus.exists_isVertexLink_of_isConnected`: a connected normal
  surface without quadrilaterals is the link of some cusp.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- All discs of a connected normal surface lie in the component of any one of them. -/
theorem componentTri_eq_of_isConnected {S : T.NormalSurface} (hS : S.IsConnected)
    {d : NormalSurface.Disc T} (hd : S.HasDisc d) (t : T.Tet) (a : Fin 4) :
    componentTri S.tri S.quad (discClass S.tri S.quad d) t a = S.tri t a := by
  rw [componentTri, filter_true_of_mem, card_range]
  exact fun p hp => Quot.eqvGen_sound
    ((hS.2 (t, .inl a, p) d (mem_range.1 hp) hd).mono fun x y hxy => (S.discLink_iff x y).1 hxy)

/-- A connected normal surface without quadrilaterals is the link of one cusp. -/
theorem exists_isVertexLink_of_isConnected {S : T.NormalSurface} (hS : S.IsConnected)
    (hq : ∀ t j, S.quad t j = 0) : ∃ h, S.IsVertexLink h := by
  classical
  obtain ⟨d, hd⟩ := hS.1
  have htri := componentTri_eq_of_isConnected hS hd
  obtain ⟨t₀, x₀ | j₀, p₀⟩ := d
  · have hκ : discClass S.tri S.quad (t₀, .inl x₀, p₀) ∈ components S.tri S.quad := by
      simp only [components, mem_biUnion, mem_univ, true_and, mem_union, mem_image, mem_range]
      exact ⟨t₀, .inl ⟨x₀, p₀, hd, rfl⟩⟩
    obtain ⟨h, hh⟩ := exists_componentTri_eq_indicator S.tri S.quad S.isMatched hκ
      fun t j => by simp [componentQuad, hq]
    refine ⟨h, fun t a => ?_, hq⟩
    rw [← htri]
    split_ifs with hta
    · exact (hh t a).1 hta
    · exact (hh t a).2 hta
  · exact absurd (hq t₀ j₀) (Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt hd))

end SpineCalculus

end
