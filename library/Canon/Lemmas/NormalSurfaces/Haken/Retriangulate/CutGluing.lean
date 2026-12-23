/-
Flat coordinates of the gluing of a simplicial complex as numbers on its labelled tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatCollar
import Canon.Lemmas.NormalSurfaces.Decide.SimplicialPairing
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells

/-!
# Cutting the gluing of a complex

When a gluing pairs the faces of labelled tetrahedra with the same labels, flat coordinates have
as many points on an edge in all tetrahedra at it, for these are joined through triangles at the
edge.  So they are numbers on the labelled tetrahedra, and the map to the weights on the labels
carries what lies outside the open slab onto what the open bands leave of the tetrahedra.

## Main results

* `NormalSurfaces.IsPairingOf.isLabelledNumbers`.
* `NormalSurfaces.IsPairingOf.nonempty_homeomorph_cutComplement`.
-/

open Set Topology NormalSurface AbstractSimplicialComplex

namespace NormalSurfaces.IsPairingOf

open Retriangulate

variable {m N : ℕ} {V : Fin m → Fin 4 → Fin N} {g : TetrahedralGluing (Fin m)}
  (hg : IsPairingOf V g) (hV : ∀ i, Function.Injective (V i))
  (htwo : ∀ i a, ∃! j, j ≠ i ∧ triangleSet V i a ⊆ tetraSet V j)
  (hconn : ∀ i j (s : Finset (Fin N)), s.Nonempty → s ⊆ tetraSet V i → s ⊆ tetraSet V j →
    Relation.ReflTransGen (fun k l => (s ⊆ tetraSet V k ∧ s ⊆ tetraSet V l) ∧
      (tetraSet V k ∩ tetraSet V l).card = 3) i j)
  {y : Fin m × Fin 10 → ℕ} (hy : IsFlatCoordinates g y)

include hg hV htwo hconn hy in
/-- **The coordinates are numbers on the labelled tetrahedra.** -/
theorem isLabelledNumbers (hset : Function.Injective (tetraSet V)) : IsLabelledNumbers V y where
  numbers := ⟨hy.compatible, hy.octagon⟩
  label_injective := hV
  eq_of_range_eq t u h := hset (Finset.coe_injective (by simpa [tetraSet] using h))
  edgeGaps_eq t u b c b' c' hb hc := by
    classical
    rcases eq_or_ne b c with rfl | hbc
    · obtain rfl : b' = c' := hV u (hb.symm.trans hc)
      rw [edgeGaps_self, edgeGaps_self]
    set s : Finset (Fin N) := {V t b, V t c}
    have hst : s ⊆ tetraSet V t := by
      simp [s, Finset.insert_subset_iff, mem_tetraSet]
    have hsu : s ⊆ tetraSet V u := by
      simp only [s, Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_tetraSet]
      exact ⟨⟨b', hb.symm⟩, c', hc.symm⟩
    suffices H : ∀ u, Relation.ReflTransGen (fun k l => (s ⊆ tetraSet V k ∧ s ⊆ tetraSet V l) ∧
        (tetraSet V k ∩ tetraSet V l).card = 3) t u → ∀ b' c', V t b = V u b' → V t c = V u c' →
          edgeGaps y t b c = edgeGaps y u b' c' from
      H u (hconn t u s (Finset.insert_nonempty _ _) hst hsu) b' c' hb hc
    intro u hu
    induction hu with
    | refl =>
      intro b' c' hb hc
      rw [hV t hb, hV t hc]
    | @tail k l _ hstep ih =>
      intro b' c' hb hc
      obtain ⟨⟨hsk, -⟩, hcard⟩ := hstep
      obtain ⟨b₁, hb₁⟩ := (mem_tetraSet V).1 (hsk (Finset.mem_insert_self _ _))
      obtain ⟨c₁, hc₁⟩ := (mem_tetraSet V).1
        (hsk (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (tetraSet V k \ tetraSet V l).card = 1 by
        rw [Finset.card_sdiff, Finset.inter_comm, hcard, card_tetraSet hV])
      obtain ⟨hvk, hvl⟩ := Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)
      obtain ⟨a, rfl⟩ := (mem_tetraSet V).1 hvk
      have hkl : l ≠ k := fun e => hvl (e ▸ hvk)
      have hsub : triangleSet V k a ⊆ tetraSet V l := fun w hw => by
        by_contra hwl
        obtain ⟨e, he, rfl⟩ := (mem_triangleSet V).1 hw
        exact he (hV k (Finset.mem_singleton.1 (hv ▸ Finset.mem_sdiff.2
          ⟨triangleSet_subset k a hw, hwl⟩)))
      obtain rfl : l = (g.partner (k, a)).1 :=
        (htwo k a).unique ⟨hkl, hsub⟩ ⟨(hg k a).1, hg.triangleSet_subset_partner k a⟩
      have hne : ∀ e e', V k e = V (g.partner (k, a)).1 e' → e ≠ a := fun e e' h he =>
        hvl ((mem_tetraSet V).2 ⟨e', by rw [← h, he]⟩)
      have hb' := hne b₁ b' (hb₁.trans hb)
      have hc' := hne c₁ c' (hc₁.trans hc)
      rw [ih b₁ c₁ hb₁.symm hc₁.symm, ← hy.edgeGaps_glued hb' hc',
        hV _ (((hg k a).2 b₁ hb').trans (hb₁.trans hb)),
        hV _ (((hg k a).2 c₁ hc').trans (hc₁.trans hc))]

include hg hV htwo hconn hy in
/-- **What lies outside the slab is what the bands leave of the tetrahedra.** -/
theorem nonempty_homeomorph_cutComplement :
    Nonempty (↥(flatSlab g y {r | |r| < 1 / 4})ᶜ ≃ₜ ↥(cutComplement V y)) := by
  obtain ⟨e, he⟩ := hg.exists_homeomorph hV htwo hconn
  have hplace : ∀ t (z : stdSimplex ℝ (Fin 4)), toRealisation V ⟨t, z⟩ = placeMap V t z := by
    intro t z
    funext v
    simp [toRealisation_apply, placeMap, Pi.single_apply, eq_comm]
  have hpart := hy.tetrahedronPart_flatSlab (R := {r | |r| < 1 / 4}) (fun r hr => by simpa using hr)
    fun r hr => (show |r| < 1 / 4 from hr).trans (by norm_num)
  refine ⟨((IsEmbedding.subtypeVal.comp e.isEmbedding).homeomorphImage _).trans
    (Homeomorph.setCongr ?_)⟩
  ext w
  simp only [cutComplement, mem_image, mem_iUnion, mem_compl_iff, Function.comp_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    induction z using Quot.ind with
    | mk p => exact ⟨p.1, p.2, fun hp => hz ((hpart p.1).superset hp), by rw [he, hplace]⟩
  · rintro ⟨t, z, hz, rfl⟩
    exact ⟨Quot.mk _ ⟨t, z⟩, fun hp => hz ((hpart t).subset hp), by rw [he, hplace]⟩

end NormalSurfaces.IsPairingOf
