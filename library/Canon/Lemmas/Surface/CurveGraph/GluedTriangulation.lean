/-
Ideal triangulations of punctured surfaces in which every side is glued.
-/
import Canon.Lemmas.FareySet.Development.Walk
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.IdealRealization.SmoothExists

/-!
# Triangulations with all sides glued

A punctured surface of negative Euler characteristic is glued from ideal triangles in such a way
that every side is glued.

## Main results

* `Surface.IsOfType.exists_idealTriangulation_glued`: the triangulation.
-/

open FareySet

noncomputable section

namespace Surface

/-- **A triangulation with all sides glued** of a surface of negative Euler characteristic with
punctures and without boundary, with `2 (2 g + n - 2)` faces. -/
theorem IsOfType.exists_idealTriangulation_glued {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g 0 n) (hn : 0 < n) (h : 2 < 2 * g + n) :
    ∃ (E : Type) (T : IdealTriangulation S (Fin (2 * (2 * g + n - 2))) E),
      ∀ b, ∃ c, Development.Glued T.side b c := by
  obtain ⟨F, E, hF, hE, side, hs, hsurj, hnb, hconn, hcusp, hcardF, -, hχ⟩ :=
    IdealRealization.exists_modelPattern g n hn h
  have : Fact (SideLeTwo side) := ⟨hs⟩
  have : Nonempty F := Fintype.card_pos_iff.1 (by omega)
  have hb : ∀ f k, ¬ IdealRealization.IsBoundarySide side f k := fun f k hfk => by
    obtain ⟨q, hq, hqs⟩ := hnb (f, k)
    exact hq (hfk q hqs)
  -- the glued space has the type of the surface
  obtain ⟨K, _, _, _, oK, P, j, _, _, hbd, hP, hj, hr, hPcard⟩ :=
    IdealRealization.exists_isOpenEmbedding_compl (side := side) hb
  obtain ⟨γ, hR⟩ := exists_isOfType_of_isOpenEmbedding_compl oK hbd hP hj hr
  rw [hPcard, hcusp] at hR
  obtain rfl : g = γ := hS.genus_eq_of_punctured hR (by
    rw [hS.eulerCharacteristic_eq_of_punctured, hχ])
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hR hS
  let ε : Fin (2 * (2 * g + n - 2)) ≃ F := (Fintype.equivFinOfCardEq hcardF).symm
  refine ⟨E, (IdealTriangulation.ofSideEquiv side ε inferInstance hsurj hs).congr e, fun b => ?_⟩
  obtain ⟨q, hq, hqs⟩ := hnb (ε b.1, b.2)
  refine ⟨(ε.symm q.1, q.2), ?_, fun e' => hq ?_⟩
  · change side (ε b.1) b.2 = side (ε (ε.symm q.1)) q.2
    rw [Equiv.apply_symm_apply, hqs]
  · subst e'
    simp

end Surface
