/-
Colourings of H-triangulations and of their complexes of tetrahedra.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ToTetComplex

/-!
# Colourings of an H-triangulation and of its complex

An H-triangulation with a positive numbering is a complex of tetrahedra. The colourings of the
complex are those of the H-triangulation: a colouring of the complex gives a degree to an edge seen
from each of its ends, and these degrees are those of exactly one colouring of the H-triangulation.
The colourings of generic degrees correspond as well.

## Main results

In the namespace `Published3.Links.TetComplexes`:

* `existsUnique_toColouring_eq`: the colourings agree.
* `toColouring_isAdmissible_iff`: so do the admissible ones.
-/

open TuraevViro SpineCalculus
open scoped Manifold

noncomputable section

namespace Published3.Links.TetComplexes

variable {M : Type} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}
  {G : Type*} [AddCommGroup G] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}
  (hπ : H.tri.IsPositiveNumbering o π)

/-- The ends of an edge of the complex. -/
theorem toTetComplex_ends {t : H.tri.Tet} {a b : Fin 4} (h : a ≠ b) :
    (toTetComplex H hπ).ends (edgeOf H.tri t a b) = s(cornerVertex H t a, cornerVertex H t b) :=
  vertexEnds_edgeOf H h

open Classical in
/-- The colouring of an H-triangulation with the degrees of a colouring of its complex. -/
def ofColouring (Ψ : (toTetComplex H hπ).Colouring G) : H.Colouring G where
  value t a b := if a = b then 0 else Ψ.value (edgeOf H.tri t a b) (cornerVertex H t a)
  value_perm f a b ha hb := by
    simp only [(H.tri.perm f).injective.eq_iff]
    split_ifs with h
    · rfl
    · rw [edgeOf_perm f h ha hb]
      exact congrArg _ (Subtype.ext (cornerPoint_perm H.quasiRegular f ha))
  value_add t a b c := by
    have hn : ∀ a b, a ≠ b → Ψ.value (edgeOf H.tri t b a) (cornerVertex H t b) =
        -Ψ.value (edgeOf H.tri t a b) (cornerVertex H t a) := fun a b h => by
      rw [edgeOf_swap]
      exact Ψ.value_neg _ _ _ (toTetComplex_ends hπ h)
    by_cases hab : a = b
    · simp [hab]
    by_cases hbc : b = c
    · simp [hbc]
    by_cases hac : a = c
    · subst hac
      simp [hab, hbc, hn a b hab]
    · have h := Ψ.value_add t ((π t).symm a) ((π t).symm b) ((π t).symm c)
        ((π t).symm.injective.ne hab) ((π t).symm.injective.ne hbc) ((π t).symm.injective.ne hac)
      simpa [hab, hbc, hac] using h

/-- **Colourings of the complex of an H-triangulation are colourings of the H-triangulation**: the
degrees of the edges seen from their ends are those of exactly one of them. -/
theorem existsUnique_toColouring_eq (Ψ : (toTetComplex H hπ).Colouring G) :
    ∃! Φ : H.Colouring G, ∀ e v, v ∈ (toTetComplex H hπ).ends e →
      (toColouring H Φ hπ).value e v = Ψ.value e v := by
  refine ⟨ofColouring hπ Ψ, fun e v hv => ?_, fun Φ hΦ => ?_⟩
  · obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
    rw [toTetComplex_ends hπ hab, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact (toColouring_value H _ hπ t hab).trans (if_neg hab)
    · rw [← edgeOf_swap]
      exact (toColouring_value H _ hπ t hab.symm).trans (if_neg hab.symm)
  · have h : Φ.value = (ofColouring hπ Ψ).value := by
      funext t a b
      by_cases hab : a = b
      · subst hab
        simpa [ofColouring] using Φ.value_add t a a a
      · rw [← toColouring_value H Φ hπ t hab,
          hΦ _ _ (by rw [toTetComplex_ends hπ hab]; exact Sym2.mem_mk_left _ _)]
        exact (if_neg hab).symm
    cases Φ
    cases h
    rfl

/-- **A colouring of an H-triangulation is admissible exactly when the one of the complex is.** -/
theorem toColouring_isAdmissible_iff (Φ : H.Colouring G) (X : Set G) :
    (toColouring H Φ hπ).IsAdmissible X ↔ Φ.IsAdmissible X := by
  refine ⟨fun h t a b hab => ?_, toColouring_isAdmissible H Φ hπ⟩
  rw [← toColouring_value H Φ hπ t hab]
  exact h _ _ (by rw [toTetComplex_ends hπ hab]; exact Sym2.mem_mk_left _ _)

end Published3.Links.TetComplexes

end
