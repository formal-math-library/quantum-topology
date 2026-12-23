/-
Admissible colourings of an H-triangulation and of its complex of tetrahedra.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ToTetComplex

/-!
# Admissible colourings of an H-triangulation and of its complex

The complex of tetrahedra of an H-triangulation has the same edges, and a colouring of the
triangulation gives a colouring of the complex. Every colouring of the complex comes from exactly
one colouring of the triangulation, if the values of an edge away from its two ends are ignored,
and one is admissible exactly when the other is.

* `SharedLemmasB.existsUnique_toColouring`: the colourings correspond.
* `SharedLemmasB.isAdmissible_toColouring_iff`: corresponding colourings are admissible together.
* `SharedLemmasB.isAdmissible_iff_of_forall_mem_ends`: the same for any colouring of the complex.
-/

open SpineCalculus TuraevViro
open scoped Manifold

noncomputable section

namespace SharedLemmasB

variable {M : Type} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)
  {G : Type*} [AddCommGroup G]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}
  (hπ : H.tri.IsPositiveNumbering o π)

/-- The ends of the edge between two corners of a tetrahedron. -/
private theorem ends_edgeOf {t : H.tri.Tet} {a b : Fin 4} (h : a ≠ b) :
    (toTetComplex H hπ).ends (edgeOf H.tri t a b) = s(cornerVertex H t a, cornerVertex H t b) :=
  vertexEnds_edgeOf H h

/-- The colouring of an H-triangulation that a colouring of its complex gives: the degree of the
oriented edge from `a` to `b` is the one seen from `a`. -/
def ofComplexColouring (Ψ : (toTetComplex H hπ).Colouring G) : H.Colouring G where
  value t a b := if a = b then 0 else Ψ.value (edgeOf H.tri t a b) (cornerVertex H t a)
  value_perm f a b ha hb := by
    by_cases hab : a = b
    · simp [hab]
    · rw [if_neg hab, if_neg ((H.tri.perm f).injective.ne hab), edgeOf_perm f hab ha hb]
      exact congrArg (Ψ.value _) (Subtype.ext (cornerPoint_perm H.quasiRegular f ha))
  value_add t a b c := by
    have hneg : ∀ {x y : Fin 4}, x ≠ y → Ψ.value (edgeOf H.tri t y x) (cornerVertex H t y) =
        -Ψ.value (edgeOf H.tri t x y) (cornerVertex H t x) := fun {x y} h => by
      rw [edgeOf_swap]
      exact Ψ.value_neg _ _ _ (ends_edgeOf H hπ h)
    by_cases hab : a = b
    · simp [hab]
    by_cases hbc : b = c
    · simp [hbc]
    by_cases hac : a = c
    · subst hac
      rw [if_pos rfl, if_neg hab, if_neg hbc, hneg hab, add_neg_cancel]
    · rw [if_neg hab, if_neg hbc, if_neg hac]
      have h := Ψ.value_add t ((π t).symm a) ((π t).symm b) ((π t).symm c)
        ((π t).symm.injective.ne hab) ((π t).symm.injective.ne hbc) ((π t).symm.injective.ne hac)
      simpa using h

/-- **The colourings of the triangulation and of its complex correspond.** Every colouring of the
complex agrees, at the ends of the edges, with that of exactly one colouring of the
triangulation. -/
theorem existsUnique_toColouring (Ψ : (toTetComplex H hπ).Colouring G) :
    ∃! Φ : H.Colouring G, ∀ e, ∀ v ∈ (toTetComplex H hπ).ends e,
      (toColouring H Φ hπ).value e v = Ψ.value e v := by
  refine ⟨ofComplexColouring H hπ Ψ, fun e v hv => ?_, fun Φ hΦ => ?_⟩
  · obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
    rw [ends_edgeOf H hπ hab, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · rw [toColouring_value H _ hπ t hab]
      exact if_neg hab
    · rw [← edgeOf_swap, toColouring_value H _ hπ t (Ne.symm hab)]
      exact if_neg (Ne.symm hab)
  · have h : Φ.value = (ofComplexColouring H hπ Ψ).value := by
      funext t a b
      by_cases hab : a = b
      · subst hab
        have h0 : Φ.value t a a = 0 := by simpa using Φ.value_add t a a a
        rw [h0]
        exact (if_pos rfl).symm
      · rw [← toColouring_value H Φ hπ t hab, hΦ _ _ (by
          rw [ends_edgeOf H hπ hab]; exact Sym2.mem_mk_left _ _)]
        exact (if_neg hab).symm
    cases Φ
    cases h
    rfl

/-- **Admissibility agrees.** A colouring of an H-triangulation is admissible exactly when the
colouring of the complex that it gives is. -/
theorem isAdmissible_toColouring_iff (Φ : H.Colouring G) {X : Set G} :
    (toColouring H Φ hπ).IsAdmissible X ↔ Φ.IsAdmissible X := by
  refine ⟨fun h t a b hab => ?_, toColouring_isAdmissible H Φ hπ⟩
  rw [← toColouring_value H Φ hπ t hab]
  exact h _ _ (by rw [ends_edgeOf H hπ hab]; exact Sym2.mem_mk_left _ _)

/-- A colouring of the complex is admissible exactly when the colouring of the triangulation with
the same values at the ends of the edges is. -/
theorem isAdmissible_iff_of_forall_mem_ends {Φ : H.Colouring G}
    {Ψ : (toTetComplex H hπ).Colouring G} (h : ∀ e, ∀ v ∈ (toTetComplex H hπ).ends e,
      (toColouring H Φ hπ).value e v = Ψ.value e v) {X : Set G} :
    Ψ.IsAdmissible X ↔ Φ.IsAdmissible X := by
  rw [← isAdmissible_toColouring_iff H hπ Φ]
  exact forall₃_congr fun e v hv => by rw [h e v hv]

end SharedLemmasB

end
