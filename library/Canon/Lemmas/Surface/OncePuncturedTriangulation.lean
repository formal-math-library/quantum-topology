/-
Triangulations of closed surfaces with one puncture.
-/
import Canon.Lemmas.Surface.IdealTriangulationCount
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Surface.IdealTriangulation.SkewAdjacency

/-!
# Ideal triangulations with a single vertex

A self-folded triangle has two different vertices: the corner between its two glued sides is
identified with no other corner.  So an ideal triangulation of a closed surface of genus `g` with
one puncture has no self-folded triangle; it has `6 g - 3` edges, all of them interior.

## Main statements

* `Surface.IdealTriangulation.quot_ne_of_side_eq`: the ends of a folded side are different.
* `Surface.IdealTriangulation.foldedCorners_eq_empty_of_subsingleton`: no self-folded triangle
  with one ideal vertex.
* `Surface.IdealTriangulation.card_of_oncePunctured`: no boundary segment and `6 g - 3` arcs.
* `Surface.IdealTriangulation.foldedCorners_eq_empty_of_oncePunctured`: no self-folded triangle on
  a closed surface with one puncture.
-/

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- **The two ends of a folded side are different ideal vertices**: the corner between the glued
sides of a self-folded triangle is identified with no other corner. -/
theorem quot_ne_of_side_eq (T : IdealTriangulation S F E) {f : F} {k : Fin 3}
    (hk : T.side f k = T.side f (k + 1)) :
    Quot.mk (CornerGlued T.side) (f, k) ≠ Quot.mk (CornerGlued T.side) (f, k + 1) := by
  classical
  have hne : (f, k) ≠ (f, k + 1) := fun h => by simp at h
  have hk' : k + 1 + 2 = k := by fin_cases k <;> rfl
  -- the corner between the glued sides is glued to itself only
  have inv : ∀ q q', CornerGlued T.side q q' → decide (q = (f, k + 1)) = decide (q' = (f, k + 1)) := by
    rintro ⟨g, i⟩ ⟨g', i'⟩ ⟨hne', hside⟩
    refine decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨rfl, rfl⟩ : g = f ∧ i = k + 1 := Prod.ext_iff.1 h
      rcases T.side_le_two (g, k) (g, k + 1) (g', i' + 2) hk hside with
        h1 | h1 | h1
      · exact absurd h1 hne
      · exact absurd h1 hne'
      · simp only [Prod.ext_iff] at h1
        refine Prod.ext h1.1.symm ?_
        fin_cases i' <;> simp_all
    · obtain ⟨rfl, rfl⟩ : g' = f ∧ i' = k + 1 := Prod.ext_iff.1 h
      have hs : T.side g i = T.side g' k := by
        have h2 : T.side g i = T.side g' (k + 1 + 2) := hside
        rwa [hk'] at h2
      have hne2 : (g, i) ≠ (g', k) := by
        intro h2
        apply hne'
        show (g, i) = (g', k + 1 + 2)
        rw [hk']
        exact h2
      rcases T.side_le_two (g, i) (g', k) (g', k + 1) hs hk with h1 | h1 | h1
      · exact absurd h1 hne2
      · exact absurd h1 hne
      · exact h1
  intro h
  have h' := congrArg (Quot.lift (fun q => decide (q = (f, k + 1))) inv) h
  simp at h'

/-- With a single ideal vertex there is no self-folded triangle. -/
theorem foldedCorners_eq_empty_of_subsingleton [Fintype F] [DecidableEq E]
    (T : IdealTriangulation S F E) [Subsingleton (Quot (CornerGlued T.side))] (e : E) :
    foldedCorners T.side e = ∅ := by
  refine Finset.eq_empty_of_forall_notMem ?_
  rintro ⟨f, k⟩ hfk
  obtain ⟨hk, hk1⟩ : T.side f k = e ∧ T.side f (k + 1) = e := by
    simpa [foldedCorners] using hfk
  exact T.quot_ne_of_side_eq (hk.trans hk1.symm) (Subsingleton.elim _ _)

variable {K : Type*} [TopologicalSpace K] {g : ℕ} {p : K} {ι : Type*} {sc : ℕ}

/-- A closed surface of genus `g` without one point is of type `(g, 0, 1)`. -/
theorem isOfType_notMem_singleton (hK : IsOfType K g 0 0) :
    IsOfType {x : K // x ∉ ({p} : Finset K)} g 0 1 := by
  have h1 : IsOfType ↥(({p} : Set K))ᶜ g 0 ({p} : Set K).ncard :=
    hK.compl_of_closed (Set.finite_singleton p)
  rw [Set.ncard_singleton] at h1
  exact h1.of_homeomorph (Homeomorph.setCongr
    (t := {x : K | x ∉ ({p} : Finset K)}) (by ext x; simp))

/-- **A closed surface with one puncture.**  A triangulation of a closed surface of genus `g`
without the point `p`, whose boundary edges are its segments, has no segment and `6 g - 3` arcs. -/
theorem card_of_oncePunctured (hK : IsOfType K g 0 0)
    (T : IdealTriangulation {x : K // x ∉ ({p} : Finset K)} F (ι ⊕ Fin sc))
    (hb : ∀ e, T.IsBoundaryEdge e ↔ e.isRight) :
    sc = 0 ∧ Nat.card ι = 6 * g - 3 := by
  have hU := isOfType_notMem_singleton (p := p) hK
  have hsc : sc = 0 := by
    by_contra h
    obtain ⟨f, k, hfk⟩ := T.side_surjective (Sum.inr ⟨0, Nat.pos_of_ne_zero h⟩)
    obtain ⟨q, hq, huniq⟩ := (hb (Sum.inr ⟨0, Nat.pos_of_ne_zero h⟩)).2 rfl
    exact T.not_isBoundarySide_of_isOfType hU q.1 q.2 fun r hr => huniq r (hr.trans hq)
  subst hsc
  refine ⟨rfl, ?_⟩
  have h1 := T.card_edges_add_six_of_isOfType hU
  have := T.finite_edges
  have : Finite ι := Finite.of_injective (Sum.inl : ι → ι ⊕ Fin 0) Sum.inl_injective
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin 0), Fintype.card_fin] at h1
  omega

/-- A triangulation of a closed surface with one puncture has no self-folded triangle. -/
theorem foldedCorners_eq_empty_of_oncePunctured [Fintype F] [DecidableEq E] (hK : IsOfType K g 0 0)
    (T : IdealTriangulation {x : K // x ∉ ({p} : Finset K)} F E) (e : E) :
    foldedCorners T.side e = ∅ := by
  have hU := isOfType_notMem_singleton (p := p) hK
  have : Subsingleton (Quot (CornerGlued T.side)) :=
    (Nat.card_eq_one_iff_unique.1 (T.card_vertices_of_isOfType hU)).1
  exact T.foldedCorners_eq_empty_of_subsingleton e

end Surface.IdealTriangulation
