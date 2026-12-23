/-
An ideal triangulation whose vertex links are projective planes.
-/
import Canon.Lemmas.NormalEfficiency.SmallModels

/-!
# An ideal triangulation with two-sided projective planes

The product of a projective plane and an interval is glued from two tetrahedra.  The links of the
two vertices are projective planes, and there are no other connected normal surfaces of positive
Euler characteristic.

## Main definitions and results

* `ComparisonTheorems.NormalEfficiency.projectiveCylinder`: the triangulation.
* `ComparisonTheorems.NormalEfficiency.isVertexLink_of_forall_pos`: a connected normal surface with
  triangles at all corners at a vertex is its link.
* `ComparisonTheorems.NormalEfficiency.projectiveCylinder_cases`: the normal surfaces.
-/

noncomputable section

open Finset Equiv

namespace ComparisonTheorems.NormalEfficiency

open TuraevViro GluedTetrahedra IndexExamples NormalSurface

/-- The gluing maps of `projectiveCylinder`. -/
@[reducible] def projectiveCylinderPerm : Fin 4 → Perm (Fin 4) :=
  ![1, swap 1 2, swap 2 3, swap 1 3 * swap 2 3]

/-- The sides of the faces of `projectiveCylinder`. -/
def projectiveCylinderSide : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun x := if x.2 then ![(true, 0), (true, 2), (false, 3), (true, 3)] x.1 else
    ![(false, 0), (false, 1), (false, 2), (true, 1)] x.1
  invFun x := if x.1 then ![(0, true), (3, false), (1, true), (3, true)] x.2 else
    ![(0, false), (1, false), (2, false), (2, true)] x.2
  left_inv := by decide
  right_inv := by decide

/-- Two tetrahedra glued along all their sides, the corners in increasing order. -/
abbrev projectiveCylinder : GluedTetrahedra
    (GluedSpace projectiveCylinderSide projectiveCylinderPerm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := projectiveCylinderSide
  perm := projectiveCylinderPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- No edge is glued to itself reversed. -/
theorem isIdeal_projectiveCylinder : projectiveCylinder.IsIdeal :=
  ⟨fun _ _ => trivial, not_hasReversedEdge_of_lt <| by
    unfold GluedTetrahedra.DirectedEdgeStep
    decide +kernel⟩

/-- It has three edges. -/
def projectiveCylinderEdgeEquiv : projectiveCylinder.Edge ≃ Fin 3 :=
  quotEquiv (fun x => if x.1 = false ∧ x.2.1 = {0, 1} then 0 else if 0 ∈ x.2.1 then 1 else 2)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(false, ⟨{0, 1}, rfl⟩), (false, ⟨{0, 2}, rfl⟩), (false, ⟨{1, 2}, rfl⟩)]
    (fun x => (if x.1 then ![1, 2, 2, 1, 2, 2] else ![0, 0, 1, 0, 1, 3] : Fin 6 → ℕ) (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- **A component that links a vertex.**  A connected normal surface with triangles at all corners
at a vertex is the link of this vertex. -/
theorem isVertexLink_of_forall_pos {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {N : T.NormalSurface} (hc : N.IsConnected) {h : T.Cusp}
    (hpos : ∀ t a, T.cuspAt t a = h → 0 < N.tri t a) : N.IsVertexLink h := by
  -- the innermost triangles at the vertex are glued to each other only
  let label : Disc T → Prop := fun x => ∃ a, x.2 = (.inl a, 0) ∧ T.cuspAt x.1 a = h
  have hlabel : ∀ t b u p, label (arcDisc N.tri N.quad t b u p) ↔ p = 0 ∧ T.cuspAt t u = h := by
    intro t b u p
    by_cases hp : p < N.tri t u
    · rw [arcDisc, if_pos hp]
      simp only [label, Prod.mk.injEq, Sum.inl.injEq]
      exact ⟨fun ⟨a, ⟨ha, h0⟩, ht⟩ => ⟨h0, ha ▸ ht⟩, fun ⟨h0, ht⟩ => ⟨u, ⟨rfl, h0⟩, ht⟩⟩
    · rw [arcDisc, if_neg hp]
      exact ⟨fun ⟨a, ha, _⟩ => by simp at ha, fun ⟨h0, ht⟩ => absurd (h0 ▸ hpos t u ht) hp⟩
  obtain ⟨⟨t₀, a₀⟩, rfl⟩ := Quot.exists_rep h
  have hall : ∀ x, N.HasDisc x → label x := fun x hx => by
    have := label_eq_of_discStep N label (fun f u p hu _ => ?_) hc hx
      (y := (t₀, .inl a₀, 0)) (hpos t₀ a₀ rfl)
    · rw [this]
      exact ⟨a₀, rfl, rfl⟩
    · have e : T.cuspAt (T.side (f, false)).1 u = T.cuspAt (T.side (f, true)).1 (T.perm f u) :=
        Quot.sound (a := ((T.side (f, false)).1, u)) ⟨f, rfl, hu, rfl⟩
      rw [eq_iff_iff, hlabel, hlabel, e]
  refine ⟨fun t a => ?_, fun t j => ?_⟩
  · split_ifs with ha
    · refine le_antisymm (not_lt.1 fun h1 => ?_) (hpos t a ha)
      obtain ⟨b, hb, -⟩ := hall (t, .inl a, 1) h1
      simp at hb
    · refine Nat.eq_zero_of_not_pos fun h1 => ?_
      obtain ⟨b, hb, ht⟩ := hall (t, .inl a, 0) h1
      simp only [Prod.mk.injEq, Sum.inl.injEq, and_true] at hb
      exact ha (hb ▸ ht)
  · refine Nat.eq_zero_of_not_pos fun h1 => ?_
    obtain ⟨b, hb, -⟩ := hall (t, .inr j, 0) h1
    simp at hb

/-- The Euler characteristic of a normal surface of `projectiveCylinder` is the sum of the least
numbers of triangles at the corners of the two vertices. -/
theorem projectiveCylinder_vector (N : projectiveCylinder.NormalSurface) :
    N.eulerChar = N.tri false 0 + N.tri false 1 ∧ N.tri false 0 ≤ N.tri true 0 ∧
      ∀ t, ∀ a ≠ 0, N.tri false 1 ≤ N.tri t a := by
  have m0 : N.tri true 1 + N.quad true 0 = N.tri false 1 + N.quad false 0 :=
    N.matching (0 : Fin 4) 1 (by decide)
  have m1 : N.tri true 2 + N.quad true 1 = N.tri false 2 + N.quad false 1 :=
    N.matching (0 : Fin 4) 2 (by decide)
  have m2 : N.tri true 3 + N.quad true 2 = N.tri false 3 + N.quad false 2 :=
    N.matching (0 : Fin 4) 3 (by decide)
  have m3 : N.tri true 0 + N.quad true 1 = N.tri false 0 + N.quad false 0 :=
    N.matching (1 : Fin 4) 0 (by decide)
  have m4 : N.tri true 1 + N.quad true 2 = N.tri false 2 + N.quad false 2 :=
    N.matching (1 : Fin 4) 2 (by decide)
  have m5 : N.tri true 3 + N.quad true 0 = N.tri false 3 + N.quad false 1 :=
    N.matching (1 : Fin 4) 3 (by decide)
  have m6 : N.tri false 0 + N.quad false 2 = N.tri false 0 + N.quad false 1 :=
    N.matching (2 : Fin 4) 0 (by decide)
  have m7 : N.tri false 1 + N.quad false 1 = N.tri false 1 + N.quad false 2 :=
    N.matching (2 : Fin 4) 1 (by decide)
  have m8 : N.tri false 2 + N.quad false 0 = N.tri false 3 + N.quad false 0 :=
    N.matching (2 : Fin 4) 3 (by decide)
  have m9 : N.tri true 0 + N.quad true 2 = N.tri true 0 + N.quad true 0 :=
    N.matching (3 : Fin 4) 0 (by decide)
  have m10 : N.tri true 1 + N.quad true 1 = N.tri true 2 + N.quad true 2 :=
    N.matching (3 : Fin 4) 2 (by decide)
  have m11 : N.tri true 2 + N.quad true 0 = N.tri true 3 + N.quad true 1 :=
    N.matching (3 : Fin 4) 3 (by decide)
  have hadm : ∀ t i j, i ≠ j → N.quad t i = 0 ∨ N.quad t j = 0 := fun t i j hij => by
    by_contra! h
    exact hij (N.admissible t i j h.1 h.2)
  have a1 := hadm false 0 1 (by decide)
  have a2 := hadm false 1 2 (by decide)
  have a3 := hadm true 0 1 (by decide)
  have a4 := hadm true 0 2 (by decide)
  have h := N.two_mul_eulerChar
  have hedge : ∑ e, (N.edgeWeight e : ℤ) =
      (N.tri false 0 + N.tri false 1 + (N.quad false 1 + N.quad false 2)) +
        (N.tri false 0 + N.tri false 2 + (N.quad false 0 + N.quad false 2)) +
          (N.tri false 1 + N.tri false 2 + (N.quad false 0 + N.quad false 1)) := by
    rw [← projectiveCylinderEdgeEquiv.symm.sum_comp, Fin.sum_univ_three]
    have h0 := N.weightAt_eq false 0 1 (by decide) 1 2 (by decide)
    have h1 := N.weightAt_eq false 0 2 (by decide) 0 2 (by decide)
    have h2 := N.weightAt_eq false 1 2 (by decide) 0 1 (by decide)
    exact_mod_cast congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2
  simp only [eulerTwice, hedge, Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_three] at h
  refine ⟨by omega, by omega, fun t a ha => ?_⟩
  cases t <;> fin_cases a <;> simp at ha ⊢ <;> omega

/-- The connected normal surfaces of `projectiveCylinder` of positive Euler characteristic are the
links of the two vertices. -/
theorem projectiveCylinder_cases (N : projectiveCylinder.NormalSurface) (hc : N.IsConnected)
    (h : 0 < N.eulerChar) : N.eulerChar = 1 ∧ ∃ c, N.IsVertexLink c := by
  obtain ⟨hχ, h0, h1⟩ := projectiveCylinder_vector N
  let f : projectiveCylinder.Cusp → Prop := Quot.lift (fun x => x.2 = 0)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel)
  have hf : ∀ t a b, projectiveCylinder.cuspAt t a = projectiveCylinder.cuspAt false b →
      (a = 0 ↔ b = 0) := fun t a b e => iff_of_eq (congrArg f e)
  rcases (by omega : 0 < N.tri false 0 ∨ 0 < N.tri false 1) with hp | hp
  · have hl := isVertexLink_of_forall_pos hc (h := projectiveCylinder.cuspAt false 0)
      fun t a e => by
        obtain rfl := (hf t a 0 e).2 rfl
        cases t <;> omega
    have e0 := hl.1 false 0
    have e1 := hl.1 false 1
    rw [if_pos rfl] at e0
    rw [if_neg fun e => by simpa using hf false 1 0 e] at e1
    exact ⟨by omega, _, hl⟩
  · have hl := isVertexLink_of_forall_pos hc (h := projectiveCylinder.cuspAt false 1)
      fun t a e => lt_of_lt_of_le hp (h1 t a fun ha => by simpa [ha] using hf t a 1 e)
    have e0 := hl.1 false 0
    have e1 := hl.1 false 1
    rw [if_pos rfl] at e1
    rw [if_neg fun e => by simpa using hf false 0 1 e] at e0
    exact ⟨by omega, _, hl⟩

end ComparisonTheorems.NormalEfficiency

end
