/-
Connected normal surfaces of small ideal triangulations.
-/
import Canon.Lemmas.Checks.VertexLinks
import Canon.Lemmas.ThreeDIndex.OneEfficient
import Canon.Lemmas.ThreeDIndex.SphereTetrahedron
import Canon.Lemmas.ThreeDIndex.Surfaces

/-!
# Normal surfaces in small triangulations

Small ideal triangulations in which all connected normal surfaces of non-negative Euler
characteristic are known.

## Main results

* `ComparisonTheorems.NormalEfficiency.twistedDouble_cases`: in the twisted double these are the link of
  the torus cusp and one surface with quadrilaterals.
* `ComparisonTheorems.NormalEfficiency.sphereTetrahedron_isVertexLink`: in the tetrahedron with a
  spherical cusp there is nothing but the link.
-/

noncomputable section

open Finset

namespace ComparisonTheorems.NormalEfficiency

open TuraevViro GluedTetrahedra IndexExamples NormalSurface

/-- If all gluings respect the order of the corners along each edge, then no edge is glued to itself
reversed. -/
theorem not_hasReversedEdge_of_lt {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (h : ∀ x y, T.DirectedEdgeStep x y → (x.2.1 < x.2.2 ↔ y.2.1 < y.2.2)) : ¬T.HasReversedEdge := by
  rintro ⟨t, b, c, hbc, hrev⟩
  have key : ∀ x y, Relation.EqvGen T.DirectedEdgeStep x y →
      (x.2.1 < x.2.2 ↔ y.2.1 < y.2.2) := fun x y hxy => by
    induction hxy with
    | rel x y hxy => exact h x y hxy
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have := key _ _ hrev
  simp only at this
  omega

/-- A labelling of the discs that is constant along common arcs is constant on a connected
surface. -/
theorem label_eq_of_discStep {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {κ : Type*}
    (S : T.NormalSurface) (label : Disc T → κ)
    (h : ∀ f u p, u ≠ (T.side (f, false)).2 →
      p < S.tri (T.side (f, false)).1 u +
        S.quad (T.side (f, false)).1 (pairIndex u (T.side (f, false)).2) →
      label (arcDisc S.tri S.quad (T.side (f, false)).1 (T.side (f, false)).2 u p) =
        label (arcDisc S.tri S.quad (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f u) p))
    (hc : S.IsConnected) {x y : Disc T} (hx : S.HasDisc x) (hy : S.HasDisc y) :
    label x = label y := by
  have := hc.2 x y hx hy
  clear hx hy
  induction this with
  | rel x y hxy =>
    obtain ⟨f, u, p, hu, hp, rfl, rfl⟩ := (S.discLink_iff x y).1 hxy
    exact h f u p hu hp
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- The Euler characteristic of a normal surface of the twisted double is minus the number of its
quadrilaterals of the first type.  Without these, the surface has as many quadrilaterals of the
second type in either tetrahedron, and its triangles are known. -/
theorem eulerChar_twistedDouble (S : twistedDouble.NormalSurface) :
    S.eulerChar = -(S.quad false 0 + S.quad true 0) ∧ (0 ≤ S.eulerChar → ∃ n k,
      (∀ t, S.tri t = ![n, n + k, n + 2 * k, n + k]) ∧ ∀ t, S.quad t = ![0, k, 0]) := by
  have m0 : S.tri true 3 + S.quad true 2 = S.tri false 1 + S.quad false 0 :=
    S.matching (0 : Fin 4) 1 (by decide)
  have m1 : S.tri true 2 + S.quad true 1 = S.tri false 2 + S.quad false 1 :=
    S.matching (0 : Fin 4) 2 (by decide)
  have m2 : S.tri true 1 + S.quad true 0 = S.tri false 3 + S.quad false 2 :=
    S.matching (0 : Fin 4) 3 (by decide)
  have m3 : S.tri true 0 + S.quad true 0 = S.tri false 0 + S.quad false 0 :=
    S.matching (1 : Fin 4) 0 (by decide)
  have m4 : S.tri true 3 + S.quad true 1 = S.tri false 2 + S.quad false 2 :=
    S.matching (1 : Fin 4) 2 (by decide)
  have m5 : S.tri true 2 + S.quad true 2 = S.tri false 3 + S.quad false 1 :=
    S.matching (1 : Fin 4) 3 (by decide)
  have m6 : S.tri true 1 + S.quad true 2 = S.tri false 0 + S.quad false 1 :=
    S.matching (2 : Fin 4) 0 (by decide)
  have m7 : S.tri true 0 + S.quad true 1 = S.tri false 1 + S.quad false 2 :=
    S.matching (2 : Fin 4) 1 (by decide)
  have m8 : S.tri true 3 + S.quad true 0 = S.tri false 3 + S.quad false 0 :=
    S.matching (2 : Fin 4) 3 (by decide)
  have m9 : S.tri true 0 + S.quad true 2 = S.tri false 0 + S.quad false 2 :=
    S.matching (3 : Fin 4) 0 (by decide)
  have m10 : S.tri true 2 + S.quad true 0 = S.tri false 1 + S.quad false 1 :=
    S.matching (3 : Fin 4) 1 (by decide)
  have m11 : S.tri true 1 + S.quad true 1 = S.tri false 2 + S.quad false 0 :=
    S.matching (3 : Fin 4) 2 (by decide)
  have h := S.two_mul_eulerChar
  have hedge : ∑ e, (S.edgeWeight e : ℤ) =
      (S.tri false 0 + S.tri false 1 + (S.quad false 1 + S.quad false 2)) +
        (S.tri false 1 + S.tri false 2 + (S.quad false 0 + S.quad false 1)) := by
    rw [← twistedDoubleEdgeEquiv.symm.sum_comp, Fin.sum_univ_two]
    have h0 := S.weightAt_eq false 0 1 (by decide) 1 2 (by decide)
    have h1 := S.weightAt_eq false 1 2 (by decide) 0 1 (by decide)
    exact_mod_cast congrArg₂ (· + ·) h0 h1
  simp only [eulerTwice, hedge, Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_three] at h
  have hχ : S.eulerChar = -(S.quad false 0 + S.quad true 0) := by omega
  refine ⟨hχ, fun h0 => ⟨S.tri false 0, S.quad false 1, fun t => ?_, fun t => ?_⟩⟩
  · ext a
    cases t <;> fin_cases a <;> simp <;> omega
  · ext a
    cases t <;> fin_cases a <;> simp <;> omega

/-- **The connected normal surfaces of the twisted double of non-negative Euler characteristic**
are the vertex link and one further surface, with a quadrilateral in each tetrahedron. -/
theorem twistedDouble_cases (S : twistedDouble.NormalSurface) (hc : S.IsConnected)
    (h0 : 0 ≤ S.eulerChar) : (∃ h, S.IsVertexLink h) ∨ S = twistedTorus := by
  obtain ⟨n, k, ht, hq⟩ := (eulerChar_twistedDouble S).2 h0
  let label : Disc twistedDouble → ℕ := fun x =>
    Sum.elim (fun _ => if n + k ≤ x.2.2 then n + (n + 2 * k - 1 - x.2.2) else x.2.2)
      (fun _ => n + x.2.2) x.2.1
  have hval : ∀ t b u p, label (arcDisc S.tri S.quad t b u p) =
      if p < ![n, n + k, n + 2 * k, n + k] u then
        if n + k ≤ p then n + (n + 2 * k - 1 - p) else p
      else n + if u = 0 ∨ b = 0 then p - ![n, n + k, n + 2 * k, n + k] u
        else ![0, k, 0] (pairIndex u b) - 1 - (p - ![n, n + k, n + 2 * k, n + k] u) := by
    intro t b u p
    rw [arcDisc, ht, hq]
    split_ifs <;> simp [label, *]
  have key : ∀ (f u : Fin 4) p, u ≠ f →
      p < ![n, n + k, n + 2 * k, n + k] u + ![0, k, 0] (pairIndex u f) →
      label (arcDisc S.tri S.quad false f u p) =
        label (arcDisc S.tri S.quad true f (twistedDoublePerm f u) p) := by
    intro f u p hu hp
    rw [hval, hval]
    have hpair : pairIndex 0 1 = 0 ∧ pairIndex 1 0 = 0 ∧ pairIndex 2 3 = 0 ∧ pairIndex 3 2 = 0 ∧
      pairIndex 0 2 = 1 ∧ pairIndex 2 0 = 1 ∧ pairIndex 1 3 = 1 ∧ pairIndex 3 1 = 1 ∧
      pairIndex 0 3 = 2 ∧ pairIndex 3 0 = 2 ∧ pairIndex 1 2 = 2 ∧ pairIndex 2 1 = 2 := by decide
    obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4⟩ := hpair
    fin_cases f <;> fin_cases u <;> simp [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4] at hu hp ⊢
    all_goals split_ifs <;> omega
  have hlabel : ∀ x y, S.HasDisc x → S.HasDisc y → label x = label y := fun x y hx hy => by
    refine label_eq_of_discStep S label (fun f u p hu hp => ?_) hc hx hy
    have e : ∀ f : Fin 4, twistedDouble.side (f, false) = (false, f) ∧
        twistedDouble.side (f, true) = (true, f) := by decide
    rw [(e f).1] at hu hp ⊢
    rw [(e f).2]
    rw [ht, hq] at hp
    exact key f u p hu hp
  have hpos : 0 < n + k := by
    obtain ⟨⟨t, a | j, i⟩, hx⟩ := hc.1
    · have : i < S.tri t a := hx
      rw [ht] at this
      fin_cases a <;> simp at this <;> omega
    · have : i < S.quad t j := hx
      rw [hq] at this
      fin_cases j <;> simp at this
      omega
  have htri : ∀ i < n + k, S.HasDisc (false, .inl 1, i) := fun i hi => by
    show i < S.tri false 1
    rw [ht]
    simpa using hi
  have h1 : n + k = 1 := by
    have := hlabel _ _ (htri 0 hpos) (htri (n + k - 1) (by omega))
    simp only [label, Sum.elim_inl] at this
    split_ifs at this <;> omega
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : n = 1 ∧ k = 0 ∨ n = 0 ∧ k = 1 := by omega
  · refine .inl ((Checks.VertexLinks.exists_isVertexLink_iff S).2 ⟨hc, fun t j => ?_⟩)
    rw [hq]
    fin_cases j <;> rfl
  · exact .inr (NormalSurface.ext (funext ht) (funext hq))

/-- **The only connected normal surface of the tetrahedron with a spherical cusp** is the vertex
link: the matching equations allow no quadrilateral. -/
theorem sphereTetrahedron_isVertexLink (S : sphereTetrahedron.NormalSurface)
    (hc : S.IsConnected) : ∃ h, S.IsVertexLink h := by
  refine (Checks.VertexLinks.exists_isVertexLink_iff S).2 ⟨hc, fun t j => ?_⟩
  obtain ⟨tri, quad, adm, match'⟩ := S
  change Fin 1 → Fin 4 → ℕ at tri
  change Fin 1 → Fin 3 → ℕ at quad
  have m0 : tri 0 2 + quad 0 0 = tri 0 0 + quad 0 1 := match' (0 : Fin 2) 0 (by decide)
  have m1 : tri 0 0 + quad 0 2 = tri 0 1 + quad 0 2 := match' (0 : Fin 2) 1 (by decide)
  have m2 : tri 0 1 + quad 0 1 = tri 0 3 + quad 0 0 := match' (0 : Fin 2) 3 (by decide)
  have m3 : tri 0 2 + quad 0 2 = tri 0 1 + quad 0 0 := match' (1 : Fin 2) 1 (by decide)
  have m4 : tri 0 3 + quad 0 1 = tri 0 2 + quad 0 1 := match' (1 : Fin 2) 2 (by decide)
  have m5 : tri 0 0 + quad 0 0 = tri 0 3 + quad 0 2 := match' (1 : Fin 2) 3 (by decide)
  have a01 : quad 0 0 = 0 ∨ quad 0 1 = 0 := by
    by_contra! h
    exact absurd (adm (0 : Fin 1) 0 1 h.1 h.2) (by decide)
  have a02 : quad 0 0 = 0 ∨ quad 0 2 = 0 := by
    by_contra! h
    exact absurd (adm (0 : Fin 1) 0 2 h.1 h.2) (by decide)
  have a12 : quad 0 1 = 0 ∨ quad 0 2 = 0 := by
    by_contra! h
    exact absurd (adm (0 : Fin 1) 1 2 h.1 h.2) (by decide)
  obtain rfl : t = (0 : Fin 1) := Subsingleton.elim _ _
  show quad 0 j = 0
  fin_cases j <;> simp <;> omega

end ComparisonTheorems.NormalEfficiency

end
