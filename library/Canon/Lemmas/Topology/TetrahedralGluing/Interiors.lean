/-
Which points of the tetrahedra of a gluing have one image in the glued space.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Iso

/-!
# Points that are glued together

A point inside a tetrahedron is glued to nothing, and a point inside a face only to its mate in
the partner face.  So two points of one tetrahedron inside the same simplex can have one image in
the glued space only when that simplex is an edge.

This file is a lemma library.
-/

open Equiv

namespace TetrahedralGluing

universe u

variable {τ : Type u} {G : TetrahedralGluing τ}

/-- A glued point lies on a face. -/
theorem Glued.exists_eq_zero {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : G.Glued p q) :
    ∃ a, ((p.2 : Fin 4 → ℝ) a) = 0 :=
  let ⟨a, ha, _⟩ := h
  ⟨a, ha⟩

/-- Gluing is symmetric. -/
theorem Glued.symm {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : G.Glued p q) : G.Glued q p := by
  obtain ⟨a, ha, hq, hc⟩ := h
  obtain ⟨t, y⟩ := q
  obtain rfl : (G.partner (p.1, a)).1 = t := hq
  refine ⟨(G.partner (p.1, a)).2, ?_, ?_, fun c => ?_⟩
  · rw [← G.vertexMap_self (p.1, a), hc, ha]
  · rw [Prod.mk.eta, G.partner_partner]
  · rw [Prod.mk.eta, G.vertexMap_partner]
    simpa using (hc ((G.vertexMap (p.1, a))⁻¹ c)).symm

/-- The mates of a point on a face are determined by the face. -/
theorem eq_of_glued_of_unique {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} {a : Fin 4}
    (hp : ∀ c, ((p.2 : Fin 4 → ℝ) c) = 0 → c = a) (h : G.Glued p q) :
    q = ⟨(G.partner (p.1, a)).1, relabelPoint (G.vertexMap (p.1, a))⁻¹ p.2⟩ := by
  obtain ⟨b, hb, hq, hc⟩ := h
  obtain rfl := hp b hb
  obtain ⟨t, y⟩ := q
  obtain rfl : (G.partner (p.1, b)).1 = t := hq
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext c
  simpa using hc ((G.vertexMap (p.1, b))⁻¹ c)

/-- A set of points that contains the mates of each of its points contains whatever has the image
of one of its points. -/
theorem mem_of_mk_eq {S : Set (Σ _ : τ, stdSimplex ℝ (Fin 4))}
    (hS : ∀ p ∈ S, ∀ q, G.Glued p q → q ∈ S) {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (hp : p ∈ S)
    (h : Quot.mk G.Glued p = Quot.mk G.Glued q) : q ∈ S :=
  (congrArg (Quot.lift (· ∈ S) fun a b hab =>
    propext ⟨fun ha => hS a ha b hab, fun hb => hS b hb a hab.symm⟩) h).mp hp

/-- A point inside a tetrahedron has the image of no other point. -/
theorem eq_of_mk_eq_of_interior {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (hp : ∀ c, (p.2 : Fin 4 → ℝ) c ≠ 0)
    (h : Quot.mk G.Glued p = Quot.mk G.Glued q) : p = q :=
  (mem_of_mk_eq (S := {p}) (fun r hr s hrs => absurd hrs.exists_eq_zero (by
    rintro ⟨c, hc⟩
    exact hp c (hr ▸ hc))) rfl h).symm

/-- Two points inside one face of one tetrahedron have different images. -/
theorem eq_of_mk_eq_of_face {t : τ} {x y : stdSimplex ℝ (Fin 4)} {a : Fin 4}
    (hx : ∀ c, x c = 0 ↔ c = a) (hy : y a = 0)
    (h : Quot.mk G.Glued ⟨t, x⟩ = Quot.mk G.Glued ⟨t, y⟩) : x = y := by
  set m : Σ _ : τ, stdSimplex ℝ (Fin 4) :=
    ⟨(G.partner (t, a)).1, relabelPoint (G.vertexMap (t, a))⁻¹ x⟩ with hm
  have hm0 : ∀ c, ((m.2 : Fin 4 → ℝ) c) = 0 → c = (G.partner (t, a)).2 := fun c hc => by
    rw [← G.vertexMap_self (t, a)]
    have := (hx _).1 hc
    simpa [Perm.inv_def, Equiv.symm_apply_eq] using this
  have hmem : (⟨t, y⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) ∈ ({⟨t, x⟩, m} : Set _) := by
    refine mem_of_mk_eq (fun p hp q hpq => ?_) (Or.inl rfl) h
    rcases hp with rfl | rfl
    · exact Or.inr (eq_of_glued_of_unique (fun c => (hx c).1) hpq)
    · refine Or.inl ((eq_of_glued_of_unique hm0 hpq).trans ?_)
      simp only [hm, Prod.mk.eta, G.partner_partner, G.vertexMap_partner]
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext c
      simp
  rcases hmem with he | he
  · exact (eq_of_heq (Sigma.mk.inj_iff.1 he).2).symm
  · obtain ⟨ht, hyx⟩ := Sigma.mk.inj_iff.1 he
    have ha : a = (G.partner (t, a)).2 := hm0 a (by
      rw [show m.2 = y from (eq_of_heq hyx).symm]
      exact hy)
    exact absurd (Prod.ext ht.symm ha.symm) (G.partner_ne (t, a))

/-- A point with three vanishing coordinates is a vertex of its tetrahedron. -/
theorem eq_of_three_zeros {x y : stdSimplex ℝ (Fin 4)} {b : Fin 4}
    (hx : ∀ c, c ≠ b → (x c) = 0) (hy : ∀ c, c ≠ b → (y c) = 0) : x = y := by
  have h1 : ∀ z : stdSimplex ℝ (Fin 4), (∀ c, c ≠ b → (z c) = 0) → (z b) = 1 := fun z hz =>
    ((Fintype.sum_eq_single b fun c hc => hz c hc).symm.trans z.2.2)
  refine Subtype.ext (funext fun c => ?_)
  rcases eq_or_ne c b with rfl | hc
  · exact (h1 x hx).trans (h1 y hy).symm
  · exact (hx c hc).trans (hy c hc).symm

/-- Two points of one tetrahedron inside the same simplex with one image are equal as soon as this
holds inside the edges. -/
theorem eq_of_mk_eq_of_edges
    (hG : ∀ (t : τ) (x y : stdSimplex ℝ (Fin 4)) (a b : Fin 4), a ≠ b →
      (∀ c, x c = 0 ↔ c = a ∨ c = b) → (∀ c, y c = 0 ↔ c = a ∨ c = b) →
        Quot.mk G.Glued ⟨t, x⟩ = Quot.mk G.Glued ⟨t, y⟩ → x = y)
    (t : τ) (x y : stdSimplex ℝ (Fin 4)) (hxy : ∀ c, x c = 0 ↔ (y c) = 0)
    (h : Quot.mk G.Glued ⟨t, x⟩ = Quot.mk G.Glued ⟨t, y⟩) : x = y := by
  by_cases h0 : ∀ c, x c ≠ 0
  · exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_mk_eq_of_interior h0 h)).2
  push Not at h0
  obtain ⟨a, ha⟩ := h0
  by_cases h1 : ∀ c, x c = 0 → c = a
  · exact eq_of_mk_eq_of_face (fun c => ⟨h1 c, fun e => e ▸ ha⟩) ((hxy a).1 ha) h
  push Not at h1
  obtain ⟨b, hb, hba⟩ := h1
  by_cases h2 : ∀ c, x c = 0 → c = a ∨ c = b
  · have hx : ∀ c, x c = 0 ↔ c = a ∨ c = b := fun c =>
      ⟨h2 c, by rintro (rfl | rfl) <;> assumption⟩
    exact hG t x y a b hba.symm hx (fun c => (hxy c).symm.trans (hx c)) h
  push Not at h2
  obtain ⟨c, hc, hca, hcb⟩ := h2
  have key : ∀ a b c : Fin 4, b ≠ a → c ≠ a → c ≠ b →
      ∃ d, ∀ e, e ≠ d → e = a ∨ e = b ∨ e = c := by decide
  obtain ⟨d, hd⟩ := key a b c hba hca hcb
  have hz : ∀ e, e ≠ d → (x e) = 0 := fun e he => by
    rcases hd e he with rfl | rfl | rfl <;> assumption
  exact eq_of_three_zeros hz fun e he => (hxy e).1 (hz e he)

end TetrahedralGluing
