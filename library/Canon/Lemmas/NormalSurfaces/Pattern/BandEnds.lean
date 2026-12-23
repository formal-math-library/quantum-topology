/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Bands
import Canon.Lemmas.NormalSurfaces.Pattern.CurveClasses

/-!
# The arcs of a band

Every band runs between two arcs that face each other, one of each region.  It is good when
points of the two regions are joined on the boundary of the tetrahedron, or when the crossings at
them lie in different components of the surface.

* `NormalSurfaces.State.IsBandAt.exists_isBandBy`: the facing arcs.
* `NormalSurfaces.State.IsBandAt.isGoodBand`: good bands.
-/

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- The uncoloured neighbours of the two regions of a band that face each other, for the first
point before the second on the rim. -/
private theorem IsBandAt.exists_facing {f : τ × Fin 4} {p r : Point N} (h : IsBandAt Q R f p r)
    (hlt : p.key f.2 < r.key f.2) : ∃ φ ψ : Q.Crossing, φ.tetrahedron = f.1 ∧ φ.face = f.2 ∧
      ψ.tetrahedron = f.1 ∧ ψ.face = f.2 ∧ Q.rel f p φ.near ∧ Q.rel f r ψ.near ∧
        Q.dualRel f φ.far ψ.far := by
  classical
  obtain ⟨hp, -, hpY, -⟩ := Q.rel_mem' h.rel_left
  obtain ⟨hr, -, hrY, -⟩ := Q.rel_mem' h.rel_right
  have := Fintype.ofFinite (Point N)
  -- the last point of the first region before the second point
  obtain ⟨u, hu, humax⟩ := ((Finset.univ : Finset (Point N)).filter fun x =>
    Q.rel f p x ∧ x.key f.2 < r.key f.2).exists_max_image (fun x => x.key f.2)
      ⟨p, by simp [h.rel_left, hlt]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu humax
  -- the first point of the second region after it
  obtain ⟨w, hw, hwmin⟩ := ((Finset.univ : Finset (Point N)).filter fun x =>
    Q.rel f r x ∧ u.key f.2 < x.key f.2).exists_min_image (fun x => x.key f.2)
      ⟨r, by simp [h.rel_right, hu.2]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hwmin
  obtain ⟨-, hu', -, huY⟩ := Q.rel_mem' hu.1
  obtain ⟨-, hw', -, hwY⟩ := Q.rel_mem' hw.1
  have hwr : w.key f.2 ≤ r.key f.2 := hwmin r ⟨h.rel_right, hu.2⟩
  have huw : ¬Q.rel f u w := fun e =>
    h.not_rel (Q.rel_trans f p u r hu.1 (Q.rel_trans f u w r e (Q.rel_symm f r w hw.1)))
  have hK := Point.key_lt hw'
  have hsucc : u.key f.2 + 1 < w.key f.2 := by
    refine lt_of_le_of_ne hw.2 fun e => huw ?_
    exact Q.rel_adj f u w hu' hw' (Point.adj_of_key hu' hw' (.inl e.symm)) huY hwY
  obtain ⟨x, hx, hxk⟩ := Point.exists_key_eq (N := N) f.2
    (show u.key f.2 + 1 < 3 * (N + 1) by omega)
  obtain ⟨y, hy, hyk⟩ := Point.exists_key_eq (N := N) f.2
    (show w.key f.2 - 1 < 3 * (N + 1) by omega)
  have hux : u.Adj x := Point.adj_of_key hu' hx (.inl hxk)
  have hyw : y.Adj w := Point.adj_of_key hy hw' (.inl (by omega))
  have hxX : x ∉ Q.pts f.1 := fun hxY => by
    have := humax x ⟨Q.rel_trans f p u x hu.1 (Q.rel_adj f u x hu' hx hux huY hxY), by omega⟩
    omega
  have hyX : y ∉ Q.pts f.1 := fun hyY => by
    have := hwmin y ⟨Q.rel_trans f r w y hw.1
      (Q.rel_symm f y w (Q.rel_adj f y w hy hw' hyw hyY hwY)), by omega⟩
    omega
  have hRuw : R.rel f u w :=
    (h.rel_iff u w).2 (.inr (.inl ⟨Q.rel_symm f p u hu.1, hw.1⟩))
  -- a chord between would cross the chord of the band
  have hsep : ∀ a b, Q.rel f a b →
      SameSide (a.key f.2) (b.key f.2) (x.key f.2) (y.key f.2) := by
    intro a b hab
    by_contra hc
    obtain ⟨ha, hb, haY, hbY⟩ := Q.rel_mem' hab
    have e1 := Q.key_ne ha hx haY hxX
    have e2 := Q.key_ne ha hy haY hyX
    have e3 := Q.key_ne hb hx hbY hxX
    have e4 := Q.key_ne hb hy hbY hyX
    wlog hin : u.key f.2 < a.key f.2 ∧ a.key f.2 < w.key f.2 generalizing a b
    · refine this b a (Q.rel_symm f a b hab) (fun e => hc e.swap) hb ha hbY haY e3 e4 e1 e2 ?_
      unfold SameSide at hc
      omega
    by_cases hpa : Q.rel f p a
    · have := humax a ⟨hpa, by omega⟩
      omega
    by_cases hra : Q.rel f r a
    · have := hwmin a ⟨hra, hin.1⟩
      omega
    have hpb : ¬Q.rel f p b := fun e => hpa (Q.rel_trans f p b a e (Q.rel_symm f a b hab))
    have hrb : ¬Q.rel f r b := fun e => hra (Q.rel_trans f r b a e (Q.rel_symm f a b hab))
    have hbu : b.key f.2 ≠ u.key f.2 := fun e =>
      hpb (Point.key_injective hb hu' e ▸ hu.1)
    have hbw : b.key f.2 ≠ w.key f.2 := fun e =>
      hrb (Point.key_injective hb hw' e ▸ hw.1)
    have hcr : ¬ SameSide (u.key f.2) (w.key f.2) (a.key f.2) (b.key f.2) := by
      unfold SameSide at hc ⊢
      omega
    rcases (h.rel_iff u a).1 (R.noncrossing f u w a b hRuw
      ((h.rel_iff a b).2 (.inl hab)) hcr) with e | ⟨-, e⟩ | ⟨e, -⟩
    · exact hpa (Q.rel_trans f p u a hu.1 e)
    · exact hra e
    · exact h.not_rel (Q.rel_trans f p u r hu.1 e)
  exact ⟨⟨f.1, f.2, u, x, hu', hx, hux, huY, hxX⟩, ⟨f.1, f.2, w, y, hw', hy, hyw.symm, hwY, hyX⟩,
    rfl, rfl, rfl, rfl, hu.1, hw.1, hx, hy, hxX, hyX, hsep⟩

/-- A band is the same band at other points of its regions. -/
theorem IsBandAt.congr {f : τ × Fin 4} {p r p' r' : Point N} (h : IsBandAt Q R f p r)
    (hp : Q.rel f p p') (hr : Q.rel f r r') : IsBandAt Q R f p' r' := by
  have t : ∀ {x y z}, Q.rel f x y → Q.rel f y z → Q.rel f x z := Q.rel_trans f _ _ _
  have s : ∀ {x y}, Q.rel f x y → Q.rel f y x := Q.rel_symm f _ _
  refine ⟨t (s hp) hp, t (s hr) hr, fun e => h.not_rel (t hp (t e (s hr))), h.pts_eq, h.rel_eq,
    fun x y => (h.rel_iff x y).trans (or_congr_right (or_congr ?_ ?_))⟩
  · exact and_congr ⟨fun e => t e hp, fun e => t e (s hp)⟩
      ⟨fun e => t (s hr) e, fun e => t hr e⟩
  · exact and_congr ⟨fun e => t e hr, fun e => t e (s hr)⟩
      ⟨fun e => t (s hp) e, fun e => t hp e⟩

/-- **Every band runs between two arcs that face each other**, one of each region. -/
theorem IsBandAt.exists_isBandBy {f : τ × Fin 4} {p r : Point N} (h : IsBandAt Q R f p r) :
    ∃ φ ψ : Q.Crossing, φ.tetrahedron = f.1 ∧ φ.face = f.2 ∧ ψ.tetrahedron = f.1 ∧
      Q.rel f p φ.near ∧ Q.rel f r ψ.near ∧ IsBandBy Q R φ ψ := by
  obtain ⟨φ, ψ, hφ, hφ', hψ, hψ', hpφ, hrψ, hfar⟩ : ∃ φ ψ : Q.Crossing,
      φ.tetrahedron = f.1 ∧ φ.face = f.2 ∧ ψ.tetrahedron = f.1 ∧ ψ.face = f.2 ∧
        Q.rel f p φ.near ∧ Q.rel f r ψ.near ∧ Q.dualRel f φ.far ψ.far := by
    rcases lt_trichotomy (p.key f.2) (r.key f.2) with e | e | e
    · exact h.exists_facing e
    · exact absurd (Point.key_injective (Q.rel_mem' h.rel_left).1 (Q.rel_mem' h.rel_right).1 e ▸
        h.rel_left) h.not_rel
    · have h' : IsBandAt Q R f r p := ⟨h.rel_right, h.rel_left,
        fun e => h.not_rel (Q.rel_symm f r p e), h.pts_eq, h.rel_eq,
        fun x y => (h.rel_iff x y).trans (or_congr_right Or.comm)⟩
      obtain ⟨ψ, φ, hψ, hψ', hφ, hφ', hrψ, hpφ, hfar⟩ := h'.exists_facing e
      exact ⟨φ, ψ, hφ, hφ', hψ, hψ', hpφ, hrψ, Q.dual.rel_symm f _ _ hfar⟩
  refine ⟨φ, ψ, hφ, hφ', hψ, hpφ, hrψ, hψ.trans hφ.symm, hψ'.trans hφ'.symm, ?_, ?_⟩ <;>
    rw [hφ, hφ']
  exacts [hfar, h.congr hpφ hrψ]

/-- **A band is good** when each two points of its regions are joined on the boundary of the
tetrahedron or have their crossings in different components. -/
theorem IsBandAt.isGoodBand {f : τ × Fin 4} {p r : Point N} (h : IsBandAt Q R f p r)
    (hgood : ∀ p' r', Q.rel f p p' → Q.rel f r r' → Q.Conn f.1 p' r' ∨
      ∀ φ ψ : Q.Crossing, φ.tetrahedron = f.1 → φ.near = p' → ψ.tetrahedron = f.1 → ψ.near = r' →
        ¬Q.componentSetoid φ ψ) : Q.IsGoodBand R := by
  obtain ⟨φ, ψ, hφ, -, hψ, hp, hr, hb⟩ := h.exists_isBandBy
  refine ⟨φ, ψ, hb, (hgood _ _ hp hr).imp (fun e => sameCurve_iff.2 ⟨hb.tetrahedron_eq, ?_, ?_⟩)
    fun e => e φ ψ hφ rfl hψ rfl⟩
  · rwa [hφ]
  · exact Q.dual.conn_of_rel hb.facing

end State

end NormalSurfaces
