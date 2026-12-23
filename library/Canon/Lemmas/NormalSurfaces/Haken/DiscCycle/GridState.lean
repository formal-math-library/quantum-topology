/-
States with prescribed crossings along the edges.
-/
import Canon.Lemmas.NormalSurface.Gluing.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Pattern.EdgeSwitches
import Canon.Lemmas.NormalSurfaces.Shrink.Segments

/-!
# States with prescribed crossings

Numbers of crossings on the oriented edges which agree across faces and do not see the
orientation, with colours of the corners of the same parity, are those of a state: the crossings
are put symmetrically on every edge and all coloured points of a face form one region.  Such a
state is a grid on which a pairing of crossings gives the arcs.

## Main results

* `NormalSurfaces.Haken.exists_gridState`: the state;
* `NormalSurfaces.State.Crossing.OnEdge.position_lt_iff`: along an edge the crossings are in the
  order of their numbers.
-/

open TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ}

/-- Along an edge the crossings are in the order of their numbers. -/
theorem State.Crossing.OnEdge.position_lt_iff {N : ℕ} {Q : State g N} {φ ψ : Q.Crossing}
    {p q : Fin 4} (hφ : φ.OnEdge p q) (ht : φ.tetrahedron = ψ.tetrahedron) :
    φ.position q < ψ.position q ↔ φ.switchIndex p q < ψ.switchIndex p q := by
  classical
  rw [Crossing.switchIndex, Crossing.switchIndex, ← ht]
  refine ⟨Nat.count_strict_mono hφ.isSwitch, fun h => lt_of_not_ge fun hle => h.not_ge ?_⟩
  exact Nat.count_monotone _ hle

namespace Haken

variable {M : ℕ} (m : OrientedEdge τ → ℕ) (σ : τ → Fin 4 → ZMod 2)

/-- The colour of a place of an edge, read from its first end. -/
private def gridColour (o : OrientedEdge τ) (x : Point (2 * M)) : ZMod 2 :=
  σ o.1.1 o.1.2.1 + segment M (m o) (x.1 o.1.2.2)

variable {m σ} (hrev : ∀ o, m o.reverse = m o)
  (hparity : ∀ o : OrientedEdge τ, σ o.1.1 o.1.2.1 + σ o.1.1 o.1.2.2 = m o)

include hparity in
/-- At a corner the colour is that of the corner. -/
private theorem gridColour_corner {o : OrientedEdge τ} {x : Point (2 * M)} {v : Fin 4}
    (hx : x.OnEdge o.1.2.1 o.1.2.2) (hv : x.1 v = 2 * M + 1) :
    gridColour m σ o x = σ o.1.1 v := by
  have h := hx.add_eq o.2
  have hne : v = o.1.2.1 ∨ v = o.1.2.2 := by
    by_contra e
    push Not at e
    have := hx v e.1 e.2
    omega
  rcases hne with rfl | rfl
  · rw [gridColour, show x.1 o.1.2.2 = 0 by omega, segment_zero, Nat.cast_zero, add_zero]
  · rw [gridColour, hv, segment_last]
    exact (by decide : ∀ a b c : ZMod 2, a + b = c → a + c = b) _ _ _ (hparity o)

include hrev hparity

/-- An edge read from the other end gives the same colour. -/
private theorem gridColour_reverse {o : OrientedEdge τ} {x : Point (2 * M)}
    (hx : x.OnEdge o.1.2.1 o.1.2.2) : gridColour m σ o.reverse x = gridColour m σ o x := by
  have h := congrArg (Nat.cast : ℕ → ZMod 2)
    (segment_add_segment (m := M) (w := m o) (x.le_succ o.1.2.2))
  rw [Nat.cast_add] at h
  have hp : x.1 o.1.2.1 = 2 * M + 1 - x.1 o.1.2.2 := by
    have := hx.add_eq o.2
    omega
  show σ o.1.1 o.1.2.2 + (segment M (m o.reverse) (x.1 o.1.2.1) : ZMod 2) = _
  rw [hrev, hp, gridColour]
  exact (by decide : ∀ a b s s' w : ZMod 2, a + b = w → s + s' = w → b + s' = a + s) _ _ _ _ _
    (hparity o) h

/-- The colour of a point can be read on any edge through it. -/
private theorem gridColour_eq {o o' : OrientedEdge τ} {x : Point (2 * M)} (ht : o'.1.1 = o.1.1)
    (hx : x.OnEdge o.1.2.1 o.1.2.2) (hx' : x.OnEdge o'.1.2.1 o'.1.2.2) :
    gridColour m σ o' x = gridColour m σ o x := by
  by_cases hc : ∃ v, x.1 v = 2 * M + 1
  · obtain ⟨v, hv⟩ := hc
    rw [gridColour_corner hparity hx' hv, gridColour_corner hparity hx hv, ht]
  push Not at hc
  have h := hx.add_eq o.2
  have h' := hx'.add_eq o'.2
  have hp : o.1.2.1 = o'.1.2.1 ∨ o.1.2.1 = o'.1.2.2 := by
    by_contra e
    push Not at e
    have := hx' _ e.1 e.2
    have := hc o.1.2.2
    omega
  have hq : o.1.2.2 = o'.1.2.1 ∨ o.1.2.2 = o'.1.2.2 := by
    by_contra e
    push Not at e
    have := hx' _ e.1 e.2
    have := hc o.1.2.1
    omega
  rcases hp with hp | hp
  · have hq' : o.1.2.2 = o'.1.2.2 := hq.resolve_left fun e => o.2 (hp.trans e.symm)
    rw [show o' = o from Subtype.ext (Prod.ext ht (Prod.ext hp.symm hq'.symm))]
  · have hq' : o.1.2.2 = o'.1.2.1 := hq.resolve_right fun e => o.2 (hp.trans e.symm)
    rw [show o' = o.reverse from Subtype.ext (Prod.ext ht (Prod.ext hq'.symm hp.symm))]
    exact gridColour_reverse hrev hparity hx

/-- **Prescribed numbers of crossings and colours of corners give a state**: all coloured points
of a face are one region. -/
theorem exists_gridState (hm : ∀ o, m o ≤ 2 * M + 1)
    (hmap : ∀ (f : τ × Fin 4) (o o' : OrientedEdge τ), o.1.1 = f.1 → f.2 ≠ o.1.2.1 →
      f.2 ≠ o.1.2.2 →
      o'.1 = ((g.partner f).1, g.vertexMap f o.1.2.1, g.vertexMap f o.1.2.2) → m o' = m o)
    (hσ : ∀ f b, b ≠ f.2 → σ (g.partner f).1 (g.vertexMap f b) = σ f.1 b) :
    ∃ R : State g (2 * M), (∀ o : OrientedEdge τ,
        R.switchCount o.1.1 o.1.2.1 o.1.2.2 = m o ∧ ∀ x : Point (2 * M),
          x.OnEdge o.1.2.1 o.1.2.2 → (x ∈ R.pts o.1.1 ↔
            σ o.1.1 o.1.2.1 + segment M (m o) (x.1 o.1.2.2) = 1)) ∧
      ∀ f p q, R.rel f p q ↔
        p.OnFace f.2 ∧ q.OnFace f.2 ∧ p ∈ R.pts f.1 ∧ q ∈ R.pts f.1 := by
  classical
  set pts : τ → Set (Point (2 * M)) := fun t => {x | ∃ o : OrientedEdge τ, o.1.1 = t ∧
    x.OnEdge o.1.2.1 o.1.2.2 ∧ gridColour m σ o x = 1}
  have hpts : ∀ (o : OrientedEdge τ) (x : Point (2 * M)), x.OnEdge o.1.2.1 o.1.2.2 →
      (x ∈ pts o.1.1 ↔ gridColour m σ o x = 1) := fun o x hx =>
    ⟨fun ⟨o', ht, hx', h⟩ => gridColour_eq hrev hparity ht hx hx' ▸ h,
      fun h => ⟨o, rfl, hx, h⟩⟩
  have hmem : ∀ (f : τ × Fin 4) (x : Point (2 * M)), x.OnFace f.2 →
      (x ∈ pts f.1 ↔ x.map (g.vertexMap f) ∈ pts (g.partner f).1) := by
    intro f x hx
    obtain ⟨p, q, hpq, hp, hq, he⟩ :
        ∃ p q, p ≠ q ∧ f.2 ≠ p ∧ f.2 ≠ q ∧ x.OnEdge p q := by
      obtain ⟨b, -, hb⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (x.2.1.trans_ne (Nat.succ_ne_zero _))
      have hfb : f.2 ≠ b := fun e => hb (e ▸ hx)
      rcases x.eq_corner_or_exists_other (Nat.pos_of_ne_zero hb) with
        ⟨-, h0⟩ | ⟨d, hdb, hd, -, h0⟩
      · obtain ⟨d, hdb, hfd⟩ :=
          (by decide : ∀ a b : Fin 4, ∃ d, b ≠ d ∧ a ≠ d) f.2 b
        exact ⟨b, d, hdb, hfb, hfd, fun c hc _ => h0 c hc⟩
      · exact ⟨b, d, hdb.symm, hfb, fun e => hd.ne' (e ▸ hx), h0⟩
    let o : OrientedEdge τ := ⟨(f.1, p, q), hpq⟩
    let o' : OrientedEdge τ := ⟨((g.partner f).1, g.vertexMap f p, g.vertexMap f q),
      (g.vertexMap f).injective.ne hpq⟩
    rw [hpts o x he, hpts o' _ (he.map _), gridColour, gridColour, hmap f o o' rfl hp hq rfl]
    show σ f.1 p + _ = 1 ↔ σ (g.partner f).1 (g.vertexMap f p) + _ = 1
    rw [hσ f p hp.symm, Point.map_apply]
  refine ⟨{ pts := pts
            rel := fun f p q =>
              p.OnFace f.2 ∧ q.OnFace f.2 ∧ p ∈ pts f.1 ∧ q ∈ pts f.1
            mem_map := hmem
            rel_map := fun f p q h => ⟨g.vertexMap_self f ▸ Point.onFace_map_iff.2 h.1,
              g.vertexMap_self f ▸ Point.onFace_map_iff.2 h.2.1, (hmem f p h.1).1 h.2.2.1,
              (hmem f q h.2.1).1 h.2.2.2⟩
            rel_mem := fun f p q h => ⟨h.1, h.2.2.1⟩
            rel_refl := fun f p hp h => ⟨hp, hp, h, h⟩
            rel_symm := fun f p q h => ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
            rel_trans := fun f p q r h h' => ⟨h.1, h'.2.1, h.2.2.1, h'.2.2.2⟩
            rel_adj := fun f p q hp hq _ h h' => ⟨hp, hq, h, h'⟩
            noncrossing := fun f p q r s h h' _ => ⟨h.1, h'.1, h.2.2.1, h'.2.2.1⟩ },
    fun o => ⟨?_, hpts o⟩, fun _ _ _ => Iff.rfl⟩
  -- the colour changes exactly where the segment does
  set R : State g (2 * M) := _
  suffices h : ∀ j ≤ 2 * M + 1,
      R.switchesBefore o.1.1 o.1.2.1 o.1.2.2 j = segment M (m o) j by
    rw [State.switchCount, h _ le_rfl, segment_last]
  intro j
  induction j with
  | zero => simp [State.switchesBefore]
  | succ j ih =>
    intro hj
    have e := ih (by omega)
    have h₁ := segment_mono (m := M) (w := m o) (Nat.le_add_right j 1)
    have h₂ := segment_succ (i := j) (hm o)
    have hiff : R.IsSwitch o.1.1 o.1.2.1 o.1.2.2 j ↔
        segment M (m o) (j + 1) = segment M (m o) j + 1 := by
      constructor
      · rintro ⟨x, y, hx, hy, hxj, hyj, hne⟩
        by_contra he
        refine hne ((hpts o x hx).trans (Iff.trans ?_ (hpts o y hy).symm))
        rw [gridColour, gridColour, hxj, hyj,
          show segment M (m o) (j + 1) = segment M (m o) j by omega]
      · intro he
        obtain ⟨x, hx, hxj⟩ := Point.exists_onEdge (N := 2 * M) o.2 (show j ≤ 2 * M + 1 by omega)
        obtain ⟨y, hy, hyj⟩ :=
          Point.exists_onEdge (N := 2 * M) o.2 (show j + 1 ≤ 2 * M + 1 by omega)
        refine ⟨x, y, hx, hy, hxj, hyj, fun h' => ?_⟩
        have h := ((hpts o x hx).symm.trans h').trans (hpts o y hy)
        rw [gridColour, gridColour, hxj, hyj, he, Nat.cast_add, Nat.cast_one, ← add_assoc] at h
        exact (by decide : ∀ u : ZMod 2, ¬(u = 1 ↔ u + 1 = 1)) _ h
    unfold State.switchesBefore at e ⊢
    rw [Nat.count_succ, e]
    split_ifs with h <;> rw [hiff] at h <;> omega

end Haken

end NormalSurfaces
