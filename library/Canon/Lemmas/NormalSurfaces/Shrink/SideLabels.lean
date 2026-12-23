/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Shrink.Separation
import Canon.Lemmas.NormalSurfaces.Pattern.Potential
import Canon.Lemmas.NormalSurfaces.Pattern.Sides

/-!
# Labels of the two sides of some components

When a union of components has exact parity, all points get a label that is the label of the
corner changed at each crossing of the union on the way along the edge.  In a face the labels
differ from a function with the same jumps across the arcs by a constant, so they are constant
on the regions of both sides.

* `NormalSurfaces.State.HasExactParity.exists_label`: **the labels.**

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}

/-- A crossing of the set lies at the place `j` of the edge from `p` to `q`. -/
def CrossesAt (Φ : Set Q.Crossing) (t : τ) (p q : Fin 4) (j : ℕ) : Prop :=
  ∃ φ ∈ Φ, φ.tetrahedron = t ∧ φ.OnEdge p q ∧ φ.position q = j

open Classical in
/-- The label of the corner `p` changed at the crossings of the set before the place `j`. -/
noncomputable def edgeLabel (Φ : Set Q.Crossing) (σ : τ → Fin 4 → ZMod 2) (t : τ) (p q : Fin 4)
    (j : ℕ) : ZMod 2 :=
  σ t p + (Nat.count (CrossesAt Φ t p q) j : ℕ)

variable {Φ : Set Q.Crossing} (hside : ∀ φ ∈ Φ, φ.sideFlip ∈ Φ)
include hside

/-- A crossing of the set may be moved into either face at its edge. -/
theorem exists_mem_face {φ : Q.Crossing} (hφ : φ ∈ Φ) {p q c : Fin 4} (he : φ.OnEdge p q)
    (hp : c ≠ p) (hq : c ≠ q) :
    ∃ χ ∈ Φ, χ.tetrahedron = φ.tetrahedron ∧ χ.face = c ∧ χ.OnEdge p q ∧
      χ.position q = φ.position q ∧ (χ = φ ∨ χ = φ.sideFlip) := by
  by_cases hc : φ.face = c
  · exact ⟨φ, hφ, rfl, hc, he, rfl, Or.inl rfl⟩
  have key : ∀ p q a b c : Fin 4, p ≠ q → a ≠ p → a ≠ q → b ≠ p → b ≠ q → b ≠ a → c ≠ p →
      c ≠ q → a ≠ c → b = c := by decide
  exact ⟨φ.sideFlip, hside φ hφ, rfl, key p q φ.face _ c he.1 he.face_ne.1 he.face_ne.2
    he.sideFlip.1.face_ne.1 he.sideFlip.1.face_ne.2 φ.sideFlip_face_ne hp hq hc,
    he.sideFlip.1, rfl, Or.inr rfl⟩

open Classical in
/-- The crossings of the set on an edge of a face are counted by their places. -/
theorem count_crossesAt {t : τ} {c p q : Fin 4} (hp : c ≠ p) (hq : c ≠ q) :
    Nat.count (CrossesAt Φ t p q) (N + 1) = (crossingsOn Φ t c p q).ncard := by
  rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun φ _ => φ.position q) ?_ ?_ ?_
  · rintro φ ⟨hφ, ht, -, he⟩
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨Nat.lt_succ_of_le he.isSwitch.le, φ, hφ, ht, he, rfl⟩
  · rintro φ ψ ⟨-, ht, hf, he⟩ ⟨-, ht', hf', he'⟩ e
    refine he.eq_of_switchIndex he' (ht.trans ht'.symm) (hf.trans hf'.symm) ?_
    simp only [Crossing.switchIndex, ht, ht', e]
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    obtain ⟨-, φ, hφ, ht, he, rfl⟩ := hj
    obtain ⟨χ, hχ, hχt, hχf, hχe, hχj, -⟩ := exists_mem_face hside hφ he hp hq
    exact ⟨χ, ⟨hχ, hχt.trans ht, hχf, hχe⟩, hχj⟩

omit hside in
/-- The places read from the other end. -/
theorem crossesAt_reverse {t : τ} {p q : Fin 4} {j : ℕ} (hj : j ≤ N) :
    CrossesAt Φ t q p j ↔ CrossesAt Φ t p q (N - j) := by
  have key : ∀ {p q : Fin 4} (φ : Q.Crossing), φ.OnEdge p q → φ.position p = N - φ.position q ∧
      φ.position q ≤ N := by
    intro p q φ h
    have h₁ := h.2.1.add_eq h.1
    have h₂ := h.2.2.add_eq h.1
    have h₃ := h.step
    unfold Crossing.position
    omega
  constructor
  · rintro ⟨φ, hφ, ht, he, rfl⟩
    exact ⟨φ, hφ, ht, he.symm, (key φ he).1⟩
  · rintro ⟨φ, hφ, ht, he, e⟩
    obtain ⟨h₁, h₂⟩ := key φ he
    exact ⟨φ, hφ, ht, he.symm, by omega⟩

/-- Gluing keeps the places of the crossings of a set that is closed under the sheets. -/
theorem crossesAt_map (hsheet : ∀ φ ∈ Φ, φ.sheetFlip ∈ Φ) {f : τ × Fin 4} {p q : Fin 4}
    (hp : f.2 ≠ p) (hq : f.2 ≠ q) {j : ℕ} :
    CrossesAt Φ (g.partner f).1 (g.vertexMap f p) (g.vertexMap f q) j ↔
      CrossesAt Φ f.1 p q j := by
  have fwd : ∀ {f : τ × Fin 4} {p q : Fin 4}, f.2 ≠ p → f.2 ≠ q → CrossesAt Φ f.1 p q j →
      CrossesAt Φ (g.partner f).1 (g.vertexMap f p) (g.vertexMap f q) j := by
    rintro f p q hp hq ⟨φ, hφ, ht, he, rfl⟩
    obtain ⟨χ, hχ, hχt, hχf, hχe, hχj, -⟩ := exists_mem_face hside hφ he hp hq
    obtain rfl : (χ.tetrahedron, χ.face) = f := Prod.ext (hχt.trans ht) hχf
    refine ⟨χ.sheetFlip, hsheet χ hχ, rfl, hχe.sheetFlip.1, ?_⟩
    rw [← hχj]
    simp [Crossing.position, Crossing.sheetFlip]
  refine ⟨fun h => ?_, fwd hp hq⟩
  have := fwd (f := g.partner f)
    (g.vertexMap_self f ▸ (g.vertexMap f).injective.ne hp)
    (g.vertexMap_self f ▸ (g.vertexMap f).injective.ne hq) h
  simpa [g.partner_partner, g.vertexMap_partner] using this

omit hside in
/-- A point of a face lies on an edge of the face. -/
theorem exists_edge_of_onFace {a p q : Fin 4} {x : Point N} (hpq : p ≠ q) (hx : x.OnEdge p q)
    (hxa : x.OnFace a) : ∃ p q, p ≠ q ∧ a ≠ p ∧ a ≠ q ∧ x.OnEdge p q := by
  have other : ∀ p q : Fin 4, ∃ c, c ≠ p ∧ c ≠ q := by decide
  have hx' : x.1 a = 0 := hxa
  by_cases h₁ : a = p
  · obtain ⟨c, hc, hc'⟩ := other a q
    refine ⟨c, q, hc', hc.symm, h₁ ▸ hpq, fun d hd hd' => ?_⟩
    by_cases e : d = a
    · exact e ▸ hx'
    · exact hx d (h₁ ▸ e) hd'
  by_cases h₂ : a = q
  · obtain ⟨c, hc, hc'⟩ := other a p
    refine ⟨p, c, hc'.symm, h₁, hc.symm, fun d hd hd' => ?_⟩
    by_cases e : d = a
    · exact e ▸ hx'
    · exact hx d hd (h₂ ▸ e)
  exact ⟨p, q, hpq, h₁, h₂, hx⟩

open Classical in
/-- A label of all points, carried by gluing, that changes between neighbours on an edge exactly
at the crossings of the set. -/
theorem HasExactParity.exists_pointLabel (hsheet : ∀ φ ∈ Φ, φ.sheetFlip ∈ Φ)
    (h : HasExactParity Φ) :
    ∃ L : τ × Point N → ZMod 2,
      (∀ f p, p.OnFace f.2 → L ((g.partner f).1, p.map (g.vertexMap f)) = L (f.1, p)) ∧
      ∀ t {p q : Fin 4} {x y : Point N}, p ≠ q → x.OnEdge p q → y.OnEdge p q →
        y.1 q = x.1 q + 1 →
          L (t, x) + L (t, y) = if CrossesAt Φ t p q (x.1 q) then 1 else 0 := by
  classical
  obtain ⟨σ, hσ, hpar⟩ := h
  have other : ∀ p q : Fin 4, ∃ c, c ≠ p ∧ c ≠ q := by decide
  have two : ∀ a b : ZMod 2, a + (a + b) = b := by decide
  have total : ∀ t p q, p ≠ q →
      ((Nat.count (CrossesAt Φ t p q) (N + 1) : ℕ) : ZMod 2) = σ t p + σ t q := fun t p q hpq => by
    obtain ⟨c, hcp, hcq⟩ := other p q
    rw [count_crossesAt hside hcp hcq, hpar t c p q hpq hcp hcq]
  have edge : ∀ x : Point N, ∃ p q, p ≠ q ∧ x.OnEdge p q := fun x => by
    obtain ⟨a, b, hab⟩ := x.2.2
    by_cases e : a = b
    · obtain ⟨c, hc, -⟩ := other a a
      exact ⟨a, c, hc.symm, fun d hd _ => hab d hd (e ▸ hd)⟩
    · exact ⟨a, b, e, hab⟩
  -- the label does not depend on the edge
  have hcorner : ∀ t (x : Point N) p q c, p ≠ q → x.OnEdge p q → x.1 c = N + 1 →
      edgeLabel Φ σ t p q (x.1 q) = σ t c := by
    intro t x p q c hpq hx hc
    have hsum := hx.add_eq hpq
    rcases eq_or_ne c p with rfl | hcp
    · simp [edgeLabel, show x.1 q = 0 by omega]
    rcases eq_or_ne c q with rfl | hcq
    · rw [hc, edgeLabel, total t p c hpq, two]
    · rw [hx c hcp hcq] at hc
      omega
  have hrevl : ∀ t (x : Point N) p q, p ≠ q → x.OnEdge p q →
      edgeLabel Φ σ t q p (x.1 p) = edgeLabel Φ σ t p q (x.1 q) := by
    intro t x p q hpq hx
    have hsum := hx.add_eq hpq
    have hc := count_reverse (P := CrossesAt Φ t p q) (P' := CrossesAt Φ t q p) (M := N + 1)
      (fun j hj => (crossesAt_reverse (by omega)).trans (by simp)) (x.1 p) (by omega)
    rw [show N + 1 - x.1 p = x.1 q by omega] at hc
    have hc' := congrArg (fun k : ℕ => (k : ZMod 2)) hc
    simp only [Nat.cast_add, total t p q hpq] at hc'
    simp only [edgeLabel]
    generalize ((Nat.count (CrossesAt Φ t q p) (x.1 p) : ℕ) : ZMod 2) = A at hc' ⊢
    generalize ((Nat.count (CrossesAt Φ t p q) (x.1 q) : ℕ) : ZMod 2) = B at hc' ⊢
    generalize σ t p = C at hc' ⊢
    generalize σ t q = D at hc' ⊢
    revert A B C D
    decide
  have hwd : ∀ t (x : Point N) p q p' q', p ≠ q → x.OnEdge p q → p' ≠ q' → x.OnEdge p' q' →
      edgeLabel Φ σ t p q (x.1 q) = edgeLabel Φ σ t p' q' (x.1 q') := by
    intro t x p q p' q' hpq hx hpq' hx'
    by_cases hc : ∃ c, x.1 c = N + 1
    · obtain ⟨c, hc⟩ := hc
      rw [hcorner t x p q c hpq hx hc, hcorner t x p' q' c hpq' hx' hc]
    push Not at hc
    have hsum := hx.add_eq hpq
    have h₁ := hc p
    have h₂ := hc q
    have mem : ∀ c, x.1 c ≠ 0 → c = p' ∨ c = q' := fun c hne => by
      by_contra e
      push Not at e
      exact hne (hx' c e.1 e.2)
    rcases mem p (by omega) with rfl | rfl <;> rcases mem q (by omega) with rfl | rfl
    · exact absurd rfl hpq
    · rfl
    · exact (hrevl t x p q hpq hx).symm
    · exact absurd rfl hpq
  choose P₀ Q₀ hPQ hon using edge
  let L : τ × Point N → ZMod 2 := fun z => edgeLabel Φ σ z.1 (P₀ z.2) (Q₀ z.2) (z.2.1 (Q₀ z.2))
  have hL : ∀ t (x : Point N) p q, p ≠ q → x.OnEdge p q →
      L (t, x) = edgeLabel Φ σ t p q (x.1 q) :=
    fun t x p q hpq hx => hwd t x _ _ p q (hPQ x) (hon x) hpq hx
  have hglue : ∀ f (x : Point N), x.OnFace f.2 →
      L ((g.partner f).1, x.map (g.vertexMap f)) = L (f.1, x) := by
    intro f x hx
    -- an edge of the face
    obtain ⟨p, q, hpq, hpf, hqf, he⟩ := exists_edge_of_onFace (hPQ x) (hon x) hx
    rw [hL _ _ _ _ ((g.vertexMap f).injective.ne hpq) (he.map _), hL _ _ _ _ hpq he,
      Point.map_apply]
    simp only [edgeLabel, hσ f p hpf.symm]
    congr 2
    exact le_antisymm (Nat.count_mono_left fun k _ hk => (crossesAt_map hside hsheet hpf hqf).1 hk)
      (Nat.count_mono_left fun k _ hk => (crossesAt_map hside hsheet hpf hqf).2 hk)
  -- the jump between neighbours
  refine ⟨L, hglue, ?_⟩
  intro t p q x y hpq hx hy e
  rw [hL t x p q hpq hx, hL t y p q hpq hy, e]
  simp only [edgeLabel, Nat.count_succ, Nat.cast_add]
  rw [← add_assoc (σ t p)]
  generalize σ t p + ((Nat.count (CrossesAt Φ t p q) (x.1 q) : ℕ) : ZMod 2) = A
  split <;> simp [← add_assoc, CharTwo.add_self_eq_zero]

open Classical in
/-- A label that jumps between neighbours on an edge at the crossings of the set jumps at a
crossing just when it is in the set. -/
theorem add_label_crossing {L : τ × Point N → ZMod 2}
    (hjump : ∀ t {p q : Fin 4} {x y : Point N}, p ≠ q → x.OnEdge p q → y.OnEdge p q →
      y.1 q = x.1 q + 1 → L (t, x) + L (t, y) = if CrossesAt Φ t p q (x.1 q) then 1 else 0)
    (φ : Q.Crossing) :
    L (φ.tetrahedron, φ.near) + L (φ.tetrahedron, φ.far) = if φ ∈ Φ then 1 else 0 := by
  obtain ⟨p, q, he⟩ := φ.exists_onEdge
  have hiff : CrossesAt Φ φ.tetrahedron p q (φ.position q) ↔ φ ∈ Φ := by
    refine ⟨fun ⟨ψ, hψ, ht, he', hj⟩ => ?_, fun hφ => ⟨φ, hφ, rfl, he, rfl⟩⟩
    obtain ⟨χ, hχ, hχt, hχf, hχe, hχj, -⟩ :=
      exists_mem_face hside hψ he' he.face_ne.1 he.face_ne.2
    have : φ = χ := he.eq_of_switchIndex hχe (hχt.trans ht).symm hχf.symm (by
      rw [Crossing.switchIndex, Crossing.switchIndex, hχj, hj, hχt, ht])
    exact this ▸ hχ
  rcases he.step with e | e
  · rw [add_comm, hjump _ he.1 he.2.2 he.2.1 e]
    refine if_congr (Iff.trans ?_ hiff) rfl rfl
    rw [Crossing.position, min_eq_right (by omega)]
  · rw [hjump _ he.1 he.2.1 he.2.2 e]
    refine if_congr (Iff.trans ?_ hiff) rfl rfl
    rw [Crossing.position, min_eq_left (by omega)]

omit hside in
/-- A function on a rim that agrees at neighbours is constant: the rim is connected. -/
theorem eq_of_forall_adj {A : Type} {a : Fin 4} {F : RimPoint N a → A}
    (h : ∀ u v : RimPoint N a, u.1.Adj v.1 → F u = F v) (u v : RimPoint N a) : F u = F v := by
  obtain ⟨o, ho, hok⟩ := Point.exists_key_eq (N := N) a (k := 0) (by omega)
  suffices key : ∀ (k : ℕ) (v : RimPoint N a), v.1.key a = k → F ⟨o, ho⟩ = F v from
    (key _ u rfl).symm.trans (key _ v rfl)
  intro k
  induction k with
  | zero =>
    intro v hv
    exact congrArg F (Subtype.ext (Point.key_injective ho v.2 (hok.trans hv.symm)))
  | succ k ih =>
    intro v hv
    obtain ⟨w, hw, hwk⟩ := Point.exists_key_eq (N := N) a (k := k) (by
      have := Point.key_lt v.2
      omega)
    exact (ih ⟨w, hw⟩ hwk).trans
      (h ⟨w, hw⟩ v (Point.adj_of_key hw v.2 (Or.inl (hwk ▸ hv))))

/-- **Labels of the two sides**: for a union of components with exact parity there is a function
on the points of the tetrahedra that agrees across glued faces, is constant on the regions of
both sides and changes exactly at the crossings of the union. -/
theorem HasExactParity.exists_label (hend : ∀ φ ∈ Φ, φ.endFlip ∈ Φ)
    (hsheet : ∀ φ ∈ Φ, φ.sheetFlip ∈ Φ) (h : HasExactParity Φ) :
    ∃ L : τ × Point N → ZMod 2,
      (∀ f p, p.OnFace f.2 → L ((g.partner f).1, p.map (g.vertexMap f)) = L (f.1, p)) ∧
      (∀ f x y, Q.rel f x y ∨ Q.dual.rel f x y → L (f.1, x) = L (f.1, y)) ∧
      ∀ φ : Q.Crossing, (L (φ.tetrahedron, φ.near) ≠ L (φ.tetrahedron, φ.far) ↔ φ ∈ Φ) := by
  classical
  obtain ⟨L, hglue, hjump⟩ := h.exists_pointLabel hside hsheet
  have hcross := fun φ => add_label_crossing hside (L := L) hjump φ
  refine ⟨L, hglue, fun f x y hxy => ?_, fun φ => ?_⟩
  swap
  · have hne : ∀ a b : ZMod 2, a ≠ b ↔ a + b = 1 := by decide
    rw [hne, hcross φ]
    by_cases hφ : φ ∈ Φ <;> simp [hφ]
  -- a function with the same jumps, constant on the regions of the face
  obtain ⟨t, a⟩ := f
  set r := Q.rimSetoid t a
  let W : RimPoint N a → RimPoint N a → Prop := fun u v =>
    ∃ φ ∈ Φ, ∃ hn : φ.near.OnFace a, ∃ hf : φ.far.OnFace a, φ.tetrahedron = t ∧ φ.face = a ∧
      (r ⟨φ.near, hn⟩ u ∧ r ⟨φ.far, hf⟩ v ∨ r ⟨φ.near, hn⟩ v ∧ r ⟨φ.far, hf⟩ u)
  obtain ⟨P, hP, hPj⟩ := ((Q.faceRegions t).isRegionPair a).exists_potential_of_weight
    (Adj := fun u v : RimPoint N a => u.1.Adj v.1) (fun h => not_separates_of_adj h)
    (fun u v => if W u v then (1 : ZMod 2) else 0)
    (fun u v => if_congr (exists_congr fun φ => and_congr_right fun _ => exists_congr fun _ =>
      exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => Or.comm) rfl rfl)
    (fun {u u'} v huu' => if_congr (exists_congr fun φ => and_congr_right fun _ =>
      exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => or_congr
        (and_congr_left fun _ => ⟨fun e => r.trans' e huu', fun e => r.trans' e (r.symm' huu')⟩)
        (and_congr_right fun _ => ⟨fun e => r.trans' e huu', fun e => r.trans' e (r.symm' huu')⟩))
      rfl rfl)
  have hadj : ∀ u v : RimPoint N a, u.1.Adj v.1 →
      P u + L (t, u.1) = P v + L (t, v.1) := by
    have main : ∀ u v : RimPoint N a, u.1.Adj v.1 → u.1 ∈ Q.pts t → v.1 ∉ Q.pts t →
        P u + L (t, u.1) = P v + L (t, v.1) := by
      intro u v huv hu hv
      let χ : Q.Crossing := ⟨t, a, u.1, v.1, u.2, v.2, huv, hu, hv⟩
      have hr : ¬ r u v := by
        rintro (e | e)
        · exact hv (Q.rel_mem' e).2.2.2
        · exact (Q.dual.rel_mem' e).2.2.1 hu
      have hW : W u v ↔ χ ∈ Φ := by
        refine ⟨?_, fun hχ => ⟨χ, hχ, u.2, v.2, rfl, rfl, Or.inl ⟨r.refl' u, r.refl' v⟩⟩⟩
        rintro ⟨φ, hφ, hn, hf, ht, hfa, ⟨h1, h2⟩ | ⟨h1, -⟩⟩
        · have h1' : Q.rel (t, a) φ.near u.1 := h1.resolve_right fun e =>
            (Q.dual.rel_mem' e).2.2.2 hu
          have h2' : Q.dual.rel (t, a) φ.far v.1 := h2.resolve_left fun e =>
            hv (Q.rel_mem' e).2.2.2
          by_cases e : χ = φ
          · exact e ▸ hφ
          · have : φ.IsOtherEnd χ := ⟨e, ht.symm, hfa.symm, by rw [ht, hfa]; exact h1',
              by rw [ht, hfa]; exact h2'⟩
            exact this.endFlip_eq ▸ hend φ hφ
        · rcases h1 with e | e
          · exact absurd (Q.rel_mem' e).2.2.2 hv
          · exact absurd (ht ▸ φ.near_mem) (Q.dual.rel_mem' e).2.2.1
      have h₁ := hPj u v huv hr
      have h₂ := hcross χ
      have hfin : ∀ A B C D : ZMod 2, A + B = C + D → A + C = B + D := by decide
      refine hfin _ _ _ _ (h₁.trans (Eq.trans ?_ h₂.symm))
      exact if_congr hW rfl rfl
    intro u v huv
    by_cases hu : u.1 ∈ Q.pts t <;> by_cases hv : v.1 ∈ Q.pts t
    swap; · exact main u v huv hu hv
    swap; · exact (main v u huv.symm hv hu).symm
    all_goals
      obtain ⟨p, q, hpq, h0, h1, h2⟩ := huv
      have hr : r u v := by
        first
          | exact Or.inl (Q.rel_adj _ _ _ u.2 v.2 ⟨p, q, hpq, h0, h1, h2⟩ hu hv)
          | exact Or.inr (Q.dual.rel_adj _ _ _ u.2 v.2 ⟨p, q, hpq, h0, h1, h2⟩ hu hv)
      have hj := hjump t hpq (fun c hc hc' => (h0 c hc hc').1) (fun c hc hc' => (h0 c hc hc').2)
        h2.symm
      rw [if_neg] at hj
      · rw [hP u v hr, CharTwo.add_eq_zero.1 hj]
      rintro ⟨φ, -, rfl, he, hpos⟩
      obtain ⟨z, w, hz, hw, hzj, hwj, hne⟩ := he.isSwitch
      rw [hpos] at hzj hwj
      rw [Point.eq_of_edge hpq hz (fun c hc hc' => (h0 c hc hc').1) hzj,
        Point.eq_of_edge hpq hw (fun c hc hc' => (h0 c hc hc').2) (by omega)] at hne
      tauto
  -- the rim is connected
  obtain ⟨hx, hy⟩ : x.OnFace a ∧ y.OnFace a := hxy.elim
    (fun e => ⟨(Q.rel_mem' e).1, (Q.rel_mem' e).2.1⟩)
    fun e => ⟨(Q.dual.rel_mem' e).1, (Q.dual.rel_mem' e).2.1⟩
  have h₁ := eq_of_forall_adj (F := fun u => P u + L (t, u.1)) hadj ⟨x, hx⟩ ⟨y, hy⟩
  have h₃ : P ⟨x, hx⟩ = P ⟨y, hy⟩ := hP _ _ hxy
  rw [h₃] at h₁
  exact add_left_cancel h₁

end NormalSurfaces.State
