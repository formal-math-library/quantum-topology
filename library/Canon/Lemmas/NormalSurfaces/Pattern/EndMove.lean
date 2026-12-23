/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags
import Canon.Lemmas.NormalSurfaces.Pattern.Edges

/-!
# Moving the end of a run

Filling an inner point that has a coloured and an uncoloured neighbour on its edge moves an end
of a run by one place.  The crossings before and after correspond, so the surface stays the same.

* `NormalSurfaces.State.IsEndMove`: each of the points moves an end.
* `NormalSurfaces.State.IsEndMove.crossingEquiv`: the crossings correspond.
* `NormalSurfaces.State.IsEndMove.chi_eq`, `numComponents_eq`, `isSpherical_iff`, `weight_eq`.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace Point

/-- An inner point has at most two neighbours. -/
theorem eq_or_eq_of_adj {p u v w : Point N} (hp : ∀ a, p.1 a ≠ N + 1) (hu : p.Adj u)
    (hv : p.Adj v) (hw : p.Adj w) (huv : u ≠ v) : w = u ∨ w = v := by
  obtain ⟨a, b, h0⟩ := p.2.2
  have hab : a ≠ b := by
    rintro rfl
    have := p.2.1
    rw [Finset.sum_eq_single a (fun c _ hc => h0 c hc hc) (by simp)] at this
    exact hp a this
  have hsum := weight_add hab h0
  have hpa := hp a
  have hpb := hp b
  have key : ∀ {q : Point N}, p.Adj q → (∀ c, c ≠ a → c ≠ b → q.1 c = 0) ∧
      (q.1 b + 1 = p.1 b ∨ p.1 b + 1 = q.1 b) := by
    intro q hq
    obtain ⟨x, y, hxy, hxy0, hx, hy⟩ := hq
    have hx' : x = a ∨ x = b := by
      by_contra h
      simp only [not_or] at h
      have := h0 x h.1 h.2
      omega
    have hay : a = x ∨ a = y := by
      by_contra h
      simp only [not_or] at h
      have := (hxy0 a h.1 h.2).1
      omega
    have hby : b = x ∨ b = y := by
      by_contra h
      simp only [not_or] at h
      have := (hxy0 b h.1 h.2).1
      omega
    have hset : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      rcases hx' with rfl | rfl
      · exact Or.inl ⟨rfl, (hby.resolve_left hab.symm).symm⟩
      · exact Or.inr ⟨rfl, (hay.resolve_left hab).symm⟩
    rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun c hc hc' => (hxy0 c hc hc').2, Or.inr hy⟩
    · exact ⟨fun c hc hc' => (hxy0 c hc' hc).2, Or.inl hx⟩
  obtain ⟨hu0, hu1⟩ := key hu
  obtain ⟨hv0, hv1⟩ := key hv
  obtain ⟨hw0, hw1⟩ := key hw
  have hne : u.1 b ≠ v.1 b := fun e => huv (eq_of_edge hab hu0 hv0 e)
  rcases (show w.1 b = u.1 b ∨ w.1 b = v.1 b by omega) with e | e
  · exact Or.inl (eq_of_edge hab hw0 hu0 e)
  · exact Or.inr (eq_of_edge hab hw0 hv0 e)

end Point

namespace State

variable (Q : State g N) {P : τ → Set (Point N)}

/-- Each of the points `P` moves an end of a run: it is uncoloured and inner, and has a coloured
neighbour and an uncoloured one that is not in `P`. -/
def IsEndMove (P : τ → Set (Point N)) : Prop :=
  IsGlueInvariant g P ∧ ∀ t, ∀ p ∈ P t, p ∉ Q.pts t ∧ (∀ a, p.1 a ≠ N + 1) ∧
    ∃ u v, p.Adj u ∧ p.Adj v ∧ u ∈ Q.pts t ∧ v ∉ Q.pts t ∧ v ∉ P t

variable {Q}

namespace IsEndMove

variable (h : Q.IsEndMove P)

include h in
/-- A coloured point is not moved. -/
theorem notMem_of_mem {t : τ} {p : Point N} (hp : p ∈ Q.pts t) : p ∉ P t :=
  fun e => (h.2 t p e).1 hp

include h in
/-- A moved point has one coloured neighbour. -/
theorem eq_of_coloured {t : τ} {p u w : Point N} (hp : p ∈ P t) (hu : p.Adj u) (hw : p.Adj w)
    (huY : u ∈ Q.pts t) (hwY : w ∈ Q.pts t) : u = w := by
  obtain ⟨-, hin, u', v', hu', hv', huY', hvY', -⟩ := h.2 t p hp
  have hne : u' ≠ v' := fun e => hvY' (e ▸ huY')
  have key : ∀ {x}, p.Adj x → x ∈ Q.pts t → x = u' := fun hx hxY =>
    (Point.eq_or_eq_of_adj hin hu' hv' hx hne).resolve_right fun e => hvY' (e ▸ hxY)
  rw [key hu huY, key hw hwY]

include h in
/-- A moved point has one uncoloured neighbour, which stays uncoloured. -/
theorem eq_of_uncoloured {t : τ} {p v w : Point N} (hp : p ∈ P t) (hv : p.Adj v) (hw : p.Adj w)
    (hvY : v ∉ Q.pts t) (hwY : w ∉ Q.pts t) : v = w := by
  obtain ⟨-, hin, u', v', hu', hv', huY', hvY', -⟩ := h.2 t p hp
  have hne : u' ≠ v' := fun e => hvY' (e ▸ huY')
  have key : ∀ {x}, p.Adj x → x ∉ Q.pts t → x = v' := fun hx hxY =>
    (Point.eq_or_eq_of_adj hin hu' hv' hx hne).resolve_left fun e => hxY (e ▸ huY')
  rw [key hv hvY, key hw hwY]

include h in
/-- The uncoloured neighbour of a moved point. -/
theorem exists_beyond {t : τ} {p : Point N} (hp : p ∈ P t) :
    ∃ v, p.Adj v ∧ v ∉ Q.pts t ∧ v ∉ P t :=
  let ⟨_, _, _, v, _, hv, _, hvY, hvP⟩ := h.2 t p hp
  ⟨v, hv, hvY, hvP⟩

include h in
/-- The coloured neighbour of a moved point. -/
theorem exists_behind {t : τ} {p : Point N} (hp : p ∈ P t) : ∃ u, p.Adj u ∧ u ∈ Q.pts t :=
  let ⟨_, _, u, _, hu, _, huY, _⟩ := h.2 t p hp
  ⟨u, hu, huY⟩

open scoped Classical in
/-- The crossing after the move. -/
noncomputable def push (φ : Q.Crossing) : (Q.fill P h.1).Crossing :=
  if hfar : φ.far ∈ P φ.tetrahedron then
    have hb := h.exists_beyond hfar
    { tetrahedron := φ.tetrahedron
      face := φ.face
      near := φ.far
      far := hb.choose
      onFace_near := φ.onFace_far
      onFace_far := φ.onFace_far.of_adj hb.choose_spec.1 (h.2 _ _ hfar).2.1
      adj := hb.choose_spec.1
      near_mem := (Q.mem_fill_pts h.1).2 (Or.inr hfar)
      far_notMem := fun e => ((Q.mem_fill_pts h.1).1 e).elim hb.choose_spec.2.1 hb.choose_spec.2.2 }
  else
    { tetrahedron := φ.tetrahedron
      face := φ.face
      near := φ.near
      far := φ.far
      onFace_near := φ.onFace_near
      onFace_far := φ.onFace_far
      adj := φ.adj
      near_mem := (Q.mem_fill_pts h.1).2 (Or.inl φ.near_mem)
      far_notMem := fun e => ((Q.mem_fill_pts h.1).1 e).elim φ.far_notMem hfar }

/-- The move keeps the tetrahedron and the face of a crossing. -/
theorem push_place (φ : Q.Crossing) :
    (h.push φ).tetrahedron = φ.tetrahedron ∧ (h.push φ).face = φ.face := by
  classical
  unfold push
  split <;> exact ⟨rfl, rfl⟩

/-- A crossing at a moved point is moved along the edge. -/
theorem push_of_mem {φ : Q.Crossing} (hfar : φ.far ∈ P φ.tetrahedron) :
    (h.push φ).near = φ.far ∧ φ.far.Adj (h.push φ).far ∧
      (h.push φ).far ∉ Q.pts φ.tetrahedron := by
  classical
  unfold push
  rw [dif_pos hfar]
  exact ⟨rfl, (h.exists_beyond hfar).choose_spec.1, (h.exists_beyond hfar).choose_spec.2.1⟩

/-- Another crossing stays. -/
theorem push_of_notMem {φ : Q.Crossing} (hfar : φ.far ∉ P φ.tetrahedron) :
    (h.push φ).near = φ.near ∧ (h.push φ).far = φ.far := by
  classical
  unfold push
  rw [dif_neg hfar]
  exact ⟨rfl, rfl⟩

/-- Different crossings stay different. -/
theorem push_injective : Function.Injective h.push := by
  intro φ ψ e
  have ht : φ.tetrahedron = ψ.tetrahedron := by
    rw [← (h.push_place φ).1, e, (h.push_place ψ).1]
  have ha : φ.face = ψ.face := by rw [← (h.push_place φ).2, e, (h.push_place ψ).2]
  by_cases hφ : φ.far ∈ P φ.tetrahedron <;> by_cases hψ : ψ.far ∈ P ψ.tetrahedron
  · have hff : φ.far = ψ.far := by rw [← (h.push_of_mem hφ).1, e, (h.push_of_mem hψ).1]
    exact Crossing.ext ht ha (h.eq_of_coloured hφ φ.adj.symm (hff ▸ ψ.adj.symm) φ.near_mem
      (ht ▸ ψ.near_mem)) hff
  · have hff : φ.far = ψ.near := by rw [← (h.push_of_mem hφ).1, e, (h.push_of_notMem hψ).1]
    exact absurd (hff ▸ hφ) (ht ▸ h.notMem_of_mem ψ.near_mem)
  · have hff : ψ.far = φ.near := by rw [← (h.push_of_mem hψ).1, ← e, (h.push_of_notMem hφ).1]
    exact absurd (hff ▸ hψ) (ht ▸ h.notMem_of_mem φ.near_mem)
  · exact Crossing.ext ht ha (by rw [← (h.push_of_notMem hφ).1, e, (h.push_of_notMem hψ).1])
      (by rw [← (h.push_of_notMem hφ).2, e, (h.push_of_notMem hψ).2])

/-- Every crossing after the move comes from one before. -/
theorem push_surjective : Function.Surjective h.push := by
  intro ψ
  have hfarY : ψ.far ∉ Q.pts ψ.tetrahedron := fun e =>
    ψ.far_notMem ((Q.mem_fill_pts h.1).2 (Or.inl e))
  have hfarP : ψ.far ∉ P ψ.tetrahedron := fun e =>
    ψ.far_notMem ((Q.mem_fill_pts h.1).2 (Or.inr e))
  by_cases hnear : ψ.near ∈ P ψ.tetrahedron
  · obtain ⟨u, hu, huY⟩ := h.exists_behind hnear
    let φ : Q.Crossing := ⟨ψ.tetrahedron, ψ.face, u, ψ.near,
      ψ.onFace_near.of_adj hu (h.2 _ _ hnear).2.1, ψ.onFace_near, hu.symm, huY,
      (h.2 _ _ hnear).1⟩
    obtain ⟨e1, e2, e3⟩ := h.push_of_mem (φ := φ) hnear
    exact ⟨φ, Crossing.ext (h.push_place φ).1 (h.push_place φ).2 e1
      (h.eq_of_uncoloured (w := ψ.far) hnear e2 ψ.adj e3 hfarY)⟩
  · let φ : Q.Crossing := ⟨ψ.tetrahedron, ψ.face, ψ.near, ψ.far, ψ.onFace_near, ψ.onFace_far,
      ψ.adj, ((Q.mem_fill_pts h.1).1 ψ.near_mem).resolve_right hnear, hfarY⟩
    exact ⟨φ, Crossing.ext (h.push_place φ).1 (h.push_place φ).2
      (h.push_of_notMem (φ := φ) hfarP).1 (h.push_of_notMem (φ := φ) hfarP).2⟩

/-- The crossings before and after the move correspond. -/
noncomputable def crossingEquiv : Q.Crossing ≃ (Q.fill P h.1).Crossing :=
  Equiv.ofBijective h.push ⟨h.push_injective, h.push_surjective⟩

/-- The move changes the coloured end of a crossing only within its region. -/
theorem rel_push_near (φ : Q.Crossing) :
    (Q.fill P h.1).rel (φ.tetrahedron, φ.face) φ.near (h.push φ).near := by
  have hY : φ.near ∈ (Q.fill P h.1).pts φ.tetrahedron := (Q.mem_fill_pts h.1).2 (Or.inl φ.near_mem)
  by_cases hfar : φ.far ∈ P φ.tetrahedron
  · rw [(h.push_of_mem hfar).1]
    exact (Q.fill P h.1).rel_adj (φ.tetrahedron, φ.face) _ _ φ.onFace_near φ.onFace_far φ.adj hY
      ((Q.mem_fill_pts h.1).2 (Or.inr hfar))
  · rw [(h.push_of_notMem hfar).1]
    exact (Q.fill P h.1).rel_refl (φ.tetrahedron, φ.face) _ φ.onFace_near hY

/-- The move changes the uncoloured end of a crossing only within its old region. -/
theorem dualRel_push_far (φ : Q.Crossing) :
    Q.dual.rel (φ.tetrahedron, φ.face) φ.far (h.push φ).far := by
  by_cases hfar : φ.far ∈ P φ.tetrahedron
  · exact Q.dual.rel_adj (φ.tetrahedron, φ.face) _ _ φ.onFace_far
      (φ.onFace_far.of_adj (h.push_of_mem hfar).2.1 (h.2 _ _ hfar).2.1) (h.push_of_mem hfar).2.1
      φ.far_notMem (h.push_of_mem hfar).2.2
  · rw [(h.push_of_notMem hfar).2]
    exact Q.dual.rel_refl (φ.tetrahedron, φ.face) _ φ.onFace_far φ.far_notMem

/-- The move keeps the other end of an arc. -/
theorem push_endPerm (φ : Q.Crossing) :
    h.crossingEquiv (Q.endPerm φ) = (Q.fill P h.1).endPerm (h.crossingEquiv φ) := by
  obtain ⟨hne, ht, ha, hrel, hdual⟩ := φ.isOtherEnd_endFlip
  have hn := h.rel_push_near φ.endFlip
  have hf := h.dualRel_push_far φ.endFlip
  rw [ht, ha] at hn hf
  refine (Crossing.IsOtherEnd.endFlip_eq ⟨fun e => hne (h.push_injective e), ?_, ?_, ?_, ?_⟩).symm
  · exact (h.push_place _).1.trans (ht.trans (h.push_place φ).1.symm)
  · exact (h.push_place _).2.trans (ha.trans (h.push_place φ).2.symm)
  · rw [(h.push_place φ).1, (h.push_place φ).2]
    exact (Q.fill P h.1).rel_trans _ _ _ _ ((Q.fill P h.1).rel_symm _ _ _ (h.rel_push_near φ))
      ((Q.fill P h.1).rel_trans _ _ _ _ ((Q.le_fill h.1).2 _ _ _ hrel) hn)
  · change (Q.fill P h.1).dual.rel ((h.push φ).tetrahedron, (h.push φ).face) (h.push φ).far
      (h.push φ.endFlip).far
    have hout : ∀ ψ : (Q.fill P h.1).Crossing, ψ.far ∉ P ψ.tetrahedron := fun ψ e =>
      ψ.far_notMem ((Q.mem_fill_pts h.1).2 (Or.inr e))
    rw [Q.dual_fill, (h.push_place φ).1, (h.push_place φ).2]
    refine ⟨Q.dual.rel_trans _ _ _ _ (Q.dual.rel_symm _ _ _ (h.dualRel_push_far φ))
      (Q.dual.rel_trans _ _ _ _ hdual hf), ?_, ?_⟩
    · exact (h.push_place φ).1 ▸ hout (h.push φ)
    · exact ((h.push_place _).1.trans ht) ▸ hout (h.push φ.endFlip)

/-- The move keeps the other face at an edge. -/
theorem push_sidePerm (φ : Q.Crossing) :
    h.crossingEquiv (Q.sidePerm φ) = (Q.fill P h.1).sidePerm (h.crossingEquiv φ) := by
  refine Crossing.eq_sideFlip ((h.push_place φ.sideFlip).1.trans (h.push_place φ).1.symm) ?_ ?_ ?_
  · change (h.push φ.sideFlip).near = (h.push φ).near
    by_cases hfar : φ.far ∈ P φ.tetrahedron
    · rw [(h.push_of_mem hfar).1, (h.push_of_mem (φ := φ.sideFlip) hfar).1]; rfl
    · rw [(h.push_of_notMem hfar).1, (h.push_of_notMem (φ := φ.sideFlip) hfar).1]; rfl
  · change (h.push φ.sideFlip).far = (h.push φ).far
    by_cases hfar : φ.far ∈ P φ.tetrahedron
    · exact h.eq_of_uncoloured hfar (h.push_of_mem (φ := φ.sideFlip) hfar).2.1
        (h.push_of_mem hfar).2.1 (h.push_of_mem (φ := φ.sideFlip) hfar).2.2
        (h.push_of_mem hfar).2.2
    · rw [(h.push_of_notMem hfar).2, (h.push_of_notMem (φ := φ.sideFlip) hfar).2]; rfl
  · change (h.push φ.sideFlip).face ≠ (h.push φ).face
    rw [(h.push_place _).2, (h.push_place _).2]
    exact φ.sideFlip_face_ne

/-- The move commutes with the gluing. -/
theorem push_sheetPerm (φ : Q.Crossing) :
    h.crossingEquiv (Q.sheetPerm φ) = (Q.fill P h.1).sheetPerm (h.crossingEquiv φ) := by
  change h.push φ.sheetFlip = (h.push φ).sheetFlip
  have e1 := (h.push_place φ).1
  have e2 := (h.push_place φ).2
  have hP : φ.sheetFlip.far ∈ P φ.sheetFlip.tetrahedron ↔ φ.far ∈ P φ.tetrahedron :=
    (h.1 (φ.tetrahedron, φ.face) φ.far φ.onFace_far).symm
  refine Crossing.ext ?_ ?_ ?_ ?_
  · rw [(h.push_place φ.sheetFlip).1]
    simp [Crossing.sheetFlip, e1, e2]
  · rw [(h.push_place φ.sheetFlip).2]
    simp [Crossing.sheetFlip, e1, e2]
  · by_cases hfar : φ.far ∈ P φ.tetrahedron
    · rw [(h.push_of_mem (hP.2 hfar)).1]
      simp [Crossing.sheetFlip, e1, e2, (h.push_of_mem hfar).1]
    · rw [(h.push_of_notMem (mt hP.1 hfar)).1]
      simp [Crossing.sheetFlip, e1, e2, (h.push_of_notMem hfar).1]
  · by_cases hfar : φ.far ∈ P φ.tetrahedron
    · obtain ⟨-, ha', hb'⟩ := h.push_of_mem (hP.2 hfar)
      obtain ⟨-, hadj, hY⟩ := h.push_of_mem hfar
      have hon : (h.push φ).far.OnFace φ.face := φ.onFace_far.of_adj hadj (h.2 _ _ hfar).2.1
      simp only [Crossing.sheetFlip, e1, e2] at ha' hb' ⊢
      exact h.eq_of_uncoloured (hP.2 hfar) ha' (hadj.map _) hb'
        fun e => hY ((Q.mem_map (φ.tetrahedron, φ.face) _ hon).2 e)
    · rw [(h.push_of_notMem (mt hP.1 hfar)).2]
      simp [Crossing.sheetFlip, e1, e2, (h.push_of_notMem hfar).2]

/-- Moving an end keeps the Euler characteristic. -/
theorem chi_eq : (Q.fill P h.1).chi = Q.chi := by
  have h₀ := h.push_endPerm
  have h₁ := h.push_sidePerm
  have h₂ := h.push_sheetPerm
  unfold chi eulerChar
  rw [numCircles_congr h.crossingEquiv h₁ h₂, numCircles_congr h.crossingEquiv h₀ h₂,
    numCircles_congr h.crossingEquiv h₀ h₁]

/-- Moving an end keeps the number of components. -/
theorem numComponents_eq : (Q.fill P h.1).numComponents = Q.numComponents :=
  (card_flagSetoid_congr h.crossingEquiv h.push_endPerm h.push_sidePerm h.push_sheetPerm).symm

/-- Moving an end keeps spheres. -/
theorem isSpherical_iff : (Q.fill P h.1).IsSpherical ↔ Q.IsSpherical := by
  rw [IsSpherical, IsSpherical, h.chi_eq, h.numComponents_eq]

/-- Moving an end keeps the weight. -/
theorem weight_eq : (Q.fill P h.1).weight = Q.weight :=
  (Nat.card_congr h.crossingEquiv).symm

end IsEndMove

end State

end NormalSurfaces
