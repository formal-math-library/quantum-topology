/-
1-efficiency and obstructions to an index structure.
-/
import Canon.ThreeDIndex.NormalSurface
import Canon.Lemmas.ThreeDIndex.ComponentClass
import Canon.Lemmas.ThreeDIndex.EdgeEnds

/-!
# 1-efficiency is the absence of an obstruction

The arcs and discs of a normal surface are those of its vector of disc numbers, and twice its
Euler characteristic is that of the vector.  With torus cusps a triangulation is therefore
1-efficient exactly when there is no obstruction to an index structure.
-/

noncomputable section

open Finset

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

theorem pairType_eq_pairIndex : ∀ b c : Fin 4, c ≠ b → pairType b c = pairIndex c b := by
  unfold pairType
  decide +kernel

namespace NormalSurface

variable (S : T.NormalSurface)

/-- The disc numbers of a normal surface are matched. -/
theorem isMatched : IsMatched (fun t a => (S.tri t a : ℤ)) fun t j => (S.quad t j : ℤ) := by
  intro f u hu
  have hu' : T.perm f u ≠ (T.side (f, true)).2 :=
    (T.perm_apex f) ▸ (T.perm f).injective.ne hu
  have h := S.matching f u hu
  simp only [faceArcs, pairType_eq_pairIndex _ _ hu, pairType_eq_pairIndex _ _ hu'] at h
  simp only [arcsAtCorner, ← Nat.cast_add, Nat.cast_inj]
  exact h.symm

/-- The list of discs at a corner of a face is the numbering of its arcs. -/
theorem getElem_arcDiscs (t : T.Tet) (b c : Fin 4) (hbc : c ≠ b) (p : ℕ)
    (hp : p < (S.arcDiscs t b c).length) :
    (S.arcDiscs t b c)[p] = arcDisc S.tri S.quad t b c p := by
  simp only [arcDiscs, pairType_eq_pairIndex _ _ hbc]
  by_cases h1 : p < S.tri t c
  · rw [List.getElem_append_left (by simpa using h1)]
    simp [arcDisc, h1]
  · rw [List.getElem_append_right (by simpa using not_lt.1 h1)]
    by_cases hb : b = 0 ∨ c = 0
    · simp [arcDisc, h1, hb, or_comm.1 hb]
    · have hb' : ¬(c = 0 ∨ b = 0) := fun h => hb (or_comm.1 h)
      simp [arcDisc, h1, hb, hb', List.getElem_reverse]

/-- The length of the list of discs at a corner of a face. -/
theorem length_arcDiscs (t : T.Tet) (b c : Fin 4) (hbc : c ≠ b) :
    (S.arcDiscs t b c).length = S.tri t c + S.quad t (pairIndex c b) := by
  simp only [arcDiscs, pairType_eq_pairIndex _ _ hbc]
  split_ifs <;> simp

/-- Discs with a common arc are the discs of one step. -/
theorem discLink_iff (x y : Disc T) : S.DiscLink x y ↔ DiscStep S.tri S.quad x y := by
  have hA := S.isMatched
  constructor
  · rintro ⟨f, c, hc, hxy⟩
    have hc' : T.perm f c ≠ (T.side (f, true)).2 :=
      (T.perm_apex f) ▸ (T.perm f).injective.ne hc
    obtain ⟨p, hp, he⟩ := List.getElem_of_mem hxy
    rw [List.getElem_zip, Prod.mk.injEq] at he
    simp only [List.length_zip] at hp
    refine ⟨f, c, p, hc, ?_, ?_, ?_⟩
    · rw [← S.length_arcDiscs _ _ _ hc]
      omega
    · rw [← S.getElem_arcDiscs _ _ _ hc p (by omega), he.1]
    · rw [← S.getElem_arcDiscs _ _ _ hc' p (by omega), he.2]
  · rintro ⟨f, c, p, hc, hp, rfl, rfl⟩
    have hc' : T.perm f c ≠ (T.side (f, true)).2 :=
      (T.perm_apex f) ▸ (T.perm f).injective.ne hc
    have h := hA f c hc
    simp only [arcsAtCorner, ← Nat.cast_add, Nat.cast_inj] at h
    have h1 : p < (S.arcDiscs (T.side (f, false)).1 (T.side (f, false)).2 c).length := by
      rw [S.length_arcDiscs _ _ _ hc]; exact hp
    have h2 : p < (S.arcDiscs (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f c)).length := by
      rw [S.length_arcDiscs _ _ _ hc', ← h]; exact hp
    refine ⟨f, c, hc, ?_⟩
    rw [← S.getElem_arcDiscs _ _ _ hc p h1, ← S.getElem_arcDiscs _ _ _ hc' p h2,
      ← List.getElem_zip (h := by rw [List.length_zip]; exact lt_min h1 h2)]
    exact List.getElem_mem _

/-- The weights of a normal surface are its disc numbers at the edges. -/
theorem edgeWeight_edge (t : T.Tet) (s : TetEdge) :
    (S.edgeWeight (T.edge t s) : ℤ) =
      discsAtEdge (fun t a => (S.tri t a : ℤ)) (fun t j => (S.quad t j : ℤ)) t s := by
  show ((S.weightAt t s : ℕ) : ℤ) = _
  have h := Finset.sum_filter_add_sum_filter_not univ (fun j => j = s.parameterIndex)
    fun j => (S.quad t j : ℤ)
  simp only [filter_eq', mem_univ, if_true, sum_singleton] at h
  simp only [weightAt, discsAtEdge, Nat.cast_add, Nat.cast_sum]
  rw [← h]
  ring

/-- Twice the number of arcs is the number of arcs in the boundaries of the discs. -/
theorem two_mul_sum_faceArcs :
    2 * ∑ f, ∑ c with c ≠ (T.side (f, false)).2,
      (faceArcs S.tri S.quad (T.side (f, false)).1 (T.side (f, false)).2 c : ℤ) =
      ∑ t, (3 * (∑ a, (S.tri t a : ℤ)) + 4 * ∑ j, (S.quad t j : ℤ)) := by
  let g (x : T.Tet × Fin 4) : ℤ := ∑ c with c ≠ x.2, (faceArcs S.tri S.quad x.1 x.2 c : ℤ)
  have hpair (f : T.Face) : g (T.side (f, true)) = g (T.side (f, false)) := by
    refine (Finset.sum_bij (fun c _ => T.perm f c) (fun c hc => ?_)
      (fun _ _ _ _ h => (T.perm f).injective h) (fun d hd => ?_) fun c hc => ?_).symm
    · simpa [← T.perm_apex f] using hc
    · refine ⟨(T.perm f).symm d, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hd ⊢
      intro h
      exact hd (by rw [← T.perm_apex f, ← h, Equiv.apply_symm_apply])
    · simp only [mem_filter, mem_univ, true_and] at hc
      exact_mod_cast (S.matching f c hc).symm
  have hall : ∑ x, g x = 2 * ∑ f, g (T.side (f, false)) := by
    rw [← Equiv.sum_comp T.side, Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun f _ => by rw [Fintype.sum_bool, hpair]; ring
  refine hall.symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  simp only [g, faceArcs, Nat.cast_add, Fin.sum_univ_four, Fin.sum_univ_three, Finset.sum_filter]
  have hp : pairType 0 1 = 0 ∧ pairType 1 0 = 0 ∧ pairType 2 3 = 0 ∧ pairType 3 2 = 0 ∧
      pairType 0 2 = 1 ∧ pairType 2 0 = 1 ∧ pairType 1 3 = 1 ∧ pairType 3 1 = 1 ∧
      pairType 0 3 = 2 ∧ pairType 3 0 = 2 ∧ pairType 1 2 = 2 ∧ pairType 2 1 = 2 := by
    unfold pairType
    decide +kernel
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4⟩ := hp
  simp [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4]
  ring

/-- Twice the Euler characteristic is that of the vector of disc numbers. -/
theorem two_mul_eulerChar :
    2 * S.eulerChar = eulerTwice (fun t a => (S.tri t a : ℤ)) (fun t j => (S.quad t j : ℤ))
      fun e => (S.edgeWeight e : ℤ) := by
  have h := S.two_mul_sum_faceArcs
  simp only [sum_add_distrib, ← mul_sum] at h
  simp only [eulerChar, eulerTwice, sum_add_distrib, ← mul_sum]
  linarith

/-- At most one type of quadrilateral in each tetrahedron. -/
theorem exists_quadType (t : T.Tet) : ∃ Q, ∀ j ≠ Q, S.quad t j = 0 := by
  by_cases h : ∃ j, S.quad t j ≠ 0
  · obtain ⟨Q, hQ⟩ := h
    exact ⟨Q, fun j hj => by_contra fun hne => hj (S.admissible t j Q hne hQ)⟩
  · push Not at h
    exact ⟨0, fun j _ => h j⟩

end NormalSurface

/-- The normal surface of a matched vector with at most one type of quadrilateral in each
tetrahedron. -/
def NormalSurface.ofMatched (tri : T.Tet → Fin 4 → ℕ) (quad : T.Tet → Fin 3 → ℕ)
    (h : IsMatched (fun t a => (tri t a : ℤ)) fun t j => (quad t j : ℤ))
    (ha : ∀ t, ∃ Q, ∀ j ≠ Q, quad t j = 0) : T.NormalSurface where
  tri := tri
  quad := quad
  admissible t i j hi hj := by
    obtain ⟨Q, hQ⟩ := ha t
    exact (by_contra fun hne => hi (hQ i hne) : i = Q).trans
      (by_contra fun hne => hj (hQ j hne) : j = Q).symm
  matching f c hc := by
    have hc' : T.perm f c ≠ (T.side (f, true)).2 :=
      (T.perm_apex f) ▸ (T.perm f).injective.ne hc
    have h' := h f c hc
    simp only [arcsAtCorner, ← Nat.cast_add, Nat.cast_inj] at h'
    simp only [faceArcs, pairType_eq_pairIndex _ _ hc, pairType_eq_pairIndex _ _ hc']
    exact h'.symm

/-- A triangulation with torus cusps is 1-efficient exactly when there is no obstruction to an
index structure. -/
theorem IsTorusCusped.isOneEfficient_iff (hT : T.IsTorusCusped) :
    T.IsOneEfficient ↔ ¬ThreeDIndex.HasObstruction T.incidence := by
  classical
  rw [T.hasObstruction_iff_exists_vector hT.card_edge_eq_card_tet]
  constructor
  · rintro h ⟨tri, quad, y, hm, hy, hadm, hne, hχ⟩
    obtain ⟨κ, hκ, z, hmκ, hz, ⟨t₀, j₀, hq⟩, hge⟩ :=
      exists_component_with_quad tri quad hm hy hne hχ hT.hasFlatLinks
    let S := NormalSurface.ofMatched (componentTri tri quad κ) (componentQuad tri quad κ) hmκ
      fun t => by
        obtain ⟨Q, hQ⟩ := hadm t
        exact ⟨Q, fun j hj => by simp [componentQuad, hQ j hj]⟩
    have hconn : S.IsConnected := by
      refine ⟨⟨(t₀, .inr j₀, 0), hq⟩, ?_⟩
      rintro ⟨t, x, q⟩ ⟨t', x', q'⟩ hx hy'
      have hlink : S.DiscLink = DiscStep S.tri S.quad :=
        funext fun a => funext fun b => propext (S.discLink_iff a b)
      rw [hlink]
      exact Quot.eqvGen_exact (discClass_component_unique tri quad hm κ
        (q := q) (q' := q') (by cases x <;> exact hx) (by cases x' <;> exact hy'))
    have hw : (fun e => (S.edgeWeight e : ℤ)) = z :=
      T.weight_unique fun t s => (S.edgeWeight_edge t s).trans (hz t s).symm
    have h2 := S.two_mul_eulerChar
    rw [hw] at h2
    obtain ⟨-, c, -, hc⟩ := h S hconn (by
      have : 0 ≤ 2 * S.eulerChar := h2 ▸ hge
      omega)
    exact hq.ne' (hc t₀ j₀)
  · intro hno S hconn hχ
    have h2 := S.two_mul_eulerChar
    have hnoquad : ∀ t j, S.quad t j = 0 := by
      intro t j
      by_contra hne
      exact hno ⟨S.tri, S.quad, fun e => (S.edgeWeight e : ℤ), S.isMatched, S.edgeWeight_edge,
        S.exists_quadType, ⟨t, j, Nat.pos_of_ne_zero hne⟩, by omega⟩
    obtain ⟨⟨⟨t₀, x₀, p₀⟩, hx₀⟩, hall⟩ := hconn
    set κ := discClass S.tri S.quad (t₀, x₀, p₀) with hκdef
    have hclass (d : NormalSurface.Disc T) (hd : S.HasDisc d) : discClass S.tri S.quad d = κ := by
      refine Quot.eqvGen_sound ((hall d (t₀, x₀, p₀) hd hx₀).mono fun a b hab => ?_)
      exact (S.discLink_iff a b).1 hab
    have htri (t : T.Tet) (a : Fin 4) : componentTri S.tri S.quad κ t a = S.tri t a := by
      rw [componentTri, filter_true_of_mem, card_range]
      exact fun p hp => hclass (t, .inl a, p) (mem_range.1 hp)
    have hκ : κ ∈ components S.tri S.quad := by
      rcases x₀ with a | j
      · simp only [components, mem_biUnion, mem_univ, true_and, mem_union, mem_image, mem_range]
        exact ⟨t₀, .inl ⟨a, p₀, hx₀, rfl⟩⟩
      · exact absurd (hnoquad t₀ j) (Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt hx₀))
    obtain ⟨c, hc⟩ := exists_componentTri_eq_indicator S.tri S.quad S.isMatched hκ fun t j => by
      simp [componentQuad, hnoquad]
    have hlink : S.IsVertexLink c := by
      refine ⟨fun t a => ?_, hnoquad⟩
      rw [← htri]
      split_ifs with hta
      · exact (hc t a).1 hta
      · exact (hc t a).2 hta
    refine ⟨?_, c, hlink⟩
    have hq0 : (fun t j => (S.quad t j : ℤ)) = 0 := by funext t j; simp [hnoquad]
    rw [hq0, hT.hasFlatLinks c _ _ (fun t a => ?_) fun t s => by rw [← hq0]; exact S.edgeWeight_edge t s]
      at h2
    · omega
    · exact ⟨fun hta => by rw [← htri, (hc t a).1 hta]; rfl,
        fun hta => by rw [← htri, (hc t a).2 hta]; rfl⟩

end TuraevViro.GluedTetrahedra

end
