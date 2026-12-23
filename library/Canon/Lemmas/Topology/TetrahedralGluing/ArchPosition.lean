/-
The relation of positions with equivalent archings.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Joined
import Canon.Lemmas.Topology.TetrahedralGluing.ThickeningArching

/-!
# Positions with equivalent archings

Two positions of a gluing in one piece are related when archings at them are equivalent by moves.
This is a position relation: positions that correspond across a face, also one folded onto
another face of the same tetrahedron, are related.
-/

open Equiv

namespace TetrahedralGluing

variable {σ τ : Type}

/-- Archings at the two positions are equivalent by moves. -/
def ArchEquivalent (K : TetrahedralGluing σ) (x y : σ × Fin 4 × Fin 4) : Prop :=
  ∀ ⦃σ₁ σ₂ : Type⦄ (L : TetrahedralGluing σ₁) (L' : TetrahedralGluing σ₂),
    K.IsArching x L → K.IsArching y L' → L.MoveEquivalent L'

namespace ArchEquivalent

variable {K : TetrahedralGluing σ} {x y z : σ × Fin 4 × Fin 4}

/-- A position has equivalent archings. -/
theorem refl (K : TetrahedralGluing σ) (x : σ × Fin 4 × Fin 4) : K.ArchEquivalent x x :=
  fun _ _ _ _ h h' => h.moveEquivalent h'

/-- Having equivalent archings is symmetric. -/
theorem symm (h : K.ArchEquivalent x y) : K.ArchEquivalent y x :=
  fun _ _ _ _ h₁ h₂ => (h _ _ h₂ h₁).symm

/-- Having equivalent archings is transitive. -/
theorem trans (hy : ¬IsVertexPair y) (h : K.ArchEquivalent x y) (h' : K.ArchEquivalent y z) :
    K.ArchEquivalent x z := fun _ _ L L' hx hz => by
  obtain ⟨_, N, hN⟩ := K.exists_isArching hy
  exact (h L N hx hN).trans (h' N L' hN hz)

/-- Having equivalent archings descends from a relabelled gluing. -/
theorem of_relabel {σ' : Type} {e : σ ≃ σ'} {π : σ → Perm (Fin 4)}
    (h : (K.relabel e π).ArchEquivalent (pairMap e π x) (pairMap e π y)) : K.ArchEquivalent x y :=
  fun _ _ L L' hx hy => h L L' (hx.relabel e π) (hy.relabel e π)

/-- Having equivalent archings goes back and forth along a replacement that keeps archings. -/
theorem iff_of_carry {σ' : Type} {K' : TetrahedralGluing σ'} {x' y' : σ' × Fin 4 × Fin 4}
    (hx : ∀ ⦃ρ ρ' : Type⦄ (L : TetrahedralGluing ρ) (L' : TetrahedralGluing ρ'),
      K.IsArching x L → K'.IsArching x' L' → L.MoveEquivalent L')
    (hy : ∀ ⦃ρ ρ' : Type⦄ (L : TetrahedralGluing ρ) (L' : TetrahedralGluing ρ'),
      K.IsArching y L → K'.IsArching y' L' → L.MoveEquivalent L')
    (vx : ¬IsVertexPair x) (vy : ¬IsVertexPair y) (vx' : ¬IsVertexPair x')
    (vy' : ¬IsVertexPair y') : K.ArchEquivalent x y ↔ K'.ArchEquivalent x' y' := by
  constructor <;> intro h σ₁ σ₂ L L' hL hL'
  · obtain ⟨_, M, hM⟩ := K.exists_isArching vx
    obtain ⟨_, N, hN⟩ := K.exists_isArching vy
    exact ((hx M L hM hL).symm.trans (h M N hM hN)).trans (hy N L' hN hL')
  · obtain ⟨_, M, hM⟩ := K'.exists_isArching vx'
    obtain ⟨_, N, hN⟩ := K'.exists_isArching vy'
    exact ((hx L M hL hM).trans (h M N hM hN)).trans (hy L' N hL' hN).symm

/-- Positions that correspond across a face between different tetrahedra have equivalent
archings. -/
theorem of_partner_ne {t : σ} {a i j : Fin 4} (h : (K.partner (t, a)).1 ≠ t) (hi : a ≠ i)
    (hj : a ≠ j) (hij : i ≠ j) :
    K.ArchEquivalent (t, i, j)
      ((K.partner (t, a)).1, K.vertexMap (t, a) i, K.vertexMap (t, a) j) := by
  obtain ⟨τ, e, π, C, hC, e0, p0, e1, p1⟩ :=
    K.exists_relabel_eq_twoBipyramid a h (swap a 3) (swap_apply_left a 3)
  refine of_relabel (e := e) (π := π) ?_
  rw [hC]
  have ex : pairMap e π (t, i, j) = (.inr 0, swap a 3 i, swap a 3 j) := by
    simp [pairMap, e0, p0]
  have ey : pairMap e π ((K.partner (t, a)).1, K.vertexMap (t, a) i, K.vertexMap (t, a) j) =
      (.inr 1, swap a 3 i, swap a 3 j) := by
    simp [pairMap, e1, p1]
  have hne : swap a 3 i ≠ swap a 3 j := (swap a 3).injective.ne hij
  have h3 : swap a 3 i ≠ 3 ∧ swap a 3 j ≠ 3 := by
    refine ⟨fun h => hi ?_, fun h => hj ?_⟩ <;>
      exact (swap a 3).injective ((swap_apply_left a 3).trans h.symm)
  have hfwd : ∀ b c : Fin 4, b ≠ 3 → c ≠ 3 →
      Patch.bipyramidReplacement.fwd (0, b, c) = Patch.bipyramidReplacement.fwd (1, b, c) := by
    decide +kernel
  rw [ex, ey]
  intro σ₁ σ₂ L L' hL hL'
  obtain ⟨_, N, hN⟩ := (Patch.threeBipyramid.assemble C).exists_isArching
    (x := Patch.bipyramidReplacement.carry (.inr 0, swap a 3 i, swap a 3 j))
    (fun he => hne ((Patch.Replacement.isVertexPair_carry _ _).1 he))
  refine (moveEquivalent_arching_carry C (x := (.inr 0, _, _)) hne hL hN).trans ?_
  simp only [Patch.Replacement.carry, hfwd _ _ h3.1 h3.2] at hN
  exact (moveEquivalent_arching_carry C (x := (.inr 1, _, _)) hne hL' hN).symm

end ArchEquivalent

/-- In a joined gluing thickening one of several tetrahedra keeps equivalence of archings. -/
theorem archEquivalent_thicken_iff [Nonempty τ] {C : Context τ (Fin 4)}
    (hj : (Patch.tetrahedron.assemble C).IsJoined) {x y : (τ ⊕ Fin 1) × Fin 4 × Fin 4}
    (hx : ¬IsVertexPair x) (hy : ¬IsVertexPair y) :
    (Patch.tetrahedron.assemble C).ArchEquivalent x y ↔
      (Patch.thickTetrahedron.assemble C).ArchEquivalent (Patch.thickReplacement.carry x)
        (Patch.thickReplacement.carry y) :=
  have h := Patch.exists_isLeft_of_isJoined hj
  ArchEquivalent.iff_of_carry (fun _ _ _ _ => moveEquivalent_arching_thicken C h hx)
    (fun _ _ _ _ => moveEquivalent_arching_thicken C h hy) hx hy
    (fun he => hx ((Patch.Replacement.isVertexPair_carry _ _).1 he))
    (fun he => hy ((Patch.Replacement.isVertexPair_carry _ _).1 he))

/-- A position and its image across a folded face have equivalent archings, seen in normal
form. -/
theorem archEquivalent_fold_normal (C : Context τ (Fin 4)) {m : Perm (Fin 4)}
    (hC : C.partner (.inr 0) = .inr 2) (hm : C.map (.inr 0) = m) {i j : Fin 4} (hi : i ≠ 0)
    (hj : j ≠ 0) (hij : i ≠ j) :
    (Patch.tetrahedron.assemble C).ArchEquivalent (.inr 0, i, j)
      (.inr 0, swap 2 3 (m (swap 0 3 i)), swap 2 3 (m (swap 0 3 j))) := by
  have hm3 : m 3 = 3 := by
    have := C.map_self (.inr 0)
    rw [hC, hm] at this
    exact this
  let g : Fin 4 → Fin 4 := fun c => swap 2 3 (m (swap 0 3 c))
  have key : ∀ m : Perm (Fin 4), m 3 = 3 → ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      swap 2 3 (m (swap 0 3 i)) ≠ swap 2 3 (m (swap 0 3 j)) ∧
        (Patch.thickReplacement.fwd (0, swap 2 3 (m (swap 0 3 i)), swap 2 3 (m (swap 0 3 j)))).1 =
          0 ∧
        ((Patch.thickReplacement.fwd (0, i, j)).1 = 2 ∨
          (Patch.thickReplacement.fwd (0, i, j)).1 = 0 ∧ ∃ c : Fin 4, 2 ≤ c.val ∧ c ≠ i ∧ c ≠ j) :=
      by
    decide +kernel
  obtain ⟨hgij, hgk, hcase⟩ := key m hm3 i j hi hj hij
  refine (ArchEquivalent.iff_of_carry
    (K' := Patch.thickTetrahedron.assemble C)
    (x' := (.inr (Patch.thickReplacement.fwd (0, i, j)).1, i, j)) (y' := (.inr 0, g i, g j))
    (fun _ _ _ _ hL hL' => Patch.moveEquivalent_arching_thick C (x := (i, j)) hij hL hL')
    (fun _ _ L L' hL hL' => Patch.moveEquivalent_arching_thick C (x := (g i, g j)) hgij hL
      (by rw [hgk]; exact hL')) hij hgij hij hgij).2 ?_
  -- from the last tetrahedron across the folded face
  have last : (Patch.thickTetrahedron.assemble C).ArchEquivalent (.inr 2, i, j)
      (.inr 0, g i, g j) := by
    obtain ⟨k1, k2⟩ := Patch.thickTetrahedron.assemble_embed C (.inr 0)
    have e0 : Patch.thickTetrahedron.embed (τ := τ) (.inr 0) = ((.inr 2, 0), swap 0 3) := by
      simp [Patch.embed, show Patch.thickTetrahedron.portFace 0 = (2, 0) by decide +kernel]
      rfl
    have e2 : Patch.thickTetrahedron.embed (τ := τ) (.inr 2) = ((.inr 0, 2), swap 2 3) := by
      simp [Patch.embed, show Patch.thickTetrahedron.portFace 2 = (0, 2) by decide +kernel]
      rfl
    rw [hC, e0, e2] at k1 k2
    rw [hm] at k2
    simp only at k1 k2
    have h := ArchEquivalent.of_partner_ne (K := Patch.thickTetrahedron.assemble C)
      (t := .inr 2) (a := 0) (i := i) (j := j) (by rw [k1]; simp) hi.symm hj.symm hij
    rw [k1, k2] at h
    simpa [g] using h
  rcases hcase with hk | ⟨hk, c, hc, hci, hcj⟩
  · rwa [hk]
  rw [hk]
  have inner : ∀ k k' : Fin 3, ∀ a : Fin 4, a ≠ i → a ≠ j →
      Patch.thickTetrahedron.partner (.inl (k, a)) = .inl (k', a) →
      Patch.thickTetrahedron.map (.inl (k, a)) = 1 → k' ≠ k →
      (Patch.thickTetrahedron.assemble C).ArchEquivalent (.inr k, i, j) (.inr k', i, j) := by
    intro k k' a ha ha' hp hp' hk'
    obtain ⟨k1, k2⟩ := Patch.thickTetrahedron.assemble_inner C hp
    simp only at k1 k2
    have h := ArchEquivalent.of_partner_ne (K := Patch.thickTetrahedron.assemble C)
      (t := .inr k) (a := a) (i := i) (j := j) (by rw [k1]; simpa using hk') ha ha' hij
    rw [k1, k2, hp'] at h
    exact h
  have faces : Patch.thickTetrahedron.partner (.inl (0, 0)) = .inl (1, 0) ∧
      Patch.thickTetrahedron.map (.inl (0, 0)) = 1 ∧ ∀ c : Fin 4, 2 ≤ c.val →
        Patch.thickTetrahedron.partner (.inl (1, c)) = .inl (2, c) ∧
          Patch.thickTetrahedron.map (.inl (1, c)) = 1 := by
    decide +kernel
  obtain ⟨f1, f2, f3⟩ := faces
  exact ArchEquivalent.trans (y := (.inr 1, i, j)) hij (inner 0 1 0 hi.symm hj.symm f1 f2 (by decide))
    (ArchEquivalent.trans (y := (.inr 2, i, j)) hij
      (inner 1 2 c hci hcj (f3 c hc).1 (f3 c hc).2 (by decide)) last)

/-- A position and its image across a folded face have equivalent archings. -/
theorem archEquivalent_fold (K : TetrahedralGluing σ) {t : σ} {a i j : Fin 4}
    (h : (K.partner (t, a)).1 = t) (hi : a ≠ i) (hj : a ≠ j) (hij : i ≠ j) :
    K.ArchEquivalent (t, i, j) (t, K.vertexMap (t, a) i, K.vertexMap (t, a) j) := by
  obtain ⟨b, hb⟩ : ∃ b, K.partner (t, a) = (t, b) := ⟨_, Prod.ext h rfl⟩
  have hab : a ≠ b := fun e => K.partner_ne (t, a) (hb.trans (by rw [e]))
  have key : ∀ a b : Fin 4, a ≠ b → ∃ ρ : Perm (Fin 4), ρ a = 0 ∧ ρ b = 2 := by decide
  obtain ⟨ρ, ha, hb'⟩ := key a b hab
  obtain ⟨τ, e, π, C, hC, e0, p0, -⟩ := K.exists_relabel_eq_tetrahedron t ρ
  refine ArchEquivalent.of_relabel (e := e) (π := π) ?_
  rw [hC]
  obtain ⟨k1, k2⟩ := Patch.tetrahedron.assemble_embed C (.inr 0)
  have emb : ∀ c, Patch.tetrahedron.embed (τ := τ) (.inr c) = ((.inr 0, c), swap c 3) := fun c => by
    have hf : Patch.tetrahedron.portFace c = (0, c) :=
      Sum.inl_injective (Patch.tetrahedron.inl_portFace c)
    simp [Patch.embed, hf]
    rfl
  rw [← hC, emb] at k1 k2
  simp only [relabel] at k1 k2
  rw [show e.symm (.inr 0) = t from e.symm_apply_eq.2 e0.symm] at k1 k2
  simp only [p0, show (ρ⁻¹ : Perm (Fin 4)) 0 = a from ρ.symm_apply_eq.2 ha.symm, hb, e0, hb'] at k1 k2
  have hC0 : C.partner (.inr 0) = .inr 2 := by
    rcases hx : C.partner (.inr 0) with f | c
    · rw [hx] at k1
      simp [Patch.embed] at k1
    · rw [hx, emb] at k1
      simp only [Prod.mk.injEq, true_and] at k1
      rw [k1]
  rw [hC0, emb] at k2
  set m := C.map (.inr 0) with hm
  have hv : K.vertexMap (t, a) = ρ⁻¹ * (swap 2 3 * m * swap 0 3) * ρ := by
    rw [show swap 2 3 * m * swap 0 3 = ρ * K.vertexMap (t, a) * ρ⁻¹ by simpa using k2.symm]
    simp [mul_assoc]
  have := archEquivalent_fold_normal C hC0 hm.symm (i := ρ i) (j := ρ j)
    (fun e => hi (ρ.injective (ha.trans e.symm))) (fun e => hj (ρ.injective (ha.trans e.symm)))
    (ρ.injective.ne hij)
  simpa [pairMap, e0, p0, hv] using this

/-- The positions are related: both have two ends, and in a gluing in one piece their archings
are equivalent. -/
def ArchRelated ⦃σ : Type⦄ (K : TetrahedralGluing σ) (x y : σ × Fin 4 × Fin 4) : Prop :=
  ¬IsVertexPair x ∧ ¬IsVertexPair y ∧ (K.IsJoined → K.ArchEquivalent x y)

/-- Having equivalent archings is a position relation. -/
theorem isPositionRelation_archRelated : IsPositionRelation @ArchRelated where
  refl _ _ K x hx := ⟨hx, hx, fun _ => ArchEquivalent.refl K x⟩
  symm _ _ _ _ h := ⟨h.2.1, h.1, fun hj => (h.2.2 hj).symm⟩
  trans _ _ _ _ _ h h' := ⟨h.1, h'.2.1, fun hj => (h.2.2 hj).trans h.2.1 (h'.2.2 hj)⟩
  relabel _ _ _ K e π x y hx hy h := ⟨hx, hy, fun hj => (h.2.2 (hj.relabel e π)).of_relabel⟩
  fold _ _ K t a i j h hi hj hij :=
    ⟨hij, (K.vertexMap (t, a)).injective.ne hij,
      fun _ => archEquivalent_fold K h hi hj hij⟩
  move τ _ C x y hx hy := by
    have hx' : ¬IsVertexPair (Patch.bipyramidReplacement.carry x) := fun he =>
      hx ((Patch.Replacement.isVertexPair_carry _ _).1 he)
    have hy' : ¬IsVertexPair (Patch.bipyramidReplacement.carry y) := fun he =>
      hy ((Patch.Replacement.isVertexPair_carry _ _).1 he)
    have hiff := ArchEquivalent.iff_of_carry (fun _ _ _ _ => moveEquivalent_arching_carry C hx)
      (fun _ _ _ _ => moveEquivalent_arching_carry C hy) hx hy hx' hy'
    refine ⟨fun h => ⟨hx', hy', fun hj => hiff.1 (h.2.2 ?_)⟩,
      fun h => ⟨hx, hy, fun hj => hiff.2 (h.2.2 ?_)⟩⟩
    exacts [Patch.isJoined_bipyramid.1.assemble hj, Patch.isJoined_bipyramid.2.assemble hj]
  thicken τ _ _ C x y hx hy := by
    refine ⟨fun h => ⟨fun he => hx ((Patch.Replacement.isVertexPair_carry _ _).1 he),
      fun he => hy ((Patch.Replacement.isVertexPair_carry _ _).1 he), fun hj => ?_⟩,
      fun h => ⟨hx, hy, fun hj => ?_⟩⟩
    · have hj' := Patch.isJoined_tetrahedron.assemble hj
      exact (archEquivalent_thicken_iff hj' hx hy).1 (h.2.2 hj')
    · exact (archEquivalent_thicken_iff hj hx hy).2
        (h.2.2 (Patch.isJoined_thickTetrahedron.assemble hj))

end TetrahedralGluing
