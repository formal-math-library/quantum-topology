/-
All positions at a material vertex are related.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.LinkMoves
import Canon.Lemmas.Topology.TriangleGluing.AllMarks

/-!
# Independence of the position at a material vertex

A position relation gives a mark relation on links: marks are related when the positions that
they stand for are related in every gluing with that link.  The smallest links are pillows, after
one flip if need be.  So a position relation that relates the edges at the corner of a pillow
relates all positions at every material vertex.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' α β τ : Type}

/-- A position seen after relabelling. -/
theorem pairMap_position (e : σ ≃ σ') (π : σ → Perm (Fin 4)) (tet : α → σ)
    (fr : α → Perm (Fin 4)) (c : α × Fin 3) :
    pairMap e π (IsLinkMap.position tet fr c) =
      IsLinkMap.position (e ∘ tet) (fun t => π (tet t) * fr t) c :=
  rfl

/-- A link stays one when its triangles are renamed. -/
theorem IsLinkMap.relabel_link {L : ClosedTriangleGluing α} {K : TetrahedralGluing σ}
    {w : K.EndPair}
    {tet : α → σ} {fr : α → Perm (Fin 4)} (h : IsLinkMap L K w tet fr) (e : β ≃ α)
    (π : β → Perm (Fin 3)) :
    IsLinkMap (L.relabel e π) K w (tet ∘ e) (fun t => fr (e t) * extendCorner (π t)) := by
  refine ⟨h.injective.comp e.injective, fun t => ?_, fun s i hi => ?_, fun t a => ?_,
    fun t a => ?_⟩
  · simpa using h.apex (e t)
  · obtain ⟨t, rfl, rfl⟩ := h.only s i hi
    exact ⟨e.symm t, by simp⟩
  · simp [ClosedTriangleGluing.relabel, h.partner]
  · simp [ClosedTriangleGluing.relabel, extendCorner_mul, extendCorner_inv, ← mul_assoc, h.map]

/-- Three tetrahedra cyclically glued around an edge are, after relabelling, the bipyramid of a
3–2 move. -/
theorem exists_relabel_eq_threeBipyramid (K : TetrahedralGluing σ) (t : Fin 3 → σ)
    (ht : Function.Injective t) (f : Fin 3 → Perm (Fin 4))
    (h : ∀ k l : Fin 3, k ≠ l →
      K.partner (t k, f k l.castSucc) = (t l, f l k.castSucc) ∧
        K.vertexMap (t k, f k l.castSucc) * f k = f l * swap k.castSucc l.castSucc) :
    ∃ (τ : Type) (e : σ ≃ τ ⊕ Fin 3) (π : σ → Perm (Fin 4))
      (C : Context τ (Fin 2 × Fin 3)), K.relabel e π = Patch.threeBipyramid.assemble C ∧
        ∀ k, e (t k) = .inr k ∧ π (t k) = (f k)⁻¹ := by
  classical
  let e' : {s : σ // ∀ k, s ≠ t k} ⊕ Fin 3 ≃ σ := Equiv.ofBijective (Sum.elim Subtype.val t) ⟨by
      rintro (p | i) (q | j) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd h (p.2 j)
      · exact absurd h.symm (q.2 i)
      · exact congrArg Sum.inr (ht h), fun s => by
      by_cases hs : ∀ k, s ≠ t k
      · exact ⟨.inl ⟨s, hs⟩, rfl⟩
      · push Not at hs
        obtain ⟨k, rfl⟩ := hs
        exact ⟨.inr k, rfl⟩⟩
  let π : σ → Perm (Fin 4) := fun s => Sum.elim (fun _ => 1) (fun k => (f k)⁻¹) (e'.symm s)
  have he : ∀ k, e'.symm (t k) = .inr k := fun k => e'.symm_apply_eq.2 rfl
  have hπ : ∀ k, π (t k) = (f k)⁻¹ := fun k => by simp [π, he]
  have key : ∀ i g, Patch.threeBipyramid.partner (.inl i) = .inl g →
      ∃ k l : Fin 3, k ≠ l ∧ i = (k, l.castSucc) ∧ g = (l, k.castSucc) ∧
        Patch.threeBipyramid.map (.inl i) = swap k.castSucc l.castSucc := by
    decide +kernel
  obtain ⟨C, hC⟩ := Patch.threeBipyramid.exists_eq_assemble (K.relabel e'.symm π) fun i g hi => by
    obtain ⟨k, l, hkl, rfl, rfl, hm⟩ := key i g hi
    have hs : e'.symm.symm (.inr k) = t k := rfl
    obtain ⟨h1, h2⟩ := h k l hkl
    simp only [TetrahedralGluing.relabel, hs, hπ, he, inv_inv, h1, hm]
    refine ⟨by simp, ?_⟩
    rw [mul_assoc, h2]
    simp
  exact ⟨_, e'.symm, π, C, hC, fun k => ⟨he k, hπ k⟩⟩

variable (R : ∀ ⦃σ : Type⦄, TetrahedralGluing σ → σ × Fin 4 × Fin 4 → σ × Fin 4 × Fin 4 → Prop)

/-- The positions of the two marks are related wherever the sphere is a link. -/
def LinkRelated ⦃α : Type⦄ (L : ClosedTriangleGluing α) (m m' : ClosedTriangleGluing.Mark α) :
    Prop :=
  L.IsSphere → ∀ ⦃σ : Type⦄ [Finite σ] [Nontrivial σ] ⦃K : TetrahedralGluing σ⦄ ⦃w : K.EndPair⦄
    ⦃tet : α → σ⦄ ⦃fr : α → Perm (Fin 4)⦄, K.IsMaterial w → IsLinkMap L K w tet fr →
      R K (IsLinkMap.position tet fr (m.1.1, m.2)) (IsLinkMap.position tet fr (m'.1.1, m'.2))

/-- All edges at the corner of a pillow are related. -/
def RelatesPillows : Prop :=
  ∀ ⦃σ : Type⦄ [Finite σ] (K : TetrahedralGluing σ) (t t' : σ), t ≠ t' →
    ∀ (a i j : Fin 4), a ≠ i → a ≠ j → ∀ M : Perm (Fin 4),
      (∀ c, c ≠ a → K.partner (t, c) = (t', M c) ∧ K.vertexMap (t, c) = M) →
        R K (t, a, i) (t, a, j)

variable {R} (hR : IsPositionRelation R)

include hR

/-- Marks at the sides of a link are related through a flip. -/
theorem linkRelated_flip [Finite τ] {L : ClosedTriangleGluing (τ ⊕ Fin 2)} (hc : L.CanFlip)
    (m m' : ClosedTriangleGluing.Mark (τ ⊕ Fin 2)) (hs : ClosedTriangleGluing.IsOuter m.1)
    (hs' : ClosedTriangleGluing.IsOuter m'.1) (hm : m.Valid) (hm' : m'.Valid)
    (h : LinkRelated R hc.flip (ClosedTriangleGluing.moveMark m)
      (ClosedTriangleGluing.moveMark m')) :
    LinkRelated R L m m' := by
  intro hsphere σ _ _ K w tet fr hw hL
  have hXY : tet (.inr 0) ≠ tet (.inr 1) := hL.injective.ne (by simp)
  have hpart : (K.partner (tet (.inr 0), fr (.inr 0) (2 : Fin 3).castSucc)).1 = tet (.inr 1) := by
    rw [hL.partner, hc.shared]
  have hne : (K.partner (tet (.inr 0), fr (.inr 0) (2 : Fin 3).castSucc)).1 ≠ tet (.inr 0) := by
    rw [hpart]
    exact hXY.symm
  obtain ⟨ρ, e, π, C, hC, e0, p0, e1, p1⟩ :=
    K.exists_relabel_eq_twoBipyramid (fr (.inr 0) (2 : Fin 3).castSucc) hne
      (swap 2 3 * (fr (.inr 0))⁻¹) (by simp)
  rw [hpart] at e1 p1
  have hinl : ∀ u, ∃ s, e (tet (.inl u)) = .inl s := fun u => by
    rcases hx : e (tet (.inl u)) with s | i
    · exact ⟨s, rfl⟩
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact absurd (hL.injective (e.injective (hx.trans e0.symm))) (by simp)
      · exact absurd (hL.injective (e.injective (hx.trans e1.symm))) (by simp)
  choose t₀ ht₀ using hinl
  have htet : e ∘ tet = Sum.map t₀ id := by
    funext x
    obtain u | i := x
    · exact ht₀ u
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [e0, e1]
  set fr' : τ ⊕ Fin 2 → Perm (Fin 4) := fun x => π (tet x) * fr x with hfr'
  have hfr : ∀ i, fr' (.inr i) = swap 2 3 := by
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp [hfr', p0]
    · have := hL.map (.inr 0) 2
      rw [hc.shared, hc.shared_map, show extendCorner 1 = 1 by decide +kernel, mul_one] at this
      simp only at this
      simp only [hfr', p1, ← this]
      simp [mul_assoc]
  have hσ : Finite (ρ ⊕ Fin 2) := Finite.of_equiv _ e
  have : Finite ρ := Finite.of_injective _ (Sum.inl_injective (β := Fin 2))
  refine hR.relabel K e π _ _ (hL.startsAt _).not_isVertexPair (hL.startsAt _).not_isVertexPair ?_
  rw [pairMap_position, pairMap_position, htet]
  have hw' := hw.relabel e π
  have hL' := hL.relabel e π
  rw [htet] at hL'
  revert hw' hL'
  generalize K.relabelEndPair e π w = w'
  revert w'
  rw [hC]
  intro w' hw' hL'
  have : Nontrivial (ρ ⊕ Fin 3) := Sum.inr_injective.nontrivial
  refine (hR.move C _ _ (hL'.startsAt _).not_isVertexPair (hL'.startsAt _).not_isVertexPair).2 ?_
  have h3 := h (hc.isSphere_flip hsphere)
    (hw'.replace C rfl Patch.bipyramidTally Patch.bipyramidTally_surplus) (hL'.flip hfr hc)
  refine hR.congr h3 ?_ ?_ ?_ ?_
  · rw [← Patch.bipyramidReplacement.oldClass_endPair]
    exact IsLinkMap.oldClass_position_flip hfr hs hm
  · rw [← Patch.bipyramidReplacement.oldClass_endPair]
    exact IsLinkMap.oldClass_position_flip hfr hs' hm'
  · exact fun he => (hL'.startsAt (m.1.1, m.2)).not_isVertexPair
      ((Patch.Replacement.isVertexPair_carry _ _).1 he)
  · exact fun he => (hL'.startsAt (m'.1.1, m'.2)).not_isVertexPair
      ((Patch.Replacement.isVertexPair_carry _ _).1 he)

/-- Marks at the rim of three triangles are related through a merge. -/
theorem linkRelated_merge [Finite τ] {L : ClosedTriangleGluing (τ ⊕ Fin 3)} (hc : L.CanMerge)
    (m m' : ClosedTriangleGluing.Mark (τ ⊕ Fin 3)) (hs : ClosedTriangleGluing.IsRim m.1)
    (hs' : ClosedTriangleGluing.IsRim m'.1) (hm : m.Valid) (hm' : m'.Valid)
    (h : LinkRelated R hc.merge (ClosedTriangleGluing.sideDown m.1, m.2)
      (ClosedTriangleGluing.sideDown m'.1, m'.2)) :
    LinkRelated R L m m' := by
  intro hsphere σ _ _ K w tet fr hw hL
  obtain ⟨ρ, e, π, C, hC, hek⟩ := K.exists_relabel_eq_threeBipyramid (fun k => tet (.inr k))
    (hL.injective.comp Sum.inr_injective) (fun k => fr (.inr k)) fun k l hkl => by
      refine ⟨by rw [hL.partner, (hc k l hkl).1], ?_⟩
      rw [hL.map, (hc k l hkl).1, (hc k l hkl).2]
      congr 1
      revert k l
      decide +kernel
  have hinl : ∀ u, ∃ s, e (tet (.inl u)) = .inl s := fun u => by
    rcases hx : e (tet (.inl u)) with s | i
    · exact ⟨s, rfl⟩
    · exact absurd (hL.injective (e.injective (hx.trans (hek i).1.symm))) (by simp)
  choose t₀ ht₀ using hinl
  have htet : e ∘ tet = Sum.map t₀ id := by
    funext x
    obtain u | i := x
    exacts [ht₀ u, (hek i).1]
  set fr' : τ ⊕ Fin 3 → Perm (Fin 4) := fun x => π (tet x) * fr x with hfr'
  have hfr : ∀ i, fr' (.inr i) = 1 := fun i => by simp [hfr', (hek i).2]
  have hσ : Finite (ρ ⊕ Fin 3) := Finite.of_equiv _ e
  have : Finite ρ := Finite.of_injective _ (Sum.inl_injective (β := Fin 3))
  refine hR.relabel K e π _ _ (hL.startsAt _).not_isVertexPair (hL.startsAt _).not_isVertexPair ?_
  rw [pairMap_position, pairMap_position, htet]
  have hw' := hw.relabel e π
  have hL' := hL.relabel e π
  rw [htet] at hL'
  revert hw' hL'
  generalize K.relabelEndPair e π w = w'
  revert w'
  rw [hC]
  intro w' hw' hL'
  obtain ⟨v, hv, rfl⟩ := hw'.exists_replace C rfl Patch.bipyramidTally
    Patch.bipyramidTally_surplus (by decide +kernel)
  have : Nontrivial (ρ ⊕ Fin 2) := Sum.inr_injective.nontrivial
  have hL2 := hL'.merge hfr hc
  have h2 := (hR.move C _ _ (hL2.startsAt _).not_isVertexPair (hL2.startsAt _).not_isVertexPair).1
    (h (hc.isSphere_merge hsphere) hv hL2)
  refine hR.congr h2 ?_ ?_ (hL'.startsAt _).not_isVertexPair (hL'.startsAt _).not_isVertexPair
  · rw [← Patch.bipyramidReplacement.oldClass_endPair]
    exact (IsLinkMap.oldClass_position_merge hfr hs hm).symm
  · rw [← Patch.bipyramidReplacement.oldClass_endPair]
    exact (IsLinkMap.oldClass_position_merge hfr hs' hm').symm

omit hR in
/-- A pillow as link relates the positions at its corners. -/
theorem RelatesPillows.position (hP : RelatesPillows R) [Finite σ] {L : ClosedTriangleGluing α}
    [Finite α] (hsphere : L.IsSphere) (h2 : Nat.card α = 2) {t u : α} (htu : t ≠ u)
    (hside : ∀ a, (L.partner (t, a)).1 = u) {K : TetrahedralGluing σ} {w : K.EndPair}
    {tet : α → σ} {fr : α → Perm (Fin 4)} (hL : IsLinkMap L K w tet fr) (b b' : Fin 3) :
    R K (IsLinkMap.position tet fr (t, b)) (IsLinkMap.position tet fr (t, b')) := by
  have two : ∀ x, x = t ∨ x = u := by
    intro x
    have h := (Nat.card_eq_two_iff' t).1 h2
    by_contra hx
    push Not at hx
    exact hx.2 (h.unique hx.1 htu.symm)
  have hV : Nat.card L.Vertex = 3 := by have := hsphere.euler; omega
  let j : Fin 3 → Fin 3 := fun a => (L.partner (t, a)).2
  have hjsurj : Function.Surjective j := Finite.surjective_of_injective fun a a' h => by
    have h' := congrArg L.partner
      (Prod.ext ((hside a).trans (hside a').symm) h : L.partner (t, a) = L.partner (t, a'))
    rw [L.partner_partner, L.partner_partner] at h'
    exact congrArg Prod.snd h'
  have ont : ∀ x, ∃ b, L.vertexAt (t, b) = L.vertexAt (u, x) := fun x => by
    obtain ⟨a, ha⟩ := hjsurj (x + 1)
    obtain ⟨b, hb⟩ := (L.map (t, a)).surjective x
    have hab : a ≠ b := by
      rintro rfl
      have hmm : L.map (t, a) a = (L.partner (t, a)).2 := L.map_self (t, a)
      have k : ∀ x : Fin 3, x ≠ x + 1 := by decide
      exact k x (hb.symm.trans (hmm.trans ha))
    refine ⟨b, ?_⟩
    rw [← L.vertexAt_map hab, hside, hb]
  have ont' : ∀ b, ∃ x, L.vertexAt (u, x) = L.vertexAt (t, b) := fun b => by
    have hb : b + 1 ≠ b := by revert b; decide
    exact ⟨L.map (t, b + 1) b, by rw [← L.vertexAt_map hb, hside]⟩
  have hsurjt : Function.Surjective fun b => L.vertexAt (t, b) := fun v => by
    obtain ⟨⟨x, b⟩, rfl⟩ := L.exists_vertexAt v
    rcases two x with rfl | rfl
    exacts [⟨b, rfl⟩, ont b]
  have hsurju : Function.Surjective fun b => L.vertexAt (u, b) := fun v => by
    obtain ⟨b, rfl⟩ := hsurjt v
    exact ont' b
  have hinju : Function.Injective fun b => L.vertexAt (u, b) :=
    (hsurju.bijective_of_nat_card_le (by rw [hV, Nat.card_fin])).1
  have hcard : Nat.card (Fin 3) ≤ Nat.card L.Vertex := by rw [hV, Nat.card_fin]
  let M : Perm (Fin 3) := (Equiv.ofBijective _ (hsurjt.bijective_of_nat_card_le hcard)).trans
    (Equiv.ofBijective _ (hsurju.bijective_of_nat_card_le hcard)).symm
  have hM : ∀ a a', L.map (t, a) = L.map (t, a') := by
    have key : ∀ (p q : Perm (Fin 3)) (a : Fin 3), (∀ b, a ≠ b → p b = q b) → p = q := by
      decide +kernel
    suffices h : ∀ a, L.map (t, a) = M from fun a a' => (h a).trans (h a').symm
    refine fun a => key _ _ a fun b hb => hinju ?_
    have h := L.vertexAt_map (t := t) hb
    rw [hside] at h
    refine h.trans ?_
    simp only [M, Equiv.trans_apply]
    exact (Equiv.ofBijective_apply_symm_apply _ (hsurju.bijective_of_nat_card_le hcard) _).symm
  refine hP K (tet t) (tet u) (hL.injective.ne htu) (fr t 3) _ _
    ((fr t).injective.ne (Fin.castSucc_ne_last b).symm)
    ((fr t).injective.ne (Fin.castSucc_ne_last b').symm)
    (fr u * extendCorner (L.map (t, 0)) * (fr t)⁻¹) fun c hc => ?_
  obtain ⟨a, rfl⟩ := (fr t).surjective c
  have ha : a ≠ 3 := fun e => hc (by rw [e])
  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 ha
  rw [hM 0 a]
  refine ⟨?_, ?_⟩
  · rw [hL.partner, hside, ← L.map_self]
    simp
  · have h := hL.map t a
    rw [hside] at h
    rw [← h]
    simp

/-- All corners of a sphere of two triangles have related positions. -/
theorem linkRelated_base (hP : RelatesPillows R) [Finite α] (L : ClosedTriangleGluing α)
    (hsphere : L.IsSphere) (h2 : Nat.card α = 2) (c c' : α × Fin 3) [Finite σ] [Nontrivial σ]
    {K : TetrahedralGluing σ} {w : K.EndPair} {tet : α → σ} {fr : α → Perm (Fin 4)}
    (hw : K.IsMaterial w) (hL : IsLinkMap L K w tet fr) :
    R K (IsLinkMap.position tet fr c) (IsLinkMap.position tet fr c') := by
  have pillow : ∀ {α : Type} [Finite α] {σ : Type} [Finite σ] (L : ClosedTriangleGluing α),
      L.IsSphere → Nat.card α = 2 → ∀ (t u : α), t ≠ u → (∀ a, (L.partner (t, a)).1 = u) →
      ∀ {K : TetrahedralGluing σ} {w : K.EndPair} {tet : α → σ} {fr : α → Perm (Fin 4)},
        IsLinkMap L K w tet fr → ∀ c c', R K (IsLinkMap.position tet fr c)
          (IsLinkMap.position tet fr c') := by
    intro α _ σ _ L hsphere h2 t u htu hside K w tet fr hL
    have key : ∀ c : α × Fin 3,
        ∃ b, R K (IsLinkMap.position tet fr c) (IsLinkMap.position tet fr (t, b)) := by
      rintro ⟨x, b⟩
      by_cases hx : x = t
      · exact ⟨b, hR.of_endPair_eq (by rw [hx]) (hL.startsAt _).not_isVertexPair⟩
      obtain rfl : x = u := ((Nat.card_eq_two_iff' t).1 h2).unique hx htu.symm
      obtain ⟨a, ha⟩ : ∃ a, (L.partner (t, a)).2 = b + 1 := by
        refine Finite.surjective_of_injective (f := fun a => (L.partner (t, a)).2)
          (fun a a' h => ?_) _
        have h' := congrArg L.partner
          (Prod.ext ((hside a).trans (hside a').symm) h : L.partner (t, a) = L.partner (t, a'))
        rw [L.partner_partner, L.partner_partner] at h'
        exact congrArg Prod.snd h'
      obtain ⟨d, hd⟩ := (L.map (t, a)).surjective b
      have had : a ≠ d := by
        rintro rfl
        have hmm : L.map (t, a) a = (L.partner (t, a)).2 := L.map_self (t, a)
        have k : ∀ x : Fin 3, x ≠ x + 1 := by decide
        exact k b (hd.symm.trans (hmm.trans ha))
      refine ⟨d, hR.of_endPair_eq ?_ (hL.startsAt _).not_isVertexPair⟩
      rw [← hL.endPair_position_map (t := t) had, hside, hd]
    intro c c'
    obtain ⟨b, hb⟩ := key c
    obtain ⟨b', hb'⟩ := key c'
    exact hR.trans hb (hR.trans (hP.position hsphere h2 htu hside hL b b') (hR.symm hb'))
  obtain ⟨t, a, hta⟩ : ∃ t a, (L.partner (t, a)).1 ≠ t := by
    by_contra h
    push Not at h
    obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1 h2
    have : ∀ z, Relation.ReflTransGen L.Adjacent x z → z = x := by
      intro z hz
      induction hz with
      | refl => rfl
      | tail _ hstep ih =>
        obtain ⟨a, rfl⟩ := hstep
        rw [h]
        exact ih
    exact hxy (this y (hsphere.connected x y)).symm
  obtain ⟨τ, _, e, π, hc, he0, hπ0, -, -⟩ :=
    ClosedTriangleGluing.exists_canFlip (L := L) (t := t) (σ := swap 2 a) (by simpa using hta)
  have hL1 := hL.relabel_link e π
  have hpos : ∀ d : α × Fin 3, IsLinkMap.position (tet ∘ e)
      (fun t => fr (e t) * extendCorner (π t)) (e.symm d.1, (π (e.symm d.1))⁻¹ d.2) =
      IsLinkMap.position tet fr d := fun d => by
    simp [IsLinkMap.position]
  rw [← hpos c, ← hpos c']
  generalize (e.symm c.1, (π (e.symm c.1))⁻¹ c.2) = d
  generalize (e.symm c'.1, (π (e.symm c'.1))⁻¹ c'.2) = d'
  have hsphere' := hsphere.relabel e π
  have h2' : Nat.card (τ ⊕ Fin 2) = 2 := by rw [Nat.card_congr e, h2]
  have : IsEmpty τ := by
    rw [← Finite.card_eq_zero_iff]
    rw [Nat.card_sum, Nat.card_fin] at h2'
    omega
  set L' := L.relabel e π
  have cases2 : ∀ x : τ ⊕ Fin 2, x = .inr 0 ∨ x = .inr 1 := by
    rintro (z | i)
    · exact isEmptyElim z
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
  by_cases h0 : (L'.partner (.inr 0, 0)).1 = .inr 1
  · refine pillow L' hsphere' h2' (.inr 0) (.inr 1) (by simp) (fun k => ?_) hL1 d d'
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · exact h0
    · rcases cases2 (L'.partner (.inr 0, 1)).1 with e' | e'
      · exfalso
        set p := (L'.partner (.inr 0, 1)).2
        have hp : L'.partner (.inr 0, 1) = (.inr 0, p) := Prod.ext e' rfl
        have hback : L'.partner (.inr 0, p) = (.inr 0, 1) := by rw [← hp, L'.partner_partner]
        obtain hp' | hp' | hp' : p = 0 ∨ p = 1 ∨ p = 2 := by omega
        · rw [hp'] at hback
          rw [hback] at h0
          simp at h0
        · exact L'.partner_ne _ (by rw [hp, hp'])
        · rw [hp'] at hback
          simp [hc.shared] at hback
      · exact e'
    · rw [hc.shared]
  -- both triangles are folded
  have h00 : L'.partner (.inr 0, 0) = (.inr 0, 1) := by
    have e' := (cases2 (L'.partner (.inr 0, 0)).1).resolve_right h0
    set p := (L'.partner (.inr 0, 0)).2
    have hp : L'.partner (.inr 0, 0) = (.inr 0, p) := Prod.ext e' rfl
    obtain hp' | hp' | hp' : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    · exact absurd (by rw [hp, hp']) (L'.partner_ne (.inr 0, 0))
    · rw [hp, hp']
    · have hback : L'.partner (.inr 0, p) = (.inr 0, 0) := by rw [← hp, L'.partner_partner]
      rw [hp'] at hback
      simp [hc.shared] at hback
  have h01 : L'.partner (.inr 0, 1) = (.inr 0, 0) := by rw [← h00, L'.partner_partner]
  have h10 : (L'.partner (.inr 1, 0)).1 = .inr 1 := by
    rcases cases2 (L'.partner (.inr 1, 0)).1 with e' | e'
    · exfalso
      set p := (L'.partner (.inr 1, 0)).2
      have hp : L'.partner (.inr 1, 0) = (.inr 0, p) := Prod.ext e' rfl
      have hback : L'.partner (.inr 0, p) = (.inr 1, 0) := by rw [← hp, L'.partner_partner]
      obtain hp' | hp' | hp' : p = 0 ∨ p = 1 ∨ p = 2 := by omega
      all_goals rw [hp'] at hback
      · simp [h00] at hback
      · simp [h01] at hback
      · simp [hc.shared] at hback
    · exact e'
  let side : Fin 3 → Fin 3 := fun b => if b = 0 then 1 else 0
  have hside : ∀ b, side b ≠ 2 ∧ b ≠ side b := by decide
  refine linkRelated_flip hR hc ((d.1, side d.2), d.2) ((d'.1, side d'.2), d'.2)
    (fun _ => (hside _).1) (fun _ => (hside _).1) (hside _).2 (hside _).2 ?_ hsphere' hw hL1
  intro hf σ' _ _ K' w' tet' fr' _ hL2
  refine pillow hc.flip hf h2' (.inr 0) (.inr 1) (by simp) (fun k => ?_) hL2 _ _
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · have hs : ClosedTriangleGluing.IsOuter ((.inr 0, 0) : (τ ⊕ Fin 2) × Fin 3) := fun _ => by
      change (0 : Fin 3) ≠ 2
      decide
    have := (hc.flip_flipTo hs).1
    rw [h00] at this
    simpa [ClosedTriangleGluing.flipTo] using congrArg Prod.fst this
  · rw [hc.flip_diagonal.1]
  · have hs : ClosedTriangleGluing.IsOuter ((.inr 1, 0) : (τ ⊕ Fin 2) × Fin 3) := fun _ => by
      change (0 : Fin 3) ≠ 2
      decide
    have := (hc.flip_flipTo hs).1
    obtain ⟨p, hp⟩ : ∃ p, L'.partner (.inr 1, 0) = (.inr 1, p) := ⟨_, Prod.ext h10 rfl⟩
    have hp0 : p ≠ 0 := fun e' => L'.partner_ne (.inr 1, 0) (by rw [hp, e'])
    have hp2 : p ≠ 2 := fun e' => by
      have hback : L'.partner (.inr 1, p) = (.inr 1, 0) := by rw [← hp, L'.partner_partner]
      rw [e'] at hback
      simp [hc.shared'.1] at hback
    obtain rfl : p = 1 := by omega
    rw [hp] at this
    simpa [ClosedTriangleGluing.flipTo] using congrArg Prod.fst this

/-- A position relation gives a mark relation on links. -/
theorem isMarkRelation_linkRelated (hP : RelatesPillows R) :
    ClosedTriangleGluing.IsMarkRelation (LinkRelated R) where
  refl _ _ _ m _ _ _ _ _ _ _ _ _ _ hL := hR.refl _ _ (hL.startsAt _).not_isVertexPair
  symm _ _ _ _ h hs _ _ _ _ _ _ _ hw hL := hR.symm (h hs hw hL)
  trans _ _ _ _ _ h h' hs _ _ _ _ _ _ _ hw hL := hR.trans (h hs hw hL) (h' hs hw hL)
  glue _ _ L m hm _ _ _ _ _ _ _ _ _ hL :=
    hR.of_endPair_eq (hL.endPair_position_map (Ne.symm hm)).symm (hL.startsAt _).not_isVertexPair
  relabel α β _ L e π m m' _ _ h hs σ _ _ K w tet fr hw hL := by
    have := h (hs.relabel e π) hw (hL.relabel_link e π)
    simpa [IsLinkMap.position, ClosedTriangleGluing.newMark] using this
  flip _ _ _ hc m m' hs hs' hm hm' h := linkRelated_flip hR hc m m' hs hs' hm hm' h
  merge _ _ _ hc m m' hs hs' hm hm' h := linkRelated_merge hR hc m m' hs hs' hm hm' h
  base _ _ L hs h2 m m' _ _ := fun _ _ _ _ _ _ _ _ hw hL =>
    linkRelated_base hR hP L hs h2 _ _ hw hL

/-- All positions at a material vertex are related. -/
theorem IsPositionRelation.allPositionsRelated (hP : RelatesPillows R) [Finite σ] [Nontrivial σ]
    (K : TetrahedralGluing σ) (w : K.EndPair) (hw : K.IsMaterial w) :
    AllPositionsRelated R K w := by
  refine hR.of_isSimpleVertex ?_ K w hw
  intro σ _ _ K w hw hs x y hx hy
  obtain ⟨α, L, tet, fr, _, hsphere, hL⟩ := exists_isLinkMap hw hs
  obtain ⟨c, rfl⟩ := hL.exists_position_eq hx
  obtain ⟨d, rfl⟩ := hL.exists_position_eq hy
  have hne : ∀ b : Fin 3, b ≠ b + 1 := by decide
  exact (isMarkRelation_linkRelated hR hP).allRelated hsphere ((c.1, c.2 + 1), c.2)
    ((d.1, d.2 + 1), d.2) (hne _) (hne _) hsphere hw hL

end TetrahedralGluing
