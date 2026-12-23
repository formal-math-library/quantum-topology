/-
Flips and merges of a link by 2–3 and 3–2 moves.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Link
import Canon.Lemmas.Topology.TriangleGluing.Flip
import Canon.Lemmas.Topology.TriangleGluing.Merge

/-!
# Moves at a vertex and its link

A 2–3 move at a face through a simple vertex flips its link, and a 3–2 move around an edge from it
merges three triangles of the link.  The oriented edges at the vertex follow the corners of the
link along the outer sides.
-/

open Equiv

namespace TetrahedralGluing

open Patch

variable {σ σ' ρ τ α : Type}

/-- A face off the shared one lies on the boundary of the bipyramid. -/
theorem exists_twoBipyramid_embed (f : (ρ ⊕ Fin 2) × Fin 4) (hf : f.1.isRight → f.2 ≠ 3) :
    ∃ z, (twoBipyramid.embed z).1 = f := by
  obtain ⟨t | i, a⟩ := f
  · exact ⟨.inl (t, a), rfl⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (show a ≠ Fin.last 3 from hf rfl)
    exact ⟨.inr (i, k), by simp [embed, twoBipyramid_portFace]⟩

/-- Different outer faces stay different after a 2–3 move. -/
theorem move23Face_inj {f g : (ρ ⊕ Fin 2) × Fin 4} (hf : f.1.isRight → f.2 ≠ 3)
    (hg : g.1.isRight → g.2 ≠ 3) (h : (move23Face f).1 = (move23Face g).1) : f = g := by
  obtain ⟨z, rfl⟩ := exists_twoBipyramid_embed f hf
  obtain ⟨z', rfl⟩ := exists_twoBipyramid_embed g hg
  rw [move23Face_embed, move23Face_embed] at h
  have := congrArg threeBipyramid.classify h
  rw [classify_embed, classify_embed] at this
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  rw [this.1]

variable (C : Context ρ (Fin 2 × Fin 3))

/-- The partner of an outer face of the two tetrahedra is outer. -/
theorem twoBipyramid_partner_outer {f : (ρ ⊕ Fin 2) × Fin 4} (hf : f.1.isRight → f.2 ≠ 3) :
    ((twoBipyramid.assemble C).partner f).1.isRight →
      ((twoBipyramid.assemble C).partner f).2 ≠ 3 := by
  intro hr ha
  obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hr
  have he : (twoBipyramid.assemble C).partner f = (.inr i, 3) := Prod.ext hi ha
  have h1 := (isMove23_bipyramid C).1
  have hshared : (twoBipyramid.assemble C).partner (.inr i, 3) = (.inr (1 - i), 3) := by
    fin_cases i
    · exact h1
    · exact (congrArg _ h1.symm).trans ((twoBipyramid.assemble C).partner_partner _)
  have := (twoBipyramid.assemble C).partner_partner f
  rw [he, hshared] at this
  exact hf (by rw [← this]; rfl) (by rw [← this])

/-- The class of a pair on an outer face after a 2–3 move. -/
theorem oldClass_endPair_move23Face {f : (ρ ⊕ Fin 2) × Fin 4} (hf : f.1.isRight → f.2 ≠ 3)
    {i j : Fin 4} (hi : f.2 ≠ i) (hj : f.2 ≠ j) :
    bipyramidReplacement.oldClass C ((twoBipyramid.assemble C).endPair (f.1, i, j)) =
      (threeBipyramid.assemble C).endPair
        ((move23Face f).1.1, (move23Face f).2 i, (move23Face f).2 j) := by
  obtain ⟨z, rfl⟩ := exists_twoBipyramid_embed f hf
  obtain ⟨i, rfl⟩ := (twoBipyramid.embed z).2.surjective i
  obtain ⟨j, rfl⟩ := (twoBipyramid.embed z).2.surjective j
  have hi' : portLabel z ≠ i := fun e => hi (by rw [← e, embed_label])
  have hj' : portLabel z ≠ j := fun e => hj (by rw [← e, embed_label])
  rw [move23Face_embed]
  simp only [Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
  exact bipyramidReplacement.fwdClass_embed C z hi' hj'

variable {C}

/-- A link may be read in a relabelled gluing. -/
theorem IsLinkMap.relabel {L : ClosedTriangleGluing α} {K : TetrahedralGluing σ} {w : K.EndPair}
    {tet : α → σ} {fr : α → Perm (Fin 4)} (h : IsLinkMap L K w tet fr) (e : σ ≃ σ')
    (π : σ → Perm (Fin 4)) :
    IsLinkMap L (K.relabel e π) (K.relabelEndPair e π w) (e ∘ tet) (fun t => π (tet t) * fr t) := by
  refine ⟨e.injective.comp h.injective, fun t => ?_, fun s i hi => ?_, fun t a => ?_,
    fun t a => ?_⟩
  · simp only [Function.comp_apply, Perm.mul_apply,
      cornerClass_relabel K e π (tet t, fr t 3), h.apex]
  · obtain ⟨s, rfl⟩ := e.surjective s
    obtain ⟨i, rfl⟩ := (π s).surjective i
    rw [cornerClass_relabel K e π (s, i), EmbeddingLike.apply_eq_iff_eq] at hi
    obtain ⟨t, rfl, rfl⟩ := h.only s i hi
    exact ⟨t, rfl, rfl⟩
  · simp [TetrahedralGluing.relabel, h.partner]
  · simp [TetrahedralGluing.relabel, h.partner, mul_assoc, h.map]

section Flip

variable {L : ClosedTriangleGluing (τ ⊕ Fin 2)} {w : (twoBipyramid.assemble C).EndPair} {t₀ : τ → ρ}
  {fr : τ ⊕ Fin 2 → Perm (Fin 4)}

/-- A face of the link map becomes the face of the flipped side. -/
theorem move23Face_flipTo (hfr : ∀ i, fr (.inr i) = swap 2 3) {s : (τ ⊕ Fin 2) × Fin 3}
    (hs : ClosedTriangleGluing.IsOuter s) :
    move23Face (Sum.map t₀ id s.1, fr s.1 s.2.castSucc) =
      ((Sum.map t₀ Fin.castSucc (ClosedTriangleGluing.flipTo s).1.1,
          fr (ClosedTriangleGluing.flipTo s).1.1 (ClosedTriangleGluing.flipTo s).1.2.castSucc),
        fr (ClosedTriangleGluing.flipTo s).1.1 * extendCorner (ClosedTriangleGluing.flipTo s).2 *
          (fr s.1)⁻¹) := by
  obtain ⟨t | i, a⟩ := s
  · rw [show ClosedTriangleGluing.flipTo ((Sum.inl t, a) : (τ ⊕ Fin 2) × Fin 3) = ((.inl t, a), 1)
      from rfl, show extendCorner 1 = 1 by decide +kernel]
    simp [move23Face]
  · have ha : a ≠ 2 := hs rfl
    have key : ∀ (i : Fin 2) (a : Fin 3), a ≠ 2 →
        (swap (2 : Fin 4) 3) a.castSucc = a.castSucc ∧
        (⟨((swap (2 : Fin 4) 3) a.castSucc : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) =
          Fin.castSucc ((![0, 1, 0] : Fin 3 → Fin 2) a) ∧
        (if i = 0 then (((swap (2 : Fin 4) 3) a.castSucc), (1 : Perm (Fin 4)))
          else (3, swap ((swap (2 : Fin 4) 3) a.castSucc) 3)) =
          ((swap (2 : Fin 4) 3) ((![a, 2] : Fin 2 → Fin 3) i).castSucc,
            swap (2 : Fin 4) 3 * extendCorner ((![1, swap a 2] : Fin 2 → Perm (Fin 3)) i) *
              (swap (2 : Fin 4) 3)⁻¹) := by
      decide +kernel
    obtain ⟨-, k1, k2⟩ := key i a ha
    simp only [ClosedTriangleGluing.flipTo, hfr, Sum.map_inr, id_eq, move23Face]
    rw [← k1]
    split_ifs with hi <;> simp only [hi, if_true, if_false, Prod.mk.injEq] at k2 ⊢ <;>
      exact ⟨⟨trivial, k2.1⟩, k2.2⟩

/-- A 2–3 move at a face through the vertex flips the link. -/
theorem IsLinkMap.flip (hL : IsLinkMap L (twoBipyramid.assemble C) w (Sum.map t₀ id) fr)
    (hfr : ∀ i, fr (.inr i) = swap 2 3) (hc : L.CanFlip) :
    IsLinkMap hc.flip (threeBipyramid.assemble C) (bipyramidReplacement.oldClass C w)
      (Sum.map t₀ Fin.castSucc) fr := by
  have hinj := bipyramidReplacement.oldClass_injective C rfl
  have ht₀ : Function.Injective t₀ := fun a b h => Sum.inl_injective
    (hL.injective (a₁ := .inl a) (a₂ := .inl b) (by simp [h]))
  have outer : ∀ {s : (τ ⊕ Fin 2) × Fin 3}, ClosedTriangleGluing.IsOuter s →
      (Sum.map t₀ id s.1).isRight → fr s.1 s.2.castSucc ≠ 3 := by
    rintro ⟨t | i, a⟩ hs hr
    · simp at hr
    · have key : ∀ a : Fin 3, a ≠ 2 → swap (2 : Fin 4) 3 a.castSucc ≠ 3 := by decide
      simpa only [hfr] using key a (hs rfl)
  obtain ⟨m1, -, m3, m4⟩ := isMove23_bipyramid C
  refine ⟨(ht₀.sumMap (Fin.castSucc_injective 2)), fun t => ?_, fun s c hsc => ?_,
    fun t a => ?_, fun t a => ?_⟩
  · rcases t with t | i
    · exact congrArg (bipyramidReplacement.oldClass C) (hL.apex (.inl t))
    · have key : ∀ i : Fin 2,
          bipyramidTally.label (i.castSucc, swap (2 : Fin 4) 3 3) = some (0, 2) := by
        decide +kernel
      rw [Sum.map_inr, hfr, cornerClass_label C bipyramidTally (_, _) (key i), ← hL.apex (.inr 0),
        hfr]
      simp
  · rcases s with s | k
    · obtain ⟨t | i, ht, h3⟩ := hL.only (.inl s) c (hinj hsc)
      · exact ⟨.inl t, by simpa using ht, h3⟩
      · simp at ht
    · have key : ∀ (k : Fin 3) (c : Fin 4), ∃ r, bipyramidTally.label (k, c) = some r ∧
          (r.2 = 2 → c = 2 ∧ k ≠ 2) := by
        decide +kernel
      obtain ⟨r, hr, hr2⟩ := key k c
      rw [cornerClass_label C bipyramidTally (k, c) hr] at hsc
      obtain ⟨t | i, ht, h3⟩ := hL.only (.inr r.1) r.2 (hinj hsc)
      · simp at ht
      · rw [hfr, swap_apply_right] at h3
        obtain ⟨rfl, hk⟩ := hr2 h3.symm
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (show k ≠ Fin.last 2 from hk)
        exact ⟨.inr j, rfl, by rw [hfr, swap_apply_right]⟩
  all_goals
    by_cases hn : ClosedTriangleGluing.IsNewOuter ((t, a) : (τ ⊕ Fin 2) × Fin 3)
  · obtain ⟨hs, hto, -⟩ := ClosedTriangleGluing.flipTo_flipBack hn
    set s := (ClosedTriangleGluing.flipBack (t, a)).1 with hs'
    have e1 : (ClosedTriangleGluing.flipTo s).1 = (t, a) := congrArg Prod.fst hto
    obtain ⟨f1, -⟩ := hc.flip_flipTo hs
    rw [e1] at f1
    have hm := (m4 (Sum.map t₀ id s.1, fr s.1 s.2.castSucc) (outer hs)).1
    rw [hL.partner, move23Face_flipTo hfr hs, move23Face_flipTo hfr (hc.isOuter_partner hs),
      e1] at hm
    rw [f1]
    exact hm
  · obtain ⟨d1, -, d3, -⟩ := hc.flip_diagonal
    obtain u | i := t
    · exact absurd trivial hn
    · have ha : a = (![1, 0] : Fin 2 → Fin 3) i := not_not.1 hn
      have key : swap (2 : Fin 4) 3 (Fin.castSucc 1) = (1 : Fin 3).castSucc ∧
          swap (2 : Fin 4) 3 (Fin.castSucc 0) = (0 : Fin 3).castSucc := by decide
      subst ha
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · change (threeBipyramid.assemble C).partner (.inr 0, fr (.inr 0) (Fin.castSucc 1)) = _
        rw [show hc.flip.partner (.inr 0, (![1, 0] : Fin 2 → Fin 3) 0) = _ from d1,
          hfr, key.1]
        simp only [Sum.map_inr, hfr, key.2]
        exact (m3 0 1 (by decide)).1
      · change (threeBipyramid.assemble C).partner (.inr 1, fr (.inr 1) (Fin.castSucc 0)) = _
        rw [show hc.flip.partner (.inr 1, (![1, 0] : Fin 2 → Fin 3) 1) = _ from d3,
          hfr, key.2]
        simp only [Sum.map_inr, hfr, key.1]
        exact (m3 1 0 (by decide)).1
  · obtain ⟨hs, hto, -⟩ := ClosedTriangleGluing.flipTo_flipBack hn
    set s := (ClosedTriangleGluing.flipBack (t, a)).1 with hs'
    have e1 : (ClosedTriangleGluing.flipTo s).1 = (t, a) := congrArg Prod.fst hto
    obtain ⟨f1, f2⟩ := hc.flip_flipTo hs
    rw [e1] at f1 f2
    have hm := (m4 (Sum.map t₀ id s.1, fr s.1 s.2.castSucc) (outer hs)).2
    rw [hL.partner, move23Face_flipTo hfr hs, move23Face_flipTo hfr (hc.isOuter_partner hs),
      e1] at hm
    rw [f1, f2, hm]
    simp only [extendCorner_mul, extendCorner_inv, mul_assoc, mul_inv_rev, inv_inv,
      inv_mul_cancel, mul_one]
    rw [← mul_assoc ((twoBipyramid.assemble C).vertexMap _), hL.map]
    simp [mul_assoc]
  · obtain ⟨d1, d2, d3, d4⟩ := hc.flip_diagonal
    obtain u | i := t
    · exact absurd trivial hn
    · have ha : a = (![1, 0] : Fin 2 → Fin 3) i := not_not.1 hn
      have key : swap (2 : Fin 4) 3 (Fin.castSucc 1) = (1 : Fin 3).castSucc ∧
          swap (2 : Fin 4) 3 (Fin.castSucc 0) = (0 : Fin 3).castSucc ∧
          swap (0 : Fin 3).castSucc (1 : Fin 3).castSucc * swap (2 : Fin 4) 3 =
            swap 2 3 * extendCorner (swap 0 1) ∧
          swap (1 : Fin 3).castSucc (0 : Fin 3).castSucc * swap (2 : Fin 4) 3 =
            swap 2 3 * extendCorner (swap 0 1) := by
        decide +kernel
      subst ha
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · change (threeBipyramid.assemble C).vertexMap (.inr 0, fr (.inr 0) (Fin.castSucc 1)) *
          fr (.inr 0) = _
        rw [show hc.flip.partner (.inr 0, (![1, 0] : Fin 2 → Fin 3) 0) = _ from d1,
          show hc.flip.map (.inr 0, (![1, 0] : Fin 2 → Fin 3) 0) = _ from d2]
        simp only [hfr, key.1]
        rw [show (threeBipyramid.assemble C).vertexMap (.inr 0, (1 : Fin 3).castSucc) = _ from
          (m3 0 1 (by decide)).2]
        exact key.2.2.1
      · change (threeBipyramid.assemble C).vertexMap (.inr 1, fr (.inr 1) (Fin.castSucc 0)) *
          fr (.inr 1) = _
        rw [show hc.flip.partner (.inr 1, (![1, 0] : Fin 2 → Fin 3) 1) = _ from d3,
          show hc.flip.map (.inr 1, (![1, 0] : Fin 2 → Fin 3) 1) = _ from d4]
        simp only [hfr, key.2.1]
        rw [show (threeBipyramid.assemble C).vertexMap (.inr 1, (0 : Fin 3).castSucc) = _ from
          (m3 1 0 (by decide)).2]
        exact key.2.2.2

/-- The edge of an end of an outer side follows the flip. -/
theorem IsLinkMap.oldClass_position_flip
    (hfr : ∀ i, fr (.inr i) = swap 2 3) {m : ClosedTriangleGluing.Mark (τ ⊕ Fin 2)}
    (hs : ClosedTriangleGluing.IsOuter m.1) (hm : m.Valid) :
    bipyramidReplacement.oldClass C ((twoBipyramid.assemble C).endPair
        (IsLinkMap.position (Sum.map t₀ id) fr (m.1.1, m.2))) =
      (threeBipyramid.assemble C).endPair (IsLinkMap.position (Sum.map t₀ Fin.castSucc) fr
        ((ClosedTriangleGluing.moveMark m).1.1, (ClosedTriangleGluing.moveMark m).2)) := by
  obtain ⟨⟨t, a⟩, b⟩ := m
  have hout : (Sum.map t₀ id t : ρ ⊕ Fin 2).isRight → fr t a.castSucc ≠ 3 := by
    rcases t with u | i
    · simp
    · have key : ∀ a : Fin 3, a ≠ 2 → swap (2 : Fin 4) 3 a.castSucc ≠ 3 := by decide
      intro _
      simpa only [hfr] using key a (hs rfl)
  have h := oldClass_endPair_move23Face C (f := (Sum.map t₀ id t, fr t a.castSucc)) hout
    (i := fr t 3) (j := fr t b.castSucc) ((fr t).injective.ne (Fin.castSucc_ne_last a))
    ((fr t).injective.ne ((Fin.castSucc_injective 3).ne (Ne.symm hm)))
  rw [move23Face_flipTo hfr hs] at h
  simp only [IsLinkMap.position, ClosedTriangleGluing.moveMark]
  rw [h]
  simp

end Flip

section Merge

variable {L : ClosedTriangleGluing (τ ⊕ Fin 3)} {t₀ : τ → ρ} {fr : τ ⊕ Fin 3 → Perm (Fin 4)}

/-- The frames after merging. -/
def mergedFrame (fr : τ ⊕ Fin 3 → Perm (Fin 4)) : τ ⊕ Unit → Perm (Fin 4) :=
  Sum.elim (fun t => fr (.inl t)) fun _ => 1

/-- The tetrahedra after merging. -/
def mergedTetrahedron (t₀ : τ → ρ) : τ ⊕ Unit → ρ ⊕ Fin 2 :=
  Sum.map t₀ fun _ => 0

/-- A face of the merged link map becomes the face of the side it was. -/
theorem move23Face_sideUp (hfr : ∀ k, fr (.inr k) = 1) (s : (τ ⊕ Unit) × Fin 3) :
    move23Face (mergedTetrahedron t₀ s.1, mergedFrame fr s.1 s.2.castSucc) =
      ((Sum.map t₀ id (ClosedTriangleGluing.sideUp s).1,
          fr (ClosedTriangleGluing.sideUp s).1 (ClosedTriangleGluing.sideUp s).2.castSucc),
        fr (ClosedTriangleGluing.sideUp s).1 * (mergedFrame fr s.1)⁻¹) := by
  obtain ⟨t | u, a⟩ := s
  · simp [move23Face, mergedTetrahedron, mergedFrame, ClosedTriangleGluing.sideUp]
  · simp [move23Face, mergedTetrahedron, mergedFrame, ClosedTriangleGluing.sideUp, hfr,
      Nat.mod_eq_of_lt a.isLt]

/-- A 3–2 move around an edge from the vertex merges three triangles of the link. -/
theorem IsLinkMap.merge {v : (twoBipyramid.assemble C).EndPair}
    (hL : IsLinkMap L (threeBipyramid.assemble C) (bipyramidReplacement.oldClass C v)
      (Sum.map t₀ id) fr)
    (hfr : ∀ k, fr (.inr k) = 1) (hc : L.CanMerge) :
    IsLinkMap hc.merge (twoBipyramid.assemble C) v (mergedTetrahedron t₀) (mergedFrame fr) := by
  have hinj := bipyramidReplacement.oldClass_injective C rfl
  have ht₀ : Function.Injective t₀ := fun a b h => Sum.inl_injective
    (hL.injective (a₁ := .inl a) (a₂ := .inl b) (by simp [h]))
  obtain ⟨-, -, -, m4⟩ := isMove23_bipyramid C
  have outer : ∀ s : (τ ⊕ Unit) × Fin 3,
      (mergedTetrahedron t₀ s.1).isRight → mergedFrame fr s.1 s.2.castSucc ≠ 3 := by
    rintro ⟨t | u, a⟩ hr
    · simp [mergedTetrahedron] at hr
    · exact Fin.castSucc_ne_last a
  have down : ∀ s, (twoBipyramid.assemble C).partner
      (mergedTetrahedron t₀ s.1, mergedFrame fr s.1 s.2.castSucc) =
        (mergedTetrahedron t₀ (hc.merge.partner s).1,
          mergedFrame fr (hc.merge.partner s).1 (hc.merge.partner s).2.castSucc) := by
    intro s
    refine move23Face_inj (twoBipyramid_partner_outer C (outer s)) (outer _) ?_
    rw [← (m4 _ (outer s)).1, move23Face_sideUp hfr, hL.partner, move23Face_sideUp hfr]
    have := (ClosedTriangleGluing.sideUp_sideDown
      (hc.isRim_partner (ClosedTriangleGluing.isRim_sideUp s))).1
    rw [show hc.merge.partner s = ClosedTriangleGluing.sideDown (L.partner 
        (ClosedTriangleGluing.sideUp s))
      from rfl, this]
  refine ⟨(ht₀.sumMap (fun _ _ _ => Subsingleton.elim _ _)), fun t => ?_, fun s c hsc => ?_,
    fun t a => down (t, a), fun t a => ?_⟩
  · refine hinj ?_
    rcases t with t | u
    · exact hL.apex (.inl t)
    · have := hL.apex (.inr 0)
      rw [hfr] at this
      exact ((cornerClass_carry C (.inr 0, 3, 3)).1.symm).trans this
  · have h' := congrArg (bipyramidReplacement.oldClass C) hsc
    rw [← (cornerClass_carry C (s, c, c)).1] at h'
    rcases s with s | i
    · obtain ⟨t | k, ht, h3⟩ := hL.only _ _ h'
      · refine ⟨.inl t, ?_, h3⟩
        have : (Sum.inl (t₀ t) : ρ ⊕ Fin 3) = .inl s := ht
        simp [mergedTetrahedron, Sum.inl_injective this]
      · simp [Patch.Replacement.carry] at ht
    · obtain ⟨t | k, ht, h3⟩ := hL.only _ _ h'
      · simp [Patch.Replacement.carry] at ht
      · simp only [hfr, Perm.one_apply, Patch.Replacement.carry] at h3
        have key : ∀ (i : Fin 2) (c : Fin 4),
            (bipyramidReplacement.fwd (i, c, c)).2.1 = 3 → i = 0 ∧ c = 3 := by
          decide +kernel
        obtain ⟨rfl, rfl⟩ := key i c h3.symm
        exact ⟨.inr (), rfl, rfl⟩
  · have h := (m4 (mergedTetrahedron t₀ t, mergedFrame fr t a.castSucc) (outer (t, a))).2
    rw [move23Face_sideUp hfr (t, a), down (t, a), move23Face_sideUp hfr] at h
    have hm := hL.map (ClosedTriangleGluing.sideUp (t, a)).1 (ClosedTriangleGluing.sideUp (t, a)).2
    rw [h] at hm
    have hu := (ClosedTriangleGluing.sideUp_sideDown
      (hc.isRim_partner (ClosedTriangleGluing.isRim_sideUp (t, a)))).1
    rw [show hc.merge.partner (t, a) =
      ClosedTriangleGluing.sideDown (L.partner (ClosedTriangleGluing.sideUp (t, a))) from
        rfl] at hm ⊢
    rw [hu] at hm
    simp only [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel, mul_one, mul_right_inj] at hm
    rw [inv_mul_eq_iff_eq_mul] at hm
    exact hm

/-- The edge of an end of a rim side follows the merge. -/
theorem IsLinkMap.oldClass_position_merge (hfr : ∀ k, fr (.inr k) = 1)
    {m : ClosedTriangleGluing.Mark (τ ⊕ Fin 3)} (hs : ClosedTriangleGluing.IsRim m.1)
    (hm : m.Valid) :
    bipyramidReplacement.oldClass C ((twoBipyramid.assemble C).endPair
        (IsLinkMap.position (mergedTetrahedron t₀) (mergedFrame fr)
          ((ClosedTriangleGluing.sideDown m.1).1, m.2))) =
      (threeBipyramid.assemble C).endPair
        (IsLinkMap.position (Sum.map t₀ id) fr (m.1.1, m.2)) := by
  obtain ⟨s, b⟩ := m
  obtain ⟨hu, hu2⟩ := ClosedTriangleGluing.sideUp_sideDown hs
  have hout : (mergedTetrahedron t₀ (ClosedTriangleGluing.sideDown s).1).isRight →
      mergedFrame fr (ClosedTriangleGluing.sideDown s).1
        (ClosedTriangleGluing.sideDown s).2.castSucc ≠ 3 := by
    obtain ⟨t | k, a⟩ := s
    · simp [mergedTetrahedron, ClosedTriangleGluing.sideDown]
    · exact fun _ => Fin.castSucc_ne_last a
  have h := oldClass_endPair_move23Face C
    (f := (mergedTetrahedron t₀ (ClosedTriangleGluing.sideDown s).1,
      mergedFrame fr (ClosedTriangleGluing.sideDown s).1
        (ClosedTriangleGluing.sideDown s).2.castSucc)) hout
    (i := mergedFrame fr (ClosedTriangleGluing.sideDown s).1 3)
    (j := mergedFrame fr (ClosedTriangleGluing.sideDown s).1 b.castSucc)
    ((mergedFrame fr _).injective.ne (Fin.castSucc_ne_last _))
    ((mergedFrame fr _).injective.ne ((Fin.castSucc_injective 3).ne (hu2 ▸ Ne.symm hm)))
  rw [move23Face_sideUp hfr, hu] at h
  simp only [IsLinkMap.position]
  rw [h]
  simp

end Merge

end TetrahedralGluing
