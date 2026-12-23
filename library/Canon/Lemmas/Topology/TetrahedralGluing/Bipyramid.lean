/-
The two sides of a 2–3 move as patches.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.PatchUnion

/-!
# The bipyramid of a 2–3 move

Two tetrahedra with a common face and three around an axis are patches with six ports, one for
each apex and each corner opposite a boundary face.  Gluings related by a 2–3 move in normal form
are exactly the two patches in one surrounding.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

/-- Two tetrahedra glued along their faces `3`; the port `(i, k)` is the face `k` of the
tetrahedron `i`. -/
def twoBipyramid : Patch (Fin 2) (Fin 2 × Fin 3) where
  partner
    | .inl (i, a) => if h : a = 3 then .inl (1 - i, 3)
        else .inr (i, a.castLT (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt)
          fun e => h (Fin.ext e)))
    | .inr (i, k) => .inl (i, k.castSucc)
  map
    | .inl (_, a) => swap a 3
    | .inr (_, k) => swap k.castSucc 3
  partner_partner := by decide +kernel
  partner_ne := by decide +kernel
  map_self := by decide +kernel
  map_partner := by decide +kernel
  isLeft_port _ := rfl

/-- Three tetrahedra around an axis, with the ports of the two tetrahedra they replace. -/
def threeBipyramid : Patch (Fin 3) (Fin 2 × Fin 3) where
  partner
    | .inl (k, a) => if h : a = 3 then .inr (1, k)
        else if a = k.castSucc then .inr (0, k)
        else .inl (a.castLT (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt)
          fun e => h (Fin.ext e)), k.castSucc)
    | .inr (i, k) => .inl (k, if i = 0 then k.castSucc else 3)
  map
    | .inl (k, a) => if a = 3 then 1 else if a = k.castSucc then swap a 3 else swap k.castSucc a
    | .inr (i, k) => if i = 0 then swap k.castSucc 3 else 1
  partner_partner := by decide +kernel
  partner_ne := by decide +kernel
  map_self := by decide +kernel
  map_partner := by decide +kernel
  isLeft_port _ := rfl

/-- The face at a port of the two tetrahedra. -/
theorem twoBipyramid_portFace (b : Fin 2 × Fin 3) :
    twoBipyramid.portFace b = (b.1, b.2.castSucc) := by
  revert b
  decide +kernel

/-- The face at a port of the three tetrahedra. -/
theorem threeBipyramid_portFace (b : Fin 2 × Fin 3) :
    threeBipyramid.portFace b = (b.2, if b.1 = 0 then b.2.castSucc else 3) := by
  revert b
  decide +kernel

/-- Corresponding faces on the boundary of the bipyramid. -/
theorem move23Face_embed {τ : Type} (x : τ × Fin 4 ⊕ Fin 2 × Fin 3) :
    move23Face (twoBipyramid.embed x).1 = ((threeBipyramid.embed x).1,
      (threeBipyramid.embed x).2 * (twoBipyramid.embed x).2⁻¹) := by
  rcases x with f | b
  · simp [embed, move23Face]
  · have key : ∀ i : Fin 2, ∀ k : Fin 3,
        (⟨(k.castSucc : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = k ∧
        (if i = 0 then (1 : Perm (Fin 4)) else swap k.castSucc 3) =
          threeBipyramid.map (.inr (i, k)) * (twoBipyramid.map (.inr (i, k)))⁻¹ := by
      decide +kernel
    obtain ⟨i, k⟩ := b
    obtain ⟨h1, h2⟩ := key i k
    simp only [embed, twoBipyramid_portFace, threeBipyramid_portFace, move23Face, ← h2, h1]
    split_ifs <;> rfl

/-- The bipyramid with two tetrahedra becomes the one with three by a 2–3 move. -/
theorem isMove23_bipyramid {τ : Type} (C : Context τ (Fin 2 × Fin 3)) :
    TetrahedralGluing.IsMove23 (twoBipyramid.assemble C) (threeBipyramid.assemble C) := by
  have h2 : twoBipyramid.partner (.inl (0, 3)) = .inl (1, 3) ∧
      twoBipyramid.map (.inl (0, 3)) = 1 := by decide +kernel
  have h3 : ∀ k l : Fin 3, k ≠ l →
      threeBipyramid.partner (.inl (k, l.castSucc)) = .inl (l, k.castSucc) ∧
        threeBipyramid.map (.inl (k, l.castSucc)) = swap k.castSucc l.castSucc := by
    decide +kernel
  refine ⟨(assemble_inner _ C h2.1).1, (assemble_inner _ C h2.1).2.trans h2.2, fun k l h =>
    ⟨(assemble_inner _ C (h3 k l h).1).1, (assemble_inner _ C (h3 k l h).1).2.trans (h3 k l h).2⟩,
    fun f hf => ?_⟩
  rcases hc : twoBipyramid.classify f with ⟨x, p⟩ | ⟨g, p⟩
  · obtain rfl : (twoBipyramid.embed x).1 = f :=
      congrArg Prod.fst (twoBipyramid.embed_of_classify hc)
    obtain ⟨e1, e2⟩ := twoBipyramid.assemble_embed C x
    obtain ⟨k1, k2⟩ := threeBipyramid.assemble_embed C x
    rw [e1, e2, move23Face_embed, move23Face_embed, k1, k2]
    exact ⟨rfl, by simp [mul_assoc]⟩
  · obtain ⟨t | i, a⟩ := f
    · simp [classify] at hc
    · have ha : twoBipyramid.partner (.inl (i, a)) = .inr (i, ⟨(a : ℕ) % 3, Nat.mod_lt _
          (by norm_num)⟩) := by
        have k : ∀ (i : Fin 2) (a : Fin 4), a ≠ 3 → twoBipyramid.partner (.inl (i, a)) =
            .inr (i, ⟨(a : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩) := by decide +kernel
        exact k i a (hf rfl)
      simp [classify, ha] at hc

end Patch

variable {τ : Type} {K : TetrahedralGluing (τ ⊕ Fin 2)}

/-- Two tetrahedra glued along their faces `3` by the identity form the bipyramid patch. -/
theorem exists_eq_twoBipyramid (h : K.partner (.inr 0, 3) = (.inr 1, 3))
    (h' : K.vertexMap (.inr 0, 3) = 1) :
    ∃ C : Context τ (Fin 2 × Fin 3), K = Patch.twoBipyramid.assemble C := by
  refine Patch.twoBipyramid.exists_eq_assemble K fun i g hi => ?_
  have key : ∀ i g, Patch.twoBipyramid.partner (.inl i) = .inl g →
      Patch.twoBipyramid.map (.inl i) = 1 ∧ (i = (0, 3) ∧ g = (1, 3) ∨ i = (1, 3) ∧ g = (0, 3)) := by
    decide +kernel
  obtain ⟨hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := key i g hi
  · exact ⟨h, h'.trans hm.symm⟩
  · exact ⟨by rw [← h, K.partner_partner],
      by rw [← h, K.vertexMap_partner, h', inv_one, hm]⟩

/-- A 2–3 move in normal form is the replacement of the one bipyramid patch by the other. -/
theorem IsMove23.exists_eq_bipyramid {L : TetrahedralGluing (τ ⊕ Fin 3)} (h : IsMove23 K L) :
    ∃ C : Context τ (Fin 2 × Fin 3),
      K = Patch.twoBipyramid.assemble C ∧ L = Patch.threeBipyramid.assemble C := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨C, rfl⟩ := exists_eq_twoBipyramid h1 h2
  refine ⟨C, rfl, Patch.threeBipyramid.eq_assemble C L (fun i g hi => ?_) fun x => ?_⟩
  · have key : ∀ i g, Patch.threeBipyramid.partner (.inl i) = .inl g →
        ∃ k l : Fin 3, k ≠ l ∧ i = (k, l.castSucc) ∧ g = (l, k.castSucc) ∧
          Patch.threeBipyramid.map (.inl i) = swap k.castSucc l.castSucc := by
      decide +kernel
    obtain ⟨k, l, hkl, rfl, rfl, hm⟩ := key i g hi
    exact ⟨(h3 k l hkl).1, (h3 k l hkl).2.trans hm.symm⟩
  · have hf : (Patch.twoBipyramid.embed x).1.1.isRight →
        (Patch.twoBipyramid.embed x).1.2 ≠ 3 := by
      rcases x with f | b
      · simp [Patch.embed]
      · intro _
        simp only [Patch.embed, Patch.twoBipyramid_portFace]
        exact Fin.castSucc_ne_last b.2
    obtain ⟨k1, k2⟩ := h4 _ hf
    obtain ⟨e1, e2⟩ := Patch.twoBipyramid.assemble_embed C x
    rw [e1, e2, Patch.move23Face_embed, Patch.move23Face_embed] at k2
    rw [e1, Patch.move23Face_embed, Patch.move23Face_embed] at k1
    exact ⟨k1, k2.trans (by simp [mul_assoc])⟩

end TetrahedralGluing
