/-
Chains of normal discs and chains of pieces.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateVectors
import Canon.Lemmas.ThreeDIndex.OneEfficient

/-!
# Chains of discs in the two descriptions of a normal surface

A closed normal surface of glued tetrahedra is a vector of numbers of discs, whose discs are named
by their types and positions.  In a gluing with the same face pairings the vector gives piece
coordinates, whose pieces are named in the same way.  Two discs share an arc exactly when the
pieces do, so the surface is connected in one description exactly when it is in the other.

## Main results

* `ComparisonTheorems.NormalEfficiency.piecesAdjacent_iff`: discs and pieces share the same arcs.
* `ComparisonTheorems.NormalEfficiency.isConnectedCoordinates_iff`: connectedness agrees.
-/

open TuraevViro TuraevViro.GluedTetrahedra

namespace ComparisonTheorems.NormalEfficiency

open _root_.NormalSurface (IsPieceArc pieceLayer arcNumber)

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The piece with the type and the number of a disc. -/
def pieceOf (d : NormalSurface.Disc T) : T.Tet × Fin 10 × ℕ :=
  (d.1, Sum.elim (fun a : Fin 4 => a.castLE (by norm_num))
    (fun j : Fin 3 => (j.natAdd 4).castLE (by norm_num)) d.2.1, d.2.2)

/-- Different discs are different pieces. -/
theorem pieceOf_injective : Function.Injective (pieceOf (T := T)) := by
  rintro ⟨t, k, i⟩ ⟨t', k', i'⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  obtain ⟨h, rfl⟩ := Prod.mk.inj h
  have key : Function.Injective (Sum.elim (fun a : Fin 4 => (a.castLE (by norm_num) : Fin 10))
      fun j : Fin 3 => (j.natAdd 4).castLE (by norm_num)) := by
    decide
  exact congrArg (fun k => (t, k, i)) (key h)

variable (N : T.NormalSurface)

/-- The discs of a normal surface are its pieces. -/
theorem lt_pieceCoordinates_iff (d : NormalSurface.Disc T) :
    (pieceOf d).2.2 < N.pieceCoordinates ((pieceOf d).1, (pieceOf d).2.1) ↔ N.HasDisc d := by
  obtain ⟨t, a | j, i⟩ := d
  · exact (N.pieceCoordinates_tri t a).symm ▸ Iff.rfl
  · exact (N.pieceCoordinates_quad t j).symm ▸ Iff.rfl

/-- Every piece of a normal surface is one of its discs. -/
theorem exists_pieceOf_eq {p : T.Tet × Fin 10 × ℕ} (hp : p.2.2 < N.pieceCoordinates (p.1, p.2.1)) :
    ∃ d, N.HasDisc d ∧ pieceOf d = p := by
  obtain ⟨t, k, i⟩ := p
  suffices ∃ d, pieceOf d = (t, k, i) by
    obtain ⟨d, hd⟩ := this
    exact ⟨d, (lt_pieceCoordinates_iff N d).1 (hd ▸ hp), hd⟩
  induction k using Fin.addCases (m := 7) (n := 3) with
  | left k =>
    induction k using Fin.addCases (m := 4) (n := 3) with
    | left a => exact ⟨(t, .inl a, i), rfl⟩
    | right j => exact ⟨(t, .inr j, i), rfl⟩
  | right o => exact absurd ((N.pieceCoordinates_octagon t o).symm ▸ hp) (Nat.not_lt_zero i)

/-- **The arcs at a corner of a face** belong to the same discs in both descriptions. -/
theorem getElem?_arcDiscs_eq_some_iff {t : T.Tet} {b c : Fin 4} (h : c ≠ b)
    (d : NormalSurface.Disc T) (i : ℕ) :
    (N.arcDiscs t b c)[i]? = some d ↔
      d.1 = t ∧ IsPieceArc N.pieceCoordinates (pieceOf d) b c i := by
  have hL : (N.arcDiscs t b c)[i]? = some d ↔
      i < N.tri t c + N.quad t (pairIndex c b) ∧ arcDisc N.tri N.quad t b c i = d := by
    rw [List.getElem?_eq_some_iff, ← N.length_arcDiscs t b c h]
    exact ⟨fun ⟨hi, he⟩ => ⟨hi, (N.getElem_arcDiscs t b c h i hi).symm.trans he⟩,
      fun ⟨hi, he⟩ => ⟨hi, (N.getElem_arcDiscs t b c h i hi).trans he⟩⟩
  have h3 : ∀ a b c : Fin 4, c ≠ b → (arcNumber (a.castLE (by norm_num)) b c = 1 ↔ c = a) := by
    decide
  have h4 : ∀ (q : Fin 3) (b c : Fin 4), c ≠ b →
      (arcNumber ((q.natAdd 4).castLE (by norm_num)) b c = 1 ↔ pairIndex c b = q) ∧
        (pairIndex c b = q → (c.val = 0 ∨ c.val = q.val + 1 ↔ c = 0 ∨ b = 0)) := by
    decide +kernel
  rw [hL, IsPieceArc, lt_pieceCoordinates_iff, arcDisc]
  obtain ⟨t', a | q, j⟩ := d
  · change _ ↔ t' = t ∧ j < N.tri t' a ∧ arcNumber (a.castLE (by norm_num)) b c = 1 ∧
      pieceLayer N.pieceCoordinates t' (a.castLE (by norm_num)) j c = i
    rw [h3 a b c h]
    constructor
    · rintro ⟨-, he⟩
      split_ifs at he with hi
      · simp only [Prod.mk.injEq, Sum.inl.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨rfl, hi, rfl, if_pos rfl⟩
      all_goals simp at he
    · rintro ⟨rfl, hj, rfl, hl⟩
      rw [pieceLayer, if_pos (by rfl)] at hl
      subst hl
      exact ⟨by omega, by rw [if_pos hj]⟩
  · change _ ↔ t' = t ∧ j < N.quad t' q ∧
      arcNumber ((q.natAdd 4).castLE (by norm_num)) b c = 1 ∧
        pieceLayer N.pieceCoordinates t' ((q.natAdd 4).castLE (by norm_num)) j c = i
    have hlayer : pairIndex c b = q → pieceLayer N.pieceCoordinates t'
        ((q.natAdd 4).castLE (by norm_num)) j c =
          if c = 0 ∨ b = 0 then N.tri t' c + j else N.tri t' c + (N.quad t' q - 1 - j) := by
      intro hq
      have h5 := (h4 q b c h).2 hq
      have h6 : (((q.natAdd 4).castLE (by norm_num) : Fin 10) : ℕ) = 4 + q := rfl
      rw [pieceLayer, if_neg (by omega), N.pieceCoordinates_tri, N.pieceCoordinates_quad, h6]
      by_cases h0 : c = 0 ∨ b = 0
      · rw [if_neg (by omega), if_pos h0]
      · rw [if_pos (by omega), if_neg h0]
    rw [(h4 q b c h).1]
    constructor
    · rintro ⟨hi, he⟩
      split_ifs at he with hi' h0
      · simp at he
      all_goals
        simp only [Prod.mk.injEq, Sum.inr.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        refine ⟨rfl, by omega, rfl, ?_⟩
        rw [hlayer rfl]
        simp only [h0, if_true, if_false]
        omega
    · rintro ⟨rfl, hj, rfl, hl⟩
      rw [hlayer rfl] at hl
      split_ifs at hl with h0
      all_goals
        refine ⟨by omega, ?_⟩
        rw [if_neg (by omega)]
        simp only [h0, if_true, if_false, Prod.mk.injEq, true_and]
        omega

/-- Two discs share an arc when they have arcs with one number on the two sides of a face. -/
theorem discLink_iff_isPieceArc (d d' : NormalSurface.Disc T) :
    N.DiscLink d d' ↔ ∃ f c i, c ≠ (T.side (f, false)).2 ∧
      (d.1 = (T.side (f, false)).1 ∧
        IsPieceArc N.pieceCoordinates (pieceOf d) (T.side (f, false)).2 c i) ∧
      (d'.1 = (T.side (f, true)).1 ∧
        IsPieceArc N.pieceCoordinates (pieceOf d') (T.side (f, true)).2 (T.perm f c) i) := by
  refine exists_congr fun f => exists_congr fun c => ?_
  rw [exists_and_left]
  refine and_congr_right fun hc => ?_
  have hc' : T.perm f c ≠ (T.side (f, true)).2 := T.perm_apex f ▸ (T.perm f).injective.ne hc
  rw [List.mem_iff_getElem?]
  refine exists_congr fun i => ?_
  rw [List.getElem?_zip_eq_some, getElem?_arcDiscs_eq_some_iff N hc,
    getElem?_arcDiscs_eq_some_iff N hc']

variable {g : TetrahedralGluing T.Tet}

/-- **Two pieces share an arc exactly when the discs do.** -/
theorem piecesAdjacent_iff (hg : T.HasSamePairings g) (d d' : NormalSurface.Disc T) :
    g.PiecesAdjacent N.pieceCoordinates (pieceOf d) (pieceOf d') ↔
      N.DiscLink d d' ∨ N.DiscLink d' d := by
  have hback : ∀ f, g.partner (T.side (f, true)) = T.side (f, false) ∧
      g.vertexMap (T.side (f, true)) = (T.perm f)⁻¹ := fun f => by
    rw [← (hg f).1, g.partner_partner, g.vertexMap_partner, (hg f).2]
    exact ⟨rfl, rfl⟩
  rw [discLink_iff_isPieceArc, discLink_iff_isPieceArc]
  constructor
  · rintro ⟨a, b, i, hab, hd, ht, hd'⟩
    obtain ⟨⟨f, s⟩, hf⟩ := T.side.surjective ((pieceOf d).1, a)
    rw [← hf] at ht hd'
    obtain ⟨hf₁, hf₂⟩ := Prod.ext_iff.1 hf
    cases s
    · rw [(hg f).1] at ht hd'
      rw [(hg f).2] at hd'
      exact Or.inl ⟨f, b, i, fun h => hab (hf₂.symm.trans h.symm), ⟨hf₁.symm, hf₂ ▸ hd⟩, ht, hd'⟩
    · rw [(hback f).1] at ht hd'
      rw [(hback f).2] at hd'
      refine Or.inr ⟨f, (T.perm f)⁻¹ b, i, fun h => hab ?_, ⟨ht, hd'⟩, hf₁.symm, ?_⟩
      · rw [Equiv.Perm.inv_eq_iff_eq, T.perm_apex] at h
        exact hf₂.symm.trans h.symm
      · rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        exact hf₂ ▸ hd
  · rintro (⟨f, c, i, hc, ⟨ht, hd⟩, ht', hd'⟩ | ⟨f, c, i, hc, ⟨ht, hd⟩, ht', hd'⟩)
    · have hf : ((pieceOf d).1, (T.side (f, false)).2) = T.side (f, false) := Prod.ext ht rfl
      refine ⟨_, c, i, hc.symm, hd, ?_, ?_⟩
      · rw [hf, (hg f).1]
        exact ht'
      · rw [hf, (hg f).1, (hg f).2]
        exact hd'
    · have hf : ((pieceOf d).1, (T.side (f, true)).2) = T.side (f, true) := Prod.ext ht' rfl
      refine ⟨_, T.perm f c, i, fun h => hc ?_, hd', ?_, ?_⟩
      · rw [← T.perm_apex f] at h
        exact ((T.perm f).injective h).symm
      · rw [hf, (hback f).1]
        exact ht
      · rw [hf, (hback f).1, (hback f).2, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        exact hd

/-- **A normal surface is connected exactly when its piece coordinates are.** -/
theorem isConnectedCoordinates_iff (hg : T.HasSamePairings g) :
    g.IsConnectedCoordinates N.pieceCoordinates ↔ N.IsConnected := by
  constructor
  · rintro ⟨⟨⟨t, k⟩, hp⟩, hall⟩
    obtain ⟨d₀, hd₀, -⟩ := exists_pieceOf_eq N (p := (t, k, 0)) hp
    refine ⟨⟨d₀, hd₀⟩, fun d d' hd hd' => ?_⟩
    have h := hall _ _ ((lt_pieceCoordinates_iff N d).2 hd) ((lt_pieceCoordinates_iff N d').2 hd')
    suffices ∀ q, Relation.ReflTransGen (g.PiecesAdjacent N.pieceCoordinates) (pieceOf d) q →
        ∃ e, pieceOf e = q ∧ Relation.EqvGen N.DiscLink d e by
      obtain ⟨e, he, hde⟩ := this _ h
      exact pieceOf_injective he ▸ hde
    intro q hq
    induction hq with
    | refl => exact ⟨d, rfl, .refl d⟩
    | tail _ hst ih =>
      obtain ⟨e, rfl, hde⟩ := ih
      obtain ⟨a, b, i, -, -, -, hq⟩ := id hst
      obtain ⟨e', -, rfl⟩ := exists_pieceOf_eq N hq.1
      refine ⟨e', rfl, hde.trans _ _ _ ?_⟩
      rcases (piecesAdjacent_iff N hg e e').1 hst with h | h
      · exact .rel _ _ h
      · exact .symm _ _ (.rel _ _ h)
  · rintro ⟨⟨d₀, hd₀⟩, hall⟩
    refine ⟨⟨_, Nat.zero_lt_of_lt ((lt_pieceCoordinates_iff N d₀).2 hd₀)⟩, fun p q hp hq => ?_⟩
    obtain ⟨d, hd, rfl⟩ := exists_pieceOf_eq N hp
    obtain ⟨d', hd', rfl⟩ := exists_pieceOf_eq N hq
    have h := hall d d' hd hd'
    clear hd hd' hp hq
    suffices Relation.ReflTransGen (g.PiecesAdjacent N.pieceCoordinates) (pieceOf d) (pieceOf d') ∧
        Relation.ReflTransGen (g.PiecesAdjacent N.pieceCoordinates) (pieceOf d') (pieceOf d) from
      this.1
    induction h with
    | rel d d' h => exact ⟨.single ((piecesAdjacent_iff N hg d d').2 (Or.inl h)),
        .single ((piecesAdjacent_iff N hg d' d).2 (Or.inr h))⟩
    | refl d => exact ⟨.refl, .refl⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩

end ComparisonTheorems.NormalEfficiency
