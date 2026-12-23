import Canon.Lemmas.Links3.Proofs.Manifold3.TorusEndedManifold
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Split
import Canon.Published3.Manifold3.TorusSplitting

/-!
# Splittings along tori

The splittings of the proofs ask that every piece is embedded and that the parts of the pieces below
their ends, together with the middle tori, fill the part of the manifold below its ends without
overlap.  The official ones say at once which points of the pieces coincide in the manifold.

## Main results

* `Published3.Links.TorusSplits.equiv`: the splittings of the proofs are the official ones, with
  numbered tori, whose pieces are embedded.
* `Published3.Links.TorusSplits.cutEquiv`: so are the cuts of a manifold without ends, once the two
  sides of every torus are identified.
-/

noncomputable section

namespace Published3.Links.TorusSplits

open SeibergWitten.TorsionSide TorusEndedManifold Function Set
open scoped Manifold ContDiff

variable {E : TorusManifold} {κ : Type} {Q : κ → TorusManifold}

/-- The point `p` on the end `e` of a piece, in the union of the pieces. -/
abbrev onEnd (Q : κ → TorusManifold) (e : Σ b, Fin (Q b).numEnds) (p : Torus × ℝ) :
    Σ b, (Q b).carrier :=
  ⟨e.1, (Q e.1).torusEnd e.2 p⟩

/-- A point on an end of a piece determines the end and its coordinates. -/
theorem onEnd_inj {e e' : Σ b, Fin (Q b).numEnds} {p p' : Torus × ℝ}
    (h : onEnd Q e p = onEnd Q e' p') : e = e' ∧ p = p' := by
  obtain ⟨b, i⟩ := e
  obtain ⟨b', i'⟩ := e'
  obtain rfl : b = b' := congrArg Sigma.fst h
  obtain ⟨rfl, rfl⟩ := (Q b).torusEnd_inj (eq_of_heq (Sigma.ext_iff.1 h).2)
  exact ⟨rfl, rfl⟩

/-- Every point of the pieces is below the ends or on the closed outer half of one. -/
theorem mem_inner_or (x : Σ b, (Q b).carrier) :
    x.2 ∈ (Q x.1).inner ∨ ∃ e p, 0 ≤ p.2 ∧ x = onEnd Q e p := by
  obtain h | ⟨i, p, hp, h⟩ := (Q x.1).mem_inner_or x.2
  · exact Or.inl h
  · exact Or.inr ⟨⟨x.1, i⟩, p, hp, Sigma.ext rfl (heq_of_eq h.symm)⟩

/-- Two points of the pieces are partners if they correspond to each other on the two sides of a
torus. -/
def Partner {n m : ℕ} (side : (Fin n × Bool) ⊕ Fin m ≃ Σ b, Fin (Q b).numEnds)
    (g : Fin n → Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus)
    (x y : Σ b, (Q b).carrier) : Prop :=
  ∃ s q t, s(x, y) = s(onEnd Q (side (.inl (s, false))) (q, t),
    onEnd Q (side (.inl (s, true))) (g s q, -t))

variable {n m : ℕ} {side : (Fin n × Bool) ⊕ Fin m ≃ Σ b, Fin (Q b).numEnds}
  {g : Fin n → Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus} {x y z : Σ b, (Q b).carrier}

/-- Being partners is symmetric. -/
theorem Partner.symm (h : Partner side g x y) : Partner side g y x := by
  obtain ⟨s, q, t, h⟩ := h
  exact ⟨s, q, t, Sym2.eq_swap.trans h⟩

/-- A point has at most one partner. -/
theorem Partner.eq (h : Partner side g x z) (h' : Partner side g z y) : x = y := by
  obtain ⟨s, q, t, h⟩ := h
  obtain ⟨s', q', t', h'⟩ := h'
  rw [Sym2.eq_iff] at h h'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
    obtain ⟨hs, hp⟩ := onEnd_inj h' <;>
    have hs := Sum.inl_injective (side.injective hs) <;>
    simp only [Prod.mk.injEq, neg_inj, reduceCtorEq, and_true, and_false] at hs hp
  · obtain rfl := hs
    obtain ⟨hq, rfl⟩ := hp
    rw [(g s).injective hq]
  · obtain rfl := hs
    obtain ⟨rfl, rfl⟩ := hp
    rfl

/-- Partners lie on the two sides of one torus, at opposite heights. -/
theorem Partner.exists_sides (h : Partner side g x y) : ∃ s c p p', p'.2 = -p.2 ∧
    x = onEnd Q (side (.inl (s, c))) p ∧ y = onEnd Q (side (.inl (s, !c))) p' := by
  obtain ⟨s, q, t, h⟩ := h
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨s, false, (q, t), (g s q, -t), rfl, rfl, rfl⟩
  · exact ⟨s, true, (g s q, -t), (q, t), (neg_neg t).symm, rfl, rfl⟩

section Split

variable (S : TorusSplit E Q)

/-- Partners are the same point of the manifold. -/
theorem incl_eq_of_partner {x y : Σ b, (Q b).carrier} (h : Partner S.side S.seamMap x y) :
    S.incl x.1 x.2 = S.incl y.1 y.2 := by
  obtain ⟨k, q, t, h⟩ := h
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact S.incl_seam k q t
  · exact (S.incl_seam k q t).symm

/-- The points of the pieces which represent every point of the manifold once: those below the ends,
those on the outer halves of the ends of the manifold, and those of the middle tori on their first
side. -/
def Normal (x : Σ b, (Q b).carrier) : Prop :=
  x.2 ∈ (Q x.1).inner ∨ (∃ i p, 0 ≤ p.2 ∧ x = onEnd Q (S.side (.inr i)) p) ∨
    ∃ k p, p.2 = 0 ∧ x = onEnd Q (S.side (.inl (k, false))) p

/-- Every point of the pieces is such a point or has one as its partner. -/
theorem exists_normal (x : Σ b, (Q b).carrier) :
    ∃ y, Normal S y ∧ (x = y ∨ Partner S.side S.seamMap x y) := by
  obtain h | ⟨e, ⟨q, t⟩, ht, rfl⟩ := mem_inner_or x
  · exact ⟨x, Or.inl h, Or.inl rfl⟩
  obtain ⟨⟨k, c⟩ | i, rfl⟩ := S.side.surjective e
  · have hp : Partner S.side S.seamMap (onEnd Q (S.side (.inl (k, false))) (q, t))
        (onEnd Q (S.side (.inl (k, true))) (S.seamMap k q, -t)) := ⟨k, q, t, rfl⟩
    have hp' : Partner S.side S.seamMap (onEnd Q (S.side (.inl (k, true))) (q, t))
        (onEnd Q (S.side (.inl (k, false))) ((S.seamMap k).symm q, -t)) :=
      ⟨k, (S.seamMap k).symm q, -t, by
        rw [neg_neg, Diffeomorph.apply_symm_apply]
        exact Sym2.eq_swap⟩
    rcases ht.eq_or_lt with rfl | ht
    · cases c
      · exact ⟨_, Or.inr (Or.inr ⟨k, _, rfl, rfl⟩), Or.inl rfl⟩
      · exact ⟨_, Or.inr (Or.inr ⟨k, _, neg_zero, rfl⟩), Or.inr hp'⟩
    · cases c
      · exact ⟨_, Or.inl (((Q _).torusEnd_mem_inner_iff _ _).2 (neg_neg_of_pos ht)), Or.inr hp⟩
      · exact ⟨_, Or.inl (((Q _).torusEnd_mem_inner_iff _ _).2 (neg_neg_of_pos ht)), Or.inr hp'⟩
  · exact ⟨_, Or.inr (Or.inl ⟨i, _, ht, rfl⟩), Or.inl rfl⟩

/-- These points represent different points of the manifold. -/
theorem eq_of_normal {x y : Σ b, (Q b).carrier} (hx : Normal S x) (hy : Normal S y)
    (h : S.incl x.1 x.2 = S.incl y.1 y.2) : x = y := by
  have hout : ∀ i (p : Torus × ℝ), 0 ≤ p.2 →
      S.incl (S.side (.inr i)).1 ((Q _).torusEnd (S.side (.inr i)).2 p) ∉ E.inner := by
    intro i p hp
    rw [S.incl_outer, E.torusEnd_mem_inner_iff]
    exact not_lt.2 hp
  have hinj : ∀ {b} {z w : (Q b).carrier}, S.incl b z = S.incl b w → z = w :=
    fun h => (S.isOpenEmbedding_incl _).injective h
  rcases hx with hx | ⟨i, p, hp, rfl⟩ | ⟨k, p, hp, rfl⟩ <;>
    rcases hy with hy | ⟨j, q, hq, rfl⟩ | ⟨l, q, hq, rfl⟩
  · obtain ⟨b, z⟩ := x
    obtain ⟨c, w⟩ := y
    obtain rfl := S.eq_of_incl_eq b c z hx w hy h
    exact congrArg (Sigma.mk b) (hinj h)
  · exact absurd (h ▸ S.incl_mem_inner _ _ hx) (hout j q hq)
  · exact absurd h (S.incl_ne_middle _ _ hx l q hq)
  · exact absurd (h ▸ S.incl_mem_inner _ _ hy) (hout i p hp)
  · rw [S.incl_outer, S.incl_outer] at h
    obtain ⟨rfl, rfl⟩ := E.torusEnd_inj h
    rfl
  · exact absurd (h ▸ S.middle_mem_inner l q hq) (hout i p hp)
  · exact absurd h.symm (S.incl_ne_middle _ _ hy k p hp)
  · exact absurd (h ▸ S.middle_mem_inner k p hp) (hout j q hq)
  · obtain rfl := S.eq_of_middle_eq k l p q hp hq h
    exact congrArg (Sigma.mk _) (hinj h)

/-- Two points of the pieces coincide in the manifold exactly if they are equal or partners. -/
theorem incl_eq_incl_iff (x y : Σ b, (Q b).carrier) :
    S.incl x.1 x.2 = S.incl y.1 y.2 ↔ x = y ∨ Partner S.side S.seamMap x y := by
  constructor
  · intro h
    obtain ⟨x', hx', hx⟩ := exists_normal S x
    obtain ⟨y', hy', hy⟩ := exists_normal S y
    have hx₁ : S.incl x.1 x.2 = S.incl x'.1 x'.2 := hx.elim (fun e => by rw [e])
      (incl_eq_of_partner S)
    have hy₁ : S.incl y.1 y.2 = S.incl y'.1 y'.2 := hy.elim (fun e => by rw [e])
      (incl_eq_of_partner S)
    obtain rfl := eq_of_normal S hx' hy' (hx₁.symm.trans (h.trans hy₁))
    rcases hx with rfl | hx
    · exact hy.imp Eq.symm Partner.symm
    · rcases hy with rfl | hy
      · exact Or.inr hx
      · exact Or.inl (hx.eq hy.symm)
  · rintro (rfl | h)
    · rfl
    · exact incl_eq_of_partner S h

/-- The pieces cover the manifold. -/
theorem exists_incl_eq (x : E.carrier) : ∃ y : Σ b, (Q b).carrier, S.incl y.1 y.2 = x := by
  obtain h | ⟨i, p, -, rfl⟩ := E.mem_inner_or x
  · obtain ⟨b, z, -, rfl⟩ | ⟨k, p, -, rfl⟩ := S.cover x h
    · exact ⟨⟨b, z⟩, rfl⟩
    · exact ⟨onEnd Q _ p, rfl⟩
  · exact ⟨onEnd Q _ p, S.incl_outer i p⟩

end Split

section Official

variable (T : TorusSplitting (TorusEnds.equiv E).2 (Fin n) fun b => (TorusEnds.equiv (Q b)).2)

/-- Points of the pieces which coincide in the manifold are equal or partners. -/
theorem eq_or_partner {x y : Σ b, (Q b).carrier} (h : T.incl x = T.incl y) :
    x = y ∨ Partner T.side T.gluing x y :=
  (T.incl_eq_incl_iff x y).1 h

/-- A point of the pieces lies below the ends of the manifold, unless it is on the outer half of one
of them. -/
theorem incl_mem_inner {x : Σ b, (Q b).carrier}
    (hx : ∀ i p, x = onEnd Q (T.side (.inr i)) p → p.2 < 0) : T.incl x ∈ E.inner := by
  refine (E.mem_inner_or _).resolve_right fun ⟨i, p, hp, h⟩ => ?_
  obtain rfl | h := eq_or_partner T ((T.incl_end i p).trans h)
  · exact not_lt.2 hp (hx i p rfl)
  · obtain ⟨s, c, q, q', -, h, -⟩ := h.exists_sides
    exact Sum.inr_ne_inl (T.side.injective (onEnd_inj h).1)

/-- The coordinate of a point below the ends of its piece is negative on every end. -/
theorem neg_of_mem_inner {x : Σ b, (Q b).carrier} (hx : x.2 ∈ (Q x.1).inner)
    (e : Σ b, Fin (Q b).numEnds) (p : Torus × ℝ) (h : x = onEnd Q e p) : p.2 < 0 := by
  subst h
  exact ((Q _).torusEnd_mem_inner_iff _ _).1 hx

/-- A point below the ends of its piece is no partner of a point which is below the ends or on a
middle torus. -/
theorem not_partner_of_mem_inner {x y : Σ b, (Q b).carrier} (hx : x.2 ∈ (Q x.1).inner)
    (hy : ∀ e p, y = onEnd Q e p → p.2 ≤ 0) : ¬ Partner T.side T.gluing x y := fun h => by
  obtain ⟨s, c, p, p', hp, rfl, rfl⟩ := h.exists_sides
  linarith [neg_of_mem_inner hx _ _ rfl, hy _ _ rfl]

/-- The splitting of the proofs of an official one whose pieces are embedded. -/
def ofOfficial (hT : ∀ b, Injective fun z => T.incl ⟨b, z⟩) : TorusSplit E Q where
  incl b := ⟨fun z => T.incl ⟨b, z⟩, (T.isLocalDiffeomorph_incl b).contMDiff.continuous⟩
  isOpenEmbedding_incl b :=
    (T.isLocalDiffeomorph_incl b).isLocalHomeomorph.isOpenEmbedding_of_injective (hT b)
  isLocalDiffeomorph_incl := T.isLocalDiffeomorph_incl
  preserves_incl := T.preserves_incl
  numSeams := n
  side := T.side
  seamMap := T.gluing
  incl_outer := T.incl_end
  incl_seam k q t := (T.incl_eq_incl_iff _ _).2 (Or.inr ⟨k, q, t, rfl⟩)
  incl_mem_inner b z hz := incl_mem_inner T fun i => neg_of_mem_inner (x := ⟨b, z⟩) hz _
  middle_mem_inner k p hp := incl_mem_inner T fun i q h =>
    absurd (T.side.injective (onEnd_inj h).1) Sum.inl_ne_inr
  cover x hx := by
    have hk : ∀ k q t, T.incl (onEnd Q (T.side (.inl (k, false))) (q, t)) =
        T.incl (onEnd Q (T.side (.inl (k, true))) (T.gluing k q, -t)) := fun k q t =>
      (T.incl_eq_incl_iff _ _).2 (Or.inr ⟨k, q, t, rfl⟩)
    have hk' : ∀ k q t, T.incl (onEnd Q (T.side (.inl (k, false))) ((T.gluing k).symm q, -t)) =
        T.incl (onEnd Q (T.side (.inl (k, true))) (q, t)) := fun k q t => by
      rw [hk, Diffeomorph.apply_symm_apply, neg_neg]
    obtain ⟨y, rfl⟩ := T.surjective_incl x
    obtain h | ⟨e, ⟨q, t⟩, ht, rfl⟩ := mem_inner_or (Q := Q) y
    · exact Or.inl ⟨y.1, y.2, h, rfl⟩
    obtain ⟨⟨k, c⟩ | i, rfl⟩ := T.side.surjective e
    · rcases ht.eq_or_lt with rfl | ht
      · cases c
        · exact Or.inr ⟨k, _, rfl, rfl⟩
        · exact Or.inr ⟨k, _, neg_zero, hk' k q 0⟩
      · have ht := neg_neg_of_pos ht
        cases c
        · exact Or.inl ⟨_, _, ((Q _).torusEnd_mem_inner_iff _ _).2 ht, (hk k q t).symm⟩
        · exact Or.inl ⟨_, _, ((Q _).torusEnd_mem_inner_iff _ _).2 ht, hk' k q t⟩
    · have h := T.incl_end i (q, t) ▸ hx
      exact absurd ht (not_le.2 ((E.torusEnd_mem_inner_iff i _).1 h))
  eq_of_incl_eq b c z hz z' hz' h := by
    obtain h | h := eq_or_partner T h
    · exact congrArg Sigma.fst h
    · exact absurd h (not_partner_of_mem_inner T hz fun e p h => (neg_of_mem_inner hz' e p h).le)
  incl_ne_middle b z hz k p hp h := by
    obtain h | h := eq_or_partner T h
    · exact (neg_of_mem_inner hz _ p h).ne hp
    · exact not_partner_of_mem_inner T hz (fun e q h => ((onEnd_inj h).2 ▸ hp).le) h
  eq_of_middle_eq k l p q hp hq h := by
    obtain h | h := eq_or_partner T h
    · exact congrArg Prod.fst (Sum.inl_injective (T.side.injective (onEnd_inj h).1))
    · obtain ⟨s, c, p', q', -, h, h'⟩ := h.exists_sides
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Sum.inl_injective (T.side.injective (onEnd_inj h).1))
      exact absurd (Prod.mk.inj (Sum.inl_injective (T.side.injective (onEnd_inj h').1))).2
        Bool.false_ne_true

end Official

/-- **Splittings along tori**: the splittings of the proofs are the official ones, with numbered
tori, whose pieces are embedded. -/
def equiv (E : TorusManifold) (Q : κ → TorusManifold) : TorusSplit E Q ≃ Σ n : ℕ,
    {T : TorusSplitting (TorusEnds.equiv E).2 (Fin n) fun b => (TorusEnds.equiv (Q b)).2 //
      ∀ b, Injective fun z => T.incl ⟨b, z⟩} where
  toFun S := ⟨S.numSeams,
    { side := S.side
      gluing := S.seamMap
      incl := fun x => S.incl x.1 x.2
      isLocalDiffeomorph_incl := S.isLocalDiffeomorph_incl
      preserves_incl := S.preserves_incl
      surjective_incl := exists_incl_eq S
      incl_end := S.incl_outer
      incl_eq_incl_iff := incl_eq_incl_iff S }, fun b => (S.isOpenEmbedding_incl b).injective⟩
  invFun T := ofOfficial T.2.1 T.2.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Cuts along tori**: a cut of a manifold without ends, with an identification of the two sides
of every torus which reverses the coordinate along them, is the same as an official splitting whose
pieces are embedded. -/
def cutEquiv (h : E.numEnds = 0) (Q : κ → TorusManifold) : (Σ C : TorusCut E Q,
    {g : Fin C.numSeams → Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus // ∀ k q t,
      C.incl (C.side (k, false)).1 ((Q _).torusEnd (C.side (k, false)).2 (q, t)) =
        C.incl (C.side (k, true)).1 ((Q _).torusEnd (C.side (k, true)).2 (g k q, -t))}) ≃
    Σ n : ℕ,
      {T : TorusSplitting (TorusEnds.equiv E).2 (Fin n) fun b => (TorusEnds.equiv (Q b)).2 //
        ∀ b, Injective fun z => T.incl ⟨b, z⟩} :=
  have : IsEmpty (Fin E.numEnds) := by rw [h]; infer_instance
  have hE := E.mem_inner_of_numEnds_eq_zero h
  Equiv.trans
    { toFun := fun C =>
        { incl := C.1.incl
          isOpenEmbedding_incl := C.1.isOpenEmbedding_incl
          isLocalDiffeomorph_incl := C.1.isLocalDiffeomorph_incl
          preserves_incl := C.1.preserves_incl
          numSeams := C.1.numSeams
          side := (Equiv.sumEmpty _ _).trans C.1.side
          seamMap := C.2.1
          incl_outer := isEmptyElim
          incl_seam := C.2.2
          incl_mem_inner := fun _ _ _ => hE _
          middle_mem_inner := fun _ _ _ => hE _
          cover := fun x _ => C.1.cover x
          eq_of_incl_eq := C.1.eq_of_incl_eq
          incl_ne_middle := C.1.incl_ne_middle
          eq_of_middle_eq := C.1.eq_of_middle_eq }
      invFun := fun S => ⟨S.toCut h, S.seamMap, S.incl_seam⟩
      left_inv := fun _ => rfl
      right_inv := fun S => by
        obtain ⟨incl, _, _, _, n, side, g⟩ := S
        have hs : (Equiv.sumEmpty _ _).trans ((Equiv.sumEmpty _ _).symm.trans side) = side := by
          rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
        simp only [TorusSplit.toCut, hs] }
    (equiv E Q)

end Published3.Links.TorusSplits
