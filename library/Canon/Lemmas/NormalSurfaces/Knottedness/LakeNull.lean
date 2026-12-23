/-
Classes mod two that die on the boundary, and two-sided surfaces of zero class mod two.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveSides
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.ConnectedCut
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod

/-!
# Surfaces with boundary of zero class

When the numbers of points of a surface on the lakes are, mod two, the changes of values at the
vertices, the surface capped off there is closed, so in an exact complex it separates: its numbers
of points are null mod two. A connected two-sided surface that separates has zero class over the
integers, as its sides are then the two parts.

## Main results

* `PatternedComplex.IsExact.isNull_of_lakePotential`: values dying on the lakes are null.
* `PatternedComplex.add_eq_of_boundarySetoid`: their height is the given one on each boundary
  component, up to a constant.
* `PatternedComplex.Pattern.IsCoorientation.isNull_signedCount`: separating two-sided connected
  surfaces have zero class.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex} {w : Fin C.size → ZMod 2} {c : Fin C.size → ZMod 2}

/-- Values on the lake darts, kept by turning round vertices, are one for each vertex. -/
theorem eq_of_vertexSetoid_of_turn (hreg : C.HasRegularVertices)
    (hsep : C.HasSeparateCaps) {α : Type*} {f : Fin C.size → α}
    (hturn : ∀ d, C.kind d = .lake → f (C.turn d) = f d) {d e : Fin C.size}
    (hd : C.kind d = .lake) (he : C.kind e = .lake) (h : C.vertexSetoid d e) : f d = f e := by
  obtain ⟨n, rfl⟩ := ((vertexSetoid_iff_sameCycle hreg (by rw [hd]; decide)
    (by rw [he]; decide)).1 h).exists_nat_pow_eq
  clear h he
  suffices C.kind ((C.turn ^ n) d) = .lake ∧ f ((C.turn ^ n) d) = f d from
    this.2.symm
  induction n with
  | zero => exact ⟨hd, rfl⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, hturn _ ih.1]
    refine ⟨?_, ih.2⟩
    rw [turn_apply, next_apply, C.kind_next]
    exact hsep _ ih.1

/-- **Values dying on the lakes are null.** In an exact complex a cocycle mod two, none on the
caps, that changes on the lakes as values at the vertices do, changes so everywhere. -/
theorem IsExact.isNull_of_lakePotential (hex : C.IsExact (ZMod 2)) (hsph : C.IsSpherical)
    (hreg : C.HasRegularVertices) (hsep : C.HasSeparateCaps) (hw : C.IsCocycle w)
    (hcap : ∀ d, C.kind d = .cap → w d = 0)
    (hturn : ∀ d, C.kind d = .lake → c (C.turn d) = c d)
    (hlake : ∀ d, C.kind d = .lake → c (C.next d) = c d + w d) : C.IsNull w := by
  classical
  let g : Fin C.size → ZMod 2 := fun d =>
    if h : ∃ e, C.kind e = .lake ∧ C.vertexSetoid d e then c h.choose else 0
  have hglake : ∀ d, C.kind d = .lake → g d = c d := fun d hd => by
    have h : ∃ e, C.kind e = .lake ∧ C.vertexSetoid d e := ⟨d, hd, Setoid.refl' _ d⟩
    simp only [g, dif_pos h]
    exact (eq_of_vertexSetoid_of_turn hreg hsep hturn hd h.choose_spec.1
      h.choose_spec.2).symm
  have hgv : ∀ d e, C.vertexSetoid d e → g d = g e := by
    intro d e h
    by_cases hd : ∃ x, C.kind x = .lake ∧ C.vertexSetoid d x
    · obtain ⟨x, hx, hdx⟩ := id hd
      have he : ∃ y, C.kind y = .lake ∧ C.vertexSetoid e y :=
        ⟨x, hx, Setoid.trans' _ (Setoid.symm' _ h) hdx⟩
      simp only [g, dif_pos hd, dif_pos he]
      exact eq_of_vertexSetoid_of_turn hreg hsep hturn hd.choose_spec.1
        he.choose_spec.1 (Setoid.trans' _ (Setoid.symm' _ hd.choose_spec.2)
          (Setoid.trans' _ h he.choose_spec.2))
    · have he : ¬ ∃ y, C.kind y = .lake ∧ C.vertexSetoid e y :=
        fun ⟨y, hy, hey⟩ => hd ⟨y, hy, Setoid.trans' _ h hey⟩
      simp only [g, dif_neg hd, dif_neg he]
  have hgcap : ∀ d, C.kind d = .cap → g d = 0 := fun d hd => by
    refine dif_neg fun ⟨e, he, hde⟩ => ?_
    have := (hreg.boundarySetoid_of_vertexSetoid hsep (by rw [hd]; decide)
      (by rw [he]; decide) hde).1
    rw [hd, he] at this
    cases this
  have hgflip : ∀ d, g (C.flip d) = g (C.next d) := fun d =>
    hgv _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
  have hgnext : ∀ d, C.kind d = .glued → g (C.next (C.glue d)) = g d := fun d hd =>
    (hgv _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hd, rfl⟩))).symm
  have hgglue : ∀ d, C.kind d = .glued → g (C.glue d) = g (C.next d) := fun d hd => by
    have := hgnext (C.next d) ((C.kind_next d).trans hd)
    rwa [show C.next (C.glue (C.next d)) = C.glue d from C.next_glue_next d hd] at this
  -- the part that lives inside
  let v : Fin C.size → ZMod 2 := fun d => g (C.next d) + g d
  have hv : C.IsCocycle v := by
    refine ⟨fun d => ?_, fun d hd => ?_, fun d => ?_⟩
    · simp only [v, next_flip, CharTwo.neg_eq]
      rw [hgflip, show g (C.rot d) = g d from
        (hgv _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm, add_comm]
    · simp only [v, CharTwo.neg_eq]
      rw [hgnext d hd, hgglue d hd, add_comm]
    · rw [Finset.sum_add_distrib, Finset.sum_equiv C.next (t := C.regionDarts d) (g := g)
        (fun e => by simp [SameRegion, -next_apply]) (fun e _ => rfl), CharTwo.add_self_eq_zero]
  have hu := hw.add hv
  have hu0 : ∀ d, C.kind d ≠ .glued → (w + v) d = 0 := by
    intro d hd
    have hk : C.kind (C.next d) = C.kind d := C.kind_next d
    cases hd' : C.kind d with
    | glued => exact absurd hd' hd
    | lake =>
      simp only [Pi.add_apply, v, hglake _ hd', hglake _ (hk.trans hd'), hlake _ hd']
      generalize c d = a, w d = b
      revert a b
      decide
    | cap =>
      simp [Pi.add_apply, v, hgcap _ hd', hgcap _ (hk.trans hd'), hcap _ hd', -next_apply]
  obtain ⟨h, hrot, hfl⟩ := hsph.exists_cellPotential hu.flip fun d => by
    convert hu.rim d using 2
    ext e
    simp
  have hnext : ∀ d, h (C.next d) = h d + (w + v) d := fun d => by rw [next_apply, hrot, hfl]
  have hh : C.IsClosedLevel h :=
    ⟨isLevel_of_isCocycle hu (fun d hd => hu0 d (by rw [hd]; decide)) hrot hnext,
      fun d hd => by rw [hnext, hu0 d (by rw [hd]; decide), add_zero]⟩
  have hnull : C.IsNull (w + v) := by
    have := (hasZeroClass_iff_isNull hh.toIsLevel).1 (hex h hh)
    simp only [hnext, add_sub_cancel_left] at this
    exact this
  have hvnull : C.IsNull v := ⟨g, hgv, fun d => by
    simp only [v]
    generalize g (C.next d) = a, g d = b
    revert a b
    decide⟩
  have := hnull.sub hvnull
  rwa [add_sub_cancel_right] at this

/-- Two heights with the same changes on the lakes differ by a constant on each component of the
boundary. -/
theorem add_eq_of_boundarySetoid (hsep : C.HasSeparateCaps) {g : Fin C.size → ZMod 2}
    (hg : ∀ d e, C.vertexSetoid d e → g d = g e) (hgw : ∀ d, g (C.next d) = g d + w d)
    (hturn : ∀ d, C.kind d = .lake → c (C.turn d) = c d)
    (hlake : ∀ d, C.kind d = .lake → c (C.next d) = c d + w d) {d e : Fin C.size}
    (h : C.boundarySetoid d e) : g d + c d = g e + c e := by
  have hnext : ∀ x, C.kind x = .lake → g (C.next x) + c (C.next x) = g x + c x := fun x hx => by
    rw [hgw, hlake x hx, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  induction h with
  | rel x y hxy =>
    obtain ⟨hx, -, rfl | rfl⟩ := hxy
    · exact (hnext x hx).symm
    · have hm := hsep x hx
      rw [← hnext _ hm, ← turn_apply, hturn x hx, turn_apply,
        hg _ _ (vertexSetoid_next_boundaryMate (by rw [hx]; decide))]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

namespace Pattern

variable (P : C.Pattern)

/-- **The numbers of points are a cocycle mod two.** -/
theorem isCocycle_count : C.IsCocycle fun d => (P.count d : ZMod 2) where
  flip d := by rw [P.count_flip, CharTwo.neg_eq]
  glue d _ := by rw [P.count_glue, CharTwo.neg_eq]
  rim d := by
    classical
    have hsum : ∀ e, (P.count e : ZMod 2) = ∑ _i : Fin (P.count e), (1 : ZMod 2) := fun e => by
      simp
    rw [Finset.sum_congr rfl fun e _ => hsum e,
      ← Finset.sum_sigma (C.regionDarts d) (fun e => (Finset.univ : Finset (Fin (P.count e))))
        fun _ => (1 : ZMod 2)]
    refine Finset.sum_involution (fun p _ => P.arc p) (fun _ _ => rfl)
      (fun p _ _ => P.arc_ne p) (fun p hp => ?_) fun p _ => P.arc_arc p
    simp only [Finset.mem_sigma, mem_regionDarts, Finset.mem_univ, and_true] at hp ⊢
    exact hp.trans (P.sameRegion_arc p)

variable {P} {s : Point P.count → Bool}

/-- **A connected two-sided surface that separates has zero class.** -/
theorem IsCoorientation.isNull_signedCount (hs : P.IsCoorientation s) (hsph : C.IsSpherical)
    (hconn : P.IsConnected) (h : C.IsNull fun d => (P.count d : ZMod 2)) :
    C.IsNull (P.signedCount s) := by
  classical
  obtain ⟨g, hg, hgw⟩ := h
  obtain ⟨ℓ, hℓ⟩ := exists_isSideLabel (P := P) hsph (S := fun _ => True)
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  have hline : ∀ d (i : ℕ) (hi : i < P.count d + 1), ℓ ⟨d, ⟨i, hi⟩⟩ = ℓ ⟨d, 0⟩ + i := by
    intro d i
    induction i with
    | zero => intro hi; simp
    | succ i ih =>
      intro hi
      have := hℓ.cross ⟨d, ⟨i, by omega⟩⟩ trivial
      rw [Nat.cast_succ, ← add_assoc, ← ih (by omega)]
      exact this
  let φ : Fin C.size → ZMod 2 := fun d => g d + ℓ ⟨d, 0⟩
  have hφnext : ∀ d, φ (C.next d) = φ d := fun d => by
    have hl : ℓ ⟨d, Fin.last _⟩ = ℓ ⟨d, 0⟩ + P.count d := hline d _ _
    simp only [φ, hgw, hℓ.corner, hl]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  let b : Point P.count → ZMod 2 := fun p => g p.1 + (p.2.1 : ZMod 2)
  have hb : ∀ p, b p = φ p.1 + ℓ (P.gapBefore p) := fun p => by
    show _ = φ p.1 + ℓ ⟨p.1, ⟨p.2.1, _⟩⟩
    rw [hline]
    simp only [b, φ]
    rw [add_assoc, ← add_assoc (ℓ _) (ℓ _), CharTwo.add_self_eq_zero, zero_add]
  have hbarc : ∀ p, b (P.arc p) = b p + 1 := fun p => by
    obtain ⟨n, hn⟩ := (P.sameRegion_arc p).exists_nat_pow_eq
    have hφ : ∀ n : ℕ, φ ((C.next ^ n) p.1) = φ p.1 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply, hφnext, ih]
    have h2 : ℓ (P.gapBefore (P.arc p)) = ℓ (P.gapBefore p) + 1 := by
      rw [← hℓ.arc p, hℓ.cross _ trivial, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [hb, hb, h2, ← hn, hφ, ← add_assoc]
  have hnot : ∀ a : ZMod 2, decide (a + 1 = 0) = !decide (a = 0) := by decide
  have hbflip : ∀ p, b (P.flipPoint p) = b p + 1 := fun p => by
    have hgf : g (C.flip p.1) = g p.1 + P.count p.1 := by
      rw [← hgw, next_apply]
      exact hg _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
    have hp := p.2.2
    simp only [b, fst_flipPoint, val_flipPoint, hgf]
    rw [show P.count p.1 - 1 - p.2.1 = P.count p.1 - (p.2.1 + 1) by omega,
      Nat.cast_sub (show p.2.1 + 1 ≤ P.count p.1 by omega), CharTwo.sub_eq_add, Nat.cast_succ]
    generalize g p.1 = u, (P.count p.1 : ZMod 2) = n, (p.2.1 : ZMod 2) = i
    revert u n i
    decide
  have hbglue : ∀ p, C.kind p.1 = .glued → b (P.gluePoint p) = b p + 1 := fun p hk => by
    have hgg : g (C.glue p.1) = g p.1 + P.count p.1 := by
      have := hg (C.next p.1) _ (Relation.EqvGen.rel _ _ (Or.inr ⟨(C.kind_next p.1).trans hk, rfl⟩))
      rw [show C.next (C.glue (C.next p.1)) = C.glue p.1 from C.next_glue_next p.1 hk] at this
      rw [← this, hgw]
    have hp := p.2.2
    simp only [b, fst_gluePoint, P.val_gluePoint hk, hgg]
    rw [show P.count p.1 - 1 - p.2.1 = P.count p.1 - (p.2.1 + 1) by omega,
      Nat.cast_sub (show p.2.1 + 1 ≤ P.count p.1 by omega), CharTwo.sub_eq_add, Nat.cast_succ]
    generalize g p.1 = u, (P.count p.1 : ZMod 2) = n, (p.2.1 : ZMod 2) = i
    revert u n i
    decide
  let t : Point P.count → Bool := fun p => decide (b p = 0)
  -- the class with the sides from the height
  have hsign : ∀ a : ZMod 2, sideSign (decide (a = 0)) = ((a + 1).val : ℤ) - (a.val : ℤ) := by
    decide
  have hnull : C.IsNull (P.signedCount t) := by
    refine ⟨fun d => ((g d).val : ℤ), fun d e hde => by simp only [hg d e hde], fun d => ?_⟩
    let f : ℕ → ℤ := fun i => ((g d + (i : ZMod 2)).val : ℤ)
    have hsum : P.signedCount t d = ∑ i ∈ Finset.range (P.count d), (f (i + 1) - f i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [t, b, f, hsign, Nat.cast_succ, add_assoc]
    rw [hsum, Finset.sum_range_sub]
    simp only [f, hgw, Nat.cast_zero, add_zero]
    ring
  -- the sides agree everywhere or nowhere
  have ht : P.IsCoorientation t := by
    refine ⟨fun p => ?_, fun p => ?_, fun p hk => ?_⟩
    · simp only [t, hbflip, hnot]
    · simp only [t, hbarc, hnot]
    · simp only [t, hbglue p hk, hnot]
  rcases ht.eq_or_eq_not hs hconn with e | e <;> subst e
  · exact hnull
  · rw [signedCount_not]
    exact hnull.neg

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
