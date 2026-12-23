/-
A connected side of a surface is at most an open disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# The genus of a connected side

The gaps of a colour with the next gap round a face and the mate across an edge make a map whose
turns fix vertices of the complex and are at least one more, for the gaps at the boundary of the
surface. So a connected side has inner vertices and faces at most one more than segments. Nothing
is asked of the vertices of the complex.

## Main results

* `PatternedComplex.Pattern.IsColouring.eqvGen_place`: the gaps at points are joined.
* `PatternedComplex.Pattern.IsColouring.innerVertices_add_faces_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

variable {C : PatternedComplex} {P : C.Pattern} {col : Place P.count → Bool}

/-- The gaps of one colour at the points of a disc are joined along its boundary. -/
theorem IsColouring.eqvGen_place (hcol : P.IsColouring col) (hsep : C.HasSeparateCaps)
    (hD : P.IsDisc) {p q : Point P.count} (hpk : C.kind p.1 = .lake) (hqk : C.kind q.1 = .lake)
    (hp : col p.place = true) (hq : col q.place = true) :
    Relation.EqvGen (fun a b : P.sideGaps col => P.gapSetoid a.1 b.1 ∨ P.faceSetoid a.1 b.1)
      ⟨p.place, hpk, hp⟩ ⟨q.place, hqk, hq⟩ := by
  let R : P.sideGaps col → P.sideGaps col → Prop := fun a b =>
    P.gapSetoid a.1 b.1 ∨ P.faceSetoid a.1 b.1
  have h := (hD.sameCycle_turnPoint_or hpk hqk).resolve_right fun h => by
    have hm : C.kind (P.matePoint p).1 = .lake := by rw [fst_matePoint]; exact hsep _ hpk
    have := (hcol.apply_place_turnPoint hsep hm h).2
    rw [hq, hcol.apply_place_matePoint hpk, hp] at this
    exact absurd this (by decide)
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  suffices key : ∀ n : ℕ, ∃ hy : C.kind ((P.turnPoint ^ n) p).place.1 = .lake ∧
      col ((P.turnPoint ^ n) p).place = true,
      Relation.EqvGen R ⟨p.place, hpk, hp⟩ ⟨_, hy⟩ from (key n).2
  intro n
  induction n with
  | zero => exact ⟨⟨hpk, hp⟩, .refl _⟩
  | succ n ih =>
    obtain ⟨hy, he⟩ := ih
    set r := (P.turnPoint ^ n) p with hr
    have hg : C.kind r.1 ≠ .glued := by rw [show C.kind r.1 = _ from hy.1]; decide
    have hmk : C.kind (P.mateGap r.place).1 = .lake := hsep _ hy.1
    have hmc : col (P.mateGap r.place) = true := (hcol.apply_mateGap hy.1).trans hy.2
    have e : P.nextGap (P.mateGap r.place) = ((P.turnPoint ^ (n + 1)) p).place := by
      rw [P.nextGap_mateGap_place hg, pow_succ' P.turnPoint, hr]
      rfl
    have hy' : C.kind ((P.turnPoint ^ (n + 1)) p).place.1 = .lake ∧
        col ((P.turnPoint ^ (n + 1)) p).place = true :=
      e ▸ ⟨(P.kind_nextGap _).trans hmk, (hcol.apply_nextGap hmk).trans hmc⟩
    refine ⟨hy', .trans _ _ _ he (.trans _ ⟨_, hmk, hmc⟩ _ (.rel _ _ (Or.inl ?_))
      (.rel _ _ (Or.inr (Relation.EqvGen.rel _ _ e.symm))))⟩
    exact P.gapSetoid_boundaryMate hg r.place.2

/-- A side holds a gap at a point of the surface. -/
private theorem IsColouring.exists_sideGap_ne_zero (hcol : P.IsColouring col)
    (hsep : C.HasSeparateCaps) {q : Point P.count} (hq : C.kind q.1 = .lake) :
    ∃ z : P.sideGaps col, z.1.2.1 ≠ 0 := by
  cases hc : col q.place
  · have hk : C.kind (P.matePoint q).1 = .lake := by rw [fst_matePoint]; exact hsep _ hq
    have hc' : col (P.matePoint q).place = true := by
      rw [hcol.apply_place_matePoint hq, hc]
      rfl
    exact ⟨⟨(P.matePoint q).place, hk, hc'⟩, Nat.succ_ne_zero _⟩
  · exact ⟨⟨q.place, hq, hc⟩, Nat.succ_ne_zero _⟩

/-- **A connected side is at most an open disc.** -/
theorem IsColouring.innerVertices_add_faces_le (hcol : P.IsColouring col)
    (hsep : C.HasSeparateCaps) {q : Point P.count} (hq : C.kind q.1 = .lake)
    (hjoined : ∀ x y : P.sideGaps col, Relation.EqvGen
      (fun a b : P.sideGaps col => P.gapSetoid a.1 b.1 ∨ P.faceSetoid a.1 b.1) x y) :
    P.innerVertices col +
        Nat.card (Quotient (P.faceSetoid.comap (Subtype.val : P.sideGaps col → _))) ≤
      Nat.card (Quotient (P.gapSetoid.comap (Subtype.val : P.sideGaps col → _))) + 1 := by
  classical
  let p : Place P.count → Prop := fun x => C.kind x.1 = .lake ∧ col x = true
  change ∀ x y : {x // p x}, _ at hjoined
  change _ + Nat.card (Quotient (P.faceSetoid.comap (Subtype.val : {x // p x} → _))) ≤
    Nat.card (Quotient (P.gapSetoid.comap (Subtype.val : {x // p x} → _))) + 1
  have hn : ∀ x, p (P.nextPerm x) ↔ p x := fun x => by
    simp only [p, nextPerm_apply, P.kind_nextGap]
    exact and_congr_right fun hx => by rw [hcol.apply_nextGap hx]
  have hm : ∀ x, p (P.mateGap x) ↔ p x := fun x => by
    have hfwd : ∀ x, p x → p (P.mateGap x) := fun x hx =>
      ⟨hsep _ hx.1, (hcol.apply_mateGap hx.1).trans hx.2⟩
    exact ⟨fun h => by simpa [P.mateGap_mateGap] using hfwd _ h, hfwd x⟩
  let a : Perm {x // p x} := P.nextPerm.subtypePerm hn
  let b : Perm {x // p x} := P.mateGap.subtypePerm hm
  have hb : ∀ x, b (b x) = x := fun x => Subtype.ext (P.mateGap_mateGap _)
  have hbne : ∀ x, b x ≠ x := fun x e =>
    boundaryMate_ne (by rw [x.2.1]; decide) (congrArg (fun u => u.1.1) e)
  have hgap : ∀ x y : {x // p x}, P.gapSetoid x.1 y.1 ↔ b.SameCycle x y := fun x y => by
    rw [P.gapSetoid_iff_mateGap (by rw [x.2.1]; decide) (by rw [y.2.1]; decide),
      sameCycle_iff_of_involutive hb, Subtype.ext_iff, Subtype.ext_iff]
    rfl
  have hface : ∀ x y : {x // p x}, P.faceSetoid x.1 y.1 ↔ a.SameCycle x y := fun x y => by
    rw [P.faceSetoid_eq]
    exact Perm.sameCycle_subtypePerm.symm
  obtain ⟨z, hz⟩ : ∃ z : {x // p x}, z.1.2.1 ≠ 0 := hcol.exists_sideGap_ne_zero hsep hq
  have hJ : Nat.card (Quotient (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b)) = 1 := by
    refine Nat.card_eq_one_iff_unique.2
      ⟨⟨fun u w => Quotient.inductionOn₂ u w fun x y => Quotient.sound ?_⟩, ⟨⟦z⟧⟩⟩
    induction hjoined x y with
    | rel u v h =>
      exact h.elim
        (fun h => (le_sup_right : Perm.SameCycle.setoid b ≤ _) ((hgap u v).1 h))
        (fun h => (le_sup_left : Perm.SameCycle.setoid a ≤ _) ((hface u v).1 h))
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  -- the turns reach every vertex inside and the boundary of the surface
  let T := Quotient (C.vertexSetoid.comap
    (Subtype.val : {d // C.kind d = .lake ∧ col ⟨d, 0⟩ = true} → Fin C.size))
  let φ : {x // p x} → Option T := fun x =>
    if h : x.1.2.1 = 0 then
      some ⟦⟨x.1.1, x.2.1, by
        rw [show (⟨x.1.1, 0⟩ : Place P.count) = x.1 from Place.ext_val rfl h.symm]
        exact x.2.2⟩⟧
    else none
  have hzero : ∀ x : {x // p x}, x.1.2.1 = 0 →
      ((a * b) x).1 = ⟨C.turn x.1.1, 0⟩ := fun x hx => by
    show P.nextPerm (P.mateGap x.1) = _
    rw [nextPerm_apply, show x.1 = ⟨x.1.1, 0⟩ from Place.ext_val rfl hx, nextGap_mateGap_zero]
  have hback : ∀ x : {x // p x}, ((a * b) x).1.2.1 = 0 → x.1.2.1 = 0 := fun x hx => by
    obtain ⟨n, hn'⟩ := Perm.SameCycle.exists_nat_pow_eq
      (Perm.SameCycle.symm (⟨1, by simp⟩ : (a * b).SameCycle x ((a * b) x)))
    rw [← hn']
    clear hn'
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, hzero _ ih]
      rfl
  have hstep : ∀ x, φ ((a * b) x) = φ x := fun x => by
    by_cases hx : x.1.2.1 = 0
    · have e := hzero x hx
      have h0 : ((a * b) x).1.2.1 = 0 := by rw [e]; rfl
      simp only [φ, dif_pos hx, dif_pos h0]
      refine congrArg some (Quotient.sound ?_)
      show C.vertexSetoid ((a * b) x).1.1 x.1.1
      rw [show ((a * b) x).1.1 = C.turn x.1.1 from congrArg Sigma.fst e,
        turn_apply]
      exact Setoid.symm' _ (vertexSetoid_next_boundaryMate (by rw [x.2.1]; decide))
    · simp only [φ, dif_neg hx, dif_neg fun h => hx (hback x h)]
  have hsurj : Nat.card T + 1 ≤ Nat.card (Quotient (Perm.SameCycle.setoid (a * b))) := by
    rw [← Finite.card_option]
    refine Nat.card_le_card_of_surjective (Quotient.lift φ fun x y h =>
      (Perm.sameCycle_setoid_le_of_step (a * b) (Setoid.ker φ) (fun u => (hstep u).symm) h :)) ?_
    rintro (_ | t)
    · exact ⟨⟦z⟧, dif_neg hz⟩
    · induction t using Quotient.inductionOn with
      | _ d => exact ⟨⟦⟨⟨d.1, 0⟩, d.2⟩⟧, dif_pos rfl⟩
  obtain ⟨g, hg⟩ := Perm.exists_genus a b
  have h2 := two_mul_card_cycles_of_involutive hb hbne
  rw [hJ] at hg
  rw [Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => hgap x y :
      Quotient (P.gapSetoid.comap (Subtype.val : {x // p x} → _)) ≃
        Quotient (Perm.SameCycle.setoid b)),
    Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => hface x y :
      Quotient (P.faceSetoid.comap (Subtype.val : {x // p x} → _)) ≃
        Quotient (Perm.SameCycle.setoid a))]
  show Nat.card T + _ ≤ _
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
