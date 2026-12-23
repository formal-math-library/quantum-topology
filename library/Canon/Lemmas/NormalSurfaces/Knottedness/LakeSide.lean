/-
A coloured disc has a disc as one side in a boundary torus.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeTurn

/-!
# The disc side of a coloured disc

The boundary of a disc is one circle in the lakes. When the lakes are one surface of Euler
characteristic at least zero and the circle parts them into two colours, each colour capped by a
disc is a closed orientable surface, and the two Euler characteristics add up to at least two. So
one of them is a sphere and that colour is an open disc.

## Main results

* `PatternedComplex.Pattern.IsDisc.exists_genus_side`: a capped colour is a closed surface.
* `PatternedComplex.Pattern.IsDisc.exists_isDiscSide`: one colour is a disc.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function StateCircles FlagSurface

section Quotients

variable {X : Type*} [Finite X]

/-- The classes on a subset split along a property they keep. -/
theorem card_quotient_comap_split (r : Setoid X) (p q q' : X → Prop)
    (hq' : ∀ x, p x → (q' x ↔ ¬ q x))
    (h : ∀ x y, p x → p y → r x y → q x → q y) :
    Nat.card (Quotient (r.comap (Subtype.val : {x // p x} → X))) =
      Nat.card (Quotient (r.comap (Subtype.val : {x // p x ∧ q x} → X))) +
        Nat.card (Quotient (r.comap (Subtype.val : {x // p x ∧ q' x} → X))) := by
  rw [card_quotient_eq_add_of_isSaturated (r.comap (Subtype.val : {x // p x} → X))
    (K := {x | q x.1}) fun x y e hx => h x.1 y.1 x.2 y.2 e hx]
  exact congrArg₂ (· + ·)
    (Nat.card_congr (Quotient.congr (Equiv.subtypeSubtypeEquivSubtypeInter p q)
      fun _ _ => Iff.rfl))
    (Nat.card_congr (Quotient.congr ((Equiv.subtypeSubtypeEquivSubtypeInter p fun x => ¬ q x).trans
      (Equiv.subtypeEquivRight fun x => and_congr_right fun hx => (hq' x hx).symm))
      fun _ _ => Iff.rfl))

/-- The points with a property split along a second one. -/
theorem card_subtype_split (p q : X → Prop) :
    Nat.card {x // p x} = Nat.card {x // p x ∧ q x} + Nat.card {x // p x ∧ ¬ q x} := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl fun x : {x // p x} => q x.1), Nat.card_sum,
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p q),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p fun x => ¬ q x)]

omit [Finite X] in
/-- The cycles of a permutation on a set it keeps are those of the whole there. -/
theorem card_cycles_subtypePerm (f : Perm X) {p : X → Prop} (hf : ∀ x, p (f x) ↔ p x) :
    Nat.card (Quotient (Perm.SameCycle.setoid (f.subtypePerm hf))) =
      Nat.card (Quotient ((Perm.SameCycle.setoid f).comap (Subtype.val : {x // p x} → X))) :=
  Nat.card_congr (Quotient.congr (Equiv.refl _) fun _ _ => Perm.sameCycle_subtypePerm)

/-- The cycles of an involution are the pairs and fixed points. -/
theorem sameCycle_iff_of_involutive {f : Perm X} (hf : ∀ x, f (f x) = x) {x y : X} :
    f.SameCycle x y ↔ y = x ∨ y = f x := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih ⟨n, by simp⟩ with e | e <;> rw [e]
      · exact Or.inr rfl
      · exact Or.inl (hf x)
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩

/-- An involution without fixed points has half as many cycles as points. -/
theorem two_mul_card_cycles_of_involutive {f : Perm X} (hf : ∀ x, f (f x) = x)
    (hf' : ∀ x, f x ≠ x) :
    2 * Nat.card (Quotient (Perm.SameCycle.setoid f)) = Nat.card X := by
  classical
  have := Fintype.ofFinite X
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (Perm.SameCycle.setoid f))).symm,
    Nat.card_sigma, Finset.sum_congr rfl (g := fun _ => 2) fun q _ => ?_, Finset.sum_const,
    smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]
  induction q using Quotient.inductionOn with
  | _ x =>
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_eq_two.2 ⟨x, f x, (hf' x).symm, Finset.ext fun y => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun e => (sameCycle_iff_of_involutive hf).1 (Quotient.exact e).symm,
      fun e => Quotient.sound ((sameCycle_iff_of_involutive hf).2 e).symm⟩

omit [Finite X] in
/-- Iterates carried along a map. -/
theorem pow_apply_of_semiconj {Y : Type*} {f : Perm Y} {g : Perm X} {φ : Y → X}
    (h : ∀ y, g (φ y) = φ (f y)) (n : ℕ) (y : Y) : (g ^ n) (φ y) = φ ((f ^ n) y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, ih, h, pow_succ', Perm.mul_apply]

end Quotients

namespace PatternedComplex

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern} {col : Place P.count → Bool}

variable (P) in
/-- The vertices inside one colour. -/
noncomputable def innerVertices (col : Place P.count → Bool) : ℕ :=
  Nat.card (Quotient (C.vertexSetoid.comap
    (Subtype.val : {d // C.kind d = .lake ∧ col ⟨d, 0⟩ = true} → Fin C.size)))

/-- The gaps of one colour after a point are joined by the faces and the mates. -/
theorem joined_side_place
    {p₀ : Point P.count} (hp₀ : C.kind p₀.1 = .lake) (hc₀ : col p₀.place = true)
    (hone : ∀ q : Point P.count, C.kind q.1 = .lake → col q.place = true →
      P.turnPoint.SameCycle p₀ q)
    (hn : ∀ x, C.kind (P.nextPerm x).1 = .lake ∧ col (P.nextPerm x) = true ↔
      C.kind x.1 = .lake ∧ col x = true)
    (hm : ∀ x, C.kind (P.mateGap x).1 = .lake ∧ col (P.mateGap x) = true ↔
      C.kind x.1 = .lake ∧ col x = true)
    (x : {x : Place P.count // C.kind x.1 = .lake ∧ col x = true}) (hx : x.1.2.1 ≠ 0) :
    (Perm.SameCycle.setoid (P.nextPerm.subtypePerm
        (p := fun x => C.kind x.1 = .lake ∧ col x = true) hn) ⊔
      Perm.SameCycle.setoid (P.mateGap.subtypePerm hm)) ⟨p₀.place, hp₀, hc₀⟩ x := by
  let p : Place P.count → Prop := fun x => C.kind x.1 = .lake ∧ col x = true
  set a := P.nextPerm.subtypePerm (p := p) hn with ha
  set b := P.mateGap.subtypePerm (p := p) hm with hb
  set J := Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b
  have hJa : ∀ x, J x (a x) := fun x =>
    (le_sup_left : Perm.SameCycle.setoid a ≤ J) ⟨1, by simp⟩
  have hJb : ∀ x, J x (b x) := fun x =>
    (le_sup_right : Perm.SameCycle.setoid b ≤ J) ⟨1, by simp⟩
  let z₀ : {x // p x} := ⟨p₀.place, hp₀, hc₀⟩
  let q : Point P.count := ⟨x.1.1, ⟨x.1.2.1 - 1, by omega⟩⟩
  have hqx : q.place = x.1 := Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hx)
  obtain ⟨n, hn'⟩ := (hone q x.2.1 (hqx ▸ x.2.2)).exists_nat_pow_eq
  have hstep : ∀ n : ℕ, ∃ hy : p (((P.turnPoint ^ n) p₀).place), J z₀ ⟨_, hy⟩ := by
    intro n
    induction n with
    | zero => exact ⟨⟨hp₀, hc₀⟩, Setoid.refl' _ _⟩
    | succ n ih =>
      obtain ⟨hy, hJ⟩ := ih
      have hk : C.kind ((P.turnPoint ^ n) p₀).1 ≠ .glued := by
        rw [show C.kind ((P.turnPoint ^ n) p₀).1 = _ from hy.1]
        decide
      have e : ((a * b) ⟨_, hy⟩).1 = ((P.turnPoint ^ (n + 1)) p₀).place := by
        show P.nextPerm (P.mateGap _) = _
        rw [nextPerm_apply, P.nextGap_mateGap_place hk, pow_succ' P.turnPoint]
        rfl
      have hy' : p ((P.turnPoint ^ (n + 1)) p₀).place := e ▸ ((a * b) ⟨_, hy⟩).2
      exact ⟨hy', Setoid.trans' _ hJ (Setoid.trans' _ (hJb _)
          ((Subtype.ext e : (a * b) ⟨_, hy⟩ = ⟨_, hy'⟩) ▸ hJa (b ⟨_, hy⟩)))⟩
  obtain ⟨hy, hJ⟩ := hstep n
  exact (Subtype.ext ((congrArg Point.place hn').trans hqx) : (⟨_, hy⟩ : {x // p x}) = x) ▸ hJ

/-- The gaps of one colour are joined by the faces and the mates, when the lakes are connected. -/
theorem joined_side
    (hconn : ∀ d e, C.kind d = .lake → C.kind e = .lake → C.boundarySetoid d e)
    {q₀ p₀ : Point P.count} (hp₀ : C.kind p₀.1 = .lake) (hc₀ : col p₀.place = true)
    (hone : ∀ q : Point P.count, C.kind q.1 = .lake → col q.place = true →
      P.turnPoint.SameCycle p₀ q)
    (hq₀ : C.kind q₀.1 = .lake)
    (hn : ∀ x, C.kind (P.nextPerm x).1 = .lake ∧ col (P.nextPerm x) = true ↔
      C.kind x.1 = .lake ∧ col x = true)
    (hm : ∀ x, C.kind (P.mateGap x).1 = .lake ∧ col (P.mateGap x) = true ↔
      C.kind x.1 = .lake ∧ col x = true)
    (x : {x : Place P.count // C.kind x.1 = .lake ∧ col x = true}) :
    (Perm.SameCycle.setoid (P.nextPerm.subtypePerm
        (p := fun x => C.kind x.1 = .lake ∧ col x = true) hn) ⊔
      Perm.SameCycle.setoid (P.mateGap.subtypePerm hm)) ⟨p₀.place, hp₀, hc₀⟩ x := by
  let p : Place P.count → Prop := fun x => C.kind x.1 = .lake ∧ col x = true
  set a := P.nextPerm.subtypePerm (p := p) hn with ha
  set b := P.mateGap.subtypePerm (p := p) hm with hb
  set J := Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b
  have hJa : ∀ x, J x (a x) := fun x =>
    (le_sup_left : Perm.SameCycle.setoid a ≤ J) ⟨1, by simp⟩
  have hJb : ∀ x, J x (b x) := fun x =>
    (le_sup_right : Perm.SameCycle.setoid b ≤ J) ⟨1, by simp⟩
  let z₀ : {x // p x} := ⟨p₀.place, hp₀, hc₀⟩
  have hpoints : ∀ x : {x // p x}, x.1.2.1 ≠ 0 → J z₀ x :=
    joined_side_place hp₀ hc₀ hone hn hm
  revert x
  by_contra! hbad
  obtain ⟨x₀, hx₀⟩ := hbad
  let Bad : Fin C.size → Prop := fun d => ∃ h : p ⟨d, 0⟩, ¬ J z₀ ⟨_, h⟩
  have hcount : ∀ x : {x // p x}, ¬ J z₀ x → x.1.2.1 = 0 ∧ P.count x.1.1 = 0 := fun x hx => by
    have h0 : x.1.2.1 = 0 := not_not.1 fun h => hx (hpoints x h)
    refine ⟨h0, not_not.1 fun h => hx ?_⟩
    refine Setoid.trans' _ (hpoints (b x) ?_) (Setoid.symm' _ (hJb x))
    show (P.mateGap x.1).2.1 ≠ 0
    rw [val_mateGap, h0]
    simpa using h
  have hzero : ∀ d, Bad d → P.count d = 0 := fun d ⟨h, hd⟩ => (hcount _ hd).2
  have hBad : ∀ x : {x // p x}, ¬ J z₀ x → Bad x.1.1 := fun x hx => by
    have e : (⟨x.1.1, 0⟩ : Place P.count) = x.1 := Place.ext_val rfl (hcount x hx).1.symm
    exact ⟨e ▸ x.2, fun h => hx ((Subtype.ext e : (⟨_, e ▸ x.2⟩ : {x // p x}) = x) ▸ h)⟩
  have hmate : ∀ d, Bad d → Bad (C.boundaryMate d) := fun d ⟨h, hd⟩ =>
    hBad (b ⟨_, h⟩) fun h' => hd (Setoid.trans' _ h' (Setoid.symm' _ (hJb _)))
  have hnext : ∀ d, C.kind d = .lake → (Bad (C.next d) ↔ Bad d) := by
    intro d hk
    let x : Place P.count := ⟨d, Fin.last _⟩
    have hnx : P.nextGap x = ⟨C.next d, 0⟩ := dif_neg (lt_irrefl _)
    refine ⟨fun ⟨h, hd⟩ => ?_, fun ⟨h, hd⟩ => ?_⟩
    · have hx : p x := (hn x).1 (by rwa [nextPerm_apply, hnx])
      refine hBad ⟨x, hx⟩ fun h' => hd ?_
      exact (Subtype.ext (by simp [ha, hnx]) : a ⟨x, hx⟩ = (⟨_, h⟩ : {x // p x})) ▸
        Setoid.trans' _ h' (hJa _)
    · have e : (⟨d, 0⟩ : Place P.count) = x := Place.ext_val rfl (hzero d ⟨h, hd⟩).symm
      have hav : (a ⟨_, h⟩).1 = ⟨C.next d, 0⟩ := by
        show P.nextPerm ⟨d, 0⟩ = _
        rw [nextPerm_apply, e, hnx]
      exact ⟨hav ▸ (a ⟨_, h⟩).2, fun h' => hd (Setoid.trans' _
        ((Subtype.ext hav : a ⟨_, h⟩ = ⟨_, hav ▸ (a ⟨_, h⟩).2⟩) ▸ h')
        (Setoid.symm' _ (hJa _)))⟩
  have hspread : ∀ d e, C.boundarySetoid d e → (Bad d ↔ Bad e) := by
    intro d e h
    induction h with
    | rel x y h =>
      obtain ⟨hx, -, rfl | rfl⟩ := h
      · exact (hnext x hx).symm
      · exact ⟨hmate x, fun h => by simpa [boundaryMate_boundaryMate] using hmate _ h⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have := hzero _ ((hspread _ _ (hconn x₀.1.1 q₀.1 x₀.2.1 hq₀)).1 (hBad x₀ hx₀))
  have := q₀.2.2
  omega

/-- The vertices of a capped colour are those inside and the centre of the cap. -/
theorem card_cycles_cappedSide (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hcol : P.IsColouring col)
    {p₀ : Point P.count} (hp₀ : C.kind p₀.1 = .lake) (hc₀ : col p₀.place = true)
    (hone : ∀ q : Point P.count, C.kind q.1 = .lake → col q.place = true →
      P.turnPoint.SameCycle p₀ q)
    (hw : ∀ x, C.kind ((P.nextPerm * P.mateGap) x).1 = .lake ∧
      col ((P.nextPerm * P.mateGap) x) = true ↔ C.kind x.1 = .lake ∧ col x = true) :
    Nat.card (Quotient (Perm.SameCycle.setoid ((P.nextPerm * P.mateGap).subtypePerm
      (p := fun x => C.kind x.1 = .lake ∧ col x = true) hw))) =
      P.innerVertices col + 1 := by
  let p : Place P.count → Prop := fun x => C.kind x.1 = .lake ∧ col x = true
  have hzero : ∀ d, (P.nextPerm * P.mateGap) ⟨d, 0⟩ = ⟨C.turn d, 0⟩ := fun d => by
    rw [Perm.mul_apply, nextPerm_apply, nextGap_mateGap_zero]
  have hpow := pow_apply_of_semiconj (φ := fun d => (⟨d, 0⟩ : Place P.count)) hzero
  rw [card_cycles_subtypePerm, card_quotient_comap_split _ p (fun x => x.2.1 = 0)
    (fun x => x.2.1 ≠ 0) (fun x _ => Iff.rfl) ?_]
  · refine congrArg₂ (· + ·) (Nat.card_congr (Quotient.congr
      { toFun := fun x => ⟨x.1.1, x.2.1.1,
          (congrArg col (Place.ext_val rfl x.2.2.symm : (⟨x.1.1, 0⟩ : Place P.count) = x.1)).trans
            x.2.1.2⟩
        invFun := fun d => ⟨⟨d.1, 0⟩, ⟨d.2.1, d.2.2⟩, rfl⟩
        left_inv := fun x => Subtype.ext (Place.ext_val rfl x.2.2.symm)
        right_inv := fun d => rfl } fun x y => ?_)) ?_
    · show (P.nextPerm * P.mateGap).SameCycle x.1 y.1 ↔ C.vertexSetoid x.1.1 y.1.1
      rw [vertexSetoid_iff_sameCycle hreg (by rw [x.2.1.1]; decide) (by rw [y.2.1.1]; decide),
        show x.1 = ⟨x.1.1, 0⟩ from Place.ext_val rfl x.2.2,
        show y.1 = ⟨y.1.1, 0⟩ from Place.ext_val rfl y.2.2]
      constructor <;> intro h <;> obtain ⟨n, hn⟩ := h.exists_nat_pow_eq <;>
        refine ⟨n, ?_⟩ <;> rw [zpow_natCast]
      · rw [hpow] at hn
        exact congrArg Sigma.fst hn
      · rw [hpow, hn]
    · refine Nat.card_eq_one_iff_unique.2
        ⟨⟨fun u w => Quotient.inductionOn₂ u w fun x y => Quotient.sound ?_⟩,
          ⟨⟦⟨p₀.place, ⟨hp₀, hc₀⟩, Nat.succ_ne_zero _⟩⟧⟩⟩
      suffices ∀ x : Place P.count, p x → x.2.1 ≠ 0 →
          (P.nextPerm * P.mateGap).SameCycle p₀.place x from
        (this _ x.2.1 x.2.2).symm.trans (this _ y.2.1 y.2.2)
      intro x hx hx'
      let q : Point P.count := ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩
      have hqx : q.place = x := Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hx')
      obtain ⟨n, hn'⟩ := (hone q hx.1 (hqx ▸ hx.2)).exists_nat_pow_eq
      refine ⟨n, ?_⟩
      rw [zpow_natCast, ← hqx, ← hn']
      clear hn'
      induction n with
      | zero => rfl
      | succ n ih =>
        have hk := (hcol.apply_place_turnPoint hsep hp₀
          (q := (P.turnPoint ^ n) p₀) ⟨n, by simp⟩).1
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply, Perm.mul_apply,
          nextPerm_apply, P.nextGap_mateGap_place (by rw [hk]; decide)]
  · intro x y hx hy hxy hx0
    obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
    rw [show x = ⟨x.1, 0⟩ from Place.ext_val rfl hx0, hpow]
    rfl

/-- **A colour capped by one disc is a closed surface.** -/
theorem IsDisc.exists_genus_side (hP : P.IsDisc) (hsep : C.HasSeparateCaps)
    (hreg : C.HasRegularVertices)
    (hconn : ∀ d e, C.kind d = .lake → C.kind e = .lake → C.boundarySetoid d e)
    (hcol : P.IsColouring col) :
    (∀ x y : P.sideGaps col, Relation.EqvGen
        (fun a b : P.sideGaps col => P.gapSetoid a.1 b.1 ∨ P.faceSetoid a.1 b.1) x y) ∧
      2 * Nat.card (Quotient (P.gapSetoid.comap (Subtype.val : P.sideGaps col → _))) =
        Nat.card (P.sideGaps col) ∧
      ∃ g : ℕ, P.innerVertices col +
          Nat.card (Quotient (P.faceSetoid.comap (Subtype.val : P.sideGaps col → _))) + 2 * g =
        Nat.card (Quotient (P.gapSetoid.comap (Subtype.val : P.sideGaps col → _))) + 1 := by
  classical
  obtain ⟨-, -, q₀, hq₀⟩ := id hP
  obtain ⟨p₀, hp₀, hc₀⟩ : ∃ p : Point P.count, C.kind p.1 = .lake ∧ col p.place = true := by
    cases hc : col q₀.place
    · exact ⟨P.matePoint q₀, by rw [fst_matePoint]; exact hsep _ hq₀,
        by rw [hcol.apply_place_matePoint hq₀, hc]; rfl⟩
    · exact ⟨q₀, hq₀, hc⟩
  have hone : ∀ q : Point P.count, C.kind q.1 = .lake → col q.place = true →
      P.turnPoint.SameCycle p₀ q := fun q hq hc =>
    (hP.sameCycle_turnPoint_or hp₀ hq).resolve_right fun h => by
      have hm : C.kind (P.matePoint p₀).1 = .lake := by rw [fst_matePoint]; exact hsep _ hp₀
      have := (hcol.apply_place_turnPoint hsep hm h).2
      rw [hc, hcol.apply_place_matePoint hp₀, hc₀] at this
      exact absurd this (by decide)
  let p : Place P.count → Prop := fun x => C.kind x.1 = .lake ∧ col x = true
  change (∀ x y : {x // p x}, _) ∧ _
  have hn : ∀ x, p (P.nextPerm x) ↔ p x := fun x => by
    simp only [p, nextPerm_apply, P.kind_nextGap]
    exact and_congr_right fun hx => by rw [hcol.apply_nextGap hx]
  have hm : ∀ x, p (P.mateGap x) ↔ p x := fun x => by
    have hfwd : ∀ x, p x → p (P.mateGap x) := fun x hx =>
      ⟨hsep _ hx.1, (hcol.apply_mateGap hx.1).trans hx.2⟩
    exact ⟨fun h => by simpa [P.mateGap_mateGap] using hfwd _ h, hfwd x⟩
  have hw : ∀ x, p ((P.nextPerm * P.mateGap) x) ↔ p x := fun x => (hn _).trans (hm x)
  let R : {x // p x} → {x // p x} → Prop := fun a b => P.gapSetoid a.1 b.1 ∨ P.faceSetoid a.1 b.1
  set a := P.nextPerm.subtypePerm (p := p) hn with ha
  set b := P.mateGap.subtypePerm (p := p) hm with hb
  have hba : ∀ x, Relation.EqvGen R x (a x) := fun x => .rel _ _ (.inr <| by
    rw [P.faceSetoid_eq]
    exact ⟨1, rfl⟩)
  have hbb : ∀ x, Relation.EqvGen R x (b x) := fun x => .rel _ _ (.inl <|
    P.gapSetoid_boundaryMate (by rw [x.2.1]; decide) x.1.2)
  set J := Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b
  have hJR : ∀ x y, J x y → Relation.EqvGen R x y := by
    refine fun x y h => (sup_le (a := Perm.SameCycle.setoid a) (b := Perm.SameCycle.setoid b)
      (c := Relation.EqvGen.setoid R) ?_ ?_) h
    · exact Perm.sameCycle_setoid_le_of_step a _ hba
    · exact Perm.sameCycle_setoid_le_of_step b _ hbb
  let z₀ : {x // p x} := ⟨p₀.place, hp₀, hc₀⟩
  have hall : ∀ x, J z₀ x := joined_side hconn hp₀ hc₀ hone hq₀ hn hm
  have hedge : Nat.card (Quotient (P.gapSetoid.comap (Subtype.val : {x // p x} → _))) =
      Nat.card (Quotient (Perm.SameCycle.setoid b)) :=
    Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => by
      have hxg : C.kind x.1.1 ≠ .glued := by rw [x.2.1]; decide
      have hyg : C.kind y.1.1 ≠ .glued := by rw [y.2.1]; decide
      simp only [Equiv.refl_apply]
      show P.gapSetoid x.1 y.1 ↔ b.SameCycle x y
      rw [P.gapSetoid_iff_mateGap hxg hyg, sameCycle_iff_of_involutive
        fun z => Subtype.ext (P.mateGap_mateGap _), Subtype.ext_iff, Subtype.ext_iff]
      rfl)
  have hb2 : 2 * Nat.card (Quotient (Perm.SameCycle.setoid b)) = Nat.card {x // p x} :=
    two_mul_card_cycles_of_involutive (fun z => Subtype.ext (P.mateGap_mateGap _))
      fun z e => boundaryMate_ne (by rw [z.2.1]; decide) (congrArg (fun u => u.1.1) e)
  refine ⟨fun x y => hJR _ _ (Setoid.trans' _ (Setoid.symm' _ (hall x)) (hall y)),
    hedge ▸ hb2, ?_⟩
  obtain ⟨g, hg⟩ := Perm.exists_genus a b
  have hJ : Nat.card (Quotient J) = 1 := Nat.card_eq_one_iff_unique.2
    ⟨⟨fun u w => Quotient.inductionOn₂ u w fun x y =>
      Quotient.sound (Setoid.trans' _ (Setoid.symm' _ (hall x)) (hall y))⟩, ⟨⟦z₀⟧⟩⟩
  have hface : Nat.card (Quotient (P.faceSetoid.comap (Subtype.val : {x // p x} → _))) =
      Nat.card (Quotient (Perm.SameCycle.setoid a)) := by
    rw [ha, card_cycles_subtypePerm, P.faceSetoid_eq]
  have hvert : Nat.card (Quotient (Perm.SameCycle.setoid (a * b))) = P.innerVertices col + 1 :=
    card_cycles_cappedSide hsep hreg hcol hp₀ hc₀ hone hw
  refine ⟨g, ?_⟩
  rw [show Nat.card (Quotient (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b)) = 1
    from hJ] at hg
  omega

/-- The gaps in the lakes are one after each dart and one after each point. -/
theorem card_lakePlaces : Nat.card {x : Place P.count // C.kind x.1 = .lake} =
    Nat.card {d // C.kind d = .lake} + Nat.card {q : Point P.count // C.kind q.1 = .lake} := by
  let L := {x : Place P.count // C.kind x.1 = .lake}
  rw [← Nat.card_sum]
  refine (Nat.card_congr (Equiv.ofBijective (Sum.elim (fun d => (⟨⟨d.1, 0⟩, d.2⟩ : L))
    fun q => (⟨q.1.place, q.2⟩ : L)) ⟨?_, ?_⟩)).symm
  · rintro (d | q) (d' | q') e <;>
      have e := congrArg Subtype.val e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg Sum.inl (Subtype.ext (congrArg Sigma.fst e))
    · exact absurd (congrArg (fun x : Place P.count => x.2.1) e) (by simp [Point.place])
    · exact absurd (congrArg (fun x : Place P.count => x.2.1) e) (by simp [Point.place])
    · exact congrArg Sum.inr (Subtype.ext (place_injective e))
  · intro x
    by_cases hx : x.1.2.1 = 0
    · exact ⟨.inl ⟨x.1.1, x.2⟩, Subtype.ext (Place.ext_val rfl hx.symm)⟩
    · exact ⟨.inr ⟨⟨x.1.1, ⟨x.1.2.1 - 1, by omega⟩⟩, x.2⟩,
        Subtype.ext (Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hx))⟩

/-- Each point in the lakes adds at most half a face to the regions. -/
theorem two_mul_card_lakeRegions_add_le :
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
        (Subtype.val : {d // C.kind d = .lake} → Fin C.size))) +
      Nat.card {q : Point P.count // C.kind q.1 = .lake} ≤
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid P.nextPerm).comap
      (Subtype.val : {x : Place P.count // C.kind x.1 = .lake} → _))) := by
  classical
  let L := {x : Place P.count // C.kind x.1 = .lake}
  have hS : ∀ x : Place P.count, C.kind (P.succPerm x).1 = .lake ↔ C.kind x.1 = .lake := fun x => by
    rw [coe_succPerm, C.kind_eq_of_sameRegion (sameRegion_succPlace x)]
  have hA : ∀ x : Place P.count, C.kind (P.chordPerm x).1 = .lake ↔ C.kind x.1 = .lake :=
    fun x => by rw [P.kind_chordPerm]
  let σ : Perm L := P.succPerm.subtypePerm hS
  let A : Perm L := P.chordPerm.subtypePerm hA
  have hiter : ∀ (j : ℕ) (x : L), (σ^[j] x).1 = (⇑P.succPerm)^[j] x.1 := fun j x =>
    (show Function.Semiconj Subtype.val σ P.succPerm from fun _ => rfl).iterate_right j x
  have hchords : 2 * Nat.card (Quotient (Perm.SameCycle.setoid σ)) + Nat.card {x // A x ≠ x} ≤
      2 * Nat.card (Quotient (Perm.SameCycle.setoid (A * σ))) := by
    refine two_mul_card_cycles_le_of_chords (fun x => Subtype.ext ?_) (fun x => ?_) ?_
    · exact P.chordPerm.symm_apply_apply x.1
    · refine Perm.sameCycle_subtypePerm.2 (P.sameCycle_succPerm_iff.2 ?_)
      by_cases h : P.chordPerm x.1 = x.1
      · show C.SameRegion x.1.1 (P.chordPerm x.1).1
        rw [h]
        exact Perm.SameCycle.refl _ _
      · obtain ⟨q, hq⟩ := P.exists_place_of_chordPerm_ne h
        show C.SameRegion x.1.1 (P.chordPerm x.1).1
        rw [← hq, chordPerm_place]
        exact P.sameRegion_arc q
    · intro x y hx hy h
      have hval : ∀ u w r : L, CycleBetween σ u w r ↔
          CycleBetween P.succPerm u.1 w.1 r.1 := fun u w r => by
        simp only [CycleBetween, ← hiter, ne_eq, ← Subtype.ext_iff]
      rw [hval] at h ⊢
      exact P.cycleBetween_chordPerm (fun e => hx (Subtype.ext e)) (fun e => hy (Subtype.ext e)) h
  have hAσ : Nat.card (Quotient (Perm.SameCycle.setoid (A * σ))) =
      Nat.card (Quotient ((Perm.SameCycle.setoid P.nextPerm).comap
        (Subtype.val : L → Place P.count))) := by
    have hN : ∀ x : Place P.count, C.kind (P.nextPerm x).1 = .lake ↔ C.kind x.1 = .lake :=
      fun x => by rw [nextPerm_apply, P.kind_nextGap]
    exact (congrArg (fun f => Nat.card (Quotient (Perm.SameCycle.setoid f)))
      (show A * σ = P.nextPerm.subtypePerm hN from rfl)).trans (card_cycles_subtypePerm _ _)
  have hσ : Nat.card (Quotient (Perm.SameCycle.setoid σ)) =
      Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
        (Subtype.val : {d // C.kind d = .lake} → Fin C.size))) := by
    rw [card_cycles_subtypePerm]
    refine Nat.card_eq_of_bijective (Quotient.map (fun x : L => (⟨x.1.1, x.2⟩ :
      {d // C.kind d = .lake})) fun x y h => P.sameCycle_succPerm_iff.1 h) ⟨?_, ?_⟩
    · intro u w
      induction u using Quotient.inductionOn with | _ x => ?_
      induction w using Quotient.inductionOn with | _ y => ?_
      exact fun e => Quotient.sound (P.sameCycle_succPerm_iff.2 (Quotient.exact e :))
    · intro u
      induction u using Quotient.inductionOn with
      | _ d => exact ⟨⟦⟨⟨d.1, 0⟩, d.2⟩⟧, rfl⟩
  have hmoved : Nat.card {q : Point P.count // C.kind q.1 = .lake} = Nat.card {x // A x ≠ x} := by
    refine Nat.card_congr (Equiv.ofBijective (fun q => ⟨⟨q.1.place, q.2⟩, fun e => ?_⟩) ⟨?_, ?_⟩)
    · have e : P.chordPerm q.1.place = q.1.place := congrArg Subtype.val e
      rw [chordPerm_place] at e
      exact P.arc_ne q.1 (place_injective e)
    · intro q q' e
      have e : q.1.place = q'.1.place := congrArg (fun x => x.1.1) e
      exact Subtype.ext (place_injective e)
    · intro x
      obtain ⟨q, hq⟩ := P.exists_place_of_chordPerm_ne
        (x := x.1.1) fun e => x.2 (Subtype.ext e)
      exact ⟨⟨q, (congrArg (fun u => C.kind u.1) hq).trans x.1.2⟩, Subtype.ext (Subtype.ext hq)⟩
  dsimp only [L] at hAσ hσ hmoved hchords
  omega

/-- Turning about a tail in a lake stays in lakes and keeps the colour of the first gaps. -/
theorem IsColouring.turn_lake (hcol : P.IsColouring col) (hsep : C.HasSeparateCaps)
    {d e : Fin C.size} (hd : C.kind d = .lake) (h : C.turn.SameCycle d e) :
    C.kind e = .lake ∧ col ⟨e, 0⟩ = col ⟨d, 0⟩ := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact ⟨hd, rfl⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ← ih.2]
    refine ⟨(C.kind_next _).trans (hsep _ ih.1), ?_⟩
    rw [← P.nextGap_mateGap_zero, hcol.apply_nextGap (hsep _ ih.1), hcol.apply_mateGap ih.1]

/-- **One side of a coloured disc is an open disc**, when the lakes are one surface of Euler
characteristic at least zero. -/
theorem IsDisc.exists_isDiscSide (hP : P.IsDisc) (hsep : C.HasSeparateCaps)
    (hreg : C.HasRegularVertices)
    (hconn : ∀ d e, C.kind d = .lake → C.kind e = .lake → C.boundarySetoid d e)
    (hχ : Nat.card {d // C.kind d = .lake} ≤
      2 * (Nat.card (Quotient (C.vertexSetoid.comap
          (Subtype.val : {d // C.kind d = .lake} → Fin C.size))) +
        Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
          (Subtype.val : {d // C.kind d = .lake} → Fin C.size)))))
    (hcol : P.IsColouring col) : ∃ col', P.IsColouring col' ∧ P.IsDiscSide col' := by
  classical
  obtain ⟨hT, hT2, g, hg⟩ := hP.exists_genus_side hsep hreg hconn hcol
  obtain ⟨hF, hF2, g', hg'⟩ := hP.exists_genus_side hsep hreg hconn hcol.not
  have hsame : ∀ x y : Place P.count, C.kind x.1 = .lake → P.nextPerm.SameCycle x y →
      C.kind y.1 = .lake ∧ col y = col x := by
    intro x y hx h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact ⟨hx, rfl⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, nextPerm_apply, P.kind_nextGap, hcol.apply_nextGap ih.1]
      exact ih
  have hfaces : Nat.card (Quotient ((Perm.SameCycle.setoid P.nextPerm).comap
      (Subtype.val : {x : Place P.count // C.kind x.1 = .lake} → _))) =
      Nat.card (Quotient (P.faceSetoid.comap (Subtype.val : P.sideGaps col → _))) +
        Nat.card (Quotient (P.faceSetoid.comap
          (Subtype.val : P.sideGaps (fun x => !col x) → _))) := by
    rw [P.faceSetoid_eq]
    exact card_quotient_comap_split _ _ (fun x => col x = true) (fun x => (!col x) = true)
      (fun x _ => by simp) fun x y hx _ h e => ((hsame x y hx h).2).trans e
  have hverts : Nat.card (Quotient (C.vertexSetoid.comap
      (Subtype.val : {d // C.kind d = .lake} → Fin C.size))) =
      P.innerVertices col + P.innerVertices fun x => !col x := by
    refine card_quotient_comap_split _ _ (fun d => col ⟨d, 0⟩ = true)
      (fun d => (!col ⟨d, 0⟩) = true) (fun d _ => by simp) fun d e hd he h hc => ?_
    have h' := (vertexSetoid_iff_sameCycle hreg (by rw [hd]; decide) (by rw [he]; decide)).1 h
    exact (hcol.turn_lake hsep hd h').2.trans hc
  let L := {x : Place P.count // C.kind x.1 = .lake}
  have : ∀ c, Finite (P.sideGaps c) := fun _ => Subtype.finite
  have hcard : Nat.card L =
      Nat.card (P.sideGaps col) + Nat.card (P.sideGaps fun x => !col x) := by
    rw [← Nat.card_sum]
    refine Nat.card_congr ((Equiv.sumCompl fun x : L => col x.1 = true).symm.trans
      (Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun x : Place P.count => C.kind x.1 = .lake) fun x => col x = true)
        ((Equiv.subtypeSubtypeEquivSubtypeInter
          (fun x : Place P.count => C.kind x.1 = .lake) fun x => ¬ col x = true).trans
          (Equiv.subtypeEquivRight fun x => by simp))))
  have hplaces := card_lakePlaces (P := P)
  have hchords := two_mul_card_lakeRegions_add_le (P := P)
  rw [hverts] at hχ
  dsimp only [L] at hcard
  rcases (show g = 0 ∨ g' = 0 by omega) with rfl | rfl
  · refine ⟨col, hcol, hT, ?_⟩
    simp only [innerVertices] at hg
    omega
  · refine ⟨_, hcol.not, hF, ?_⟩
    simp only [innerVertices] at hg'
    omega

end Pattern

end PatternedComplex

end NormalSurfaces.Knottedness
