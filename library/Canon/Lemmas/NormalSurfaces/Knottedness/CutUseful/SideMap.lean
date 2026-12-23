/-
The planar map of a disc side in the boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful

/-!
# The map of a side that is a disc

The gaps of a colour that is a disc, with the next gap round a face and the mate across an edge,
make a planar map once the colour is capped: the vertices inside are those of the complex, and
one more vertex holds all the gaps that begin at points of the disc.

## Main results

* `PatternedComplex.Pattern.IsDisc.exists_sideMap`: the map.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

variable {C : PatternedComplex} {L : C.Pattern} {col : Place L.count → Bool}

/-- Powers of a product of restricted permutations are restricted powers. -/
theorem coe_pow_mul_subtypePerm {X : Type*} {f g : Perm X} {p : X → Prop}
    (hf : ∀ x, p (f x) ↔ p x) (hg : ∀ x, p (g x) ↔ p x) (n : ℕ) (x : {x // p x}) :
    (((f.subtypePerm hf * g.subtypePerm hg) ^ n) x).1 = ((f * g) ^ n) x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Perm.mul_apply, ← ih]
    rfl

/-- The vertices of a set of gaps are no more than the cycles that stay at corners. -/
theorem card_option_le_of_corner {w : Perm {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}}
    (z : {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}) (hz : z.1.2.1 ≠ 0)
    (hvert : ∀ x y, x.1.2.1 = 0 → w.SameCycle x y → y.1.2.1 = 0 ∧ C.vertexSetoid x.1.1 y.1.1) :
    Nat.card (Option (Quotient (C.vertexSetoid.comap
      (Subtype.val : {d // C.kind d = .lake ∧ col ⟨d, 0⟩ = true} → Fin C.size)))) ≤
      Nat.card (Quotient (Perm.SameCycle.setoid w)) := by
  refine Nat.card_le_card_of_injective (fun t => t.elim ⟦z⟧ fun u => ⟦⟨⟨u.out.1, 0⟩, u.out.2⟩⟧) ?_
  rintro (_ | u) (_ | v) e
  · rfl
  · exact absurd (hvert _ _ rfl (Quotient.exact e.symm)).1 hz
  · exact absurd (hvert _ _ rfl (Quotient.exact e)).1 hz
  · refine congrArg some ?_
    rw [← u.out_eq, ← v.out_eq]
    exact Quotient.sound (hvert _ _ rfl (Quotient.exact e)).2

/-- **The planar map of a disc side.** -/
theorem IsDisc.exists_sideMap (hL : L.IsDisc) (hsep : C.HasSeparateCaps)
    (hreg : C.HasRegularVertices) (hcol : L.IsColouring col) (hside : L.IsDiscSide col) :
    ∃ a b : Perm {x : Place L.count // C.kind x.1 = .lake ∧ col x = true},
      (∀ x, (a x).1 = L.nextGap x.1) ∧ (∀ x, (b x).1 = L.mateGap x.1) ∧ (∀ x, b x ≠ x) ∧
      (∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y) ∧
      (Nat.card (Quotient (Perm.SameCycle.setoid b)) + 2 ≤
        Nat.card (Quotient (Perm.SameCycle.setoid (a * b))) +
          Nat.card (Quotient (Perm.SameCycle.setoid a))) ∧
      (∀ x y, x.1.2.1 = 0 → ((a * b).SameCycle x y ↔
        y.1.2.1 = 0 ∧ C.vertexSetoid x.1.1 y.1.1)) ∧
      (∃ z, z.1.2.1 ≠ 0 ∧ ∀ x, x.1.2.1 ≠ 0 → (a * b).SameCycle z x) := by
  classical
  let p : Place L.count → Prop := fun x => C.kind x.1 = .lake ∧ col x = true
  have hn : ∀ x, p (L.nextPerm x) ↔ p x := fun x => by
    simp only [p, nextPerm_apply, L.kind_nextGap]
    exact and_congr_right fun hx => by rw [hcol.apply_nextGap hx]
  have hm : ∀ x, p (L.mateGap x) ↔ p x := fun x => by
    have hfwd : ∀ x, p x → p (L.mateGap x) := fun x hx =>
      ⟨hsep _ hx.1, (hcol.apply_mateGap hx.1).trans hx.2⟩
    exact ⟨fun h => by simpa [L.mateGap_mateGap] using hfwd _ h, hfwd x⟩
  let a : Perm {x // p x} := L.nextPerm.subtypePerm hn
  let b : Perm {x // p x} := L.mateGap.subtypePerm hm
  have hb : ∀ x, b (b x) = x := fun x => Subtype.ext (L.mateGap_mateGap _)
  have hbne : ∀ x, b x ≠ x := fun x e =>
    boundaryMate_ne (by rw [x.2.1]; decide) (congrArg (fun u => u.1.1) e)
  have hgap : ∀ x y : {x // p x}, L.gapSetoid x.1 y.1 ↔ b.SameCycle x y := fun x y => by
    rw [L.gapSetoid_iff_mateGap (by rw [x.2.1]; decide) (by rw [y.2.1]; decide),
      sameCycle_iff_of_involutive hb, Subtype.ext_iff, Subtype.ext_iff]
    rfl
  have hface : ∀ x y : {x // p x}, L.faceSetoid x.1 y.1 ↔ a.SameCycle x y := fun x y => by
    rw [L.faceSetoid_eq]
    exact Perm.sameCycle_subtypePerm.symm
  have hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y := fun x y => by
    induction hside.1 x y with
    | rel u v h =>
      exact h.elim
        (fun h => (le_sup_right : Perm.SameCycle.setoid b ≤ _) ((hgap u v).1 h))
        (fun h => (le_sup_left : Perm.SameCycle.setoid a ≤ _) ((hface u v).1 h))
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  -- the turns at corners and at points
  have hzero : ∀ d, (L.nextPerm * L.mateGap) ⟨d, 0⟩ = ⟨C.turn d, 0⟩ := fun d => by
    rw [Perm.mul_apply, nextPerm_apply, nextGap_mateGap_zero]
  have hpow := pow_apply_of_semiconj (φ := fun d => (⟨d, 0⟩ : Place L.count)) hzero
  have habpow : ∀ (n : ℕ) (x : {x // p x}), (((a * b) ^ n) x).1 =
      ((L.nextPerm * L.mateGap) ^ n) x.1 := fun n x => coe_pow_mul_subtypePerm hn hm n x
  have hvert : ∀ x y : {x // p x}, x.1.2.1 = 0 → ((a * b).SameCycle x y ↔
      y.1.2.1 = 0 ∧ C.vertexSetoid x.1.1 y.1.1) := fun x y hx => by
    rw [vertexSetoid_iff_sameCycle hreg (by rw [x.2.1]; decide) (by rw [y.2.1]; decide)]
    have hx' : x.1 = ⟨x.1.1, 0⟩ := Place.ext_val rfl hx
    refine ⟨fun h => ?_, fun ⟨hy, h⟩ => ?_⟩ <;> obtain ⟨n, hn'⟩ := h.exists_nat_pow_eq
    · have e := congrArg Subtype.val hn'
      rw [habpow, hx', hpow] at e
      exact ⟨congrArg (fun z : Place L.count => z.2.1) e.symm,
        ⟨n, by rw [zpow_natCast]; exact congrArg Sigma.fst e⟩⟩
    · refine ⟨n, Subtype.ext ?_⟩
      rw [zpow_natCast, habpow, hx', hpow, hn']
      exact Place.ext_val rfl hy.symm
  obtain ⟨p₀, hp₀, hc₀⟩ : ∃ q : Point L.count, C.kind q.1 = .lake ∧ col q.place = true := by
    obtain ⟨-, -, q₀, hq₀⟩ := id hL
    cases hc : col q₀.place
    · exact ⟨L.matePoint q₀, by rw [fst_matePoint]; exact hsep _ hq₀,
        by rw [hcol.apply_place_matePoint hq₀, hc]; rfl⟩
    · exact ⟨q₀, hq₀, hc⟩
  let z₀ : {x // p x} := ⟨p₀.place, hp₀, hc₀⟩
  have hcap : ∀ x : {x // p x}, x.1.2.1 ≠ 0 → (a * b).SameCycle z₀ x := fun x hx => by
    let q : Point L.count := ⟨x.1.1, ⟨x.1.2.1 - 1, by omega⟩⟩
    have hqx : q.place = x.1 := Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hx)
    have hturn : L.turnPoint.SameCycle p₀ q :=
      (hL.sameCycle_turnPoint_or hp₀ (q := q) x.2.1).resolve_right fun h => by
        have hm' : C.kind (L.matePoint p₀).1 = .lake := by rw [fst_matePoint]; exact hsep _ hp₀
        have := (hcol.apply_place_turnPoint hsep hm' h).2
        rw [hqx, x.2.2, hcol.apply_place_matePoint hp₀, hc₀] at this
        exact absurd this (by decide)
    obtain ⟨n, hn'⟩ := hturn.exists_nat_pow_eq
    refine ⟨n, Subtype.ext ?_⟩
    rw [zpow_natCast, habpow, ← hqx, ← hn']
    clear hn'
    induction n with
    | zero => rfl
    | succ n ih =>
      have hk := (hcol.apply_place_turnPoint hsep hp₀
        (q := (L.turnPoint ^ n) p₀) ⟨n, by simp⟩).1
      rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply, Perm.mul_apply,
        nextPerm_apply, L.nextGap_mateGap_place (by rw [hk]; decide)]
  have : Finite (L.sideGaps col) := Subtype.finite
  have hplanar : Nat.card (Quotient (Perm.SameCycle.setoid b)) + 2 ≤
      Nat.card (Quotient (Perm.SameCycle.setoid (a * b))) +
        Nat.card (Quotient (Perm.SameCycle.setoid a)) := by
    have he : Nat.card (Quotient (L.gapSetoid.comap (Subtype.val : L.sideGaps col → _))) =
        Nat.card (Quotient (Perm.SameCycle.setoid b)) :=
      Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => hgap x y)
    have hf : Nat.card (Quotient (L.faceSetoid.comap (Subtype.val : L.sideGaps col → _))) =
        Nat.card (Quotient (Perm.SameCycle.setoid a)) :=
      Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => hface x y)
    have hle := card_option_le_of_corner (w := a * b) z₀ (Nat.succ_ne_zero _)
      fun x y hx h => (hvert x y hx).1 h
    simp only [Finite.card_option] at hle
    have := hside.2
    rw [he, hf] at this
    omega
  exact ⟨a, b, fun x => L.nextPerm_apply x.1, fun _ => rfl, hbne, hconn, hplanar, hvert, z₀,
    Nat.succ_ne_zero _, hcap⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
