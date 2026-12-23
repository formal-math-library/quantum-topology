import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.ArcJoining

/-!
# Splitting off a circle of one arc

If an arc runs from `a` to `b`, then gluing `a` to `b` and `x` to `y`, rather than `a` to `x` and
`b` to `y`, leaves the paths as they are and adds one circle.
-/

namespace Canon.FiniteType

variable {α : Type*} {ι g g' : Equiv.Perm α} {a b x y : α}
  (hι : Function.Involutive ι) (hg : Function.Involutive g) (hg' : Function.Involutive g')
  (hab : ι a = b) (hga : g a = x) (hgb : g b = y) (hg'a : g' a = b) (hg'x : g' x = y)
  (hagree : ∀ p, p ≠ a → p ≠ b → p ≠ x → p ≠ y → g' p = g p)

include hg' hab hga hgb hg'a hg'x hagree in
/-- Regluing to split off a circle joins no two components. -/
theorem mk_eq_of_mk_eq_shortCircle {p q : α}
    (h : Quot.mk (ArcStep ι g') p = Quot.mk _ q) :
    Quot.mk (ArcStep ι g) p = Quot.mk _ q := by
  refine congrArg (Quot.lift (Quot.mk (ArcStep ι g)) fun u v huv => ?_) h
  rcases huv with rfl | rfl
  · exact (mk_arc u).symm
  · have hxy : Quot.mk (ArcStep ι g) x = Quot.mk _ y := by
      rw [← hga, mk_glue, ← hgb, mk_glue, ← hab, mk_arc]
    have hab' : Quot.mk (ArcStep ι g) a = Quot.mk _ b := by rw [← hab, mk_arc]
    by_cases ha : u = a
    · rw [ha, hg'a]; exact hab'
    by_cases hb : u = b
    · rw [hb, ← hg'a, hg', hg'a]; exact hab'.symm
    by_cases hx : u = x
    · rw [hx, hg'x]; exact hxy
    by_cases hy : u = y
    · rw [hy, ← hg'x, hg', hg'x]; exact hxy.symm
    rw [hagree u ha hb hx hy]
    exact (mk_glue u).symm

include hι hg hg' hab hga hgb hg'a hg'x hagree in
/-- Regluing to split off a circle adds one to the number of circles. -/
theorem numCircles_shortCircle [Finite α] (hne : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a)
    (hyb : y ≠ b) : numCircles ι g' = numCircles ι g + 1 := by
  classical
  have hxy : x ≠ y := fun h => hne (g.injective (by rw [hga, hgb, h]))
  have hba : g' b = a := by rw [← hg'a, hg']
  have hyx : g' y = x := by rw [← hg'x, hg']
  have hfix : ∀ p, g' p = p ↔ g p = p := fun p => by
    by_cases ha : p = a
    · subst ha; simp [hg'a, hga, hne.symm, hxa]
    by_cases hb : p = b
    · subst hb; simp [hba, hgb, hne, hyb]
    by_cases hx : p = x
    · subst hx
      rw [hg'x, show g p = a from by rw [← hga, hg]]
      simp [hxy.symm, hxa.symm]
    by_cases hy : p = y
    · subst hy
      rw [hyx, show g p = b from by rw [← hgb, hg]]
      simp [hxy, hyb.symm]
    rw [hagree p ha hb hx hy]
  have hshort : ∀ p, Quot.mk (ArcStep ι g') p = Quot.mk _ a → p = a ∨ p = b := fun p hp =>
    mem_of_mk_eq hι hg' (S := {p | p = a ∨ p = b})
      (by rintro p (rfl | rfl); exacts [Or.inr hab, Or.inl (by rw [← hab, hι])])
      (by rintro p (rfl | rfl) <;> simp [hg'a, hba]) (Or.inl rfl) hp
  -- the component of a point, the split circle going to the component of `x`
  let back : ArcComponent ι g → ArcComponent ι g' := Quot.lift
    (fun p => if p = a ∨ p = b then Quot.mk _ x else Quot.mk _ p) fun p q hpq => by
      have hqx : Quot.mk (ArcStep ι g') y = Quot.mk _ x := by rw [← hg'x, mk_glue]
      rcases hpq with rfl | rfl
      · by_cases hp : p = a ∨ p = b
        · rw [if_pos hp, if_pos]
          rcases hp with rfl | rfl
          · exact Or.inr hab
          · exact Or.inl (by rw [← hab, hι])
        · rw [if_neg hp, if_neg, mk_arc]
          rintro (h | h)
          · exact hp (Or.inr (by rw [← hab, ← h, hι]))
          · exact hp (Or.inl (ι.injective (h.trans hab.symm)))
      · by_cases ha : p = a
        · subst ha; rw [if_pos (Or.inl rfl), hga, if_neg (by simp [hxa, hxb])]
        by_cases hb : p = b
        · subst hb; rw [if_pos (Or.inr rfl), hgb, if_neg (by simp [hya, hyb]), hqx]
        by_cases hx : p = x
        · subst hx
          rw [if_neg (by simp [hxa, hxb]), show g p = a from by rw [← hga, hg],
            if_pos (Or.inl rfl)]
        by_cases hy : p = y
        · subst hy
          rw [if_neg (by simp [hya, hyb]), show g p = b from by rw [← hgb, hg],
            if_pos (Or.inr rfl), hqx]
        have hga' : g p ≠ a := fun h => hx (by rw [← hga, ← h, hg])
        have hgb' : g p ≠ b := fun h => hy (by rw [← hgb, ← h, hg])
        rw [if_neg (by simp [ha, hb]), if_neg (by simp [hga', hgb']), ← hagree p ha hb hx hy,
          mk_glue]
  have hdown : ∀ {p q}, Quot.mk (ArcStep ι g') p = Quot.mk _ q →
      Quot.mk (ArcStep ι g) p = Quot.mk _ q := fun h =>
    mk_eq_of_mk_eq_shortCircle hg' hab hga hgb hg'a hg'x hagree h
  have hback_mk : ∀ p, Quot.mk (ArcStep ι g') p ≠ Quot.mk _ a →
      back (Quot.mk _ p) = Quot.mk _ p := fun p hp => by
    show (if p = a ∨ p = b then Quot.mk _ x else Quot.mk _ p) = _
    rw [if_neg]
    rintro (rfl | rfl)
    · exact hp rfl
    · exact hp (by rw [← hab, mk_arc])
  have hback_ne : ∀ c, back c ≠ Quot.mk _ a := fun c => by
    induction c using Quot.ind with
    | _ p =>
      show (if p = a ∨ p = b then Quot.mk _ x else Quot.mk _ p) ≠ _
      split_ifs with hp
      · exact fun h => (hshort x h).elim hxa hxb
      · exact fun h => hp (hshort p h)
  let fwd : ArcComponent ι g' → ArcComponent ι g :=
    Quot.lift (Quot.mk _) fun p q h => hdown (Quot.sound h)
  have hfwd_back : ∀ c, fwd (back c) = c := fun c => by
    induction c using Quot.ind with
    | _ p =>
      show fwd (if p = a ∨ p = b then Quot.mk _ x else Quot.mk _ p) = _
      split_ifs with hp
      · show Quot.mk (ArcStep ι g) x = _
        rcases hp with rfl | rfl
        · rw [← hga, mk_glue]
        · rw [← hga, mk_glue, ← hab, mk_arc]
      · rfl
  have hback_fwd : ∀ c, c ≠ Quot.mk _ a → back (fwd c) = c := fun c => by
    induction c using Quot.ind with
    | _ p => exact hback_mk p
  let short : ClosedComponent ι g' :=
    ⟨Quot.mk _ a, fun p hp => by rcases hshort p hp with rfl | rfl <;>
      simp [hg'a, hba, hne, hne.symm]⟩
  let e : ClosedComponent ι g ≃ {c : ClosedComponent ι g' // c ≠ short} :=
    { toFun c := ⟨⟨back c.1, fun p hp hfp => c.2 p (by
          have := congrArg fwd hp
          rwa [hfwd_back] at this) ((hfix p).1 hfp)⟩,
          fun h => hback_ne c.1 (congrArg Subtype.val h)⟩
      invFun c := ⟨fwd c.1.1, fun p hp hfp => c.1.2 p (by
          have hpa : ¬(p = a ∨ p = b) := by
            rintro (rfl | rfl) <;> simp_all
          have := congrArg back hp
          rw [hback_fwd c.1.1 fun h => c.2 (Subtype.ext h)] at this
          exact (if_neg hpa).symm.trans this) ((hfix p).2 hfp)⟩
      left_inv c := Subtype.ext (hfwd_back c.1)
      right_inv c := Subtype.ext (Subtype.ext (hback_fwd c.1.1 fun h => c.2 (Subtype.ext h))) }
  unfold numCircles
  rw [Nat.card_congr e, ← Finite.card_option]
  exact Nat.card_congr (Equiv.optionSubtypeNe short).symm

end Canon.FiniteType
