/-
The identification of chains in the third Reidemeister move carries enhanced states to enhanced
states.
-/
import Canon.Lemmas.KhovanovR3.LeePosition
import Canon.Lemmas.KhovanovR3.TriangleChains
import Canon.StatementNotions.TriangleIdentification

/-!
# The identification of chains in the third Reidemeister move

The identification of chains `StatementNotions.triangleIdentification` sends the basis vector of an
enhanced state to the sum of the basis vectors of the enhanced states to which the isotopy carries
it.  If `c` has the 1-smoothing, or `a`, `b` have the smoothings `1`, `0`, there is exactly one such
enhanced state, and otherwise there is none; every enhanced state of the second diagram over the
corresponding smoothings arises in this way exactly once.  The height and the degree are kept.

## Main results

* `StatementNotions.isLeePosition_of_isOmega3At`: a third move at the last three crossings is in the
  position of Lee's proof;
* `StatementNotions.exists_equiv_isCarriedTo`: the isotopy carries the enhanced states of the two
  parts of `D` bijectively to those of the two parts of `D'`, and keeps height and degree;
* `StatementNotions.triangleIdentification_single`: the image of a basis vector;
* `StatementNotions.existsUnique_isCarriedTo`: every enhanced state of the two parts is carried to
  exactly one enhanced state, and `StatementNotions.triangleIdentification_single_eq`: its basis
  vector goes to the basis vector of that one;
* `StatementNotions.triangleIdentification_apply_eq`: a linear map with this property agrees with the
  identification on the chains of the two parts.
-/

namespace StatementNotions

open Diagram Function ReidemeisterII KhovanovB KhovanovR3

universe u

variable {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {a' b' c' : D'.Crossing} {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart}

/-- The darts on the sides of a triangle are its corner darts and the darts whose arcs end at
corner darts. -/
theorem isInner_iff (h : IsTriangle D x y z) (u : D.Dart) :
    IsInner x y z u ↔ u ∈ ({x, y, z} : Finset D.Dart) ∨ D.edge u ∈ ({x, y, z} : Finset D.Dart) := by
  have h0 (k : Fin 3) : IsInner x y z (corner x y z k) :=
    ⟨(k, 0), by simp [LDart.inner], by simp [chart]⟩
  have h1 (k : Fin 3) : IsInner x y z (D.rot (corner x y z k)) :=
    ⟨(k, 1), by simp [LDart.inner], rfl⟩
  have hinj : Injective D.edge := Involutive.injective D.edge_edge
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨k, j⟩, hj, rfl⟩
    have key : ∀ (k : Fin 3) (j : ZMod 4), LDart.inner (k, j) = true → j = 0 ∨ j = 1 := by decide
    rcases key k j hj with rfl | rfl
    · left
      fin_cases k <;> simp [chart, corner]
    · right
      fin_cases k
      · exact Or.inr (Or.inl h.edge_a)
      · exact Or.inr (Or.inr h.edge_b)
      · exact Or.inl h.edge_c
  · rintro ((rfl | rfl | rfl) | hu | hu | hu)
    · exact h0 0
    · exact h0 1
    · exact h0 2
    · rw [hinj (hu.trans h.edge_c.symm)]
      exact h1 2
    · rw [hinj (hu.trans h.edge_a.symm)]
      exact h1 0
    · rw [hinj (hu.trans h.edge_b.symm)]
      exact h1 1

/-- A third move at the last three crossings, after which the crossings have the same order except
that `a` and `b` are exchanged, is in Lee's position. -/
theorem isLeePosition_of_isOmega3At (ha : (a : ℕ) + 3 = D.numCrossings)
    (hb : (b : ℕ) + 2 = D.numCrossings) (hc : (c : ℕ) + 1 = D.numCrossings)
    (he : ∀ k, (e k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
    (hx : x.1 = b) (hyz : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a) (hxo : D.isOver x = true)
    (hyo : D.isOver y = false) (hzo : D.isOver z = false)
    (hmove : D.IsOmega3At D' x y z e r Ψ) :
    IsLeePosition D D' a b c x y z e r ∧
      Ψ = fun u => dartEquiv e r (D.trianglePerm x y z u) := by
  obtain ⟨hxy, hyz', hxz, h1, h2, h3, -, hover, hΨ, hedge, hl⟩ := hmove
  have hT : IsTriangle D x y z := ⟨hxy, hyz', hxz, h1, h2, h3⟩
  refine ⟨isLeePosition_of_swaps D.isPlanar D'.isPlanar ha hb hc hx hyz h1 h2 h3 hxo hyo hzo he
    (Φ := dartEquiv e r) (fun _ => rfl) rfl (fun u => ?_) hover hl, funext hΨ⟩
  have h := hedge (D.trianglePerm x y z u)
  rw [hΨ, hΨ, trianglePerm_trianglePerm hT] at h
  exact h

/-- The corners of the triangle of a third move lie at different crossings. -/
theorem ne_of_isOmega3At (hx : x.1 = b) (hyz : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a)
    (hmove : D.IsOmega3At D' x y z e r Ψ) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨hxy, hyz', hxz, -⟩ := hmove
  subst hx
  rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hxy.symm, hyz', hxz⟩
  · exact ⟨hxz.symm, hyz'.symm, hxy⟩

/-- The enhanced states to which the isotopy carries `S`, with the two kinds of smoothings in one
formula: with the 1-smoothing at `c` the crossings `a` and `b` are exchanged. -/
theorem isCarriedTo_iff (hne : a ≠ b ∧ a ≠ c ∧ b ≠ c) (ha' : a' = e b) (hb' : b' = e a)
    (hc' : c' = e c) (S : EnhancedState D) (S' : EnhancedState D') :
    IsCarriedTo a b c a' b' c' x y z e Ψ S S' ↔
      (S.state c = true ∨ S.state a = true ∧ S.state b = false) ∧
        (∀ k, S'.state (e k) = S.state (if S.state c = true then Equiv.swap a b k else k)) ∧
        (∀ u, u ≠ x → u ≠ y → u ≠ z → D.edge u ≠ x → D.edge u ≠ y → D.edge u ≠ z →
          S'.labelAt (.inl (Ψ u)) = S.labelAt (.inl u)) ∧
        ∀ (l : Fin D.loops) (l' : Fin D'.loops), (l' : ℕ) = l →
          S'.labelAt (.inr l') = S.labelAt (.inr l) := by
  obtain ⟨hab, hac, hbc⟩ := hne
  subst ha' hb' hc'
  unfold IsCarriedTo
  rw [← and_assoc, ← and_assoc (a := _ ∨ _)]
  refine and_congr ?_ (and_congr_left' (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, and_imp]))
  constructor
  · rintro ⟨⟨hc, h1, h2, h3⟩ | ⟨ha, hb, hc, h1, h2, h3⟩, h⟩
    · refine ⟨Or.inl hc, fun k => ?_⟩
      rw [if_pos hc]
      by_cases hka : k = a
      · rw [hka, Equiv.swap_apply_left, h3]
      by_cases hkb : k = b
      · rw [hkb, Equiv.swap_apply_right, h2]
      rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
      by_cases hkc : k = c
      · rw [hkc, h1, hc]
      · exact h k (by simp [hka, hkb, hkc])
    · refine ⟨Or.inr ⟨ha, hb⟩, fun k => ?_⟩
      rw [if_neg (Bool.eq_false_iff.1 hc)]
      by_cases hka : k = a
      · rw [hka, h2, ha]
      by_cases hkb : k = b
      · rw [hkb, h1, hb]
      by_cases hkc : k = c
      · rw [hkc, h3, hc]
      · exact h k (by simp [hka, hkb, hkc])
  · rintro ⟨hS, h⟩
    by_cases hc : S.state c = true
    · simp only [if_pos hc] at h
      refine ⟨Or.inl ⟨hc, ?_, ?_, ?_⟩, fun k hk => ?_⟩
      · rw [h, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, hc]
      · rw [h, Equiv.swap_apply_right]
      · rw [h, Equiv.swap_apply_left]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [h, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2.1]
    · obtain ⟨ha, hb⟩ := hS.resolve_left hc
      simp only [if_neg hc] at h
      exact ⟨Or.inr ⟨ha, hb, Bool.eq_false_iff.2 hc, (h b).trans hb, (h a).trans ha,
        (h c).trans (Bool.eq_false_iff.2 hc)⟩, fun k _ => h k⟩

section Move

variable (hx : x.1 = b) (hyz : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a) (hxo : D.isOver x = true)
  (hyo : D.isOver y = false) (hzo : D.isOver z = false) (ha' : a' = e b) (hb' : b' = e a)
  (hc' : c' = e c) (hmove : D.IsOmega3At D' x y z e r Ψ)

include hx hyz hxo hyo hzo ha' hb' hc' hmove

/-- **The isotopy carries the enhanced states of the two parts bijectively.**  The enhanced states
of `D` with the 1-smoothing at `c`, or with the smoothings `1`, `0` at `a`, `b`, correspond to those
of `D'` with the 1-smoothing at `c'`, or with the smoothings `0`, `1` at `a'`, `b'`; the isotopy
carries each of them to the one that corresponds to it and to no other one, and carries no other
enhanced state; heights and degrees are kept. -/
theorem exists_equiv_isCarriedTo :
    ∃ β : {S : EnhancedState D // S.state c = true ∨ S.state a = true ∧ S.state b = false} ≃
        {S' : EnhancedState D' // S'.state c' = true ∨ S'.state a' = false ∧ S'.state b' = true},
      (∀ S S', IsCarriedTo a b c a' b' c' x y z e Ψ S S' ↔ ∃ hS, (β ⟨S, hS⟩).1 = S') ∧
      ∀ S, (β S).1.height = S.1.height ∧ (β S).1.qDegree = S.1.qDegree := by
  have hne := ne_of_isOmega3At hx hyz hmove
  have hcar := fun S S' => isCarriedTo_iff (x := x) (y := y) (z := z) (Ψ := Ψ) hne ha' hb' hc' S S'
  subst ha' hb' hc'
  obtain ⟨hxy, hyz', hxz, h1, h2, h3, -, hover, hΨ, hedge', hl⟩ := hmove
  have hT : IsTriangle D x y z := ⟨hxy, hyz', hxz, h1, h2, h3⟩
  have hedge : ∀ u, D'.edge (dartEquiv e r u) =
      dartEquiv e r (D.trianglePerm x y z (D.edge (D.trianglePerm x y z u))) := by
    intro u
    have h := hedge' (D.trianglePerm x y z u)
    rw [hΨ, hΨ, trianglePerm_trianglePerm hT] at h
    exact h
  have hP := isTrianglePair_of_dartEquiv D.isPlanar D'.isPlanar hne.1 hne.2.1 hne.2.2 hx hyz h1 h2
    h3 hxo hyo hzo e r hedge hover hl.symm
  have hrest {D : PD} (a b c : D.Crossing) (S : EnhancedState D) :
      (S.state c = true ∨ S.state a = true ∧ S.state b = false) ↔
        RestState b a c false S.state :=
    or_congr (by simp) and_comm
  obtain ⟨β, hβ, -⟩ := exists_partner_enhancedState hP
  obtain rfl : Ψ = fun u => dartEquiv e r (D.trianglePerm x y z u) := funext hΨ
  -- the smoothings of the enhanced state that corresponds to `S`
  have hpart (S : EnhancedState D) (X : Gen (pullCirc e D'.Circle))
      (hX : Partner (outerEdge D x y z) (flipOuterEdge (dartEquiv e r) hl.symm) D.circleOf
        (pullCircle e D'.circleOf) b a c false (EnhancedState.equivSigma D S) X) (k : D.Crossing) :
      (push e D'.Circle X).1 (e k) =
        S.state (if S.state c = true then Equiv.swap a b k else k) := by
    by_cases hc : S.state c = true
    · have h3 : (EnhancedState.equivSigma D S).1 c ≠ false := fun h0 =>
        Bool.noConfusion (hc.symm.trans h0)
      rw [hX.push_apply_of_ne h3, if_pos hc, Equiv.swap_comm b a]
      rfl
    · have h3 : (EnhancedState.equivSigma D S).1 c = false := Bool.eq_false_iff.2 hc
      rw [hX.push_apply_of_eq h3, if_neg hc]
      rfl
  refine ⟨(Equiv.subtypeEquivRight (hrest a b c)).trans
    (β.trans (Equiv.subtypeEquivRight fun S' => ((hrest (e a) (e b) (e c) S').symm.trans
      (or_congr Iff.rfl and_comm)))), fun S S' => ⟨fun hS => ?_, ?_⟩, fun S => ?_⟩
  · obtain ⟨hR, hs, hd, hl'⟩ := (hcar S S').1 hS
    refine ⟨hR, ?_⟩
    obtain ⟨X, hX, hXe⟩ := hβ ⟨S, (hrest a b c S).1 hR⟩
    refine hXe.trans ?_
    obtain ⟨X', rfl⟩ : ∃ X' : Gen (pullCirc e D'.Circle),
        (EnhancedState.equivSigma D').symm (push e D'.Circle X') = S' :=
      ((push e D'.Circle).trans (EnhancedState.equivSigma D').symm).surjective S'
    have hst : X'.1 = X.1 := funext fun k => by
      have hk (Y : Gen (pullCirc e D'.Circle)) : Y.1 k = (push e D'.Circle Y).1 (e k) :=
        congrArg Y.1 (e.symm_apply_apply k).symm
      rw [hk X', hk X, hpart S X hX]
      exact hs k
    have hm : GenMatches (outerEdge D x y z) (flipOuterEdge (dartEquiv e r) hl.symm) D.circleOf
        (pullCircle e D'.circleOf) (EnhancedState.equivSigma D S) X' := by
      refine ⟨by rw [hst]; exact hX.1.1, ?_⟩
      rintro (⟨u, hu⟩ | l)
      · rw [isInner_iff hT] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        exact hd u hu.1.1 hu.1.2.1 hu.1.2.2 hu.2.1 hu.2.2.1 hu.2.2.2
      · exact hl' l (Fin.cast hl.symm l) rfl
    rw [hm.unique_right hP.tri'.surj hX.1 hst]
  · rintro ⟨hR, rfl⟩
    obtain ⟨X, hX, hXe⟩ := hβ ⟨S, (hrest a b c S).1 hR⟩
    refine (hcar S _).2 ⟨hR, fun k => ?_, fun u h1 h2 h3 h4 h5 h6 => ?_, fun l l' hll => ?_⟩
    · exact (congrArg (fun S' : EnhancedState D' => S'.state (e k)) hXe).trans (hpart S X hX k)
    · refine (congrArg (fun S' : EnhancedState D' => S'.labelAt _) hXe).trans
        (hX.1.2 (Sum.inl ⟨u, ?_⟩))
      rw [isInner_iff hT]
      simp [h1, h2, h3, h4, h5, h6]
    · obtain rfl : l' = Fin.cast hl.symm l := Fin.ext hll
      exact (congrArg (fun S' : EnhancedState D' => S'.labelAt _) hXe).trans (hX.1.2 (Sum.inr l))
  · obtain ⟨X, hX, hXe⟩ := hβ ⟨S.1, (hrest a b c S.1).1 S.2⟩
    refine ⟨(congrArg EnhancedState.height hXe).trans ?_,
      (congrArg EnhancedState.qDegree hXe).trans ?_⟩
    · rw [height_eq_cube, Equiv.apply_symm_apply, hX.height_push]
      rfl
    · rw [qDegree_eq_cube, Equiv.apply_symm_apply,
        hX.qDegree_push D.circleOf_surjective D'.circleOf_surjective, qDegree_eq_cube]

/-- **Every enhanced state of the two parts is carried to exactly one enhanced state.** -/
theorem existsUnique_isCarriedTo {S : EnhancedState D}
    (hS : S.state c = true ∨ S.state a = true ∧ S.state b = false) :
    ∃! S' : EnhancedState D', IsCarriedTo a b c a' b' c' x y z e Ψ S S' := by
  obtain ⟨β, hβ, -⟩ := exists_equiv_isCarriedTo hx hyz hxo hyo hzo ha' hb' hc' hmove
  exact ⟨(β ⟨S, hS⟩).1, (hβ _ _).2 ⟨hS, rfl⟩, fun S' hS' => ((hβ _ _).1 hS').2.symm⟩

/-- The identification of chains sends the basis vector of `S` to the sum of the basis vectors of
the enhanced states to which the isotopy carries `S`. -/
theorem triangleIdentification_single (R : Type u) [CommRing R] (S : EnhancedState D)
    (S' : EnhancedState D') :
    triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove (Pi.single S 1) S' =
      if IsCarriedTo a b c a' b' c' x y z e Ψ S S' then 1 else 0 :=
  congrFun (Matrix.single_one_vecMul S _) S'

/-- An enhanced state in the image of a chain is one to which the isotopy carries an enhanced state
in the chain. -/
theorem exists_isCarriedTo_of_ne_zero {R : Type u} [CommRing R] {v : EnhancedState D → R}
    {S' : EnhancedState D'}
    (h : triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove v S' ≠ 0) :
    ∃ S, v S ≠ 0 ∧ IsCarriedTo a b c a' b' c' x y z e Ψ S S' := by
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨S, left_ne_zero_of_mul hS, by_contra fun hn => right_ne_zero_of_mul hS ?_⟩
  exact if_neg hn

/-- **The identification of chains carries enhanced states to enhanced states**: the basis vector
of an enhanced state of the two parts goes to the basis vector of the enhanced state to which the
isotopy carries it. -/
theorem triangleIdentification_single_eq (R : Type u) [CommRing R] {S : EnhancedState D}
    {S' : EnhancedState D'} (h : IsCarriedTo a b c a' b' c' x y z e Ψ S S') :
    triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove (Pi.single S 1) =
      Pi.single S' 1 := by
  have hu := existsUnique_isCarriedTo hx hyz hxo hyo hzo ha' hb' hc' hmove
    (h.1.imp (fun h => h.1) fun h => ⟨h.1, h.2.1⟩)
  refine funext fun T => ?_
  rw [triangleIdentification_single, Pi.single_apply]
  exact if_congr ⟨fun hT => hu.unique hT h, fun hT => hT ▸ h⟩ rfl rfl

/-- **The identification of chains is determined by the isotopy.**  A linear map that carries the
basis vectors of the enhanced states of the two parts in the same way agrees with it on the chains
over these enhanced states. -/
theorem triangleIdentification_apply_eq {R : Type u} [CommRing R]
    {J : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R)}
    (hJ : ∀ S : EnhancedState D, S.state c = true ∨ S.state a = true ∧ S.state b = false →
      ∃ S' : EnhancedState D', J (Pi.single S 1) = Pi.single S' 1 ∧
        IsCarriedTo a b c a' b' c' x y z e Ψ S S')
    {v : EnhancedState D → R}
    (hv : ∀ S, v S ≠ 0 → S.state c = true ∨ S.state a = true ∧ S.state b = false) :
    triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove v = J v := by
  rw [pi_eq_sum_univ' v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, map_smul]
  by_cases h0 : v S = 0
  · rw [h0, zero_smul, zero_smul]
  obtain ⟨S', hS', h⟩ := hJ S (hv S h0)
  exact congrArg (v S • ·) ((triangleIdentification_single_eq hx hyz hxo hyo hzo ha' hb' hc' hmove R
    h).trans hS'.symm)

end Move

end StatementNotions
