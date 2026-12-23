import Canon.Lemmas.SharedLemmas.Switch.YangLee.Squash

/-!
# Erasing the sides between two columns of faces

`mergedNets` are the string nets that the faces of the last column fix. Their restriction to the
labellings that are trivial on the erased sides identifies them with the string nets of the torus
with one column less, and carries the loop of every other face to a loop of that torus.
-/

namespace SharedLemmas.GoldenNet

open YangLeeNet

/-- Corners with a trivial leg force equal sides before and after. -/
theorem corner_of_leg_false {K : Type*} [CommRing K] (p : Param K) (u v : Bool) :
    corner p false u u v v = if u || v then 1 else 0 := by
  cases u <;> cases v <;> simp [corner, admissible]

/-- The four corners at the ends of an erased side, after one loop has made it `τ` and the next
has erased it again. -/
theorem corner_erase {K : Type*} [CommRing K] (p : Param K) (u v a b a' b' : Bool) :
    p.d * (corner p u u false a true * corner p a true u false b *
        (corner p v false v true a' * corner p a' v true b' false)) =
      if a = b ∧ a' = b' then (if (u || a) && (v || a') then 1 else 0) else 0 := by
  have h1 := p.s_pow_four
  cases u <;> cases v <;> cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [corner, admissible, block, Param.d, Param.sInv] <;> grind

/-- With a trivial leg, unequal sides have weight zero. -/
theorem corner_of_leg_false_ne {K : Type*} [CommRing K] (p : Param K) (u v w : Bool) (h : v ≠ w) :
    corner p false u u v w = 0 := by
  cases u <;> cases v <;> cases w <;> simp_all [corner, admissible]

variable {K : Type*} [CommRing K] (p : Param K) {a m : ℕ}

/-- The labels of the two faces next to an erased side, in terms of those of the merged face. -/
theorem weight_merge (L X x y : Fin 6 → Bool) (hx : x 1 = true) (hy : y 4 = false) :
    p.d * (weight p ![X 5, X 2, L 2, L 3, L 4, false] ![X 5, false, X 2, X 3, X 4, X 5] x *
        weight p ![L 0, L 1, false, x 2, x 0, L 5] ![X 0, X 1, X 2, X 2, x 1, X 5] y) =
      if x 5 = x 0 ∧ x 0 = y 5 ∧ x 2 = y 3 ∧ y 3 = y 2 then
        weight p L X ![y 0, y 1, x 2, x 3, x 4, x 5] else 0 := by
  simp only [weight, Fin.prod_univ_six, hx]
  simp only [Fin.reduceAdd, Matrix.cons_val, hx, hy]
  have hid := corner_erase p (X 5) (X 2) (x 0) (y 5) (x 2) (y 3)
  split_ifs with h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    rw [if_pos ⟨h2, h3⟩] at hid
    simp only [← h4, ← h3, ← h2, ← h1] at hid ⊢
    simp only [corner_of_leg_false]
    have e2 : corner p (L 1) (X 1) (X 2) (y 1) (x 2) *
        (if X 2 || x 2 then (1 : K) else 0) = corner p (L 1) (X 1) (X 2) (y 1) (x 2) := by
      split_ifs with hh
      · rw [mul_one]
      · simp [corner, Bool.eq_false_iff.2 hh]
    have e5 : corner p (L 4) (X 4) (X 5) (x 4) (x 5) *
        (if X 5 || x 5 then (1 : K) else 0) = corner p (L 4) (X 4) (X 5) (x 4) (x 5) := by
      split_ifs with hh
      · rw [mul_one]
      · simp [corner, Bool.eq_false_iff.2 hh]
    have e25 : (if (X 5 || x 5) && (X 2 || x 2) then (1 : K) else 0) =
        (if X 5 || x 5 then 1 else 0) * (if X 2 || x 2 then 1 else 0) := by
      cases X 5 || x 5 <;> cases X 2 || x 2 <;> simp
    rw [e25] at hid
    linear_combination
      (corner p (L 0) (X 0) (X 1) (y 0) (y 1) * corner p (L 1) (X 1) (X 2) (y 1) (x 2) *
        corner p (L 2) (X 2) (X 3) (x 2) (x 3) * corner p (L 3) (X 3) (X 4) (x 3) (x 4) *
        corner p (L 4) (X 4) (X 5) (x 4) (x 5) * corner p (L 5) (X 5) (X 0) (x 5) (y 0) *
        (if X 5 || x 5 then 1 else 0) * (if X 2 || x 2 then 1 else 0)) * hid +
      (corner p (L 0) (X 0) (X 1) (y 0) (y 1) * corner p (L 2) (X 2) (X 3) (x 2) (x 3) *
        corner p (L 3) (X 3) (X 4) (x 3) (x 4) * corner p (L 5) (X 5) (X 0) (x 5) (y 0)) *
        (((if X 2 || x 2 then 1 else 0) + 1) * (if X 5 || x 5 then 1 else 0) ^ 2 *
          corner p (L 4) (X 4) (X 5) (x 4) (x 5)) * e2 +
      (corner p (L 0) (X 0) (X 1) (y 0) (y 1) * corner p (L 1) (X 1) (X 2) (y 1) (x 2) *
        corner p (L 2) (X 2) (X 3) (x 2) (x 3) * corner p (L 3) (X 3) (X 4) (x 3) (x 4) *
        corner p (L 5) (X 5) (X 0) (x 5) (y 0)) * ((if X 5 || x 5 then 1 else 0) + 1) * e5
  · by_cases h' : x 0 = y 5 ∧ x 2 = y 3
    · rcases Decidable.not_and_iff_or_not.1 (fun hh : x 5 = x 0 ∧ y 3 = y 2 =>
        h ⟨hh.1, h'.1, h'.2, hh.2⟩) with h5 | h3
      · simp [corner_of_leg_false_ne p _ _ _ h5]
      · simp [corner_of_leg_false_ne p _ _ _ (Ne.symm h3)]
    · rw [if_neg h'] at hid
      linear_combination
        (corner p (L 2) (X 2) (X 3) (x 2) (x 3) * corner p (L 3) (X 3) (X 4) (x 3) (x 4) *
          corner p (L 4) (X 4) (X 5) (x 4) (x 5) * corner p false (X 5) (X 5) (x 5) (x 0) *
          corner p (L 0) (X 0) (X 1) (y 0) (y 1) * corner p (L 1) (X 1) (X 2) (y 1) (y 2) *
          corner p false (X 2) (X 2) (y 2) (y 3) * corner p (L 5) (X 5) (X 0) (y 5) (y 0)) * hid

/-- The pairs of relabellings that occur in a merge correspond to the relabellings of the merged
face. -/
theorem sum_pairs_of_merge (F : (Fin 6 → Bool) → (Fin 6 → Bool) → K) :
    (∑ x, ∑ y, if x 1 = true ∧ y 4 = false ∧ x 5 = x 0 ∧ x 0 = y 5 ∧ x 2 = y 3 ∧ y 3 = y 2 then
        F x y else 0) =
      ∑ z : Fin 6 → Bool, F ![z 5, true, z 2, z 3, z 4, z 5] ![z 0, z 1, z 2, z 2, false, z 5] := by
  let pair : (Fin 6 → Bool) → (Fin 6 → Bool) × (Fin 6 → Bool) := fun z =>
    (![z 5, true, z 2, z 3, z 4, z 5], ![z 0, z 1, z 2, z 2, false, z 5])
  have inj : Function.Injective pair := fun z z' h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    funext k
    fin_cases k
    · exact congrFun h2 0
    · exact congrFun h2 1
    · exact congrFun h1 2
    · exact congrFun h1 3
    · exact congrFun h1 4
    · exact congrFun h1 5
  rw [← Fintype.sum_prod_type', eq_comm]
  refine Fintype.sum_of_injective pair inj _ _ (fun q hq => if_neg fun h => hq ?_) fun z => ?_
  · obtain ⟨h1, h4, h50, h05, h23, h32⟩ := h
    refine ⟨![q.2 0, q.2 1, q.1 2, q.1 3, q.1 4, q.1 5], Prod.ext ?_ ?_⟩ <;> funext k <;>
      fin_cases k <;> simp [pair, h1, h4, h50, ← h05, h23, h32]
  · exact (if_pos ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).symm

variable [NeZero m]

/-- Two edges become the same edge only along a chain through a merged pair of faces. -/
theorem eq_of_squashEdge_eq {t : Fin 3} {i : ZMod a} {J : ZMod m} (h2 : t ≠ 2 ∨ J ≠ -1)
    {e e' : TorusEdge a (m + 1)} (he : squashEdge e = some (t, i, J))
    (he' : squashEdge e' = some (t, i, J)) : e = e' := by
  obtain ⟨t₁, i₁, J₁⟩ := e
  obtain ⟨t₂, i₂, J₂⟩ := e'
  have key : ∀ (t₀ : Fin 3) (i₀ : ZMod a) (J₀ : ZMod (m + 1)),
      squashEdge (t₀, i₀, J₀) = some (t, i, J) → J₀ ≠ -2 := by
    intro t₀ i₀ J₀ h hJ
    rw [hJ, squashEdge_neg_two] at h
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h2.elim (fun h2 => h2 h.1.symm) fun h2 => h2 h.2.2.symm
  have k1 := key _ _ _ he
  have k2 := key _ _ _ he'
  rw [squashEdge_of_ne k1, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at he
  rw [squashEdge_of_ne k2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at he'
  rw [he.1, he'.1, he.2.1, he'.2.1, squashIndex_inj k1 k2 (he.2.2.trans he'.2.2.symm)]

/-- The edges of a chain through a merged pair of faces. -/
theorem eq_of_squashEdge_eq_chain {e : TorusEdge a (m + 1)} {i : ZMod a}
    (he : squashEdge e = some (2, i, -1)) :
    e = (0, i, -2) ∨ e = (2, i, -2) ∨ e = (2, i, -1) := by
  obtain ⟨t, i', J⟩ := e
  by_cases hJ : J = -2
  · subst hJ
    rw [squashEdge_neg_two] at he
    fin_cases t <;> simp at he ⊢ <;> simp [he]
  · rw [squashEdge_of_ne hJ, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at he
    have : J = -1 := squashIndex_inj hJ neg_one_ne_neg_two (he.2.2.trans squashIndex_neg_one.symm)
    simp [he.1, he.2.1, this]

section

variable (ha : a ≠ 1) (hm : 2 ≤ m)


/-- A face outside the merged columns becomes a face: on lifted labellings the two loops
agree. -/
theorem loop_liftLabel_of_ne (i : ZMod a) {J : ZMod (m + 1)} (h1 : J ≠ -1) (h2 : J ≠ -2)
    (φ : (TorusEdge a (m + 1) → Bool) → K) (c : TorusEdge a m → Bool) :
    (face ha (by omega) (i, J)).loop p φ (liftLabel c) =
      (face (b := m) ha (by omega) (i, squashIndex J)).loop p (fun d => φ (liftLabel d)) c := by
  have h3 : J - 1 ≠ -2 := fun h => h1 (by linear_combination h)
  have hsI : squashIndex J ≠ -1 := fun h =>
    h1 (squashIndex_inj h2 neg_one_ne_neg_two (h.trans squashIndex_neg_one.symm))
  have hside : ∀ k, squashEdge (faceSide (i, J) k) = some (faceSide (i, squashIndex J) k) := by
    intro k
    fin_cases k <;>
      simp [faceSide, squashEdge_of_ne h2, squashEdge_of_ne h3, squashIndex_sub_one h1]
  have hleg : ∀ k, liftLabel c (faceLeg (i, J) k) = c (faceLeg (i, squashIndex J) k) := by
    intro k
    fin_cases k <;>
      simp [faceLeg, liftLabel_of_ne c _ _ h2, liftLabel_of_ne c _ _ h3, liftLabel_two,
        squashIndex_sub_one h1, squashIndex_add_one h2]
  have hval : ∀ k, liftLabel c (faceSide (i, J) k) = c (faceSide (i, squashIndex J) k) := fun k =>
    liftLabel_of_squashEdge (hside k)
  rw [Hexagon.loop_apply, Hexagon.loop_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  · simp only [Hexagon.weightAt, Function.comp_def, face, hleg, hval]
  · congr 1
    funext e
    by_cases he : ∃ k, faceSide (i, J) k = e
    · obtain ⟨k, rfl⟩ := he
      rw [liftLabel_of_squashEdge (hside k)]
      exact ((face ha _ (i, J)).relabel_side _ x k).trans
        ((face (b := m) ha _ (i, squashIndex J)).relabel_side c x k).symm
    · push Not at he
      rw [(face ha _ (i, J)).relabel_of_forall_ne _ _ he, liftLabel, liftLabel]
      rcases hs : squashEdge e with _ | e'
      · rfl
      · refine ((face (b := m) ha _ _).relabel_of_forall_ne c x fun k hk => ?_).symm
        refine he k ?_
        obtain ⟨t, i', J'⟩ := e'
        refine eq_of_squashEdge_eq (t := t) (i := i') (J := J') ?_ ?_ hs
        · change faceSide (i, squashIndex J) k = _ at hk
          fin_cases k <;> simp [faceSide, Prod.ext_iff] at hk <;> simp [← hk.1, ← hk.2.2, hsI]
        · rw [hside]; exact congrArg some hk

omit [NeZero m] in
/-- The sides of the two faces next to an erased side. -/
theorem faceSide_neg_two (i : ZMod a) :
    faceSide (b := m + 1) (i, -2) = ![(0, i, -2), (1, i + 1, -2), (2, i + 1, -2),
        (0, i + 1, -2 - 1), (1, i + 1, -2 - 1), (2, i, -2)] ∧
      faceSide (b := m + 1) (i, -1) = ![(0, i, -1), (1, i + 1, -1), (2, i + 1, -1),
        (0, i + 1, -2), (1, i + 1, -2), (2, i, -1)] := by
  refine ⟨rfl, ?_⟩
  rw [faceSide, show (-1 : ZMod (m + 1)) - 1 = -2 by ring]

include hm in
/-- The corner weights of a pair of faces with the erased side between them are those of the
merged face, after a loop in the first has made that side `τ` and one in the second has erased
it again. -/
theorem weightAt_merge (i : ZMod a) (c : TorusEdge a m → Bool) (x y : Fin 6 → Bool)
    (hx : x 1 = true) (hy : y 4 = false) :
    p.d * ((face ha (by omega) (i, -2)).weightAt p (liftLabel c) x *
      (face ha (by omega) (i, -1)).weightAt p
        ((face (b := m + 1) ha (by omega) (i, -2)).relabel (liftLabel c) x) y) =
      if x 5 = x 0 ∧ x 0 = y 5 ∧ x 2 = y 3 ∧ y 3 = y 2 then
        (face (b := m) ha (by omega) (i, -1)).weightAt p c ![y 0, y 1, x 2, x 3, x 4, x 5]
      else 0 := by
  have ha1 : (1 : ZMod a) ≠ 0 := fun h => by
    have := faceSide_injective (b := m + 1) ha (by omega) (0, 0) (a₁ := 5) (a₂ := 2)
      (by simp [faceSide, h])
    simp at this
  have hb1 : (1 : ZMod (m + 1)) ≠ 0 := fun h => neg_one_ne_neg_two (by linear_combination h)
  have hb2 : (1 : ZMod (m + 1)) + 1 ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 (m + 1)).1
      (by push_cast; linear_combination h))
    omega
  obtain ⟨hP, -⟩ := faceSide_neg_two (m := m) i
  have e0 : (-1 : ZMod (m + 1)) + 1 = 0 := by ring
  have e1 : (-2 : ZMod (m + 1)) + 1 = -1 := by ring
  have e3 : (-2 : ZMod (m + 1)) - 1 ≠ -2 := fun h => hb1 (by linear_combination -h)
  have e4 : (-1 : ZMod (m + 1)) - 1 = -2 := by ring
  have e5 : i + 2 = i + 1 + 1 := by ring
  have s0 : squashIndex (0 : ZMod (m + 1)) = (0 : ZMod m) := by
    unfold squashIndex
    rw [if_neg fun h => hb1 (by linear_combination h), ZMod.val_zero, Nat.cast_zero]
  have s3 : squashIndex ((-2 : ZMod (m + 1)) - 1) = (-1 : ZMod m) - 1 := by
    rw [squashIndex_sub_one neg_one_ne_neg_two.symm, squashIndex_neg_two]
  have out : ∀ e, (∀ k, faceSide (i, -2) k ≠ e) →
      (face (b := m + 1) ha (by omega) (i, -2)).relabel (liftLabel c) x e = liftLabel c e :=
    fun e he => Hexagon.relabel_of_forall_ne _ _ _ he
  have inn : ∀ k, (face (b := m + 1) ha (by omega) (i, -2)).relabel (liftLabel c) x
      (faceSide (i, -2) k) = x k := Hexagon.relabel_side _ _ x
  have i0 := inn 0
  have i1 := inn 1
  have i2 := inn 2
  simp only [hP, Matrix.cons_val] at i0 i1 i2
  have c0 : (-2 : ZMod (m + 1)) ≠ 0 := fun h => hb2 (by linear_combination -h)
  have c1 : (-2 : ZMod (m + 1)) - 1 ≠ -1 := fun h => hb2 (by linear_combination -h)
  have c2 : (-2 : ZMod (m + 1)) ≠ -1 := neg_one_ne_neg_two.symm
  have c3 : i + 1 ≠ i + 1 + 1 := fun h => ha1 (by linear_combination -h)
  have c4 : i ≠ i + 1 := fun h => ha1 (by linear_combination -h)
  have n0 := out (2, i, 0) fun k => by rw [hP]; fin_cases k <;> simp [c0]
  have n1 := out (0, i + 1, -1) fun k => by rw [hP]; fin_cases k <;> simp [c1, c2]
  have n2 := out (1, i + 1 + 1, -2) fun k => by rw [hP]; fin_cases k <;> simp [c3, e3]
  have n5 := out (1, i, -1) fun k => by rw [hP]; fin_cases k <;> simp [c1, c2]
  have q0 := out (0, i, -1) fun k => by rw [hP]; fin_cases k <;> simp [c1, c2]
  have q1 := out (1, i + 1, -1) fun k => by rw [hP]; fin_cases k <;> simp [c1, c2]
  have q2 := out (2, i + 1, -1) fun k => by rw [hP]; fin_cases k <;> simp [c2]
  have q3 := out (0, i + 1, -2) fun k => by rw [hP]; fin_cases k <;> simp [c4, e3]
  have q5 := out (2, i, -1) fun k => by rw [hP]; fin_cases k <;> simp [c2]
  refine Eq.trans ?_ (weight_merge p (fun k => c (faceLeg (i, -1) k))
    (fun k => c (faceSide (i, -1) k)) x y hx hy)
  congr 2
  · unfold Hexagon.weightAt
    congr 1 <;> funext k <;> fin_cases k <;>
      simp [face, faceSide, faceLeg, e1, liftLabel_erased, liftLabel_two,
        liftLabel_chain c 0 (by decide), squashIndex_neg_two, squashIndex_neg_one,
        liftLabel_of_ne c _ _ e3, s3]
  · generalize hR : (face (b := m + 1) ha (by omega) (i, -2)).relabel (liftLabel c) x = R
      at i0 i1 i2 n0 n1 n2 n5 q0 q1 q2 q3 q5 ⊢
    unfold Hexagon.weightAt
    congr 1 <;> funext k <;> fin_cases k <;>
      simp [face, faceSide, faceLeg, e0, e4, e5, i0, i1, i2, n0, n1, n2, n5, q0,
        q1, q2, q3, q5, liftLabel_erased,
        liftLabel_two, liftLabel_chain c 0 (by decide),
        liftLabel_of_ne c _ _ neg_one_ne_neg_two, squashIndex_neg_one, s0]

include hm in
/-- Relabelling the pair of faces next to an erased side, with the side trivial at the end, is
the lift of relabelling the merged face. -/
theorem relabel_merge (i : ZMod a) (c : TorusEdge a m → Bool) (z : Fin 6 → Bool) :
    (face (b := m + 1) ha (by omega) (i, -1)).relabel
        ((face (b := m + 1) ha (by omega) (i, -2)).relabel (liftLabel c)
          ![z 5, true, z 2, z 3, z 4, z 5]) ![z 0, z 1, z 2, z 2, false, z 5] =
      liftLabel ((face (b := m) ha (by omega) (i, -1)).relabel c z) := by
  obtain ⟨hP, hQ⟩ := faceSide_neg_two (m := m) i
  have hb1 : (1 : ZMod (m + 1)) ≠ 0 := fun h => neg_one_ne_neg_two (by linear_combination h)
  have e3 : (-2 : ZMod (m + 1)) - 1 ≠ -2 := fun h => hb1 (by linear_combination -h)
  have s3 : squashIndex ((-2 : ZMod (m + 1)) - 1) = (-1 : ZMod m) - 1 := by
    rw [squashIndex_sub_one neg_one_ne_neg_two.symm, squashIndex_neg_two]
  funext e
  have mval : ∀ k, (face (b := m) ha (by omega) (i, -1)).relabel c z (faceSide (i, -1) k) = z k :=
    Hexagon.relabel_side _ c z
  have m0 := mval 0
  have m1 := mval 1
  have m2 := mval 2
  have m3 := mval 3
  have m4 := mval 4
  have m5 := mval 5
  simp [faceSide] at m0 m1 m2 m3 m4 m5
  by_cases hq : ∃ k, faceSide (b := m + 1) (i, -1) k = e
  · obtain ⟨k, rfl⟩ := hq
    refine (Hexagon.relabel_side _ _ _ k).trans ?_
    rw [hQ]
    fin_cases k <;> simp [liftLabel_erased, liftLabel_chain _ 0 (by decide),
      liftLabel_of_ne _ _ _ neg_one_ne_neg_two, squashIndex_neg_one, m0, m1, m2, m5]
  · push Not at hq
    rw [Hexagon.relabel_of_forall_ne _ _ _ hq]
    by_cases hp : ∃ k, faceSide (b := m + 1) (i, -2) k = e
    · obtain ⟨k, rfl⟩ := hp
      refine (Hexagon.relabel_side _ _ _ k).trans ?_
      rw [hP]
      fin_cases k
      all_goals first
        | exact absurd (show faceSide (b := m + 1) (i, -1) 4 = faceSide (i, -2) 1 by
            simp [hP, hQ]) (hq 4)
        | simp [liftLabel_two, liftLabel_chain _ 0 (by decide), squashIndex_neg_two,
            liftLabel_of_ne _ _ _ e3, s3, m2, m3, m4, m5]
    · push Not at hp
      rw [Hexagon.relabel_of_forall_ne _ _ _ hp, liftLabel, liftLabel]
      rcases hs : squashEdge e with _ | e'
      · rfl
      · refine (Hexagon.relabel_of_forall_ne _ c z fun k hk => ?_).symm
        change faceSide (i, -1) k = e' at hk
        subst hk
        have u2 : ∀ (t : Fin 3) (i' : ZMod a),
            squashEdge (t, i', (-1 : ZMod (m + 1))) = some (t, i', (-1 : ZMod m)) :=
          fun t i' => by rw [squashEdge_of_ne neg_one_ne_neg_two, squashIndex_neg_one]
        have u3 : ∀ (t : Fin 3) (i' : ZMod a),
            squashEdge (t, i', (-2 : ZMod (m + 1)) - 1) = some (t, i', (-1 : ZMod m) - 1) :=
          fun t i' => by rw [squashEdge_of_ne e3, s3]
        fin_cases k <;> simp [faceSide] at hs
        · exact hq 0 (by rw [hQ]; exact eq_of_squashEdge_eq (Or.inl (by decide)) (u2 0 i) hs)
        · exact hq 1 (by rw [hQ]; exact eq_of_squashEdge_eq (Or.inl (by decide)) (u2 1 (i + 1)) hs)
        · rcases eq_of_squashEdge_eq_chain hs with rfl | rfl | rfl
          · exact hq 3 (by rw [hQ]; rfl)
          · exact hp 2 (by rw [hP]; rfl)
          · exact hq 2 (by rw [hQ]; rfl)
        · exact hp 3 (by rw [hP]; exact eq_of_squashEdge_eq (Or.inl (by decide)) (u3 0 (i + 1)) hs)
        · exact hp 4 (by rw [hP]; exact eq_of_squashEdge_eq (Or.inl (by decide)) (u3 1 (i + 1)) hs)
        · rcases eq_of_squashEdge_eq_chain hs with rfl | rfl | rfl
          · exact hp 0 (by rw [hP]; rfl)
          · exact hp 5 (by rw [hP]; rfl)
          · exact hq 5 (by rw [hQ]; rfl)

include hm in
/-- A pair of merged faces becomes a face: on lifted labellings, and for a function fixed by
the second face of the pair, the loop of the first is the loop of the merged face. -/
theorem loop_liftLabel_merged (i : ZMod a) (h0 : IsUnit (1 + p.d ^ 2))
    {φ : (TorusEdge a (m + 1) → Bool) → K} (hφ : (face ha (by omega) (i, -1)).IsFixed p φ)
    (c : TorusEdge a m → Bool) :
    (face ha (by omega) (i, -2)).loop p φ (liftLabel c) =
      (face (b := m) ha (by omega) (i, -1)).loop p (fun d => φ (liftLabel d)) c := by
  obtain ⟨hP, hQ⟩ := faceSide_neg_two (m := m) i
  set P := face (b := m + 1) ha (by omega) (i, -2) with hPdef
  set Q := face (b := m + 1) ha (by omega) (i, -1) with hQdef
  have hP1 : ∀ x, x 1 = false → P.weightAt p (liftLabel c) x = 0 := fun x hx => by
    rw [Hexagon.weightAt, weight]
    refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
    simp [hPdef, face, faceSide, liftLabel_erased, corner, hx]
  have h41 : Q.side 4 = P.side 1 := by
    change faceSide (i, -1) 4 = faceSide (i, -2) 1
    rw [hP, hQ]; rfl
  rw [Hexagon.loop_apply, Hexagon.loop_apply]
  calc
    ∑ x, P.weightAt p (liftLabel c) x * φ (P.relabel (liftLabel c) x) =
        ∑ x, ∑ y, if x 1 = true ∧ y 4 = false then
          p.d * (P.weightAt p (liftLabel c) x * Q.weightAt p (P.relabel (liftLabel c) x) y) *
            φ (Q.relabel (P.relabel (liftLabel c) x) y) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      cases hx : x 1
      · rw [hP1 x hx, zero_mul]
        exact (Finset.sum_eq_zero fun y _ => if_neg (by simp)).symm
      · rw [eq_loop_of_isFixed_side p Q 4 hφ h0 (c := P.relabel (liftLabel c) x)
          (by rw [h41, P.relabel_side, hx]), Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y 4 = false
        · rw [if_pos hy, if_pos ⟨rfl, hy⟩]
          ring
        · rw [if_neg hy, if_neg (fun h => hy h.2)]
          simp
    _ = ∑ x, ∑ y, if x 1 = true ∧ y 4 = false ∧ x 5 = x 0 ∧ x 0 = y 5 ∧ x 2 = y 3 ∧ y 3 = y 2 then
          (face (b := m) ha (by omega) (i, -1)).weightAt p c ![y 0, y 1, x 2, x 3, x 4, x 5] *
            φ (Q.relabel (P.relabel (liftLabel c) x) y) else 0 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : x 1 = true ∧ y 4 = false
      · rw [if_pos h, hPdef, hQdef, weightAt_merge p ha hm i c x y h.1 h.2, ite_mul, zero_mul]
        simp only [h.1, h.2, true_and]
      · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1⟩]
    _ = _ := by
      rw [sum_pairs_of_merge]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hPdef, hQdef, relabel_merge ha hm]
      congr 2
      funext k
      fin_cases k <;> rfl

end

end SharedLemmas.GoldenNet
