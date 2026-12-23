/-
The multicurve induced under a 2–3 move exists and is unique.
-/
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Labels

/-!
# The induced multicurve of a 2–3 move

The arcs of the induced multicurve are given in the names of the vertices of the bipyramid.  The
arcs around a corner at an equatorial vertex that go to a pole are those of the old tetrahedron at
that pole, followed by those around the end of the old diagonal that do not pass through both old
triangles.  These lists satisfy the gluing conditions, and the conditions of `IsInduced` fix
them.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A list of directions as read from the other end and the other side. -/
def opposed (l : List Bool) : List Bool :=
  l.reverse.map not

theorem opposed_opposed (l : List Bool) : opposed (opposed l) = l := by
  simp [opposed, List.map_reverse, Function.comp_def]

theorem opposed_append (a b : List Bool) : opposed (a ++ b) = opposed b ++ opposed a := by
  simp [opposed]

theorem opposed_inj {a b : List Bool} (h : opposed a = opposed b) : a = b := by
  rw [← opposed_opposed a, h, opposed_opposed]

/-- If two crossing lists with two ends agree, the parts beyond what is common at either end
agree. -/
theorem opposed_drop_append {a b c d : List Bool} (h : a ++ opposed b = c ++ opposed d) :
    opposed (a.drop (min a.length c.length)) ++ c.drop (min a.length c.length) =
      opposed (b.drop (min b.length d.length)) ++ d.drop (min b.length d.length) := by
  rcases List.append_eq_append_iff.1 h with ⟨e, rfl, he⟩ | ⟨e, rfl, he⟩
  · have hb : b = d ++ opposed e := by
      rw [← opposed_opposed b, he, opposed_append, opposed_opposed]
    subst hb
    simp [opposed, Function.comp_def]
  · have hd : d = b ++ opposed e := by
      rw [← opposed_opposed d, he, opposed_append, opposed_opposed]
    subst hd
    simp [opposed]

/-- The arcs common at the two ends make up those at one end of each triangle. -/
theorem signedCount_take_add {a b c d : List Bool} (h : a ++ opposed b = c ++ opposed d) :
    signedCount (a.take (min a.length c.length)) + signedCount (b.take (min b.length d.length)) =
      signedCount a + signedCount d := by
  rcases List.append_eq_append_iff.1 h with ⟨e, rfl, he⟩ | ⟨e, rfl, he⟩
  · have hb : b = d ++ opposed e := by
      rw [← opposed_opposed b, he, opposed_append, opposed_opposed]
    subst hb
    simp [opposed]
  · have hd : d = b ++ opposed e := by
      rw [← opposed_opposed d, he, opposed_append, opposed_opposed]
    subst hd
    have he := signedCount_reverse_not e
    rw [List.map_reverse] at he
    simp [opposed, signedCount_append, he]
    ring

/-- The crossings of the side between the corners `x` and `y` of the triangle at `v`. -/
def crossing (A : Fin 5 → Fin 5 → List Bool) (v x y : Fin 5) : List Bool :=
  A v x ++ opposed (A v y)

theorem opposed_crossing (A : Fin 5 → Fin 5 → List Bool) (v x y : Fin 5) :
    opposed (crossing A v x y) = crossing A v y x := by
  rw [crossing, crossing, opposed_append, opposed_opposed]

namespace NormalMulticurve

variable {T : GluedTetrahedra M}

/-- Neighbouring sides are crossed in the same way. -/
theorem sideCrossings_neighbourSide (γ : T.NormalMulticurve) (t : T.Tet) (π : Perm (Fin 4)) (hπ : Perm.sign π = 1) :
    sideCrossings γ.arcs (T.neighbourSide t (π 1)).1 (T.gluingPerm t (π 1) * π * swap 2 3) =
      opposed (sideCrossings γ.arcs t π) := by
  obtain ⟨f, b, h⟩ := T.exists_side_eq (t, π 1)
  have h1 : π 1 = (T.side (f, b)).2 := (congrArg Prod.snd h).symm
  obtain rfl : (T.side (f, b)).1 = t := congrArg Prod.fst h
  rw [h1]
  cases b
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    exact γ.glue f π hπ h1
  · rw [neighbourSide_side_true, gluingPerm_side_true]
    have hσ : Perm.sign ((T.perm f)⁻¹ * π * swap 2 3) = 1 := by
      rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, γ.sign_perm, hπ,
        Perm.sign_swap (by decide)]
      rfl
    have hσ1 : ((T.perm f)⁻¹ * π * swap 2 3 : Perm (Fin 4)) 1 = (T.side (f, false)).2 := by
      rw [Perm.mul_apply, Perm.mul_apply, show swap (2 : Fin 4) 3 1 = 1 by decide, h1,
        Perm.inv_def, Equiv.symm_apply_eq, T.perm_apex]
    have hg := γ.glue f _ hσ hσ1
    rw [show T.perm f * ((T.perm f)⁻¹ * π * swap 2 3) * swap 2 3 = π by
      simp [mul_assoc, Equiv.swap_mul_self]] at hg
    exact (congrArg opposed hg).trans (opposed_opposed _) |>.symm

end NormalMulticurve

/-- Any other vertex is the third or the fourth of an ordering. -/
theorem eq_two_or_three : ∀ (π : Perm (Fin 4)) (b : Fin 4),
    b ≠ π 0 → b ≠ π 1 → b = π 2 ∨ b = π 3 := by
  decide +kernel

/-- The third equatorial vertex. -/
def thirdEquator (q v : Fin 5) : Fin 5 :=
  1 - q - v

theorem thirdEquator_spec : ∀ q v : Fin 5, ¬IsPole q → ¬IsPole v → v ≠ q →
    ¬IsPole (thirdEquator q v) ∧ thirdEquator q v ≠ q ∧ thirdEquator q v ≠ v ∧
      ∀ y, ¬IsPole y → y ≠ q → y ≠ v → y = thirdEquator q v := by
  unfold IsPole thirdEquator
  decide

/-- The old tetrahedron at a pole, with value `1` away from the pole `0`. -/
def poleTet (v : Fin 5) : Fin 2 :=
  if v = 0 then 0 else 1

theorem poleTet_eq : ∀ v j, IsPole v → v ≠ missedOld j → poleTet v = j := by
  unfold IsPole
  decide

namespace TwoThreeMove

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')
  (γ : T.NormalMulticurve)

/-- The arcs of `γ` at the corner named `(v, w)` of an old tetrahedron of the bipyramid. -/
def oldArcs (j : Fin 2) (v w : Fin 5) : List Bool :=
  γ.arcs (m.oldTet j) (m.oldVertex j v) (m.oldVertex j w)

/-- The number of arcs around the end `w` of an old diagonal at `v` that can pass through both old
triangles. -/
def commonLength (v w : Fin 5) : ℕ :=
  min (m.oldArcs γ 0 v w).length (m.oldArcs γ 1 v w).length

open Classical in
/-- The arcs of the induced multicurve at the corner named `(v, w)` of a new tetrahedron. -/
def newArcs (k : Fin 3) (v w : Fin 5) : List Bool :=
  if IsPole v then (if IsPole w then [] else m.oldArcs γ (poleTet v) v w)
  else if IsPole w then
    m.oldArcs γ (poleTet w) v w ++
      opposed ((m.oldArcs γ (poleTet w) v (thirdEquator (missedNew k) v)).drop
        (m.commonLength γ v (thirdEquator (missedNew k) v)))
  else (m.oldArcs γ 0 v w).take (m.commonLength γ v w)

theorem sideCrossings_oldTet (j : Fin 2) (π : Perm (Fin 4)) :
    sideCrossings γ.arcs (m.oldTet j) π =
      crossing (m.oldArcs γ j) (m.oldLabel j (π 0)) (m.oldLabel j (π 2)) (m.oldLabel j (π 3)) := by
  simp only [crossing, oldArcs, m.oldVertex_oldLabel]
  rfl

/-- The old diagonal is crossed in the same way in both old triangles. -/
theorem crossing_oldArcs_zero_one {v x y : Fin 5} (hv : ¬IsPole v) (hx : ¬IsPole x)
    (hy : ¬IsPole y) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    crossing (m.oldArcs γ 0) v x y = crossing (m.oldArcs γ 1) v x y := by
  have hlab {w : Fin 5} (hw : ¬IsPole w) : m.oldLabel 0 (m.oldVertex 0 w) = w :=
    m.oldLabel_oldVertex fun e => hw (e ▸ isPole_missedOld 0)
  have h0 : m.oldLabel 0 (m.oldVertex 0 0) = 0 := m.oldLabel_oldVertex (by decide)
  obtain ⟨π, hπ, hπ0, hπ1⟩ := exists_even_ordering (m.oldVertex 0 v) (m.oldVertex 0 0) fun e =>
    hv (Or.inl (by rw [← hlab hv, e, h0]))
  obtain ⟨hn, hg⟩ := m.neighbourSide_inner h0
  have hc := γ.sideCrossings_neighbourSide (m.oldTet 0) π hπ
  rw [hπ1, hn] at hc
  simp only [sideCrossings_oldTet, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
    show swap (2 : Fin 4) 3 2 = 3 by decide, show swap (2 : Fin 4) 3 3 = 2 by decide,
    hπ0, opposed_crossing] at hc
  have hne (i : Fin 4) (hi : i ≠ 1) : π i ≠ m.oldVertex 0 0 :=
    hπ1 ▸ π.injective.ne hi
  rw [hg _ (hπ0 ▸ hne 0 (by decide)), hg _ (hne 2 (by decide)), hg _ (hne 3 (by decide)),
    hlab hv] at hc
  have hmem {w : Fin 5} (hw : ¬IsPole w) (hwv : w ≠ v) :
      w = m.oldLabel 0 (π 2) ∨ w = m.oldLabel 0 (π 3) := by
    refine (eq_two_or_three π (m.oldVertex 0 w) (fun e => hwv ?_) fun e => hw (Or.inl ?_)).imp
      (fun e => by rw [← e, hlab hw]) fun e => by rw [← e, hlab hw]
    · rw [← hlab hw, e, hπ0, hlab hv]
    · rw [← hlab hw, e, hπ1, h0]
  have hc' := congrArg opposed hc
  simp only [opposed_crossing] at hc'
  rcases hmem hx (Ne.symm hvx) with rfl | rfl <;> rcases hmem hy (Ne.symm hvy) with h | h
  · exact absurd h.symm hxy
  · rw [h]; exact hc'.symm
  · rw [h]; exact hc.symm
  · exact absurd h.symm hxy

/-- The common parts of the arcs around an end of the old diagonal agree. -/
theorem take_oldArcs {v y : Fin 5} (hv : ¬IsPole v) (hy : ¬IsPole y) (hvy : v ≠ y) (j : Fin 2) :
    (m.oldArcs γ j v y).take (m.commonLength γ v y) =
      (m.oldArcs γ 0 v y).take (m.commonLength γ v y) := by
  fin_cases j
  · rfl
  obtain ⟨hz, hzy, hzv, -⟩ := thirdEquator_spec y v hy hv hvy
  have h := congrArg (List.take (m.commonLength γ v y))
    (m.crossing_oldArcs_zero_one γ hv hy hz hvy hzv.symm hzy.symm)
  rw [crossing, crossing, List.take_append_of_le_length (show m.commonLength γ v y ≤ _ from
      min_le_left _ _),
    List.take_append_of_le_length (show m.commonLength γ v y ≤ _ from min_le_right _ _)] at h
  exact h.symm

/-- An outer side is crossed by the new arcs as by the old ones. -/
theorem crossing_newArcs_outer {j : Fin 2} {k : Fin 3} {v x y : Fin 5}
    (hv : v ≠ missedOld j ∧ v ≠ missedNew k) (hx : x ≠ missedOld j ∧ x ≠ missedNew k)
    (hy : y ≠ missedOld j ∧ y ≠ missedNew k) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    crossing (m.newArcs γ k) v x y = crossing (m.oldArcs γ j) v x y := by
  have key : ∀ (j : Fin 2) (k : Fin 3) (v x y : Fin 5), v ≠ missedOld j → v ≠ missedNew k →
      x ≠ missedOld j → x ≠ missedNew k → y ≠ missedOld j → y ≠ missedNew k →
      v ≠ x → v ≠ y → x ≠ y →
      (IsPole v ∧ ¬IsPole x ∧ ¬IsPole y) ∨ (¬IsPole v ∧ IsPole x ∧ ¬IsPole y) ∨
        (¬IsPole v ∧ ¬IsPole x ∧ IsPole y) := by
    unfold IsPole
    decide
  have pole {x y : Fin 5} (hv0 : ¬IsPole v) (hx0 : IsPole x) (hy0 : ¬IsPole y)
      (hxj : x ≠ missedOld j) (hyk : y ≠ missedNew k) (hvy : v ≠ y) :
      crossing (m.newArcs γ k) v x y = crossing (m.oldArcs γ j) v x y := by
    obtain ⟨-, -, -, huniq⟩ :=
      thirdEquator_spec (missedNew k) v (missedNew_not_isPole k) hv0 hv.2
    rw [crossing, crossing, newArcs, newArcs, if_neg hv0, if_pos hx0, if_neg hv0, if_neg hy0,
      ← huniq y hy0 hyk hvy.symm, poleTet_eq x j hx0 hxj, List.append_assoc, ← opposed_append,
      ← m.take_oldArcs γ hv0 hy0 hvy j, List.take_append_drop]
  obtain ⟨hv0, hx0, hy0⟩ | ⟨hv0, hx0, hy0⟩ | ⟨hv0, hx0, hy0⟩ :=
    key j k v x y hv.1 hv.2 hx.1 hx.2 hy.1 hy.2 hvx hvy hxy
  · rw [crossing, crossing, newArcs, newArcs, if_pos hv0, if_neg hx0, if_pos hv0, if_neg hy0,
      poleTet_eq v j hv0 hv.1]
  · exact pole hv0 hx0 hy0 hx.1 hy.2 hvy
  · exact opposed_inj (by rw [opposed_crossing, opposed_crossing, pole hv0 hy0 hx0 hy.1 hx.2 hvx])

/-- The new tetrahedra are crossed in the same way along their triangles at the new edge. -/
theorem crossing_newArcs_inner {k l : Fin 3} (hkl : k ≠ l) {v x y : Fin 5}
    (hv : v ≠ missedNew k ∧ v ≠ missedNew l) (hx : x ≠ missedNew k ∧ x ≠ missedNew l)
    (hy : y ≠ missedNew k ∧ y ≠ missedNew l) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    crossing (m.newArcs γ k) v x y = crossing (m.newArcs γ l) v x y := by
  have key : ∀ (k l : Fin 3) (v x y : Fin 5), k ≠ l → v ≠ missedNew k → v ≠ missedNew l →
      x ≠ missedNew k → x ≠ missedNew l → y ≠ missedNew k → y ≠ missedNew l →
      v ≠ x → v ≠ y → x ≠ y →
      IsPole v ∨ (¬IsPole v ∧ ((x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0)) ∧
        thirdEquator (missedNew k) v = missedNew l ∧
          thirdEquator (missedNew l) v = missedNew k) := by
    unfold IsPole thirdEquator
    decide
  obtain hv0 | ⟨hv0, hxy', hk, hl⟩ :=
    key k l v x y hkl hv.1 hv.2 hx.1 hx.2 hy.1 hy.2 hvx hvy hxy
  · simp only [crossing, newArcs, if_pos hv0]
  have main : crossing (m.newArcs γ k) v 0 4 = crossing (m.newArcs γ l) v 0 4 := by
    have h := opposed_drop_append (m.crossing_oldArcs_zero_one γ hv0 (missedNew_not_isPole l)
      (missedNew_not_isPole k) hv.2 hv.1 (missedNew_injective.ne hkl.symm))
    simp only [crossing, newArcs, if_neg hv0, if_pos (show IsPole 0 from Or.inl rfl),
      if_pos (show IsPole 4 from Or.inr rfl), show poleTet 0 = 0 from rfl,
      show poleTet 4 = 1 from rfl, hk, hl, opposed_append, opposed_opposed, List.append_assoc,
      commonLength]
    rw [← List.append_assoc (opposed _) ((m.oldArcs γ 1 v (missedNew l)).drop _), h,
      List.append_assoc]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hxy'
  · exact main
  · exact opposed_inj (by rw [opposed_crossing, opposed_crossing, main])

open Classical in
/-- The arcs of the induced multicurve. -/
def inducedArcs : T'.Tet → Fin 4 → Fin 4 → List Bool :=
  Function.extend m.newTet
    (fun k a c => if a = c then [] else m.newArcs γ k (m.newLabel k a) (m.newLabel k c))
    fun t => if h : t ∉ Set.range m.newTet then γ.arcs (m.keep.symm ⟨t, h⟩).1 else fun _ _ => []

theorem inducedArcs_newTet (k : Fin 3) {a c : Fin 4} (h : a ≠ c) :
    m.inducedArcs γ (m.newTet k) a c = m.newArcs γ k (m.newLabel k a) (m.newLabel k c) := by
  rw [inducedArcs, m.newTet_injective.extend_apply, if_neg h]

theorem inducedArcs_keep (t : {t : T.Tet // t ∉ Set.range m.oldTet}) :
    m.inducedArcs γ (m.keep t).1 = γ.arcs t.1 := by
  rw [inducedArcs, Function.extend_apply' _ _ _ (m.keep t).2, dif_pos (m.keep t).2]
  simp

theorem inducedArcs_self (t : T'.Tet) (a : Fin 4) : m.inducedArcs γ t a a = [] := by
  by_cases h : t ∈ Set.range m.newTet
  · obtain ⟨k, rfl⟩ := h
    rw [inducedArcs, m.newTet_injective.extend_apply, if_pos rfl]
  · rw [inducedArcs, Function.extend_apply' _ _ _ h, dif_pos h, γ.arcs_self]

theorem inducedArcs_ideal (t : T'.Tet) (a c : Fin 4) (ha : ¬T'.ideal t a) :
    m.inducedArcs γ t a c = [] := by
  by_cases h : t ∈ Set.range m.newTet
  · obtain ⟨k, rfl⟩ := h
    rcases eq_or_ne a c with rfl | hac
    · exact m.inducedArcs_self γ _ a
    have hold : ∀ j w, m.newLabel k a ≠ missedOld j → m.oldArcs γ j (m.newLabel k a) w = [] :=
      fun j w hj => γ.arcs_ideal _ _ _ fun hi =>
        ha ((m.ideal_bipyramid j _ k a (m.oldLabel_oldVertex hj).symm).2 hi)
    have hpole : ∀ v : Fin 5, IsPole v → v ≠ missedOld (poleTet v) := by
      unfold IsPole
      decide
    rw [m.inducedArcs_newTet γ k hac, newArcs]
    by_cases hv : IsPole (m.newLabel k a)
    · rw [if_pos hv, hold _ _ (hpole _ hv)]
      split_ifs <;> rfl
    · have hne : ∀ j, m.newLabel k a ≠ missedOld j := fun j e => hv (e ▸ isPole_missedOld j)
      simp [hv, hold _ _ (hne _), opposed]
  · rw [inducedArcs, Function.extend_apply' _ _ _ h, dif_pos h]
    refine γ.arcs_ideal _ _ _ fun hi => ha ?_
    have := (m.ideal_keep (m.keep.symm ⟨t, h⟩) a).2 hi
    rwa [Equiv.apply_symm_apply] at this

theorem sideCrossings_inducedArcs_newTet (k : Fin 3) (π : Perm (Fin 4)) :
    sideCrossings (m.inducedArcs γ) (m.newTet k) π = crossing (m.newArcs γ k)
      (m.newLabel k (π 0)) (m.newLabel k (π 2)) (m.newLabel k (π 3)) := by
  simp only [sideCrossings, crossing,
    m.inducedArcs_newTet γ k (π.injective.ne (show (0 : Fin 4) ≠ 2 by decide)),
    m.inducedArcs_newTet γ k (π.injective.ne (show (0 : Fin 4) ≠ 3 by decide))]
  rfl

/-- Corresponding sides are crossed in the same way. -/
theorem sideCrossings_inducedArcs {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Perm (Fin 4)}
    (h : m.SideCorr x x' φ) (π : Perm (Fin 4)) (h1 : π 1 = x.2) :
    sideCrossings (m.inducedArcs γ) x'.1 (φ * π) = sideCrossings γ.arcs x.1 π := by
  obtain ⟨hx, rfl, rfl⟩ | ⟨j, k, hj, hl, rfl, rfl⟩ := h.cases
  · simp only [sideCrossings, one_mul, inducedArcs_keep]
  have hlab (i : Fin 4) (hi : i ≠ 1) :
      m.newLabel k ((m.outerMap j k * π) i) = m.oldLabel j (π i) ∧
        m.oldLabel j (π i) ≠ missedOld j ∧ m.oldLabel j (π i) ≠ missedNew k :=
    have hx : π i ≠ x.2 := h1 ▸ π.injective.ne hi
    ⟨by rw [Perm.mul_apply, m.newLabel_outerMap_of_ne hl hx], m.oldLabel_ne j _,
      fun e => hx (m.oldLabel_injective j (e.trans hl.symm))⟩
  have hne {a b : Fin 4} (hab : a ≠ b) : m.oldLabel j (π a) ≠ m.oldLabel j (π b) :=
    (m.oldLabel_injective j).ne (π.injective.ne hab)
  obtain ⟨e0, d0⟩ := hlab 0 (by decide)
  obtain ⟨e2, d2⟩ := hlab 2 (by decide)
  obtain ⟨e3, d3⟩ := hlab 3 (by decide)
  have key := m.crossing_newArcs_outer γ d0 d2 d3 (hne (a := 0) (b := 2) (by decide))
    (hne (a := 0) (b := 3) (by decide)) (hne (a := 2) (b := 3) (by decide))
  rw [hj, sideCrossings_oldTet, ← key, sideCrossings_inducedArcs_newTet, e0, e2, e3]

/-- The multicurve induced by `γ`. -/
def induced (h : ∀ f, Perm.sign (T'.perm f) = -1) : T'.NormalMulticurve where
  arcs := m.inducedArcs γ
  arcs_self := m.inducedArcs_self γ
  arcs_ideal := m.inducedArcs_ideal γ
  sign_perm := h
  glue f π hπ h1 := by
    show _ = opposed _
    rw [← neighbourSide_side_false, ← gluingPerm_side_false]
    generalize T'.side (f, false) = x' at h1 ⊢
    obtain ⟨k, l, hkl, hx, hl⟩ | ⟨x, φ, hc⟩ := m.inner_or_sideCorr x'
    · obtain ⟨t, a⟩ := x'
      simp only at hx hl h1
      subst hx h1
      obtain ⟨hn, hg⟩ := m.neighbourSide_newTet hkl hl
      have hlab (i : Fin 4) (hi : i ≠ 1) :
          m.newLabel k (π i) ≠ missedNew k ∧ m.newLabel k (π i) ≠ missedNew l :=
        ⟨m.newLabel_ne k _, hl ▸ (m.newLabel_injective k).ne (π.injective.ne hi)⟩
      have hne {a b : Fin 4} (hab : a ≠ b) : m.newLabel k (π a) ≠ m.newLabel k (π b) :=
        (m.newLabel_injective k).ne (π.injective.ne hab)
      rw [hn]
      simp only [sideCrossings_inducedArcs_newTet, Perm.mul_apply,
        show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (2 : Fin 4) 3 2 = 3 by decide,
        show swap (2 : Fin 4) 3 3 = 2 by decide, opposed_crossing]
      rw [hg _ (π.injective.ne (by decide)), hg _ (π.injective.ne (by decide)),
        hg _ (π.injective.ne (by decide)), m.crossing_newArcs_inner γ hkl (hlab 0 (by decide))
          (hlab 3 (by decide)) (hlab 2 (by decide)) (hne (by decide)) (hne (by decide))
          (hne (by decide))]
    · obtain ⟨y', ψ, hy⟩ := m.exists_sideCorr_neighbourSide hc
      obtain ⟨hn, hg⟩ := m.glue_outer x x' φ hc y' ψ hy
      have h1' : (φ⁻¹ * π) 1 = x.2 := by
        rw [Perm.mul_apply, h1, Perm.inv_def, Equiv.symm_apply_eq, hc.apply]
      have hσ : Perm.sign (φ⁻¹ * π) = 1 := by
        rw [Perm.sign_mul, Perm.sign_inv, hc.sign, hπ, mul_one]
      have hX := m.sideCrossings_inducedArcs γ hc (φ⁻¹ * π) h1'
      rw [mul_inv_cancel_left] at hX
      have hY := m.sideCrossings_inducedArcs γ hy
        (T.gluingPerm x.1 x.2 * (φ⁻¹ * π) * swap 2 3) (by
          rw [Perm.mul_apply, Perm.mul_apply, show swap (2 : Fin 4) 3 1 = 1 by decide, h1',
            gluingPerm_apply_self])
      have hc' := γ.sideCrossings_neighbourSide x.1 (φ⁻¹ * π) hσ
      rw [h1'] at hc'
      rw [hn, hg, hX, ← hc', ← hY]
      simp only [mul_assoc]

theorem isInduced_induced (h : ∀ f, Perm.sign (T'.perm f) = -1) : m.IsInduced γ (m.induced γ h) := by
  refine ⟨fun t a c => congrFun (congrFun (m.inducedArcs_keep γ t) a) c,
    fun x x' φ hc π _ h1 => m.sideCrossings_inducedArcs γ hc π h1, ?_, ?_, ?_⟩
  · intro j k a c a' c' ha hc hla hlc
    have hne : a' ≠ c' := fun e => hc (by rw [← hlc, ← e, hla]; exact ha)
    show m.inducedArcs γ _ _ _ = _
    rw [m.inducedArcs_newTet γ k hne, hla, hlc, newArcs, if_pos ha, if_neg hc,
      poleTet_eq _ j ha (m.oldLabel_ne j a), oldArcs, m.oldVertex_oldLabel, m.oldVertex_oldLabel]
  · intro k a c hne ha hc
    show m.inducedArcs γ _ _ _ = _
    rw [m.inducedArcs_newTet γ k hne, newArcs, if_pos ha, if_pos hc]
  · intro k a c b d a' c' hne ha hc la lc lb ld
    show m.inducedArcs γ _ _ _ = _
    rw [m.inducedArcs_newTet γ k hne, newArcs, if_neg ha, if_neg hc]
    have ea := la ▸ m.oldVertex_oldLabel 0 a
    have ec := lc ▸ m.oldVertex_oldLabel 0 c
    have eb := lb ▸ m.oldVertex_oldLabel 1 b
    have ed := ld ▸ m.oldVertex_oldLabel 1 d
    simp only [commonLength, oldArcs, ea, ec, eb, ed]

/-- Only one multicurve is induced. -/
theorem IsInduced.eq {m : TwoThreeMove T T'} {γ : T.NormalMulticurve}
    {γ₁ γ₂ : T'.NormalMulticurve} (h₁ : m.IsInduced γ γ₁) (h₂ : m.IsInduced γ γ₂) : γ₁ = γ₂ := by
  refine NormalMulticurve.ext (funext fun t => ?_)
  by_cases ht : t ∉ Set.range m.newTet
  · obtain ⟨s, hs⟩ := m.keep.surjective ⟨t, ht⟩
    obtain rfl : (m.keep s).1 = t := congrArg Subtype.val hs
    exact funext fun a => funext fun c => (h₁.1 s a c).trans (h₂.1 s a c).symm
  obtain ⟨k, rfl⟩ := not_not.1 ht
  have equator {a c : Fin 4} (hac : a ≠ c) (ha : ¬IsPole (m.newLabel k a))
      (hc : ¬IsPole (m.newLabel k c)) :
      γ₁.arcs (m.newTet k) a c = γ₂.arcs (m.newTet k) a c := by
    have hl (j : Fin 2) {v : Fin 5} (hv : ¬IsPole v) : m.oldLabel j (m.oldVertex j v) = v :=
      m.oldLabel_oldVertex fun e => hv (e ▸ isPole_missedOld j)
    exact (h₁.2.2.2.2 k _ _ _ _ a c hac ha hc (hl 0 ha) (hl 0 hc) (hl 1 ha) (hl 1 hc)).trans
      (h₂.2.2.2.2 k _ _ _ _ a c hac ha hc (hl 0 ha) (hl 0 hc) (hl 1 ha) (hl 1 hc)).symm
  have hpole : ∀ v : Fin 5, IsPole v → v ≠ missedOld (poleTet v) := by
    unfold IsPole
    decide
  have hpole₂ : ∀ v w : Fin 5, IsPole v → IsPole w → w ≠ missedOld (poleTet v) → w = v := by
    unfold IsPole
    decide
  refine funext fun a => funext fun c => ?_
  rcases eq_or_ne a c with rfl | hac
  · rw [γ₁.arcs_self, γ₂.arcs_self]
  by_cases ha : IsPole (m.newLabel k a)
  · by_cases hc : IsPole (m.newLabel k c)
    · rw [h₁.2.2.2.1 k a c hac ha hc, h₂.2.2.2.1 k a c hac ha hc]
    · set j := poleTet (m.newLabel k a)
      have la := m.oldLabel_oldVertex (hpole _ ha)
      have lc := m.oldLabel_oldVertex (j := j) (v := m.newLabel k c)
        fun e => hc (e ▸ isPole_missedOld j)
      exact (h₁.2.2.1 j k _ _ a c (by rw [la]; exact ha) (by rw [lc]; exact hc) la.symm
        lc.symm).trans (h₂.2.2.1 j k _ _ a c (by rw [la]; exact ha) (by rw [lc]; exact hc)
          la.symm lc.symm).symm
  by_cases hc : IsPole (m.newLabel k c)
  swap
  · exact equator hac ha hc
  set j := poleTet (m.newLabel k c) with hj
  have lu := m.oldLabel_oldVertex (j := j) (v := m.newLabel k a)
    fun e => ha (e ▸ isPole_missedOld j)
  have lq := m.oldLabel_oldVertex (missedOld_ne_missedNew j k).symm
  obtain ⟨π, hπ, hπ0, hπ1⟩ := exists_even_ordering (m.oldVertex j (m.newLabel k a))
    (m.oldVertex j (missedNew k)) fun e => m.newLabel_ne k a (by rw [← lu, e, lq])
  set σ := m.outerMap j k * π with hσ
  have hσ0 : σ 0 = a := m.newLabel_injective k (by
    rw [hσ, Perm.mul_apply, hπ0, m.newLabel_outerMap_of_ne lq
      (fun e => m.newLabel_ne k a (by rw [← lu, e, lq])), lu])
  have hσ1 : m.newLabel k (σ 1) = missedOld j := by
    rw [hσ, Perm.mul_apply, hπ1, m.newLabel_outerMap, lq, Equiv.swap_apply_right]
  have hc1 : c ≠ σ 1 := fun e => hpole _ hc (by rw [← hj, ← hσ1, e])
  have hσne {i : Fin 4} (hi : i ≠ 1) : m.newLabel k (σ i) ≠ missedOld j := by
    rw [← hσ1]
    exact (m.newLabel_injective k).ne (σ.injective.ne hi)
  have hother {i : Fin 4} (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hi : σ i ≠ c) :
      γ₁.arcs (m.newTet k) (σ 0) (σ i) = γ₂.arcs (m.newTet k) (σ 0) (σ i) := by
    refine equator (σ.injective.ne hi0.symm) (by rw [hσ0]; exact ha) fun h => hi ?_
    exact m.newLabel_injective k (hpole₂ _ _ hc h (hσne hi1))
  have hx := m.sideCorr_outer lq
  have hcross := (h₁.2.1 _ _ _ hx π hπ hπ1).trans (h₂.2.1 _ _ _ hx π hπ hπ1).symm
  simp only [sideCrossings, ← hσ] at hcross
  rcases eq_two_or_three σ c (hσ0 ▸ hac.symm) hc1 with hc' | hc'
  · rw [hother (i := 3) (by decide) (by decide) (hc' ▸ σ.injective.ne (by decide))] at hcross
    rw [← hσ0, hc']
    exact List.append_cancel_right hcross
  · rw [hother (i := 2) (by decide) (by decide) (hc' ▸ σ.injective.ne (by decide))] at hcross
    rw [← hσ0, hc']
    exact opposed_inj (List.append_cancel_left hcross)

/-- A multicurve away from the bipyramid, read in the new triangulation, is induced. -/
theorem isInduced_of_avoids {m : TwoThreeMove T T'} {γ : T.NormalMulticurve} (h : m.Avoids γ)
    {γ' : T'.NormalMulticurve} (hkeep : ∀ t a c, γ'.arcs (m.keep t).1 a c = γ.arcs t.1 a c)
    (hnew : ∀ k a c, γ'.arcs (m.newTet k) a c = []) : m.IsInduced γ γ' := by
  refine ⟨hkeep, fun x x' φ hc π _ _ => ?_, fun j k a c a' c' _ _ _ _ => by rw [hnew, h],
    fun k a c _ _ _ => hnew k a c, fun k a c b d a' c' _ _ _ _ _ _ _ => by
      rw [hnew, h, List.take_nil]⟩
  obtain ⟨hx, rfl, rfl⟩ | ⟨j, k, hj, -, rfl, -⟩ := hc.cases
  · simp only [sideCrossings, one_mul, hkeep]
  · simp only [sideCrossings, hnew, hj, h j]

end TwoThreeMove

end TuraevViro.GluedTetrahedra

end
