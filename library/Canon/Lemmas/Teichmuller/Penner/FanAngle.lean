/-
Horocyclic segments of a vector model as sums of the segments in the corners between them.
-/
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Teichmuller.MondelloBracket

/-!
# The fan at a cusp and Mondello's generalized angles

The corners at a cusp of a lifted triangulation follow each other counterclockwise as the corners
round the vertex below do.  In a vector model the horocyclic segment between the geodesics from
the cusp of `u` to those of `a` and `b` has length `|det (a, b)| / (|det (u, a)| |det (u, b)|)`,
and these lengths add up by the Plücker relation.  So generalized angles are such segments and
the horocycle is the sum of the segments in the corners round its puncture.

## Main statements

* `Teichmuller.cornerSucc_eq`: the next corner.
* `Teichmuller.generalizedAngle_add_swap`: two opposite angles make up the whole round.
* `Teichmuller.exists_corner_fan`: the corners at a cusp over the iterates of `cornerSucc`.
* `Teichmuller.sum_cornerLength_eq`: sums of consecutive segments.
* `Teichmuller.exists_generalizedAngle_eq`: generalized angles as segments.
* `Teichmuller.horocycleLength_eq_sum_cornerLength`: the horocycle.
-/

open Filter Topology FareySet FareySet.IdealTriangulation

noncomputable section

namespace Teichmuller

section Orbit

variable {S F E : Type*} [TopologicalSpace S] {T₁ : Surface.IdealTriangulation S F E}

/-- A generalized angle stops before one round of the puncture is complete. -/
theorem find_iterate_lt_minimalPeriod {p q : F × Fin 3}
    [DecidablePred fun m => (cornerSucc T₁)^[m] p = q]
    (hper : 0 < Function.minimalPeriod (cornerSucc T₁) p)
    (hex : ∃ m, (cornerSucc T₁)^[m] p = q) :
    Nat.find hex < Function.minimalPeriod (cornerSucc T₁) p := by
  obtain ⟨m, hm⟩ := hex
  have h : (cornerSucc T₁)^[m % Function.minimalPeriod (cornerSucc T₁) p] p = q :=
    Function.iterate_mod_minimalPeriod_eq.trans hm
  exact (Nat.find_le h).trans_lt (Nat.mod_lt _ hper)

/-- **The two generalized angles between different ends at a puncture make up the whole round.** -/
theorem generalizedAngle_add_swap (y : E → ℝ) {p q : F × Fin 3} (hpq : p ≠ q)
    (hper : 0 < Function.minimalPeriod (cornerSucc T₁) p)
    (hex : ∃ m, (cornerSucc T₁)^[m] p = q) :
    generalizedAngle T₁ y p q + generalizedAngle T₁ y q p =
      ∑ i ∈ Finset.range (Function.minimalPeriod (cornerSucc T₁) p),
        cornerLength T₁ y ((cornerSucc T₁)^[i] p) := by
  classical
  set d := Function.minimalPeriod (cornerSucc T₁) p with hd
  set k := Nat.find hex with hk
  have hkd : k < d := find_iterate_lt_minimalPeriod hper hex
  have hkq : (cornerSucc T₁)^[k] p = q := Nat.find_spec hex
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hpq (by rwa [h] at hkq)
  have hback : (cornerSucc T₁)^[d - k] q = p := by
    rw [← hkq, ← Function.iterate_add_apply, Nat.sub_add_cancel hkd.le, hd,
      Function.iterate_minimalPeriod]
  have hex' : ∃ m, (cornerSucc T₁)^[m] q = p := ⟨_, hback⟩
  have hfind : Nat.find hex' = d - k := (Nat.find_eq_iff hex').2 ⟨hback, fun i hi he => by
    rw [← hkq, ← Function.iterate_add_apply] at he
    have := Nat.le_of_dvd (by omega) (Function.IsPeriodicPt.minimalPeriod_dvd he)
    rw [← hd] at this
    omega⟩
  rw [generalizedAngle, dif_pos hex, generalizedAngle, dif_pos hex']
  conv_rhs => rw [← Nat.add_sub_cancel' hkd.le, Finset.sum_range_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr (congrArg _ (by convert hk.symm)) fun i _ => rfl
  · refine Finset.sum_congr (congrArg _ (by convert hfind)) fun i _ => ?_
    rw [← hkq, ← Function.iterate_add_apply, add_comm]

end Orbit

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G X] [SimplyConnectedSpace X]
  {pr : X → S} {cusp : C → Filter X} {F E : Type*}
  {T : FareySet.IdealTriangulation G pr cusp E} {T₁ : Surface.IdealTriangulation S F E}
  {π : C × C × C → F × Fin 3}
  (hlab : ∀ v x y : C, IsCorner T.label v x y →
    T.label s(v, x) = some (T₁.side (π (v, x, y)).1 (π (v, x, y)).2))
  (hrot : ∀ v x y : C, IsCorner T.label v x y →
    π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
  (hsurj : ∀ c : F × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = c)
  (heq : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
    (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
  (hinn : ∀ i, T.IsInnerEdge i)

include hinn in
/-- Every corner at a cusp is followed by one across its second side. -/
theorem exists_next_corner {v x y : C} (hc : IsCorner T.label v x y) :
    ∃ z, IsCorner T.label v y z := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hc.2.2.2
  have hedge : T.IsEdge s(y, v) := Option.isSome_iff_exists.2 ⟨i, hi⟩
  obtain ⟨c, hc'⟩ := hinn i y v hi
  obtain ⟨z, hz, h1, h2⟩ := T.exists_face hedge hc'
  refine ⟨z, hz.cyclic_right, ?_, h1, h2⟩
  rw [Sym2.eq_swap]
  exact hedge

include hlab hrot heq in
/-- The corner across the second side is glued to the first. -/
theorem cornerGlued_of_isCorner {v x y z : C} (hc : IsCorner T.label v x y)
    (hc' : IsCorner T.label v y z) :
    Surface.CornerGlued T₁.side (π (v, y, z)) (π (v, x, y)) := by
  have hr : IsCorner T.label y v x := hc.rotate.rotate
  have e : π (y, v, x) = ((π (v, x, y)).1, (π (v, x, y)).2 + 2) := by
    rw [hrot x y v hc.rotate, hrot v x y hc, add_assoc]
    rfl
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := (heq _ _ _ _ _ _ hc' hr).1 (h.trans e.symm)
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    obtain ⟨hgv, hgy, -⟩ := hg
    have hg2 : g ^ 2 = 1 := T.eq_one_of_smul_eq (g ^ 2) v y hc.ne_fst_thd
      (by rw [sq, mul_smul, hgv, hgy]) (by rw [sq, mul_smul, hgy, hgv])
    rw [T.eq_one_of_pow_eq_one g 2 two_ne_zero hg2, one_smul] at hgv
    exact hc.ne_fst_thd hgv
  · have h1 := hlab y v x hr
    rw [e, Sym2.eq_swap, hlab v y z hc'] at h1
    exact Option.some_injective _ h1

include hlab hrot heq in
/-- **The next corner round the puncture lies under the next corner at the cusp.** -/
theorem cornerSucc_eq {v x y z : C} (hc : IsCorner T.label v x y)
    (hc' : IsCorner T.label v y z) : cornerSucc T₁ (π (v, x, y)) = π (v, y, z) := by
  have h := cornerGlued_of_isCorner hlab hrot heq hc hc'
  have hex : ∃ q, Surface.CornerGlued T₁.side q (π (v, x, y)) := ⟨_, h⟩
  rw [cornerSucc, dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  rcases T₁.side_le_two hex.choose ((π (v, x, y)).1, (π (v, x, y)).2 + 2) (π (v, y, z)) h2
    h.2.symm with e | e | e
  · exact absurd e h1
  · exact absurd e.symm h.1
  · exact e

include hlab hrot hsurj heq hinn in
/-- The passage to the next corner is injective. -/
theorem cornerSucc_injective : Function.Injective (cornerSucc T₁) := by
  have key : ∀ p, Surface.CornerGlued T₁.side (cornerSucc T₁ p) p := fun p => by
    obtain ⟨v, x, y, hc, rfl⟩ := hsurj p
    obtain ⟨z, hc'⟩ := exists_next_corner hinn hc
    exact cornerSucc_eq hlab hrot heq hc hc' ▸ cornerGlued_of_isCorner hlab hrot heq hc hc'
  intro p q hpq
  obtain ⟨h1, h2⟩ := key p
  obtain ⟨h3, h4⟩ := key q
  rw [← hpq] at h3 h4
  rcases T₁.side_le_two (p.1, p.2 + 2) (cornerSucc T₁ p) (q.1, q.2 + 2) h2.symm h4 with e | e | e
  · exact absurd e.symm h1
  · exact absurd e h3
  · simpa [Prod.ext_iff] using e

include hlab hrot hsurj heq hinn in
/-- Every corner comes back to itself round its puncture. -/
theorem minimalPeriod_cornerSucc_pos (p : F × Fin 3) :
    0 < Function.minimalPeriod (cornerSucc T₁) p :=
  have := T₁.finite_faces
  Function.minimalPeriod_pos_of_mem_periodicPts
    ((cornerSucc_injective hlab hrot hsurj heq hinn).mem_periodicPts p)

include hlab hrot heq hinn in
/-- **The corners at a cusp, one after the other.** -/
theorem exists_corner_fan {v x y : C} (hc : IsCorner T.label v x y) :
    ∃ w : ℕ → C, w 0 = x ∧ w 1 = y ∧ (∀ i, IsCorner T.label v (w i) (w (i + 1))) ∧
      ∀ i, π (v, w i, w (i + 1)) = (cornerSucc T₁)^[i] (π (v, x, y)) := by
  let β := {q : C × C // IsCorner T.label v q.1 q.2}
  have hnext : ∀ q : β, ∃ q' : β, q'.1.1 = q.1.2 := fun q => by
    obtain ⟨z, hz⟩ := exists_next_corner hinn q.2
    exact ⟨⟨(q.1.2, z), hz⟩, rfl⟩
  choose nx hnx using hnext
  let u : ℕ → β := fun i => nx^[i] ⟨(x, y), hc⟩
  have hu : ∀ i, (u (i + 1)).1.1 = (u i).1.2 := fun i => by
    simp only [u, Function.iterate_succ', Function.comp_apply]
    exact hnx _
  have hw : ∀ i, IsCorner T.label v (u i).1.1 (u (i + 1)).1.1 := fun i => by
    rw [hu]
    exact (u i).2
  refine ⟨fun i => (u i).1.1, rfl, hu 0, hw, fun i => ?_⟩
  induction i with
  | zero => simp only [hu 0]; rfl
  | succ i ih =>
    rw [Function.iterate_succ', Function.comp_apply, ← ih]
    exact (cornerSucc_eq hlab hrot heq (hw i) (hw (i + 1))).symm

variable {u : C → ℝ × ℝ} {y : E → ℝ}
  (hlen : ∀ a b i, T.label s(a, b) = some i → |vecDet (u a) (u b)| = y i)

include hlab hrot hlen in
/-- The segment in a corner. -/
theorem cornerLength_eq_abs_vecDet {v a b : C} (hc : IsCorner T.label v a b) :
    cornerLength T₁ y (π (v, a, b)) =
      |vecDet (u a) (u b)| / (|vecDet (u v) (u a)| * |vecDet (u v) (u b)|) := by
  have e : π (b, v, a) = ((π (v, a, b)).1, (π (v, a, b)).2 + 2) := by
    rw [hrot a b v hc.rotate, hrot v a b hc, add_assoc]
    rfl
  have h1 := hlab a b v hc.rotate
  have h2 := hlab b v a hc.rotate.rotate
  rw [hrot v a b hc] at h1
  rw [e, Sym2.eq_swap] at h2
  rw [cornerLength, hlen _ _ _ h1, hlen _ _ _ (hlab v a b hc), hlen _ _ _ h2]

variable (hpos : ∀ a b c, IsCorner T.label a b c → 0 < vecDet3 (u a) (u b) (u c))

include hlab hrot hlen hpos in
/-- **Consecutive segments add up.** -/
theorem sum_cornerLength_eq {v : C} {w : ℕ → C} {p₀ : F × Fin 3}
    (hw : ∀ i, IsCorner T.label v (w i) (w (i + 1)))
    (hπ : ∀ i, π (v, w i, w (i + 1)) = (cornerSucc T₁)^[i] p₀) (k : ℕ) :
    ∑ i ∈ Finset.range k, cornerLength T₁ y ((cornerSucc T₁)^[i] p₀) =
      vecDet (u (w k)) (u (w 0)) / (vecDet (u v) (u (w 0)) * vecDet (u v) (u (w k))) := by
  induction k with
  | zero => simp [vecDet, mul_comm]
  | succ k ih =>
    have h3 := hpos _ _ _ (hw k)
    obtain ⟨h1, -, h2⟩ := vecDet3_ne_zero h3
    have h0 : vecDet (u v) (u (w 0)) ≠ 0 := (vecDet3_ne_zero (hpos _ _ _ (hw 0))).1
    have h2' : vecDet (u v) (u (w (k + 1))) ≠ 0 := by
      rw [vecDet_swap]; exact neg_ne_zero.2 h2
    have hd : |vecDet (u (w k)) (u (w (k + 1)))| /
        (|vecDet (u v) (u (w k))| * |vecDet (u v) (u (w (k + 1)))|) =
        vecDet (u (w (k + 1))) (u (w k)) /
          (vecDet (u v) (u (w k)) * vecDet (u v) (u (w (k + 1)))) := by
      rw [vecDet_swap (u (w k)) (u (w (k + 1))), ← abs_mul, ← abs_div,
        ← abs_neg, ← neg_div]
      refine abs_of_nonneg (le_of_lt ?_)
      simp only [vecDet3, vecDet_swap (u v) (u (w (k + 1)))] at h3
      rcases (mul_ne_zero h1 h2').lt_or_gt with hn | hn
      · exact div_pos_of_neg_of_neg (by nlinarith) hn
      · exact div_pos (by nlinarith) hn
    rw [Finset.sum_range_succ, ih, ← hπ, cornerLength_eq_abs_vecDet hlab hrot hlen (hw k), hd,
      div_add_div _ _ (mul_ne_zero h0 h1) (mul_ne_zero h1 h2'),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h0 h1) (mul_ne_zero h1 h2')) (mul_ne_zero h0 h2')]
    simp only [vecDet]
    ring

include hlab hrot hlen hpos in
/-- Consecutive segments add up to the segment between their ends. -/
theorem sum_cornerLength_eq_abs {v : C} {w : ℕ → C} {p₀ : F × Fin 3}
    (hw : ∀ i, IsCorner T.label v (w i) (w (i + 1)))
    (hπ : ∀ i, π (v, w i, w (i + 1)) = (cornerSucc T₁)^[i] p₀) (k : ℕ) :
    ∑ i ∈ Finset.range k, cornerLength T₁ y ((cornerSucc T₁)^[i] p₀) =
      |vecDet (u (w 0)) (u (w k))| / (|vecDet (u v) (u (w 0))| * |vecDet (u v) (u (w k))|) := by
  have h0 : 0 ≤ ∑ i ∈ Finset.range k, cornerLength T₁ y ((cornerSucc T₁)^[i] p₀) :=
    Finset.sum_nonneg fun i _ => by
      rw [← hπ, cornerLength_eq_abs_vecDet hlab hrot hlen (hw i)]
      positivity
  rw [← abs_of_nonneg h0, sum_cornerLength_eq hlab hrot hlen hpos hw hπ, abs_div, abs_mul,
    vecDet_swap (u (w 0)) (u (w k)), abs_neg]

include hlab hrot heq hinn hlen hpos in
/-- **A generalized angle is a horocyclic segment**: over the end at the corner `p` and over an
end at the corner `q` at the same puncture lie edges from one cusp `v` to `a` and `b`, the second
`k` corners after the first, and the generalized angle is the segment between them. -/
theorem exists_generalizedAngle_eq {v x x' : C} {p q : F × Fin 3}
    (hc : IsCorner T.label v x x') (hp : π (v, x, x') = p)
    (hex : ∃ m, (cornerSucc T₁)^[m] p = q) :
    ∃ b b' : C, IsCorner T.label v b b' ∧ π (v, b, b') = q ∧
      generalizedAngle T₁ y p q =
        |vecDet (u x) (u b)| / (|vecDet (u v) (u x)| * |vecDet (u v) (u b)|) := by
  classical
  obtain ⟨w, hw0, -, hw, hπ⟩ := exists_corner_fan hlab hrot heq hinn hc
  rw [hp] at hπ
  refine ⟨w (Nat.find hex), w (Nat.find hex + 1), hw _, (hπ _).trans (Nat.find_spec hex), ?_⟩
  rw [generalizedAngle, dif_pos hex, ← hw0]
  convert sum_cornerLength_eq_abs hlab hrot hlen hpos hw hπ (Nat.find hex)

include hlab hrot hsurj heq hinn in
/-- After one period a generator of the stabiliser of the cusp has carried the first edge. -/
theorem exists_generator_smul_eq {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface j g n) {v : C} {w : ℕ → C} {p₀ : F × Fin 3}
    (hw : ∀ i, IsCorner T.label v (w i) (w (i + 1)))
    (hπ : ∀ i, π (v, w i, w (i + 1)) = (cornerSucc T₁)^[i] p₀) :
    ∃ a : G, a ≠ 1 ∧ MulAction.stabilizer G v = Subgroup.zpowers a ∧
      a • w 0 = w (Function.minimalPeriod (cornerSucc T₁) p₀) := by
  have := T.isFareyAction
  obtain ⟨a, ha1, ha, hfor⟩ := exists_stabilizer_forwards hS T (hw 0).ne_fst_snd
  have hav : a • v = v := by
    rw [← MulAction.mem_stabilizer_iff, ha]
    exact Subgroup.mem_zpowers a
  set m := Function.minimalPeriod (cornerSucc T₁) p₀ with hm
  have hm0 : 0 < m := minimalPeriod_cornerSucc_pos hlab hrot hsurj heq hinn p₀
  have hend : π (v, w 0, w 1) = π (v, w m, w (m + 1)) := by
    rw [hπ, hπ, hm, Function.iterate_minimalPeriod]
    rfl
  obtain ⟨g', hg⟩ := (heq _ _ _ _ _ _ (hw 0) (hw m)).1 hend
  simp only [Prod.smul_mk, Prod.mk.injEq] at hg
  obtain ⟨hgv, hg0, -⟩ := hg
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have hlt : ∀ {z z' : C}, sbtw v z z' ↔ v < z ∧ z < z' := fun {z z'} => by
    have := hbot z
    have := hbot z'
    simp only [hL]
    grind
  have hmono : StrictMono w := strictMono_nat_of_lt_succ fun i => (hlt.1 (hw i).1).2
  have ha_mono : StrictMono fun z : C => a • z := fun z z' hz => by
    rcases (hbot z).eq_or_lt with rfl | hzv
    · refine lt_of_le_of_ne ?_ fun e => hz.ne (MulAction.injective a e)
      change a • v ≤ a • z'
      rw [hav]
      exact hbot _
    · have h := (sbtw_smul_iff a).2 (hlt.2 ⟨hzv, hz⟩)
      rw [hav] at h
      exact (hlt.1 h).2
  have hfirst : w 0 < a • w 0 := (hlt.1 hfor).2
  -- the edge carried by the generator is met within a period
  have hle : a • w 0 ≤ w m := by
    obtain ⟨e, he⟩ : g' ∈ Subgroup.zpowers a := ha ▸ MulAction.mem_stabilizer_iff.2 hgv
    simp only at he
    have hpow : ∀ k : ℕ, w 0 ≤ a ^ k • w 0 := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul]
        exact hfirst.le.trans (ha_mono.monotone ih)
    obtain ⟨k, rfl | rfl⟩ := e.eq_nat_or_neg
    · obtain rfl | hk := Nat.eq_zero_or_pos k
      · rw [← he, Nat.cast_zero, zpow_zero, one_smul] at hg0
        exact absurd (hmono.injective hg0) hm0.ne
      · rw [← hg0, ← he, zpow_natCast, ← Nat.sub_add_cancel hk, pow_succ', mul_smul]
        exact ha_mono.monotone (hpow _)
    · rw [← he, zpow_neg, zpow_natCast, inv_smul_eq_iff] at hg0
      have h1 : a ^ k • w 0 < a ^ k • w m := by
        clear hg0 he
        induction k with
        | zero => simpa using hmono hm0
        | succ k ih =>
          rw [pow_succ', mul_smul, mul_smul]
          exact ha_mono ih
      rw [← hg0] at h1
      exact absurd (hpow k) h1.not_ge
  obtain ⟨i, hi, hi1, hi2⟩ : ∃ i < m, w i < a • w 0 ∧ a • w 0 ≤ w (i + 1) := by
    by_contra! hne
    have : ∀ i ≤ m, w i < a • w 0 := fun i hi => by
      induction i with
      | zero => exact hfirst
      | succ i ih => exact hne i (Nat.lt_of_succ_le hi) (ih (Nat.le_of_succ_le hi))
    exact (this m le_rfl).not_ge hle
  have hca : IsCorner T.label v (a • w 0) (a • w 1) := hav ▸ isCorner_smul T.label_smul a (hw 0)
  have hi3 : a • w 0 = w (i + 1) := by
    rcases hi2.eq_or_lt with h | h
    · exact h
    have hn := T.not_crosses s(v, a • w 0) s(w i, w (i + 1)) hca.2.1 (hw i).2.2.1
    rw [crosses_iff] at hn
    have := (hlt.1 (hw i).1).1
    simp only [hL] at hn
    grind
  refine ⟨a, ha1, ha, ?_⟩
  -- that corner is over the first
  have hc' : IsCorner T.label v (w (i + 1)) (a • w 1) := hi3 ▸ hca
  have h' : a • w 1 = w (i + 2) := by
    have hc'' := hw (i + 1)
    refine face_unique_of_label T.not_crosses hc'.1.cyclic_left hc''.1.cyclic_left hc'.2.2.1
      hc'.2.2.2 hc''.2.2.1 hc''.2.2.2
  have hper : (cornerSucc T₁)^[i + 1] p₀ = p₀ := by
    refine (hπ (i + 1)).symm.trans (((heq _ _ _ _ _ _ (hw 0) (hw (i + 1))).2
      ⟨a, ?_⟩).symm.trans (hπ 0))
    simp only [Prod.smul_mk, hav, hi3, h', zero_add]
  have hdvd : m ∣ i + 1 := Function.IsPeriodicPt.minimalPeriod_dvd hper
  rw [hi3, le_antisymm (Nat.le_of_dvd (Nat.succ_pos i) hdvd) hi]

include hlab hrot hsurj heq hinn hlen hpos in
/-- **The horocycle is the sum of the segments in the corners round its puncture.** -/
theorem horocycleLength_eq_sum_cornerLength {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar}
    {g n : ℕ} (hS : Surface.IsPuncturedSurface j g n) {Φ : X ≃ₜ UpperHalfPlane}
    {x : DecoratedSpace j} (hx : IsVectorModel T j u Φ x) {v a b : C}
    (hc : IsCorner T.label v a b) {q : Puncture j}
    (hq : Tendsto (fun e => j (pr e)) (cusp v) (𝓝 q.1)) :
    (x.horocycleLength q : ℝ) =
      ∑ i ∈ Finset.range (Function.minimalPeriod (cornerSucc T₁) (π (v, a, b))),
        cornerLength T₁ y ((cornerSucc T₁)^[i] (π (v, a, b))) := by
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨w, hw0, hw1, hw, hπ⟩ := exists_corner_fan hlab hrot heq hinn hc
  obtain ⟨c, hc1, hcst, hca⟩ := exists_generator_smul_eq hlab hrot hsurj heq hinn hS hw hπ
  set m := Function.minimalPeriod (cornerSucc T₁) (π (v, a, b)) with hm
  have hlast : |vecDet (u v) (u (w m))| = |vecDet (u v) (u (w 0))| := by
    rw [hlen _ _ _ (hlab _ _ _ (hw m)), hlen _ _ _ (hlab _ _ _ (hw 0)), hπ, hπ, hm,
      Function.iterate_minimalPeriod]
    rfl
  have hne := (vecDet3_ne_zero (hpos _ _ _ (hw 0))).1
  rw [sum_cornerLength_eq_abs hlab hrot hlen hpos hw hπ, hlast, ← sq, sq_abs,
    hx.horocycleLength_eq hne hc1 hcst hq, hca]

end Teichmuller
