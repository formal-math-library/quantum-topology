import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.EndAxis

/-!
# The polygons of the last waypoint

The sixteen edges of a tube of the last waypoint follow the shape of the cores of the last stages.

## Main definitions

* `Canon.CraneYetter.endVertex`: the vertices.

## Main results

* `Canon.CraneYetter.endShaped_polygon`: **they have the shape**.
-/

open Set Real

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The first eight vertices of a tube seen from an end. -/
def endKnee (j : Fin 10) (e : Bool) (i : ℕ) : E :=
  let p := arcEnd true j e
  let S := courseFrom j e
  ([endCentre p.1, endNode p.1 (legDir (upSlot p.1 p.2)), !₂[S.start, 232 / 10, S.first],
    !₂[S.start, 45 / 2, S.first], !₂[S.start, 22, S.layer], !₂[S.start, 43 / 2, S.layer],
    !₂[S.start, 45 / 2 - S.depth + 1 / 2, S.layer], !₂[S.start, 45 / 2 - S.depth, S.layer]] :
    List E).getD i 0

/-- The vertices of a tube. -/
def endVertex (j : Fin 10) (i : ℕ) : E :=
  if i < 8 then endKnee j false i
  else if i = 8 then (1 / 2 : ℝ) • (endKnee j false 7 + endKnee j true 7)
  else endKnee j true (16 - i)

/-- The vertices of a tube seen from one of its ends. -/
private def endSeen (j : Fin 10) (e : Bool) (i : ℕ) : E := endVertex j (if e then 16 - i else i)

/-- The first ten vertices seen from an end. -/
private theorem endSeen_values (j : Fin 10) (e : Bool) :
    let p := arcEnd true j e
    let S := courseFrom j e
    endSeen j e 0 = !₂[16 * ((p.1 : ℕ) : ℝ), 24 - 1 / 20, -39 / 2000] ∧
    endSeen j e 1 = !₂[S.start, 24 - 1 / 20 + legRise (upSlot p.1 p.2), S.first] ∧
    endSeen j e 2 = !₂[S.start, 232 / 10, S.first] ∧
    endSeen j e 3 = !₂[S.start, 45 / 2, S.first] ∧
    endSeen j e 4 = !₂[S.start, 22, S.layer] ∧
    endSeen j e 5 = !₂[S.start, 43 / 2, S.layer] ∧
    endSeen j e 6 = !₂[S.start, 45 / 2 - S.depth + 1 / 2, S.layer] ∧
    endSeen j e 7 = !₂[S.start, 45 / 2 - S.depth, S.layer] ∧
    endSeen j e 8 = !₂[(S.start + S.finish) / 2, 45 / 2 - S.depth, S.layer] ∧
    endSeen j e 9 = !₂[S.finish, 45 / 2 - S.depth, S.layer] := by
  intro p S
  have hk : ∀ i, i < 8 → endSeen j e i = endKnee j e i := fun i hi => by
    cases e <;> simp only [endSeen, endVertex, Bool.false_eq_true, ↓reduceIte]
    · rw [if_pos hi]
    · rw [if_neg (by omega), if_neg (by omega), show 16 - (16 - i) = i by omega]
  have hd : (courseFrom j (!e)).depth = S.depth ∧ (courseFrom j (!e)).layer = S.layer ∧
      (courseFrom j (!e)).start = S.finish :=
    ⟨by simp only [S, courseFrom_depth], by simp only [S, courseFrom_layer],
      by simp only [S, courseFrom_start, courseFrom_finish]⟩
  have h8 : endSeen j e 8 = (1 / 2 : ℝ) • (endKnee j e 7 + endKnee j (!e) 7) := by
    cases e <;> simp [endSeen, endVertex, add_comm]
  have h9 : endSeen j e 9 = endKnee j (!e) 7 := by
    cases e <;> simp [endSeen, endVertex]
  obtain ⟨a1, a2⟩ := endSide_legAim p.1 p.2
  have h1 : endKnee j e 1 = !₂[S.start, 24 - 1 / 20 + legRise (upSlot p.1 p.2), S.first] := by
    rw [show endKnee j e 1 = endNode p.1 (legDir (upSlot p.1 p.2)) from rfl, endNode,
      endLinear_legDir]
    ext i
    fin_cases i <;> simp [S, p, endCentre, endSide, courseFrom_start, courseFrom_first,
      slotPlace] <;>
      linarith
  refine ⟨(hk 0 (by norm_num)).trans rfl, (hk 1 (by norm_num)).trans h1,
    (hk 2 (by norm_num)).trans rfl, (hk 3 (by norm_num)).trans rfl, (hk 4 (by norm_num)).trans rfl,
    (hk 5 (by norm_num)).trans rfl, (hk 6 (by norm_num)).trans rfl, (hk 7 (by norm_num)).trans rfl,
    ?_, ?_⟩
  · rw [h8]
    ext i
    fin_cases i <;> simp [endKnee, hd, S] <;> ring
  · rw [h9]
    ext i
    fin_cases i <;> simp [endKnee, hd, S]

/-- A combination of three numbers in a convex set. -/
private theorem mem_of_three {s : Set ℝ} (hs : Convex ℝ s) {a b u v w : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ 1) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    (1 - a - b) * u + a * v + b * w ∈ s := by
  have := hs.sum_mem (t := Finset.univ) (w := ![1 - a - b, a, b]) (z := ![u, v, w])
    (fun i _ => by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring) fun i _ => by fin_cases i <;> simp [hu, hv, hw]
  simpa [Fin.sum_univ_three] using this

/-- The polygon seen from an end is that of the vertices seen from it. -/
private theorem roundedPolygon_from (j : Fin 10) (e : Bool) :
    (fun x => roundedPolygon (endVertex j) 16 (timeFrom e x)) =
      roundedPolygon (endSeen j e) 16 := by
  funext x
  cases e
  · simp only [timeFrom, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [timeFrom, ↓reduceIte]
    exact roundedPolygon_reverse _ _

/-- Within half a unit of a corner the coordinates lie between those of the corner and the middles
of its edges, and the velocity between the edges. -/
private theorem corner_mem (Q : ℕ → E) {k : ℕ} {x : ℝ} (hk : k + 1 < 16)
    (hxk : x ∈ Icc ((k : ℝ) + 1 / 2) (k + 3 / 2)) :
    (∀ (i : Fin 3) {s : Set ℝ}, Convex ℝ s → Q (k + 1) i ∈ s →
        (Q k i + Q (k + 1) i) / 2 ∈ s → (Q (k + 1) i + Q (k + 2) i) / 2 ∈ s →
        roundedPolygon Q 16 x i ∈ s) ∧
      ∀ (u v : ℝ) {s : Set ℝ}, Convex ℝ s →
        u * (Q (k + 1) 0 - Q k 0) + v * (Q (k + 1) 1 - Q k 1) ∈ s →
        u * (Q (k + 2) 0 - Q (k + 1) 0) + v * (Q (k + 2) 1 - Q (k + 1) 1) ∈ s →
        u * deriv (roundedPolygon Q 16) x 0 + v * deriv (roundedPolygon Q 16) x 1 ∈ s := by
  obtain ⟨a, b, σ, ha, hb, hab, ⟨hσ0, hσ1⟩, hPx, hcx⟩ :=
    exists_roundedPolygon_corner Q 16 (x := x) (k := k) hk hxk
  refine ⟨fun i s hs h h' h'' => ?_, fun u v s hs h h' => ?_⟩
  · convert mem_of_three hs ha hb hab h h' h'' using 1
    rw [hPx]
    simp
    ring
  · convert hs h h' (sub_nonneg.2 hσ1) hσ0 (by ring) using 1
    rw [hcx]
    simp
    ring

/-- Up to `5/2` from an end the polygon is on the ray to its strand. -/
private theorem leg_part (j : Fin 10) (e : Bool) {x : ℝ} (hx : 0 ≤ x) (hx5 : x ≤ 5 / 2) :
    let p := arcEnd true j e
    let P := roundedPolygon (endSeen j e) 16 x
    let c := deriv (roundedPolygon (endSeen j e) 16) x
    ∃ q : ℝ, legShare p P = q ∧
      P 2 = -39 / 2000 + q * ((strandPlace p.2).2 + 39 / 2000) ∧ q ∈ Icc (0 : ℝ) 1 ∧
      (0 < x → 0 < q) ∧ (3 / 2 ≤ x → q = 1) ∧ 227 / 10 ≤ P 1 ∧ (x ≤ 3 / 2 → 232 / 10 < P 1) ∧
      0 < 3 / 75 * (c 0 / (strandPlace p.2).1) - c 1 := by
  intro p P c
  obtain ⟨v0, v1, v2, v3, -⟩ := endSeen_values j e
  simp only [show arcEnd true j e = p from rfl] at v0 v1
  set S := courseFrom j e with hS
  set Q := endSeen j e with hQ
  set r := legRise (upSlot p.1 p.2) with hrdef
  have hr : -1 / 75 ≤ r ∧ r ≤ 1 / 75 := by
    rw [hrdef]
    generalize upSlot p.1 p.2 = m
    fin_cases m <;> norm_num [legRise]
  have hsp : (strandPlace p.2).1 ≠ 0 := strandPlace_fst_ne_zero _
  have hstart : S.start = 16 * ((p.1 : ℕ) : ℝ) + (strandPlace p.2).1 := by
    rw [hS, courseFrom_start, slotPlace]
  have hfirst : S.first = (strandPlace p.2).2 := by rw [hS, courseFrom_first]
  have hPdef : P = roundedPolygon Q 16 x := rfl
  have hcdef : c = deriv (roundedPolygon Q 16) x := rfl
  rcases le_or_gt x (1 / 2) with h1 | h1
  · have hPx : P = Q 0 + x • (Q 1 - Q 0) := roundedPolygon_first _ (by linarith)
    have hcx : c = Q 1 - Q 0 := deriv_roundedPolygon_first _ (by linarith)
    have hb1 := mul_le_mul_of_nonneg_left hr.1 hx
    refine ⟨x, ?_, ?_, ⟨hx, by linarith⟩, id, fun h => by linarith, ?_, fun _ => ?_, ?_⟩
    · simp only [legShare, hPx, v0, v1, hstart, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [hPx, v0, v1, hfirst, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, Matrix.cons_val]
      ring
    all_goals simp [hPx, hcx, v0, v1, hstart, hsp]
    all_goals linarith
  rcases le_or_gt x (3 / 2) with h2 | h2
  · obtain ⟨a, b, σ, ha, hb, hab, ⟨hσ0, hσ1⟩, hPx, hcx⟩ :=
      exists_roundedPolygon_corner Q 16 (x := x) (k := 0) (by norm_num)
        ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hhalf : x = 3 / 2 → a = 0 := fun hx3 => by
      have e : P = Q 1 + (1 / 2 : ℝ) • (Q 2 - Q 1) := by
        rw [hPdef, roundedPolygon_edge Q 16 (k := 1) (by norm_num)
          (.inr (by rw [hx3]; norm_num)) (.inr (by rw [hx3]; norm_num)), hx3]
        norm_num
      have e0 := congrArg (fun v : E => v 0) e
      simp [hPdef, hPx, v0, v1, v2, hstart] at e0
      have h0 : a * (strandPlace p.2).1 = 0 := by linarith
      exact (mul_eq_zero.1 h0).resolve_right hsp
    have hy : P 1 ∈ Ioi (232 / 10 : ℝ) :=
      (corner_mem Q (k := 0) (x := x) (by norm_num)
        ⟨by norm_num; linarith, by norm_num; linarith⟩).1 1
        (convex_Ioi _) (by simp [v1]; linarith) (by simp [v0, v1]; linarith)
        (by simp [v1, v2]; linarith)
    refine ⟨1 - a / 2, ?_, ?_, ⟨by linarith, by linarith⟩, fun _ => by linarith,
      fun h => by rw [hhalf (le_antisymm h2 h)]; norm_num,
      by linarith [mem_Ioi.1 hy], fun _ => hy, ?_⟩
    · simp [legShare, hPdef, hPx, v0, v1, v2, hstart]
      field_simp
      ring
    · simp [hPdef, hPx, v0, v1, v2, hfirst]
      ring
    · simp [hcdef, hcx, v0, v1, v2, hstart]
      rw [mul_div_assoc, div_self hsp]
      nlinarith [mul_nonneg (sub_nonneg.2 hσ1) (show 0 ≤ 3 / 75 - r by linarith),
        mul_nonneg hσ0 (show 0 ≤ 24 - 1 / 20 + r - 232 / 10 by linarith)]
  · have C := corner_mem Q (k := 1) (x := x) (by norm_num)
      ⟨by norm_num; linarith, by norm_num; linarith⟩
    have p0 : P 0 = S.start := C.1 0 (convex_singleton S.start) (by simp [v2])
      (by simp [v1, v2]) (by simp [v2, v3])
    have p2 : P 2 = S.first := C.1 2 (convex_singleton S.first) (by simp [v2])
      (by simp [v1, v2]) (by simp [v2, v3])
    have hy : P 1 ∈ Ici (227 / 10 : ℝ) := C.1 1 (convex_Ici (227 / 10 : ℝ)) (by simp [v2]; norm_num)
      (by simp [v1, v2]; linarith) (by simp [v2, v3]; norm_num)
    have c0 : (1 : ℝ) * c 0 + 0 * c 1 ∈ ({0} : Set ℝ) := C.2 1 0 (convex_singleton (0 : ℝ))
      (by simp [v1, v2]) (by simp [v2, v3])
    have c1 : (0 : ℝ) * c 0 + 1 * c 1 ∈ Iio (0 : ℝ) := C.2 0 1 (convex_Iio (0 : ℝ))
      (by simp [v1, v2]; linarith) (by simp [v2, v3]; norm_num)
    simp at c0 c1
    refine ⟨1, ?_, ?_, by norm_num, fun _ => one_pos, fun _ => rfl, hy,
      fun h => absurd h (not_le.2 h2), ?_⟩
    · simp [legShare, p0, hstart, hsp]
    · rw [p2, hfirst]; ring
    · rw [c0, zero_div, mul_zero]; linarith

/-- The polygons of the last waypoint have the shape of the cores of the last stages. -/
theorem endShaped_polygon : EndShaped (fun j => roundedPolygon (endVertex j) 16)
    (fun j => deriv (roundedPolygon (endVertex j) 16)) := by
  have hdiff : ∀ (j : Fin 10) (x : ℝ), HasDerivAt (roundedPolygon (endVertex j) 16)
      (deriv (roundedPolygon (endVertex j) 16) x) x := fun j x =>
    ((contDiff_roundedPolygon (endVertex j) 16).differentiable (by simp) x).hasDerivAt
  refine ⟨hdiff, fun j e x hx => ?_⟩
  have hP : roundedPolygon (endVertex j) 16 (timeFrom e x) = roundedPolygon (endSeen j e) 16 x :=
    congrFun (roundedPolygon_from j e) x
  have hc : (if e then -1 else 1 : ℝ) • deriv (roundedPolygon (endVertex j) 16) (timeFrom e x) =
      deriv (roundedPolygon (endSeen j e) 16) x := by
    rw [← roundedPolygon_from]
    cases e
    · simp [timeFrom]
    · simpa [timeFrom, Function.comp_def] using
        ((hdiff j (16 - x)).scomp x ((hasDerivAt_id x).const_sub 16)).deriv.symm
  simp only [hP, hc]
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := endSeen_values j e
  set S := courseFrom j e with hS
  set p := arcEnd true j e with hp
  set Q := endSeen j e with hQ
  set r := legRise (upSlot p.1 p.2) with hrdef
  have hr : -1 / 75 ≤ r ∧ r ≤ 1 / 75 := by
    rw [hrdef]
    generalize upSlot p.1 p.2 = m
    fin_cases m <;> norm_num [legRise]
  have hsp : (strandPlace p.2).1 ≠ 0 := strandPlace_fst_ne_zero _
  have hd : 3 ≤ S.depth := S.three_le_depth
  have hstart : S.start = 16 * ((p.1 : ℕ) : ℝ) + (strandPlace p.2).1 := by
    rw [hS, courseFrom_start, ← hp, slotPlace]
  have hfirst : S.first = (strandPlace p.2).2 := by rw [hS, courseFrom_first]
  have hw : sideSign S.right * (S.finish - S.start) = S.width := by
    rw [Staple.finish, add_sub_cancel_left, ← mul_assoc, S.sideSign_mul_self, one_mul]
  have hw2 := S.two_le_width
  set P := roundedPolygon Q 16 x with hPdef
  set c := deriv (roundedPolygon Q 16) x with hcdef
  have corner := fun k (hk : k ≤ 7) hxk => corner_mem Q (k := k) (x := x) (by omega) hxk
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · obtain ⟨q, e', h1, h2, h3, h4, h5, h6, h7⟩ := leg_part j e hx.1 h
    rw [← hp, ← hQ] at *
    rw [e']
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · rw [← hS]
    obtain ⟨k, hk, hxk⟩ : ∃ k : ℕ, (k = 2 ∨ k = 3) ∧ x ∈ Icc ((k : ℝ) + 1 / 2) (k + 3 / 2) := by
      rcases le_total x (7 / 2) with h' | h'
      · exact ⟨2, .inl rfl, by norm_num; exact ⟨h.1, h'⟩⟩
      · exact ⟨3, .inr rfl, by norm_num; exact ⟨h', h.2⟩⟩
    have C := corner k (by omega) hxk
    rcases hk with rfl | rfl <;>
      exact ⟨C.1 0 (convex_singleton _) (by simp [v3, v4]) (by simp [v2, v3, v4])
          (by simp [v3, v4, v5]),
        C.1 1 (convex_Icc _ _) (by simp [v3, v4]; norm_num) (by simp [v2, v3, v4]; norm_num)
          (by simp [v3, v4, v5]; norm_num)⟩
  · rw [← hS]
    obtain ⟨k, hk, hxk⟩ : ∃ k : ℕ, (k = 4 ∨ k = 5) ∧ x ∈ Icc ((k : ℝ) + 1 / 2) (k + 3 / 2) := by
      rcases le_total x (11 / 2) with h' | h'
      · exact ⟨4, .inl rfl, by norm_num; exact ⟨h.1, h'⟩⟩
      · exact ⟨5, .inr rfl, by norm_num; exact ⟨h', h.2⟩⟩
    have C := corner k (by omega) hxk
    rcases hk with rfl | rfl <;>
      exact ⟨C.1 0 (convex_singleton _) (by simp [v5, v6]) (by simp [v4, v5, v6])
          (by simp [v5, v6, v7]),
        C.1 1 (convex_Icc _ _) (by simp [v5, v6]; constructor <;> linarith)
          (by simp [v4, v5, v6]; constructor <;> linarith)
          (by simp [v5, v6, v7]; constructor <;> linarith),
        C.1 2 (convex_singleton _) (by simp [v5, v6]) (by simp [v4, v5, v6])
          (by simp [v5, v6, v7])⟩
  · rw [← hS]
    obtain ⟨k, hk, hxk⟩ : ∃ k : ℕ, (k = 6 ∨ k = 7) ∧ x ∈ Icc ((k : ℝ) + 1 / 2) (k + 3 / 2) := by
      rcases le_total x (15 / 2) with h' | h'
      · exact ⟨6, .inl rfl, by norm_num; exact ⟨h.1, h'⟩⟩
      · exact ⟨7, .inr rfl, by norm_num; exact ⟨h', by linarith [h.2]⟩⟩
    have C := corner k (by omega) hxk
    have m0 : S.start ∈ uIcc S.start S.finish := left_mem_uIcc
    have mh : (S.start + S.finish) / 2 ∈ uIcc S.start S.finish := by
      rw [mem_uIcc]; rcases le_total S.start S.finish with h' | h'
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    have hm : ∀ {u v : ℝ}, u ∈ uIcc S.start S.finish → v ∈ uIcc S.start S.finish →
        (u + v) / 2 ∈ uIcc S.start S.finish := fun {u v} hu hv => by
      convert convex_uIcc _ _ hu hv (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) using 1
      simp
      ring
    rcases hk with rfl | rfl
    all_goals
      refine ⟨C.1 0 (convex_uIcc _ _) ?_ ?_ ?_,
        C.1 1 (convex_Icc _ _) (by simp [v7, v8])
          (by simp [v6, v7, v8] <;> constructor <;> linarith) (by simp [v7, v8, v9]),
        C.1 2 (convex_singleton _) (by simp [v7, v8]) (by simp [v6, v7, v8])
          (by simp [v7, v8, v9])⟩
    · simp [v7]
    · simp [v6, v7]
    · simpa [v7, v8] using hm m0 mh
    · simpa [v8] using mh
    · simpa [v7, v8] using hm m0 mh
    · simpa [v8, v9] using hm mh right_mem_uIcc
  · rw [← hS]
    obtain ⟨k, hk, hk7, hxk⟩ : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧
        x ∈ Icc ((k : ℝ) + 1 / 2) (k + 3 / 2) := by
      have hf := Nat.floor_le (show (0 : ℝ) ≤ x - 1 / 2 by linarith [h.1])
      have hf' := Nat.lt_floor_add_one (x - 1 / 2)
      refine ⟨⌊x - 1 / 2⌋₊, Nat.le_floor (by norm_num; linarith [h.1]),
        Nat.lt_succ_iff.1 ((Nat.floor_lt (by linarith [h.1])).2 (by push_cast; linarith [h.2])),
        by linarith, by linarith⟩
    have := (corner k hk7 hxk).2 (sideSign S.right) (-1) (convex_Ioi (0 : ℝ))
    refine lt_of_lt_of_eq (this ?_ ?_) (by ring) <;>
      interval_cases k <;> simp [v1, v2, v3, v4, v5, v6, v7, v8, v9] <;> linarith
  · rw [← hS]
    obtain ⟨k, hk, hxk⟩ : ∃ k : ℕ, (k = 6 ∨ k = 7) ∧ x ∈ Icc ((k : ℝ) + 1 / 2) (k + 3 / 2) := by
      rcases le_total x (15 / 2) with h' | h'
      · exact ⟨6, .inl rfl, by norm_num; exact ⟨h.1, h'⟩⟩
      · exact ⟨7, .inr rfl, by norm_num; exact ⟨h', by linarith [h.2]⟩⟩
    have := (corner k (by omega) hxk).2 (sideSign S.right) 0 (convex_Ici (0 : ℝ))
    refine le_of_le_of_eq (this ?_ ?_) (by ring) <;> rcases hk with rfl | rfl <;>
      simp [v6, v7, v8, v9] <;> linarith
  · rw [← hS]
    have := (corner 7 le_rfl ⟨by norm_num; linarith [h.1], by norm_num; linarith [h.2]⟩).2
      (sideSign S.right) 0 (convex_Ioi (0 : ℝ))
    refine lt_of_lt_of_eq (this ?_ ?_) (by ring) <;>
      simp [v7, v8, v9] <;> linarith

end Canon.CraneYetter

end
