import Canon.Other.Proofs.Lemmas.FactorizationHomology.PointShadow

/-!
# Appending the marked point to a family of framed points

The surface of a gluing pattern is squeezed horizontally to the left of the marked disc, without a
change of heights or of what lies over the places. So a family of framed points gets the centre of
the marked disc as a new first point, which is the last in the order of positions, while the others
keep their order.

## Main definitions

* `Canon.GluingPattern.squeezeBy`: the isotopy squeezing the surface.
* `Canon.GluingPattern.markedPoint`: the shadow of the marked disc.
* `Canon.GluingPattern.appendLast`: a family squeezed, after the marked point.

## Main results

* `Canon.GluingPattern.position_squeezeBy`: squeezing in positions.
* `Canon.GluingPattern.key_squeezeBy_lt_iff`: squeezing keeps the order.
* `Canon.GluingPattern.order_appendLast`: the marked point is last.
-/

open Set Topology Filter Complex
open scoped unitInterval

noncomputable section

namespace Canon

/-- A rank with one more, last, rank for a new first number. -/
def appendPerm {r : ℕ} (τ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) :=
  (finRotate (r + 1)).trans (fixFirst τ)

@[simp]
theorem appendPerm_castSucc {r : ℕ} (τ : Equiv.Perm (Fin r)) (i : Fin r) :
    appendPerm τ i.castSucc = (τ i).succ := by
  simp [appendPerm, finRotate_apply]

@[simp]
theorem appendPerm_last {r : ℕ} (τ : Equiv.Perm (Fin r)) : appendPerm τ (Fin.last r) = 0 := by
  simp [appendPerm]

/-- The squeeze of the real line: fixed up to `b`, with image below `b + 1` at the time `1`. -/
def squeezeRight (b : ℝ) (s : ℝ) (x : ℝ) : ℝ :=
  (1 - s) * x + s * (min x b + max 0 (x - b) / (1 + max 0 (x - b)))

theorem squeezeRight_of_le {b x : ℝ} (s : ℝ) (h : x ≤ b) : squeezeRight b s x = x := by
  rw [squeezeRight, min_eq_left h, max_eq_left (sub_nonpos.2 h)]
  ring

theorem squeezeRight_one_lt (b x : ℝ) : squeezeRight b 1 x < b + 1 := by
  have hu := le_max_left (0 : ℝ) (x - b)
  have : max 0 (x - b) / (1 + max 0 (x - b)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  rw [squeezeRight]
  linarith [min_le_right x b]

theorem squeezeRight_le (b x : ℝ) {s : ℝ} (hs : 0 ≤ s) : squeezeRight b s x ≤ x := by
  rcases le_total x b with h | h
  · rw [squeezeRight_of_le s h]
  · rw [squeezeRight, min_eq_right h, max_eq_right (sub_nonneg.2 h)]
    have : (x - b) / (1 + (x - b)) ≤ x - b := div_le_self (by linarith) (by linarith)
    nlinarith

theorem strictMono_squeezeRight (b : ℝ) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    StrictMono (squeezeRight b s) := by
  have key : StrictMono fun x => min x b + max 0 (x - b) / (1 + max 0 (x - b)) := by
    intro x y hxy
    dsimp only
    rcases le_or_gt y b with hy | hy
    · rw [min_eq_left hy, min_eq_left (hxy.le.trans hy), max_eq_left (sub_nonpos.2 hy),
        max_eq_left (sub_nonpos.2 (hxy.le.trans hy))]
      simpa using hxy
    rw [min_eq_right hy.le, max_eq_right (sub_nonneg.2 hy.le)]
    have hy' : 0 < (y - b) / (1 + (y - b)) := div_pos (by linarith) (by linarith)
    rcases le_or_gt x b with hx | hx
    · rw [min_eq_left hx, max_eq_left (sub_nonpos.2 hx)]
      simp only [zero_div, add_zero]
      linarith
    · rw [min_eq_right hx.le, max_eq_right (sub_nonneg.2 hx.le), add_lt_add_iff_left,
        div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  intro x y hxy
  rcases h₀.eq_or_lt with e | e
  · simpa [squeezeRight, ← e] using hxy
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 h₁))
      (mul_lt_mul_of_pos_left (key hxy) e)

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The squeeze of the plane to the left of the marked disc. -/
def squeezePlane (n : ℕ) (s : ℝ) (z : ℂ) : ℂ := ⟨squeezeRight (4 * n + 1) s z.re, z.im⟩

theorem continuous_squeezePlane (n : ℕ) : Continuous fun q : ℝ × ℂ => squeezePlane n q.1 q.2 := by
  have h : Continuous fun q : ℝ × ℂ => squeezeRight (4 * n + 1) q.1 q.2.re := by
    unfold squeezeRight
    fun_prop (disch := intro q; positivity)
  exact Complex.equivRealProdCLM.symm.continuous.comp (h.prodMk (by fun_prop))

theorem squeezePlane_of_le {z : ℂ} (s : ℝ) (h : z.re ≤ 4 * n + 1) : squeezePlane n s z = z :=
  Complex.ext (squeezeRight_of_le s h) rfl

theorem squeezePlane_mem {s : ℝ} {z : ℂ} (hz : z ∈ gluingDisc n) :
    squeezePlane n s z ∈ gluingDisc n := by
  rcases le_or_gt z.re (4 * n + 1) with h | h
  · rwa [squeezePlane_of_le s h]
  · rcases hz with hz | hz
    · exact .inl hz
    · obtain ⟨k, ⟨-, h₂⟩, -⟩ := mem_iUnion.1 hz
      have hk : ((k : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast k.2
      linarith

theorem re_position_bandMap_le (p : Fin n × handleBand) :
    (P.position (P.bandMap p)).re ≤ 4 * n := by
  obtain ⟨i, w⟩ := p
  obtain ⟨⟨h₁, h₂⟩, -⟩ := w.2
  have h₃ : ((P.fst i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast (P.fst i).2
  have h₄ : ((P.snd i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast (P.snd i).2
  rw [position_bandMap]
  rcases le_or_gt (w : ℂ).im 0 with h | h
  · simp [P.bandPosition_of_nonpos h, lowerEnd]
    linarith
  · simp [P.bandPosition_of_pos h, upperEnd]
    linarith

/-- The isotopy which squeezes the surface to the left of the marked disc, fixing the bands. -/
def squeezeBy : C(I × P.Surface, P.Surface) where
  toFun q := P.unfold (squeezePlane n q.1 (P.position q.2))
  continuous_toFun := continuous_iff_continuousAt.2 fun ⟨t, x⟩ => by
    rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
    · refine (IsOpenEmbedding.id.prodMap P.isOpenEmbedding_discMap).continuousAt_iff.1
        (Continuous.continuousAt (x := (t, z)) ?_)
      refine (P.discMap.continuous.comp (((continuous_squeezePlane n).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
          continuous_snd))).subtype_mk fun q => squeezePlane_mem q.2.2)).congr fun q => ?_
      exact (P.unfold_of_mem_gluingDisc _).symm
    · refine (IsOpenEmbedding.id.prodMap P.isOpenEmbedding_bandMap).continuousAt_iff.1
        (Continuous.continuousAt (x := (t, (i, w))) ?_)
      refine (P.bandMap.continuous.comp continuous_snd).congr fun q => ?_
      show P.bandMap q.2 = P.unfold (squeezePlane n q.1 (P.position (P.bandMap q.2)))
      rw [squeezePlane_of_le _ (by linarith [P.re_position_bandMap_le q.2]), unfold_position]

/-- Squeezing in positions. -/
theorem position_squeezeBy (s : I) (x : P.Surface) :
    P.position (P.squeezeBy (s, x)) = squeezePlane n s (P.position x) := by
  refine P.position_unfold ?_
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · exact ⟨P.discMap ⟨_, squeezePlane_mem z.2⟩, rfl⟩
  · exact ⟨_, (squeezePlane_of_le _ (by linarith [P.re_position_bandMap_le (i, w)])).symm⟩

theorem squeezeBy_of_le (s : I) {x : P.Surface} (h : (P.position x).re ≤ 4 * n + 1) :
    P.squeezeBy (s, x) = x := by
  rw [squeezeBy, ContinuousMap.coe_mk, squeezePlane_of_le _ h, unfold_position]

theorem squeezeBy_zero (x : P.Surface) : P.squeezeBy (0, x) = x :=
  P.injective_position (by
    rw [position_squeezeBy]
    exact Complex.ext (by simp [squeezePlane, squeezeRight]) rfl)

/-- Squeezing keeps the order of positions. -/
theorem key_squeezeBy_lt_iff (s : I) (x y : P.Surface) :
    lexKey (P.position (P.squeezeBy (s, x))) < lexKey (P.position (P.squeezeBy (s, y))) ↔
      lexKey (P.position x) < lexKey (P.position y) := by
  have h := strictMono_squeezeRight (4 * n + 1) s.2.1 s.2.2
  simp only [lexKey_lt_lexKey, position_squeezeBy, squeezePlane, h.lt_iff_lt, h.injective.eq_iff]

theorem injective_squeezeBy (s : I) : Function.Injective fun x => P.squeezeBy (s, x) := by
  intro x y h
  have h' := congrArg P.position h
  simp only [position_squeezeBy, squeezePlane, Complex.mk.injEq] at h'
  exact P.injective_position
    (Complex.ext ((strictMono_squeezeRight _ s.2.1 s.2.2).injective h'.1) h'.2)

/-- The squeezed surface lies left of the marked disc. -/
theorem re_position_squeezeBy_one_lt (x : P.Surface) :
    (P.position (P.squeezeBy (1, x))).re < 4 * n + 2 := by
  rw [position_squeezeBy]
  have h := squeezeRight_one_lt (4 * n + 1) (P.position x).re
  have e : ((1 : I) : ℝ) = 1 := rfl
  simp only [squeezePlane, e]
  linarith

/-- Squeezing neither brings points onto cocores nor takes them off. -/
theorem squeezeBy_mem_cocore_iff (s : I) (x : P.Surface) (a : Fin n) :
    P.squeezeBy (s, x) ∈ P.cocore a ↔ x ∈ P.cocore a := by
  have key : ∀ {y : P.Surface}, y ∈ P.cocore a → P.squeezeBy (s, y) = y := by
    rintro _ ⟨w, -, rfl⟩
    exact P.squeezeBy_of_le s (by linarith [P.re_position_bandMap_le (a, w)])
  refine ⟨fun h => ?_, fun h => (key h).symm ▸ h⟩
  rwa [← P.injective_squeezeBy s (key h)]

/-- The shadow of the marked disc. -/
def markedPoint : P.Surface × ℂ := (P.shadow 1 P.markedEmbedding).1 0

theorem markedPoint_framing_ne_zero : P.markedPoint.2 ≠ 0 :=
  (P.shadow 1 P.markedEmbedding).2.2 0

theorem position_markedPoint : P.position P.markedPoint.1 = 4 * n + 3 + Complex.I := by
  show (4 * n + 3 + Complex.I : ℂ) + 1 / 2 * (planeDiscCentre : ℂ) = _
  simp [planeDiscCentre]

/-- The marked point is framed by a positive number. -/
theorem exists_markedPoint_framing : ∃ c : ℝ, 0 < c ∧ P.markedPoint.2 = c := by
  obtain ⟨c, hc, h⟩ := P.shadow_framing_of_affine (e := P.markedEmbedding) (i := 0) (a := 1 / 2)
    fun z => by
      show (4 * n + 3 + Complex.I : ℂ) + 1 / 2 * (z : ℂ) =
        (4 * n + 3 + Complex.I : ℂ) + 1 / 2 * (planeDiscCentre : ℂ) + 1 / 2 * z
      simp [planeDiscCentre]
  refine ⟨c / 2, half_pos hc, h.trans ?_⟩
  push_cast
  ring

/-- Framed points which avoid the marked point, after the marked point. -/
def appendMarked (x : Fin r → P.Surface × ℂ) (hx : Function.Injective fun i => (x i).1)
    (hm : ∀ i, (x i).1 ≠ P.markedPoint.1) (h0 : ∀ i, (x i).2 ≠ 0) : P.PointFamily (r + 1) :=
  ⟨Fin.cons P.markedPoint x, by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact absurd h.symm (by simpa using hm j)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (by simpa using hm i)
      | succ j => exact congrArg Fin.succ (hx (by simpa using h)),
    Fin.cases P.markedPoint_framing_ne_zero fun i => by simpa using h0 i⟩

theorem continuous_appendMarked {Z : Type*} [TopologicalSpace Z] {f : Z → Fin r → P.Surface × ℂ}
    (hf : Continuous f) {hx : ∀ z, Function.Injective fun i => (f z i).1}
    {hm : ∀ z i, (f z i).1 ≠ P.markedPoint.1} {h0 : ∀ z i, (f z i).2 ≠ 0} :
    Continuous fun z => P.appendMarked (f z) (hx z) (hm z) (h0 z) :=
  (continuous_pi (Fin.cases continuous_const fun i => (continuous_apply i).comp hf)).subtype_mk _

/-- A family squeezed to the left of the marked disc, after the marked point. -/
def appendLast (r : ℕ) : C(P.PointFamily r, P.PointFamily (r + 1)) where
  toFun c := P.appendMarked (fun i => (P.squeezeBy (1, c.point i), c.framing i))
    (fun _ _ h => c.2.1 (P.injective_squeezeBy 1 h))
    (fun i h => by
      have := P.re_position_squeezeBy_one_lt (c.point i)
      rw [show P.squeezeBy (1, c.point i) = P.markedPoint.1 from h, position_markedPoint] at this
      simp at this
      linarith)
    c.2.2
  continuous_toFun := P.continuous_appendMarked (continuous_pi fun i =>
    (P.squeezeBy.continuous.comp (continuous_const.prodMk (PointFamily.continuous_point i))).prodMk
      (PointFamily.continuous_framing i))

@[simp]
theorem appendLast_zero (c : P.PointFamily r) : (P.appendLast r c).1 0 = P.markedPoint :=
  rfl

@[simp]
theorem appendLast_succ (c : P.PointFamily r) (i : Fin r) :
    (P.appendLast r c).1 i.succ = (P.squeezeBy (1, c.point i), c.framing i) :=
  rfl

/-- The marked point is the last in the order, and the other points keep their order. -/
theorem order_appendLast (c : P.PointFamily r) :
    P.order (P.appendLast r c) = appendPerm (P.order c) := by
  refine P.order_eq_iff.2 (Fin.strictMono_iff_lt_succ.2 fun k => ?_)
  simp only [Function.comp_apply, key, PointFamily.point]
  rcases k.succ.eq_castSucc_or_eq_last with ⟨j, hj⟩ | hl
  · rw [hj, appendPerm_castSucc, appendPerm_castSucc, appendLast_succ, appendLast_succ]
    have hkj : k < j := by
      rw [← Fin.castSucc_lt_castSucc_iff, ← hj]
      exact Fin.castSucc_lt_succ
    exact (P.key_squeezeBy_lt_iff 1 _ _).2 (P.strictMono_key_order c hkj)
  · rw [hl, appendPerm_castSucc, appendPerm_last, appendLast_succ, appendLast_zero,
      position_markedPoint]
    refine lexKey_lt_lexKey.2 (.inl ?_)
    have := P.re_position_squeezeBy_one_lt (c.point (P.order c k))
    simp
    linarith

end GluingPattern

end Canon

end
