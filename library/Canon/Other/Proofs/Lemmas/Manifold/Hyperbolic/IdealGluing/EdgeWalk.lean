import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Sectors

/-!
# Going round an edge

Seen along an edge, the tetrahedra met on the walk round it are sectors of the plane between
consecutive directions. When the walk is a cycle the directions make one full turn.

## Main results

* `Canon.IdealGluing.frameValue_eq`
* `Canon.IdealGluing.IsEdgeCycle.isTurning`
-/

noncomputable section

open Matrix
open scoped MatrixGroups ComplexConjugate Real

namespace Canon.IdealGluing

open UpperHalfSpace3 IdealTetrahedron

/-- The direction of a Hermitian form seen along the edge of two vectors. -/
def edgeForm (v w : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ where
  toFun M := v 1 * conj (w 1) * M 0 0 - v 1 * conj (w 0) * M 0 1 - v 0 * conj (w 1) * M 1 0 +
    v 0 * conj (w 0) * M 1 1
  map_add' M N := by simp; ring
  map_smul' c M := by simp; ring

theorem edgeForm_nullForm (v w x : Fin 2 → ℂ) :
    edgeForm v w (nullForm x) = direction v w x := by
  simp [edgeForm, nullForm_apply, direction, vecDet]
  ring

@[simp]
theorem direction_left (v w : Fin 2 → ℂ) : direction v w v = 0 := by simp [direction]

@[simp]
theorem direction_right (v w : Fin 2 → ℂ) : direction v w w = 0 := by simp [direction]

/-- The direction of a congruent combination. -/
theorem edgeForm_congr_nullSum (v w : Fin 2 → ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ)
    {ι : Type*} [Fintype ι] (u : ι → Fin 2 → ℂ) (c : ι → ℝ) :
    edgeForm v w (P * nullSum u c * Pᴴ) = ∑ k, (c k : ℂ) * direction v w (P *ᵥ u k) := by
  rw [← nullSum_mulVec, nullSum_eq_sum, map_sum]
  simp [edgeForm_nullForm]

/-- Equal null forms come from vectors that differ by a phase. -/
theorem exists_smul_of_nullForm_eq {v w : Fin 2 → ℂ} (hw : w ≠ 0)
    (h : nullForm v = nullForm w) : ∃ ε : ℂ, ε ≠ 0 ∧ v = ε • w := by
  obtain ⟨b, hb⟩ : ∃ b, w b ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hw (funext hne)
  have hbb := congrFun₂ h b b
  simp only [nullForm_apply] at hbb
  have hvb : v b ≠ 0 := fun h0 => by simp [h0, hb] at hbb
  refine ⟨conj (w b) / conj (v b), by simp [hb, hvb], funext fun a => ?_⟩
  have hab := congrFun₂ h a b
  simp only [nullForm_apply] at hab
  have : conj (v b) ≠ 0 := by simpa using hvb
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff this, hab]
  ring

/-- Moving back by a matrix of determinant one. -/
theorem nullForm_inv_mulVec (g : SL(2, ℂ)) {u w : Fin 2 → ℂ}
    (h : nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) = nullForm w) :
    nullForm ((g⁻¹ : SL(2, ℂ)).1 *ᵥ w) = nullForm u := by
  rw [nullForm_mulVec, ← h, ← nullForm_mulVec, mulVec_mulVec,
    ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, one_mulVec]

theorem vecDet_mulVec (g : SL(2, ℂ)) (v w : Fin 2 → ℂ) :
    vecDet ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) =
      vecDet v w := by
  have h := g.det_coe
  rw [det_fin_two] at h
  simp [vecDet, mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * h

variable {ι : Type*} {D : IdealGluing ι}

theorem next_fst (F : Flag ι) : (D.next F).1 = D.neighbour F.1 (F.2 3) := rfl

theorem next_zero (F : Flag ι) : (D.next F).2 0 = D.perm F.1 (F.2 3) (F.2 0) := by
  simp [next, Equiv.swap_apply_of_ne_of_ne]

theorem next_one (F : Flag ι) : (D.next F).2 1 = D.perm F.1 (F.2 3) (F.2 1) := by
  simp [next, Equiv.swap_apply_of_ne_of_ne]

theorem next_two (F : Flag ι) : (D.next F).2 2 = D.perm F.1 (F.2 3) (F.2 3) := by
  simp [next]

theorem next_three (F : Flag ι) : (D.next F).2 3 = D.perm F.1 (F.2 3) (F.2 2) := by
  simp [next]

/-- The edge of a flag is carried along the walk. -/
theorem nullForm_cycleElt_edge (hD : D.IsMatched) (F : Flag ι) (n : ℕ) :
    nullForm ((D.cycleElt D.pairing F n).1 *ᵥ
        D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 0)) = nullForm (D.vertex F.1 (F.2 0)) ∧
      nullForm ((D.cycleElt D.pairing F n).1 *ᵥ
        D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 1)) = nullForm (D.vertex F.1 (F.2 1)) := by
  induction n with
  | zero => simp [cycleElt]
  | succ n ih =>
    rw [Function.iterate_succ_apply', next_zero, next_one, next_fst, cycleElt]
    generalize D.next^[n] F = E at ih ⊢
    have step : ∀ b, b ≠ E.2 3 →
        nullForm ((D.cycleElt D.pairing F n * (D.pairing E.1 (E.2 3))⁻¹ : SL(2, ℂ)).1 *ᵥ
          D.vertex (D.neighbour E.1 (E.2 3)) (D.perm E.1 (E.2 3) b)) =
        nullForm ((D.cycleElt D.pairing F n).1 *ᵥ D.vertex E.1 b) := by
      intro b hb
      rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, nullForm_mulVec,
        nullForm_inv_mulVec _ (hD.nullForm_pairing _ _ b hb), ← nullForm_mulVec]
    exact ⟨(step _ (E.2.injective.ne (by decide))).trans ih.1,
      (step _ (E.2.injective.ne (by decide))).trans ih.2⟩

variable (D) in
/-- The direction of the ray between the tetrahedra before and after `n` crossings. -/
def edgeDir (F : Flag ι) (n : ℕ) : ℂ :=
  direction (D.vertex F.1 (F.2 0)) (D.vertex F.1 (F.2 1))
    ((D.cycleElt D.pairing F n).1 *ᵥ
      D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 3))

/-- The next ray is the other side of the tetrahedron. -/
theorem edgeDir_succ (hD : D.IsMatched) (F : Flag ι) (n : ℕ) : D.edgeDir F (n + 1) =
    direction (D.vertex F.1 (F.2 0)) (D.vertex F.1 (F.2 1))
      ((D.cycleElt D.pairing F n).1 *ᵥ
        D.vertex (D.next^[n] F).1 ((D.next^[n] F).2 2)) := by
  rw [edgeDir, Function.iterate_succ_apply', next_three, next_fst, cycleElt,
    ← edgeForm_nullForm, ← edgeForm_nullForm, SpecialLinearGroup.coe_mul, ← mulVec_mulVec,
    nullForm_mulVec, nullForm_inv_mulVec _ (hD.nullForm_pairing _ _ _
      ((D.next^[n] F).2.injective.ne (by decide))), ← nullForm_mulVec]

/-- The ratio of consecutive rays is the ratio of the flag there. -/
theorem edgeDir_succ_div (hD : D.IsMatched) (F : Flag ι) (n : ℕ) :
    D.edgeDir F (n + 1) / D.edgeDir F n = D.flagRatio (D.next^[n] F) := by
  obtain ⟨h0, h1⟩ := nullForm_cycleElt_edge hD F n
  rw [edgeDir_succ hD, edgeDir, flagRatio]
  generalize D.next^[n] F = E at h0 h1 ⊢
  generalize D.cycleElt D.pairing F n = P at h0 h1 ⊢
  have hne : ∀ k, (P : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ D.vertex E.1 k ≠ 0 := fun k h => by
    obtain ⟨l, hl⟩ : ∃ l, k ≠ l := ⟨k + 1, by simp⟩
    apply vecDet_ne_zero (hD.independent E.1) hl
    rw [← vecDet_mulVec P, h]
    simp [vecDet]
  obtain ⟨ε, hε, he⟩ := exists_smul_of_nullForm_eq (hne _) h0.symm
  obtain ⟨η, hη, hh⟩ := exists_smul_of_nullForm_eq (hne _) h1.symm
  have key : ∀ x, direction (D.vertex F.1 (F.2 0)) (D.vertex F.1 (F.2 1))
      ((P : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) =
      ε * conj η * direction (D.vertex E.1 (E.2 0)) (D.vertex E.1 (E.2 1)) x := by
    intro x
    have hs : ∀ (c : ℂ) a b, vecDet (c • a) b = c * vecDet a b := fun c a b => by
      simp [vecDet]; ring
    simp only [direction, he, hh, hs, vecDet_mulVec, map_mul]
    ring
  rw [key, key, mul_div_mul_left _ _ (mul_ne_zero hε (by simpa using hη))]

theorem direction_ne_zero (hD : D.IsMatched) (i : ι) {k l a : Fin 4} (hk : k ≠ a) (hl : l ≠ a) :
    direction (D.vertex i k) (D.vertex i l) (D.vertex i a) ≠ 0 :=
  mul_ne_zero (vecDet_ne_zero (hD.independent i) hk)
    (by simpa using vecDet_ne_zero (hD.independent i) hl)

/-- The two sides of a tetrahedron at an edge are not on one line. -/
theorem flagRatio_im_ne_zero (hD : D.IsMatched) (F : Flag ι) : (D.flagRatio F).im ≠ 0 := by
  intro him
  obtain ⟨i, τ⟩ := F
  set v := D.vertex i (τ 0) with hv
  set w := D.vertex i (τ 1) with hw
  set e := direction v w (D.vertex i (τ 3))
  have he : e ≠ 0 := direction_ne_zero hD i (τ.injective.ne (by decide))
    (τ.injective.ne (by decide))
  set r := (D.flagRatio (i, τ)).re
  have hr : D.flagRatio (i, τ) = (r : ℂ) := Complex.ext rfl (by simpa using him)
  have hline : ∀ x, ∃ c : ℝ, direction v w x = c * e := by
    intro x
    have hx := edgeForm_congr_nullSum v w 1 (D.vertex i) (coord (D.vertex i) (nullForm x))
    rw [one_mul, conjTranspose_one, mul_one, nullSum_coord (hD.independent i) (by
      ext a b; simp [nullForm_apply, mul_comm]), edgeForm_nullForm] at hx
    refine ⟨coord (D.vertex i) (nullForm x) (τ 3) +
      coord (D.vertex i) (nullForm x) (τ 2) * r, ?_⟩
    have h2 : direction v w (D.vertex i (τ 2)) = r * e := by
      rw [← hr, flagRatio, div_mul_cancel₀ _ he]
    rw [hx, ← Equiv.sum_comp τ, Fin.sum_univ_four]
    simp only [one_mulVec, h2, ← hv, ← hw, direction_left, direction_right]
    push_cast
    ring
  obtain ⟨c, hc⟩ := hline (v + w)
  obtain ⟨c', hc'⟩ := hline (v + Complex.I • w)
  have hd : vecDet v w ≠ 0 := vecDet_ne_zero (hD.independent i) (τ.injective.ne (by decide))
  have h1 : direction v w (v + w) = -(vecDet v w * conj (vecDet v w)) := by
    simp [direction, vecDet]; ring
  have h2 : direction v w (v + Complex.I • w) =
      -(Complex.I * (vecDet v w * conj (vecDet v w))) := by
    simp [direction, vecDet]; ring
  rw [h1, Complex.mul_conj] at hc
  rw [h2, Complex.mul_conj] at hc'
  have hn : Complex.normSq (vecDet v w) ≠ 0 := (Complex.normSq_pos.2 hd).ne'
  have hc0 : (c : ℂ) ≠ 0 := fun h => hn (by simpa [h] using hc)
  have : Complex.I * c = c' := mul_right_cancel₀ he (by linear_combination hc' - Complex.I * hc)
  exact hc0 (by simpa using congrArg Complex.im this)

/-- Consecutive flags turn the same way. -/
theorem flagRatio_next_im_pos_iff (hD : D.IsMatched) (F : Flag ι) :
    0 < (D.flagRatio (D.next F)).im ↔ 0 < (D.flagRatio F).im := by
  set g := D.pairing F.1 (F.2 3) with hg
  set j := D.neighbour F.1 (F.2 3) with hj
  set K := coord (D.vertex j) (nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
    D.vertex F.1 (F.2 3))) with hKdef
  have hP : D.cycleElt D.pairing F 1 = g⁻¹ := by simp [cycleElt, hg]
  have hsum : nullForm (D.vertex F.1 (F.2 3)) =
      (g⁻¹ : SL(2, ℂ)).1 * nullSum (D.vertex j) K * ((g⁻¹ : SL(2, ℂ)).1)ᴴ := by
    rw [hKdef, nullSum_coord (hD.independent j) (by ext a b; simp [nullForm_apply, mul_comm]),
      ← nullForm_mulVec, nullForm_inv_mulVec g rfl]
  obtain ⟨h0, h1⟩ := nullForm_cycleElt_edge hD F 1
  have he0 : D.edgeDir F 0 = direction (D.vertex F.1 (F.2 0)) (D.vertex F.1 (F.2 1))
      (D.vertex F.1 (F.2 3)) := by simp [edgeDir, cycleElt]
  have hrel : D.edgeDir F 0 =
      K ((D.next F).2 2) * D.edgeDir F 2 + K ((D.next F).2 3) * D.edgeDir F 1 := by
    rw [edgeDir_succ hD F 1, he0, ← edgeForm_nullForm, hsum, edgeForm_congr_nullSum,
      ← Equiv.sum_comp (D.next F).2, Fin.sum_univ_four]
    simp only [← edgeForm_nullForm, edgeDir, Function.iterate_one, hP] at h0 h1 ⊢
    rw [show j = (D.next F).1 from rfl, h0, h1, edgeForm_nullForm, edgeForm_nullForm,
      direction_left, direction_right]
    ring
  have hz := edgeDir_succ_div hD F 0
  have hz' := edgeDir_succ_div hD F 1
  simp only [Function.iterate_zero, id_eq, Function.iterate_one] at hz hz'
  have hne := flagRatio_im_ne_zero hD F
  have he1 : D.edgeDir F 1 ≠ 0 := fun h => hne (by rw [← hz, h]; simp)
  have hinv : (D.flagRatio F)⁻¹ =
      K ((D.next F).2 2) * D.flagRatio (D.next F) + K ((D.next F).2 3) := by
    rw [← hz, inv_div, ← hz', show (1 + 1 : ℕ) = 2 from rfl, hrel]
    field_simp
  have him := congrArg Complex.im hinv
  simp [Complex.inv_im] at him
  have hK : K ((D.next F).2 2) < 0 := by
    rw [next_two]; exact hD.opposite _ _
  have hn : 0 < Complex.normSq (D.flagRatio F) :=
    Complex.normSq_pos.2 fun h => hne (by simp [h])
  field_simp at him
  constructor <;> intro h <;> by_contra h' <;> push Not at h' <;>
    nlinarith [mul_pos hn (neg_pos.2 hK)]

/-- Round a cycle the rays make one turn. -/
theorem IsEdgeCycle.isTurning {G : Type*} [Group G] {p : ι → Fin 4 → G} (hD : D.IsMatched)
    {F : Flag ι} {m : ℕ} (h : D.IsEdgeCycle p F m) : IsTurning (D.edgeDir F) m := by
  have hsame : ∀ t, 0 < (D.flagRatio (D.next^[t] F)).im ↔ 0 < (D.flagRatio F).im := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', flagRatio_next_im_pos_iff hD, ih]
  refine ⟨?_, ?_⟩
  · simp only [edgeDir_succ_div hD]
    by_cases hpos : 0 < (D.flagRatio F).im
    · exact Or.inl fun t _ => (hsame t).2 hpos
    · exact Or.inr fun t _ => lt_of_le_of_ne (not_lt.1 fun ht => hpos ((hsame t).1 ht))
        (flagRatio_im_ne_zero hD _)
  · simp only [edgeDir_succ_div hD]
    exact h.sum_angle

variable {G : Type*} [Group G] [MulAction G UpperHalfSpace3] {p : ι → Fin 4 → G}

/-- The placing elements act as the products of the matrices. -/
theorem cycleElt_smul (hp : D.IsGauge p) (F : Flag ι) (n : ℕ) (x : UpperHalfSpace3) :
    D.cycleElt p F n • x = D.cycleElt D.pairing F n • x := by
  induction n generalizing x with
  | zero => simp [cycleElt]
  | succ n ih =>
    rw [cycleElt, cycleElt, mul_smul, mul_smul, ← ih]
    congr 1
    rw [inv_smul_eq_iff, hp.smul_eq, smul_inv_smul]

variable (D) in
/-- A point seen along the first edge of a walk placed by a group element. -/
def frameValue (F : Flag ι) (γ : G) (x : UpperHalfSpace3) : ℂ :=
  edgeForm (D.vertex F.1 (F.2 0)) (D.vertex F.1 (F.2 1)) (γ⁻¹ • x).toHermitian

/-- A point seen along the edge, from its coordinates in any tetrahedron of the walk. -/
theorem frameValue_eq (hD : D.IsMatched) (hp : D.IsGauge p) (F : Flag ι) (γ : G) (n : ℕ)
    (x : UpperHalfSpace3) :
    D.frameValue F γ x =
      (D.tileCoord (γ * D.cycleElt p F n, (D.next^[n] F).1) x ((D.next^[n] F).2 3) : ℂ) *
          D.edgeDir F n +
        (D.tileCoord (γ * D.cycleElt p F n, (D.next^[n] F).1) x ((D.next^[n] F).2 2) : ℂ) *
          D.edgeDir F (n + 1) := by
  obtain ⟨h0, h1⟩ := nullForm_cycleElt_edge hD F n
  rw [edgeDir_succ hD F n, edgeDir, frameValue, tileCoord, pointCoord]
  simp only [_root_.mul_inv_rev, mul_smul]
  generalize γ⁻¹ • x = y
  set z := (D.cycleElt p F n)⁻¹ • y with hz
  have hy : y = D.cycleElt D.pairing F n • z := by
    rw [← cycleElt_smul hp, hz, smul_inv_smul]
  conv_lhs => rw [hy, toHermitian_smul, ← nullSum_coord (hD.independent (D.next^[n] F).1)
    (isHermitian_toHermitian z), edgeForm_congr_nullSum,
    ← Equiv.sum_comp (D.next^[n] F).2, Fin.sum_univ_four]
  simp only [← edgeForm_nullForm]
  rw [h0, h1, edgeForm_nullForm, edgeForm_nullForm, direction_left, direction_right]
  ring

end Canon.IdealGluing

end
