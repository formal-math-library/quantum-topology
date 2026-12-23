import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockModel
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Shear

/-!
# The legs of the model of a block

Up to height `2/3` the model of a tetrahedron stays in a bounded region, and outside the unit ball
it consists of four round legs that end at the distance `2` in discs, the images of the faces.

## Main definitions

* `Canon.ChainMail.blockHeight`: the height in a tetrahedron;
* `Canon.ChainMail.faceSide`: the side of its triangle on which a face is seen.

## Main results

* `Canon.ChainMail.blockHeight_le_iff`: the height, read off pairs of coordinates;
* `Canon.ChainMail.blockMap_bounded`, `Canon.ChainMail.blockMap_leg`,
  `Canon.ChainMail.blockMap_face`: the region, the legs and the end discs.
-/

open Set Real

noncomputable section

namespace Canon.ChainMail

/-- The height of the point with the coordinates `u`. -/
def blockHeight (u : Fin 4 → ℝ) : ℝ :=
  faceGauge (legTurn (nearestFace u)) (faceCoord (nearestFace u) u)

/-- Whether the face `i` is seen from the positive side of its triangle. -/
def faceSide (positive : Bool) (i : Fin 4) : Bool := positive == ![true, false, true, false] i

variable {u : Fin 4 → ℝ} {i : Fin 4}

lemma blockHeight_eq (hu : u ∈ stdSimplex ℝ (Fin 4)) (hi : ∀ k, u i ≤ u k) :
    blockHeight u = faceGauge (legTurn i) (faceCoord i u) := by
  rw [blockHeight]
  have hj := nearestFace_le u
  set j := nearestFace u
  rcases eq_or_ne j i with e | hne
  · rw [e]
  have e : u i = u j := le_antisymm (hi j) (hj i)
  obtain ⟨k, hk, a⟩ := (faceGauge_faceCoord j hu.2).2
  obtain ⟨l, hl, b⟩ := (faceGauge_faceCoord i hu.2).2
  linarith [(faceGauge_faceCoord i hu.2).1 j hne, (faceGauge_faceCoord j hu.2).1 i hne.symm,
    hi k, hj l]

/-- The height is at most `c` if and only if for every pair of coordinates one of the two others
makes up for it up to `c`. -/
theorem blockHeight_le_iff (hu : u ∈ stdSimplex ℝ (Fin 4)) (c : ℝ) :
    blockHeight u ≤ c ↔ ∀ σ : Equiv.Perm (Fin 4),
      u (σ 0) + u (σ 1) ≤ c + 2 * max (u (σ 2)) (u (σ 3)) := by
  have hi := nearestFace_le u
  rw [blockHeight]
  set i := nearestFace u
  obtain ⟨h1, k, hk, hk'⟩ := faceGauge_faceCoord i hu.2
  have four : ∀ σ : Equiv.Perm (Fin 4), ∀ f : Fin 4 → ℝ,
      f (σ 0) + f (σ 1) + f (σ 2) + f (σ 3) = f 0 + f 1 + f 2 + f 3 := fun σ f => by
    simpa only [Fin.sum_univ_four] using Equiv.sum_comp σ f
  have hs := hu.2
  simp only [Fin.sum_univ_four] at hs
  constructor
  · intro h σ
    have := four σ u
    rcases eq_or_ne (σ 2) i with e | e
    · have := h1 (σ 3) (e ▸ fun e' => by simpa using σ.injective e')
      have : u (σ 2) = u i := by rw [e]
      linarith [le_max_right (u (σ 2)) (u (σ 3))]
    rcases eq_or_ne (σ 3) i with e' | e'
    · have := h1 (σ 2) e
      have : u (σ 3) = u i := by rw [e']
      linarith [le_max_left (u (σ 2)) (u (σ 3))]
    · have a := h1 (σ 2) e
      linarith [le_max_left (u (σ 2)) (u (σ 3)), hi (σ 3)]
  · intro h
    obtain ⟨σ, e2, e3⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 2 = k ∧ σ 3 = i :=
      (by decide : ∀ a b : Fin 4, a ≠ b → ∃ σ : Equiv.Perm (Fin 4), σ 2 = a ∧ σ 3 = b) k i hk
    have hσ := h σ
    have := four σ u
    rw [e2, e3] at this
    rw [e2, e3, max_eq_left (hi k)] at hσ
    linarith

/-- Near a face the model is a straight leg. -/
lemma conePoint_straight {p : ℝ × ℝ} (hμ : 0 < 1 - 4 * u i)
    (hp : p = (1 - 4 * u i)⁻¹ • faceCoord i u) (hg : faceGauge (legTurn i) p ≤ 9 / 10) :
    conePoint i u =
      (2 * (1 - 4 * u i) * axialShare (faceGauge (legTurn i) p)) • legAxis i +
      (faceGauge (legTurn i) (faceCoord i u) / 8) •
        ((cellDirection (legTurn i) (faceGauge (legTurn i) p) p).1 • legRight i +
          (cellDirection (legTurn i) (faceGauge (legTurn i) p) p).2 • upright) := by
  have hσ := legTurn_cases i
  have ha := axis_part_pos i (p := p) (by linarith)
  set e := cellPoint (legTurn i) p with he
  set v := cellDirection (legTurn i) (faceGauge (legTurn i) p) p
  set μ := 1 - 4 * u i
  set g := faceGauge (legTurn i) p
  set a := 1 + apexSign (legTurn i) * e.2
  have hd : (2 : ℝ) • e = (a * (capGauge g / 16)) • v := cellPoint_disc hσ hg
  have hc : faceGauge (legTurn i) (faceCoord i u) = μ * g := by
    simp only [g, hp, faceGauge_smul (inv_nonneg.2 hμ.le)]
    field_simp
  have hK := axialShare_mul_capGauge (g := g) (faceGauge_nonneg _ _)
  have e1 := congrArg Prod.fst hd
  have e2 := congrArg Prod.snd hd
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  have s1 : ∀ w : ℝ, 2 * axialShare g / a * (a * (capGauge g / 16) * w) = g / 8 * w := fun w => by
    field_simp [ha.ne']
    linear_combination (16 : ℝ) * w * hK
  have s0 : 2 * axialShare g / a * a = 2 * axialShare g := div_mul_cancel₀ _ ha.ne'
  rw [conePoint, ← hp, faceImage, if_pos hg, ← he, cellVector_eq, hc, e1, e2]
  simp only [smul_add, smul_smul, ← add_assoc]
  rw [show 1 + apexSign (legTurn i) * e.2 = a from rfl, show 1 - 4 * u i = μ from rfl,
    show faceGauge (legTurn i) p = g from rfl]
  congr 1
  · congr 1
    · congr 1
      linear_combination μ * s0
    · congr 1
      linear_combination μ * s1 v.1
  · congr 1
    linear_combination μ * s1 v.2

/-- A direction near an axis is that of a cell point of one of the two faces on it. -/
lemma eq_face_of_thin {e : ℝ × ℝ} (he : planeGauge (legTurn i) e ≤ 1) (w : ℝ)
    (hw : 0 ≤ w ∧ w ≤ 1 / 100) :
    (cellVector i e 1 ^ 2 + cellVector i e 2 ^ 2 ≤ w * ‖cellVector i e‖ ^ 2 →
      (i = 0 ∨ i = 1) ∧ 0 < 1 + apexSign (legTurn i) * e.2) ∧
    (cellVector i e 0 ^ 2 + cellVector i e 2 ^ 2 ≤ w * ‖cellVector i e‖ ^ 2 →
      (i = 2 ∨ i = 3) ∧ 0 < 1 + apexSign (legTurn i) * e.2) := by
  have hs := sum_cellWeights i e
  simp only [Fin.sum_univ_four] at hs
  have h0 := cellWeights_nonneg he 0
  have h1 := cellWeights_nonneg he 1
  have h2 := cellWeights_nonneg he 2
  have h3 := cellWeights_nonneg he 3
  have hii := cellWeights_self i e
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have ex : ∀ k : Fin 3, cellVector i e k = ![2 * (cellWeights i e 1 - cellWeights i e 0),
      2 * (cellWeights i e 2 - cellWeights i e 3),
      2 * (cellWeights i e 2 + cellWeights i e 3 - cellWeights i e 0 - cellWeights i e 1)] k := by
    intro k
    fin_cases k <;> simp [cellVector, realisePoint]
  rw [ex 0, ex 1, ex 2]
  simp only [Matrix.cons_val]
  constructor <;> intro h <;> fin_cases i <;> simp [cellWeights, legTurn, apexSign] at h hii ⊢ <;>
    simp [cellWeights] at h0 h1 h2 h3 hs <;> nlinarith

/-- Up to the height `2/3` a point of the model is in the unit ball, or on a leg. -/
theorem model_cases (hu : u ∈ stdSimplex ℝ (Fin 4)) (hi : ∀ k, u i ≤ u k)
    (hc : blockHeight u ≤ 2 / 3) :
    ‖conePoint i u‖ < 1 ∨ ∃ s x y : ℝ,
      conePoint i u = s • legAxis i + x • legRight i + y • upright ∧
        0 ≤ s ∧ s ≤ 2 * (1 - 4 * u i) ∧ x ^ 2 + y ^ 2 ≤ (1 / 12) ^ 2 := by
  rw [blockHeight_eq hu hi] at hc
  obtain ⟨hμ, -, hp⟩ := faceGauge_scaled_le hu hi
  rcases hμ.eq_or_lt with h | h
  · left
    simp [conePoint, ← h]
  set p := (1 - 4 * u i)⁻¹ • faceCoord i u with hpdef
  set g := faceGauge (legTurn i) p with hg
  set μ := 1 - 4 * u i
  have hC : faceGauge (legTurn i) (faceCoord i u) = μ * g := by
    rw [hg, hpdef, faceGauge_smul (inv_nonneg.2 h.le), ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  rcases (faceGauge_nonneg (legTurn i) p).eq_or_lt with h0 | h0
  · right
    refine ⟨2 * μ, 0, 0, ?_, by linarith, le_rfl, by norm_num⟩
    rw [conePoint_straight h hpdef (by rw [← h0]; norm_num), hC, ← hg, show g = 0 from h0.symm,
      axialShare_of_le (by norm_num), mul_one]
    simp [μ]
  have hσ := legTurn_cases i
  set e := cellPoint (legTurn i) p
  obtain ⟨he, -⟩ := planeGauge_cellPoint_le i hp
  obtain ⟨n1, n2⟩ := cellVector_off_axes i he (cellPoint_ne_zero i hp h0)
  set x := cellVector i e with hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 (cellVector_ne_zero i e)
  have hQ := one_le_blockShape n1 n2
  have hcp : 0 < μ * g := mul_pos h h0
  have hpoint : conePoint i u = (μ * g * blockShape x / ‖x‖) • x := by
    rw [conePoint, ← hpdef, faceImage_eq i hp h0, smul_smul]
    congr 1
    ring
  rcases lt_or_ge (μ * g * blockShape x) 1 with hlt | hge
  · left
    rw [hpoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn.ne']
    exact hlt
  right
  rw [hC] at hc
  have hbig : 3 / 2 ≤ blockShape x := by nlinarith
  have hsum : 1 ≤ (x 1 ^ 2 + x 2 ^ 2) / ‖x‖ ^ 2 + (x 0 ^ 2 + x 2 ^ 2) / ‖x‖ ^ 2 := by
    rw [← add_div, le_div_iff₀ (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (x 2)]
  have thin : ∀ s, 0 < s → 1 / 2 ≤ legBulge s → s ≤ 1 / 144 ∧ 1 + legBulge s = 1 / (8 * √s) := by
    intro s hs hb
    have hr := sqrt_pos.2 hs
    have hsh : legShare √s ∈ Icc (0 : ℝ) 1 :=
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have h8 : 1 / 2 ≤ 1 / (8 * √s) - 1 := by
      rw [legBulge] at hb
      by_contra! hlt
      rcases le_or_gt 0 (1 / (8 * √s) - 1) with h | h
      · nlinarith [hsh.1, hsh.2]
      · nlinarith [hsh.1, hsh.2]
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)] at h8
    have hsq : √s ≤ 1 / 12 := by linarith
    refine ⟨by nlinarith [mul_self_sqrt hs.le], ?_⟩
    rw [legBulge, legShare, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
    ring
  have hlx := planeLength_sq e
  obtain ⟨ha, hS, hs⟩ : 0 < 1 + apexSign (legTurn i) * e.2 ∧
      4 * planeLength e ^ 2 ≤ 1 / 144 * ‖x‖ ^ 2 ∧
      blockShape x = ‖x‖ / (16 * planeLength e) := by
    rcases le_or_gt (1 / 5) ((x 0 ^ 2 + x 2 ^ 2) / ‖x‖ ^ 2) with h' | h'
    · obtain ⟨hs, hQ'⟩ := thin _ (div_pos n1 (pow_pos hn 2)) (by
        rw [blockShape, legBulge_of_large h'] at hbig; linarith)
      have hs' := (div_le_iff₀ (pow_pos hn 2)).1 hs
      obtain ⟨hi', ha⟩ := (eq_face_of_thin he (1 / 144) (by norm_num)).1 (by rw [← hx]; linarith)
      have hl : x 1 ^ 2 + x 2 ^ 2 = 4 * planeLength e ^ 2 := by
        rw [hx, cellVector_eq, hlx]
        rcases hi' with rfl | rfl <;> simp [legAxis, legRight, upright, legTurn] <;> ring
      rw [hl] at hs' hQ'
      refine ⟨ha, by linarith, ?_⟩
      rw [blockShape, legBulge_of_large h', hl, add_zero, hQ',
        show √(4 * planeLength e ^ 2 / ‖x‖ ^ 2) = 2 * planeLength e / ‖x‖ by
          rw [show 4 * planeLength e ^ 2 / ‖x‖ ^ 2 = (2 * planeLength e / ‖x‖) ^ 2 by ring,
            sqrt_sq (div_nonneg (by linarith [planeLength_nonneg e]) hn.le)]]
      field_simp
      ring
    · have h'' : 1 / 5 ≤ (x 1 ^ 2 + x 2 ^ 2) / ‖x‖ ^ 2 := by linarith
      obtain ⟨hs, hQ'⟩ := thin _ (div_pos n2 (pow_pos hn 2)) (by
        rw [blockShape, legBulge_of_large h''] at hbig; linarith)
      have hs' := (div_le_iff₀ (pow_pos hn 2)).1 hs
      obtain ⟨hi', ha⟩ := (eq_face_of_thin he (1 / 144) (by norm_num)).2 (by rw [← hx]; linarith)
      have hl : x 0 ^ 2 + x 2 ^ 2 = 4 * planeLength e ^ 2 := by
        rw [hx, cellVector_eq, hlx]
        rcases hi' with rfl | rfl <;> simp [legAxis, legRight, upright, legTurn] <;> ring
      rw [hl] at hs' hQ'
      refine ⟨ha, by linarith, ?_⟩
      rw [blockShape, legBulge_of_large h'', hl, add_zero, hQ',
        show √(4 * planeLength e ^ 2 / ‖x‖ ^ 2) = 2 * planeLength e / ‖x‖ by
          rw [show 4 * planeLength e ^ 2 / ‖x‖ ^ 2 = (2 * planeLength e / ‖x‖) ^ 2 by ring,
            sqrt_sq (div_nonneg (by linarith [planeLength_nonneg e]) hn.le)]]
      field_simp
      ring
  have hl : 0 < planeLength e := planeLength_pos (cellPoint_ne_zero i hp h0)
  set t := μ * g / (16 * planeLength e) with ht
  refine ⟨t * (1 + apexSign (legTurn i) * e.2), t * (2 * e.1), t * (2 * e.2), ?_, by positivity,
    ?_, ?_⟩
  · have hscal : μ * g * blockShape x / ‖x‖ = t := by
      rw [hs, ht]
      field_simp
    rw [hpoint, hscal, hx, cellVector_eq]
    simp only [smul_add, smul_smul]
  · rw [ht, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hlow : g * (1 + apexSign (legTurn i) * e.2) ≤ 32 * planeLength e := by
      have hv := planeLength_cellDirection hσ g (p := p)
        (fun hb => h0.ne (by rw [hb]; norm_num [faceGauge]))
      obtain ⟨hden, -⟩ := capRadius_bounds hσ hv ⟨h0.le, hp⟩
      set v := cellDirection (legTurn i) g p
      obtain ⟨hr, hcap⟩ := cellRadius_nonneg hσ hv ⟨h0.le, hp⟩
      have hge : capRadius (legTurn i) g v ≤ cellRadius (legTurn i) g v :=
        le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.2 hcap))
      rw [capRadius, div_le_iff₀ hden] at hge
      have k1 := mul_le_mul_of_nonneg_right (capGauge_bounds h0.le).1 ha.le
      have el : planeLength e = cellRadius (legTurn i) g v := by
        rw [show e = cellRadius (legTurn i) g v • v from rfl,
          planeLength_smul (by linarith), hv, mul_one]
      have e2 : e.2 = cellRadius (legTurn i) g v * v.2 := rfl
      rw [el, e2]
      rw [e2] at k1
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hlow h.le]
  · have e4 : (t * (2 * e.1)) ^ 2 + (t * (2 * e.2)) ^ 2 = (μ * g / 8) ^ 2 := by
      have : (t * (2 * e.1)) ^ 2 + (t * (2 * e.2)) ^ 2 = (t * (2 * planeLength e)) ^ 2 := by
        rw [mul_pow t, mul_pow t, mul_pow t, mul_pow 2, mul_pow 2, mul_pow 2, hlx]; ring
      rw [this, ht]
      field_simp
      ring
    rw [e4]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- The straight leg of a hole in the model's terms. -/
lemma axisPoint_eq (positive : Bool) (k : Fin 4) (s x y : ℝ) :
    axisPoint k s x y =
      if positive then
        s • legAxis (blockFace true k) + x • legRight (blockFace true k) + y • upright
      else mirrorPoint
        (s • legAxis (blockFace false k) + (-x) • legRight (blockFace false k) + y • upright) := by
  ext l
  cases positive <;> fin_cases k <;> fin_cases l <;>
    simp [axisPoint, axisDirection, legAxis, legRight, upright, blockFace, mirrorPoint]

lemma norm_mirrorPoint (x : EuclideanSpace ℝ (Fin 3)) : ‖mirrorPoint x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mirrorPoint]

/-- The face `i` in the coordinates of its leg's disc. -/
lemma turn_faceCoord (u : Fin 4 → ℝ) (i : Fin 4) :
    cellTurn (legTurn i) 1 (faceCoord i u) =
      ((if ![true, false, true, false] i then 1 else -1) *
          ((u ∘ i.succAbove) 0 - (u ∘ i.succAbove) 1),
        2 / 3 * (2 * (u ∘ i.succAbove) 2 - (u ∘ i.succAbove) 0 - (u ∘ i.succAbove) 1)) := by
  fin_cases i <;> ext <;>
    simp [cellTurn, legTurn, faceCoord, Fin.succAbove, Fin.succ, Fin.castSucc] <;> ring

/-- On a face the model is its disc. -/
theorem blockMap_face (positive : Bool) (k : Fin 4) (hu : u ∈ stdSimplex ℝ (Fin 4))
    (h0 : u (blockFace positive k) = 0) (hc : blockHeight u ≤ 2 / 3) :
    blockMap positive u = axisPoint k 2
      (faceDisc (faceSide positive (blockFace positive k))
        (u ∘ (blockFace positive k).succAbove)).1
      (faceDisc (faceSide positive (blockFace positive k))
        (u ∘ (blockFace positive k).succAbove)).2 := by
  set i := blockFace positive k with hidef
  have hi : ∀ l, u i ≤ u l := fun l => h0.trans_le (hu.1 l)
  have hm : positiveModel u = conePoint i u :=
    conePoint_eq_conePoint _ hu (nearestFace_le u) hi
  have hμ : 1 - 4 * u i = 1 := by rw [h0]; norm_num
  have hp : faceCoord i u = (1 - 4 * u i)⁻¹ • faceCoord i u := by rw [hμ, inv_one, one_smul]
  rw [blockHeight_eq hu hi] at hc
  have hs := conePoint_straight (i := i) (by rw [hμ]; exact one_pos) hp (by linarith)
  rw [hμ, mul_one, axialShare_of_le (by linarith), mul_one] at hs
  set w := u ∘ i.succAbove with hw
  set q : ℝ × ℝ := (w 0 - w 1, 2 / 3 * (2 * w 2 - w 0 - w 1)) with hq
  set ε : ℝ := if ![true, false, true, false] i then 1 else -1
  have hg : faceGauge (legTurn i) (faceCoord i u) = faceGauge 0 q := by
    obtain ⟨h1, l, hl, hl'⟩ := faceGauge_faceCoord i hu.2
    have e0 : apexSign 0 = 1 := by norm_num [apexSign]
    have hsum : w 0 + w 1 + w 2 = 1 := by
      have := hu.2
      rw [Fin.sum_univ_succAbove _ i, h0, zero_add, Fin.sum_univ_three] at this
      exact this
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hl
    refine le_antisymm ?_ ?_
    · rw [hl', h0]
      have a := le_abs_self q.1
      have b := neg_le_abs q.1
      fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
        simp only [faceGauge, e0, le_max_iff, hq] at a b ⊢ <;>
        simp only [hw, Function.comp_apply] at * <;>
        first | exact .inl (by norm_num; linarith) | exact .inr (by norm_num; linarith)
    · rw [faceGauge]
      have hh : ∀ n, 1 - 3 * w n ≤ faceGauge (legTurn i) (faceCoord i u) := fun n => by
        have := h1 _ (Fin.succAbove_ne i n)
        rw [h0] at this
        simpa [hw] using this
      refine max_le ?_ ?_
      · simp only [e0, hq]; linarith [hh 2]
      · simp only [e0, hq]
        rcases abs_choice (w 0 - w 1) with e | e <;> rw [e] <;> linarith [hh 0, hh 1]
  have hd : ∀ g ≤ (81 / 100 : ℝ), discShare g = 1 := fun g hg => by
    rw [discShare, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), sub_zero]
  have ht := turn_faceCoord u i
  rw [← hw] at ht
  have hv : cellDirection (legTurn i) (faceGauge (legTurn i) (faceCoord i u))
      (faceCoord i u) = (ε * (cellDirection 0 0 q).1, (cellDirection 0 0 q).2) := by
    have hε : ε = 1 ∨ ε = -1 := by simp only [ε]; split_ifs <;> simp
    have hT : cellTurn 0 1 q = q := by ext <;> simp [cellTurn]
    have hl : planeLength (ε * q.1, q.2) = planeLength q := by
      rcases hε with e | e <;> simp [e, planeLength]
    have harm : cellArm (legTurn i) 1 (faceCoord i u) =
        (ε * (cellArm 0 1 q).1, (cellArm 0 1 q).2) := by
      simp only [cellArm, sub_self, zero_mul, zero_smul, add_zero, ht, hT]
      rw [show (ε * q.1, q.2) = ((if ![true, false, true, false] i then 1 else -1) * (w 0 - w 1),
        2 / 3 * (2 * w 2 - w 0 - w 1)) from rfl] at hl
      rw [hl]
    simp only [cellDirection, hd _ (hc.trans (by norm_num)), hd 0 (by norm_num), harm]
    have : planeLength (ε * (cellArm 0 1 q).1, (cellArm 0 1 q).2) =
        planeLength (cellArm 0 1 q) := by
      rcases hε with e | e <;> simp [e, planeLength]
    rw [this]
    ext <;> simp [mul_left_comm]
  rw [hv, hg] at hs
  rw [blockMap, hm, hs, axisPoint_eq positive]
  simp only [faceDisc, faceSide, ← hq, smul_add, smul_smul, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  cases positive <;> rcases Bool.eq_false_or_eq_true (![true, false, true, false] i) with e | e <;>
    simp [e, ← hidef, ε, add_assoc]

/-- At the gauge `g` a point of an end disc is at most `g / 8` from its middle in either
coordinate. -/
theorem abs_faceDisc_le (b : Bool) (w : Fin 3 → ℝ) :
    |(faceDisc b w).1| ≤ faceGauge 0 (w 0 - w 1, 2 / 3 * (2 * w 2 - w 0 - w 1)) / 8 ∧
      |(faceDisc b w).2| ≤ faceGauge 0 (w 0 - w 1, 2 / 3 * (2 * w 2 - w 0 - w 1)) / 8 := by
  simp only [faceDisc]
  set q : ℝ × ℝ := (w 0 - w 1, 2 / 3 * (2 * w 2 - w 0 - w 1))
  have hg := faceGauge_nonneg 0 q
  rcases eq_or_ne q 0 with e | e
  · cases b <;> simp [e, faceGauge]
  have h := planeLength_cellDirection (σ := 0) (.inl rfl) 0 e
  have a := (abs_fst_le_planeLength (cellDirection 0 0 q)).trans h.le
  have c := (abs_snd_le_planeLength (cellDirection 0 0 q)).trans h.le
  cases b <;> simp [abs_mul, abs_of_nonneg (show 0 ≤ faceGauge 0 q / 8 by linarith)] <;>
    constructor <;>
    nlinarith [abs_nonneg (cellDirection 0 0 q).1, abs_nonneg (cellDirection 0 0 q).2]

/-- Up to the height `2/3` the model stays in a bounded region. -/
theorem blockMap_bounded (positive : Bool) (hu : u ∈ stdSimplex ℝ (Fin 4))
    (hc : blockHeight u ≤ 2 / 3) :
    |blockMap positive u 0| + |blockMap positive u 1| ≤ 3 ∧ |blockMap positive u 2| ≤ 2 := by
  set q := positiveModel u with hq
  have e : |blockMap positive u 0| = |q 0| ∧ blockMap positive u 1 = q 1 ∧
      blockMap positive u 2 = q 2 := by
    cases positive <;> simp [blockMap, mirrorPoint, q]
  rw [e.1, e.2.1, e.2.2]
  rcases model_cases hu (nearestFace_le u) hc with h | ⟨s, x, y, h, hs0, hs, hxy⟩
  · have hk : ∀ k, |q k| ≤ 1 := fun k => by
      refine le_trans ?_ h.le
      exact PiLp.norm_apply_le (conePoint (nearestFace u) u) k
    constructor <;> linarith [hk 0, hk 1, hk 2]
  · have hμ : 1 - 4 * u (nearestFace u) ≤ 1 := by linarith [hu.1 (nearestFace u)]
    have hx : |x| ≤ 1 / 12 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    have hy : |y| ≤ 1 / 12 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    rw [hq, positiveModel, h]
    generalize nearestFace u = i at hs hμ
    fin_cases i <;>
      simp [legAxis, legRight, upright, abs_of_nonneg hs0] at hs hμ ⊢ <;>
      constructor <;> linarith

/-- A point of the model far out along a straight leg is on that leg, well inside it and short of
its end, and at the end exactly on its face. -/
theorem blockMap_leg (positive : Bool) (k : Fin 4) (hu : u ∈ stdSimplex ℝ (Fin 4))
    (hc : blockHeight u ≤ 2 / 3) {s x y : ℝ} (h : blockMap positive u = axisPoint k s x y)
    (hs : 1 ≤ s) (hx : |x| ≤ 1 / 8) :
    (s ≤ 2 ∧ (s = 2 ↔ u (blockFace positive k) = 0)) ∧ |x| < 1 / 8 ∧ |y| < 1 / 8 := by
  obtain ⟨x', hx', hxx, hP⟩ : ∃ x' : ℝ, |x'| ≤ 1 / 8 ∧ |x| = |x'| ∧
      positiveModel u = s • legAxis (blockFace positive k) + x' • legRight (blockFace positive k) +
        y • upright := by
    rw [axisPoint_eq positive] at h
    cases positive
    · exact ⟨-x, by rwa [abs_neg], (abs_neg x).symm,
        Function.LeftInverse.injective mirrorPoint_mirrorPoint h⟩
    · exact ⟨x, hx, rfl, h⟩
  have hi := nearestFace_le u
  set i := nearestFace u
  rw [show positiveModel u = conePoint i u from rfl] at hP
  set j := blockFace positive k with hj
  have hne : ¬‖conePoint i u‖ < 1 := by
    have := PiLp.norm_apply_le (conePoint i u) (![0, 0, 1, 1] j : Fin 3)
    rw [hP] at this ⊢
    clear_value j
    fin_cases j <;> simp [legAxis, legRight, upright, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans hs)] at this ⊢ <;> linarith
  obtain ⟨t, a, b, h', ht0, ht, hab⟩ := (model_cases hu hi hc).resolve_left hne
  rw [h'] at hP
  have ha : |a| ≤ 1 / 12 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  rw [abs_le] at ha hx'
  have hb : |b| ≤ 1 / 12 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  have key : i = j ∧ t = s ∧ |a| = |x'| ∧ b = y := by
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hP
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hP
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hP
    clear_value i j
    have main : i = j ∧ t = s := by
      fin_cases i <;> fin_cases j <;> simp [legAxis, legRight, upright] at e0 e1 ⊢ <;> linarith
    obtain ⟨rfl, rfl⟩ := main
    refine ⟨rfl, rfl, ?_, ?_⟩
    · fin_cases i <;> simp [legAxis, legRight, upright] at e0 e1 ⊢ <;>
        first | rw [e0] | rw [e1]
    · fin_cases i <;> simpa [legAxis, legRight, upright] using e2
  obtain ⟨e, rfl, hax, rfl⟩ := key
  have hμ : 0 ≤ u i := hu.1 i
  refine ⟨⟨by linarith, fun h2 => by rw [← e]; linarith, fun h2 => ?_⟩,
    by rw [hxx, ← hax, abs_lt]; constructor <;> linarith, hb.trans_lt (by norm_num)⟩
  have hf := blockMap_face positive k hu h2 hc
  rw [h, axisPoint_eq positive, axisPoint_eq positive] at hf
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hf
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hf
  cases positive <;> fin_cases k <;>
    simp [mirrorPoint, legAxis, legRight, upright, blockFace] at e0 e1 <;> linarith

end Canon.ChainMail

end
