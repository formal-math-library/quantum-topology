import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockArcsPlace

/-!
# The arcs of a block are the pictures of the rings

The ring round an edge runs through a tetrahedron in two halves, one in each of the faces at that
edge. A half goes into the leg of its face, turns with the gauge of the face and then runs in one
direction of the cell to the middle; so it is the half of an arc.

## Main results

* `Canon.ChainMail.coreArc_image_Icc`: an arc is the image of its ring in the model.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace Canon.ChainMail

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Half a ring -/

/-- The point of a half ring in the face `i`, next to the face `d`, with the least coordinate
`x`. -/
def ringPoint (i d : Fin 4) (x : ℝ) : Fin 4 → ℝ :=
  fun l => if l = i then x else if l = d then (1 / 2 - x) / 3 else (5 / 4 - x) / 3

/-- The two halves of a ring. -/
lemma blockRing_eq_union {a b i d : Fin 4} (h : [a, b, i, d].Nodup) :
    blockRing a b = ringPoint i d '' Icc 0 (1 / 8) ∪ ringPoint d i '' Icc 0 (1 / 8) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at h
  obtain ⟨⟨hab, hai, had⟩, ⟨hbi, hbd⟩, hid⟩ := h
  have hcases : ∀ l : Fin 4, l = a ∨ l = b ∨ l = i ∨ l = d := by
    revert a b i d; decide
  have hsum : ∀ f : Fin 4 → ℝ, ∑ l, f l = f a + f b + f i + f d := fun f => by
    have huniv : (Finset.univ : Finset (Fin 4)) = {a, b, i, d} :=
      Finset.eq_of_superset_of_card_ge (fun l _ => by simp)
        (by simp [hab, hai, had, hbi, hbd, hid])
    rw [huniv, Finset.sum_insert (by simp [hab, hai, had]),
      Finset.sum_insert (by simp [hbi, hbd]), Finset.sum_insert (by simp [hid]),
      Finset.sum_singleton]
    ring
  have val : ∀ {u v : Fin 4}, u ≠ v → a ≠ u → a ≠ v → b ≠ u → b ≠ v → ∀ x : ℝ,
      ringPoint u v x u = x ∧ ringPoint u v x v = (1 / 2 - x) / 3 ∧
        ringPoint u v x a = (5 / 4 - x) / 3 ∧ ringPoint u v x b = (5 / 4 - x) / 3 :=
    fun huv hau hav hbu hbv x => by simp [ringPoint, huv.symm, hau, hav, hbu, hbv]
  ext w
  constructor
  · rintro ⟨hw, he, hle, k, hka, hkb, hk⟩
    have hs := hw.2
    rw [hsum] at hs
    rcases hcases k with e | e | e | e
    · exact absurd e hka
    · exact absurd e hkb
    · rw [e] at hk
      refine .inr ⟨w d, ⟨hw.1 d, ?_⟩, funext fun l => ?_⟩
      · linarith [hle d (Ne.symm had) (Ne.symm hbd)]
      obtain ⟨v1, v2, v3, v4⟩ := val (Ne.symm hid) had hai hbd hbi (w d)
      rcases hcases l with e | e | e | e <;> rw [e] <;> linarith
    · rw [e] at hk
      refine .inl ⟨w i, ⟨hw.1 i, ?_⟩, funext fun l => ?_⟩
      · linarith [hle i (Ne.symm hai) (Ne.symm hbi)]
      obtain ⟨v1, v2, v3, v4⟩ := val hid hai had hbi hbd (w i)
      rcases hcases l with e | e | e | e <;> rw [e] <;> linarith
  · have key : ∀ {u v : Fin 4}, u ≠ v → a ≠ u → a ≠ v → b ≠ u → b ≠ v →
        (∀ f : Fin 4 → ℝ, ∑ l, f l = f a + f b + f u + f v) →
        (∀ l : Fin 4, l = a ∨ l = b ∨ l = u ∨ l = v) →
        ∀ x ∈ Icc (0 : ℝ) (1 / 8), ringPoint u v x ∈ blockRing a b :=
      fun {u v} huv hau hav hbu hbv hs hc x hx => by
        obtain ⟨e1, e2, e3, e4⟩ := val huv hau hav hbu hbv x
        refine ⟨⟨fun l => ?_, ?_⟩, e3.trans e4.symm, fun l hla hlb => ?_, v, hav.symm, hbv.symm, ?_⟩
        · rcases hc l with e | e | e | e <;> rw [e] <;> linarith [hx.1, hx.2]
        · rw [hs, e1, e2, e3, e4]; ring
        · rcases hc l with e | e | e | e
          · exact absurd e hla
          · exact absurd e hlb
          · rw [e]; linarith [hx.2]
          · rw [e]; linarith
        · rw [e2, e3]; ring
    rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact key hid hai had hbi hbd hsum hcases x hx
    · exact key (Ne.symm hid) had hai hbd hbi (fun f => by rw [hsum f]; ring)
        (fun l => (hcases l).imp_right (Or.imp_right Or.symm)) x hx

lemma exists_complement {i d : Fin 4} (h : i ≠ d) : ∃ a b, [a, b, i, d].Nodup := by
  revert i d; decide

/-- On a half ring the coordinates in the face do not change. -/
lemma faceCoord_ringPoint {i d : Fin 4} (hid : i ≠ d) (x : ℝ) :
    faceCoord i (ringPoint i d x) = faceCoord i (ringPoint i d 0) ∧
      faceGauge (legTurn i) (faceCoord i (ringPoint i d 0)) = 1 / 2 := by
  fin_cases i <;> fin_cases d <;> simp at hid <;>
    (refine ⟨?_, ?_⟩ <;> simp [faceCoord, ringPoint, faceGauge, legTurn, apexSign] <;>
      first | (constructor <;> ring1) | ring1 | (norm_num [abs_of_nonneg, abs_of_nonpos, max_def]))

lemma surfacePoint_smul {c : ℝ} (hc : 0 < c) (X : E3) : surfacePoint (c • X) = surfacePoint X := by
  rw [surfacePoint, surfacePoint, blockGauge_smul hc.ne', abs_of_pos hc, smul_smul]
  congr 1
  rw [show 2 * (c * blockGauge X) = c * (2 * blockGauge X) by ring, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

lemma axisPoint_smul (k : Fin 4) (c s u v : ℝ) :
    axisPoint k (c * s) (c * u) (c * v) = c • axisPoint k s u v := by
  ext l
  fin_cases l <;> simp [axisPoint] <;> ring

lemma cellArm_smul (σ t : ℝ) {c : ℝ} (hc : 0 ≤ c) (p : ℝ × ℝ) :
    cellArm σ t (c • p) = c • cellArm σ t p := by
  have h : c • p + ((1 - t) * faceGauge σ (c • p)) • ((0 : ℝ), -(apexSign σ / 3)) =
      c • (p + ((1 - t) * faceGauge σ p) • ((0 : ℝ), -(apexSign σ / 3))) := by
    rw [faceGauge_smul hc]
    module
  simp only [cellArm]
  rw [h, cellTurn_smul, planeLength_smul hc]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  all_goals ring

/-- The image of a half ring, seen from the centre: along the leg at the distance `ρ`, across it
in the direction of the gauge. -/
lemma blockMap_ringPoint {k : Fin 4} {i d : Fin 4} (hi : i = blockFace true k) (hid : i ≠ d)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 8)) :
    let σ := legTurn i
    let g := 1 / (2 * (1 - 4 * x))
    let a := cellArm σ (discShare g) (faceCoord i (ringPoint i d 0))
    let v := (planeLength a)⁻¹ • a
    let r := cellRadius σ g v
    g ∈ Icc (1 / 2 : ℝ) 1 ∧ planeLength v = 1 ∧
      blockMap true (ringPoint i d x) =
        surfacePoint (axisPoint k ((1 + apexSign σ * r * v.2) / (2 * r)) v.1 v.2) := by
  obtain ⟨hcoord, hq⟩ := faceCoord_ringPoint hid x
  intro σ g a v r
  have hσ : σ = 0 ∨ σ = 1 ∨ σ = -1 := legTurn_cases i
  have hμ : 1 / 2 ≤ 1 - 4 * x := by linarith [hx.2]
  have hg : g ∈ Icc (1 / 2 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by linarith)]; linarith [hx.1]
    · rw [div_le_iff₀ (by linarith)]; linarith
  set u := ringPoint i d x with hu
  have hui : u i = x := by simp [hu, ringPoint]
  have hle : ∀ l, u i ≤ u l := fun l => by
    simp only [hu, ringPoint, if_true]
    split_ifs <;> linarith [hx.2]
  obtain ⟨a', b', hab⟩ := exists_complement hid
  have hsimp : u ∈ stdSimplex ℝ (Fin 4) :=
    ((blockRing_eq_union hab).symm ▸ Or.inl (mem_image_of_mem _ hx) : u ∈ blockRing a' b').1
  set q := faceCoord i (ringPoint i d 0) with hqdef
  set p := (1 - 4 * x)⁻¹ • q with hp
  have hpg : faceGauge σ p = g := by
    rw [hp, faceGauge_smul (inv_nonneg.2 (by linarith)), hq]
    simp only [g]
    field_simp
  have hq0 : q ≠ 0 := fun e => by
    rw [e] at hq; simp [faceGauge] at hq
  have ha : a ≠ 0 := cellArm_ne_zero hσ (discShare_mem g) hq0
  have hv : planeLength v = 1 := by
    rw [planeLength_smul (inv_nonneg.2 (planeLength_nonneg a)),
      inv_mul_cancel₀ (planeLength_pos ha).ne']
  have hdir : cellDirection σ g p = v := by
    have hc : 0 < (1 - 4 * x)⁻¹ := inv_pos.2 (by linarith)
    rw [cellDirection, hp, cellArm_smul _ _ hc.le, planeLength_smul hc.le, smul_smul]
    congr 1
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  have hcell : cellPoint σ p = r • v := by simp only [cellPoint, hpg, hdir, r]
  have hr : 0 < r := by
    have := (cellRadius_nonneg hσ hv ⟨by linarith [hg.1], hg.2⟩).1
    linarith [hg.1]
  refine ⟨hg, hv, ?_⟩
  rw [blockMap, if_pos rfl, positiveModel, conePoint_eq_conePoint _ hsimp (nearestFace_le u) hle,
    conePoint, hui, hcoord, ← hp,
    faceImage_eq i (by rw [hpg]; exact hg.2) (by rw [hpg]; linarith [hg.1]), hpg, hcell, smul_smul]
  set cv := cellVector i (r • v) with hcv
  have hpos : 0 < ‖cv‖ := norm_pos_iff.2 (cellVector_ne_zero _ _)
  have e : cv = (2 * r) • axisPoint k ((1 + apexSign σ * r * v.2) / (2 * r)) v.1 v.2 := by
    have e1 : 2 * r * ((1 + apexSign σ * r * v.2) / (2 * r)) = 1 + apexSign σ * r * v.2 := by
      field_simp
    rw [← axisPoint_smul, e1, hcv, cellVector_eq, axisPoint_eq true, if_pos rfl, ← hi]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, σ]
    ring_nf
  rw [← surfacePoint_smul (mul_pos two_pos hr) (axisPoint k _ _ _), ← e, surfacePoint]
  congr 1
  rw [blockGauge]
  simp only [g]
  field_simp

/-! ### Half an arc -/

/-- The kinds of turned middle at the start and at the finish of an arc. -/
def endKind : Bool → Fin 6 → Fin 4
  | true => ![0, 0, 0, 1, 0, 3]
  | false => ![2, 0, 2, 0, 1, 3]

/-- The side of its leg to which an arc turns at its start and at its finish. -/
def endTurn : Bool → Fin 6 → ℝ
  | true => ![-1, 0, 1, 1, 1, 1]
  | false => ![1, 0, -1, -1, -1, -1]

/-- The leg at the start and at the finish of an arc. -/
def endLeg : Bool → Fin 6 → Fin 4
  | true, n => (blockArcEnds n).1.1
  | false, n => (blockArcEnds n).2.1

lemma endLeg_ne (b : Bool) (n : Fin 6) :
    blockFace true (endLeg b n) ≠ blockFace true (endLeg (!b) n) := by
  revert b n; decide

/-- The direction in the disc of a half ring is that in which its arc turns. -/
lemma endDirection (b : Bool) (n : Fin 6) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let i := blockFace true (endLeg b n)
    let a := cellArm (legTurn i) t (faceCoord i (ringPoint i (blockFace true (endLeg (!b) n)) 0))
    (planeLength a)⁻¹ • a = if n = 1 then (0, -1)
      else (endTurn b n * (middleDir (endKind b n) t).1, (middleDir (endKind b n) t).2) := by
  intro i a
  obtain ⟨t0, t1⟩ := ht
  by_cases hn : n = 1
  · subst hn
    rw [if_pos rfl]
    have ha : a = (0, -(1 / 3 + (1 - t) / 6) * (1 + 3 / 4 * t)) := by
      have hl : ∀ y : ℝ, y ≤ 0 → planeLength (0, y) = -y := fun y hy => by
        rw [planeLength, zero_pow two_ne_zero, zero_add, sqrt_sq_eq_abs, abs_of_nonpos hy]
      have hy : -(1 / 3 : ℝ) + -((1 - t) / 6) ≤ 0 := by linarith
      cases b <;>
        simp [a, i, endLeg, blockArcEnds, blockFace, legTurn, cellArm, cellTurn, ringPoint,
          faceCoord, faceGauge, apexSign] <;> norm_num <;> ring_nf at hy ⊢ <;>
        rw [hl _ (by linarith)] <;> ring
    have hneg : -(1 / 3 + (1 - t) / 6) * (1 + 3 / 4 * t) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    rw [ha, planeLength, zero_pow two_ne_zero, zero_add, sqrt_sq_eq_abs, abs_of_neg hneg]
    ext
    · simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]
  rw [if_neg hn]
  set ε := endTurn b n with hε
  have hε1 : ε = 1 ∨ ε = -1 := by
    fin_cases n <;> simp at hn <;> cases b <;> simp [hε, endTurn]
  obtain ⟨-, hm, -, -⟩ := middle_props (endKind b n) (t := t) ⟨t0, t1⟩
  set m := middleTurn (endKind b n) t with hmT
  have hu : cellTurn (legTurn i) t (faceCoord i (ringPoint i (blockFace true (endLeg (!b) n)) 0) +
      ((1 - t) * (1 / 2)) • ((0 : ℝ), -(apexSign (legTurn i) / 3))) =
      (1 / 2 : ℝ) • (ε * m.1, m.2) := by
    fin_cases n <;> simp at hn <;> cases b <;>
      simp [hε, hmT, i, endTurn, endKind, endLeg, blockArcEnds, blockFace, legTurn, cellTurn,
        ringPoint, faceCoord, middleTurn, apexSign] <;> constructor <;> ring
  have hlen : ∀ p : ℝ × ℝ, planeLength (ε * p.1, p.2) = planeLength p := fun p => by
    rcases hε1 with e | e <;> simp [e, planeLength]
  have hq : faceGauge (legTurn i) (faceCoord i (ringPoint i (blockFace true (endLeg (!b) n)) 0)) =
      1 / 2 := (faceCoord_ringPoint (endLeg_ne b n) 0).2
  have ha : a =
      (1 / 2 : ℝ) • (ε * (middleArm (endKind b n) t).1, (middleArm (endKind b n) t).2) := by
    simp only [a, cellArm, hq, hu,
      planeLength_smul (show (0 : ℝ) ≤ 1 / 2 by norm_num), hlen, middleArm, ← hmT]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    all_goals ring
  rw [ha, planeLength_smul (by norm_num), hlen, middleDir, smul_smul]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp

/-- An arc read from one of its ends. -/
lemma arcVector_half (b : Bool) (n : Fin 6) :
    (∀ τ ≤ (17 / 50 : ℝ), arcVector n (if b then τ else 1 - τ) =
      let v : ℝ × ℝ := if n = 1 then (0, -1) else
        (endTurn b n * (middleDir (endKind b n) (turnShare (2 - 4 * τ))).1,
          (middleDir (endKind b n) (turnShare (2 - 4 * τ))).2)
      axisPoint (endLeg b n) (32 - 64 * τ) v.1 v.2) ∧
    ∀ τ ∈ Icc (9 / 28 : ℝ) (1 / 2), arcVector n (if b then τ else 1 - τ) =
      if n = 1 then axisPoint (endLeg b n) (32 - 64 * τ) 0 (-1)
      else if n = 5 then axisPoint (endLeg b n) (32 - 64 * τ) 0 1
      else axisPoint (endLeg b n) (arcFall τ + 1) (endTurn b n * (arcFall (1 - τ) + 1)) 0 := by
  have hz : middleDir 0 0 = (1, 0) ∧ middleDir 1 0 = (1, 0) ∧ middleDir 2 0 = (1, 0) :=
    ⟨middleDir_zero (by decide), middleDir_zero (by decide), middleDir_zero (by decide)⟩
  constructor <;> intro τ hτ
  · have f := arcFall_eq_line (τ := τ) hτ
    have f' := arcFall_eq_zero (τ := 1 - τ) (by linarith)
    have tr : turnShare (4 * τ - 2) = 0 := turnShare_eq_zero (by linarith)
    have e1 : 2 - 4 * (1 - τ) = 4 * τ - 2 := by ring
    have e2 : 4 * (1 - τ) - 2 = 2 - 4 * τ := by ring
    set T := turnShare (2 - 4 * τ) with hT
    fin_cases n <;> cases b <;> ext l <;> fin_cases l <;>
      simp [arcVector, sideCoord, axisPoint, axisDirection, blockArcEnds, endLeg, endTurn, endKind,
        f, f', tr, e1, e2, hz.1, hz.2.1, hz.2.2, ← hT] <;> ring
  · have t0 : ∀ s ≤ (5 / 7 : ℝ), turnShare s = 0 := fun s hs => by
      rw [turnShare]
      split_ifs with h'
      · rfl
      · refine discShare_eq_zero ?_
        rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
        linarith
    have h1 : turnShare (2 - 4 * τ) = 0 := t0 _ (by linarith [hτ.1])
    have h2 : turnShare (4 * τ - 2) = 0 := t0 _ (by linarith [hτ.2])
    have e1 : 2 - 4 * (1 - τ) = 4 * τ - 2 := by ring
    have e2 : 4 * (1 - τ) - 2 = 2 - 4 * τ := by ring
    fin_cases n <;> cases b <;> ext l <;> fin_cases l <;>
      simp [arcVector, sideCoord, axisPoint, axisDirection, blockArcEnds, endLeg, endTurn,
        h1, h2, e1, e2, hz.1, hz.2.1, hz.2.2, middleDir_three_zero] <;> ring

/-- A point of a half ring is on the half of its arc, at the end or in the middle with it. -/
lemma blockMap_ringPoint_mem (b : Bool) (n : Fin 6) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 8)) :
    let f := fun x => blockMap true
      (ringPoint (blockFace true (endLeg b n)) (blockFace true (endLeg (!b) n)) x)
    let h := fun τ => coreArc true n (if b then τ else 1 - τ)
    f x ∈ h '' Icc 0 (1 / 2) ∧ (x = 0 → f x = h 0) ∧ (x = 1 / 8 → f x = h (1 / 2)) := by
  intro f h
  set i := blockFace true (endLeg b n) with hi
  set d := blockFace true (endLeg (!b) n)
  set σ := legTurn i with hσdef
  have hσ : σ = 0 ∨ σ = 1 ∨ σ = -1 := legTurn_cases i
  have hid : i ≠ d := endLeg_ne b n
  obtain ⟨hS, hM⟩ := arcVector_half b n
  have hP : ∀ τ, h τ = surfacePoint (arcVector n (if b then τ else 1 - τ)) := fun τ => rfl
  -- the direction in the cell at the rim
  set w : ℝ × ℝ := if n = 1 then (0, -1) else if n = 5 then (0, 1) else (endTurn b n, 0) with hw
  set e := if n = 1 ∨ n = 5 then (0 : ℝ) else 1 with he
  have hw0 : ∀ {t : ℝ}, t = 0 → (if n = 1 then ((0 : ℝ), (-1 : ℝ))
      else (endTurn b n * (middleDir (endKind b n) t).1, (middleDir (endKind b n) t).2)) = w := by
    rintro _ rfl
    have hz : ∀ c : Fin 4, c ≠ 3 → middleDir c 0 = (1, 0) := fun c hc => middleDir_zero hc
    fin_cases n <;> cases b <;> simp [hw, endKind, endTurn, hz, middleDir_three_zero]
  have hend : planeGauge σ w / 2 + apexSign σ * w.2 / 2 = e := by
    fin_cases n <;> cases b <;>
      simp [hw, he, hσdef, hi, endLeg, endTurn, blockArcEnds, blockFace, legTurn, planeGauge,
        apexSign] <;> norm_num
  obtain ⟨hg, hv, hf⟩ := blockMap_ringPoint hi hid hx
  set g := 1 / (2 * (1 - 4 * x)) with hgdef
  have hdir := endDirection b n (discShare_mem g)
  simp only [← hi, ← hσdef] at hdir hv hf
  rw [hdir] at hv hf
  set v : ℝ × ℝ := if n = 1 then (0, -1) else
    (endTurn b n * (middleDir (endKind b n) (discShare g)).1,
      (middleDir (endKind b n) (discShare g)).2) with hvdef
  have hgI : g ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hg.1], hg.2⟩
  obtain ⟨hden, -⟩ := capRadius_bounds hσ hv hgI
  obtain ⟨k1, k2, k3⟩ := capGauge_bounds hgI.1
  have hcap : ∀ g', (1 : ℝ) - capGauge g' / 32 * (apexSign σ * v.2) ≠ 0 → capGauge g' ≠ 0 →
      (1 + apexSign σ * capRadius σ g' v * v.2) / (2 * capRadius σ g' v) = 16 / capGauge g' := by
    intro g' h1 h2
    have hr : capRadius σ g' v * (1 - capGauge g' / 32 * (apexSign σ * v.2)) = capGauge g' / 32 :=
      div_mul_cancel₀ _ h1
    have hr0 : capRadius σ g' v ≠ 0 := div_ne_zero (div_ne_zero h2 (by norm_num)) h1
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hr0) h2]
    linear_combination (-32 : ℝ) * hr
  rcases le_or_gt g (9 / 10) with h9 | h9
  · -- the straight part
    have hrim : rimShare g = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    have hr : cellRadius σ g v = capRadius σ g v := by simp [cellRadius, hrim]
    rw [hr, hcap g hden.ne' (by linarith [hg.1])] at hf
    set τ := (2 - 1 / capGauge g) / 4 with hτ
    have hK : 1 / 2 ≤ capGauge g := by linarith [hg.1]
    have hK' : capGauge g ≤ 7 / 5 := by linarith
    have hinv : 5 / 7 ≤ 1 / capGauge g ∧ 1 / capGauge g ≤ 2 := by
      constructor
      · rw [le_div_iff₀ (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; linarith
    have hturn : turnShare (2 - 4 * τ) = discShare g := by
      rw [show 2 - 4 * τ = 1 / capGauge g by rw [hτ]; ring, turnShare, if_neg (by linarith),
        one_div_one_div]
      rcases le_or_gt g (4 / 5) with h8 | h8
      · rw [discShare_eq_one (by linarith), discShare_eq_one (by linarith)]
      · rw [capGauge, capShift_of_ge h8.le]
        ring_nf
    have heq : f x = h τ := by
      simp only [f]
      rw [hf, hP, hS τ (by linarith), hturn, ← hvdef]
      congr 2
      rw [hτ]
      ring
    refine ⟨⟨τ, ⟨by linarith, by linarith⟩, heq.symm⟩, fun h0 => ?_, fun h1 => ?_⟩
    · rw [heq]
      congr 1
      have : g = 1 / 2 := by rw [hgdef, h0]; norm_num
      rw [hτ, this, capGauge, capShift_of_le (by norm_num)]
      norm_num
    · rw [hgdef, h1] at h9; norm_num at h9
  · -- the middle
    have hvw : v = w := by rw [hvdef]; exact hw0 (discShare_eq_zero (by linarith))
    set r := cellRadius σ g v with hrdef
    set ρ := (1 + apexSign σ * r * v.2) / (2 * r) with hρdef
    have hr0 : 0 < r := by linarith [(cellRadius_nonneg hσ hv hgI).1]
    obtain ⟨hG, -⟩ := planeGauge_bounds hσ hv
    have hr1 : r ≤ (planeGauge σ v)⁻¹ := cellRadius_le hσ hv hgI
    have hr9 : capRadius σ (9 / 10) v ≤ r := by
      have := (cellRadius_strictMonoOn hσ hv).monotoneOn (a := 9 / 10)
        ⟨by norm_num, by norm_num⟩ hgI h9.le
      have e9 : cellRadius σ (9 / 10) v = capRadius σ (9 / 10) v := by
        simp [cellRadius, rimShare]
      simp only [e9] at this
      exact this
    have hρ : ρ = 1 / (2 * r) + apexSign σ * v.2 / 2 := by
      rw [hρdef]; field_simp
    have hlow : e ≤ ρ := by
      rw [hρ, ← hend, ← hvw]
      refine add_le_add ?_ le_rfl
      rw [div_le_div_iff₀ two_pos (by positivity)]
      calc planeGauge σ v * (2 * r) ≤ planeGauge σ v * (2 * (planeGauge σ v)⁻¹) := by gcongr
        _ = 1 * 2 := by field_simp
    have hhigh : ρ ≤ 80 / 7 := by
      obtain ⟨hden9, hcap9, -⟩ := capRadius_bounds hσ hv (g := 9 / 10) ⟨by norm_num, by norm_num⟩
      have hc9 : 0 < capRadius σ (9 / 10) v := by linarith
      have h16 : 16 / capGauge (9 / 10) = 80 / 7 := by
        rw [capGauge, capShift_of_ge (by norm_num)]; norm_num
      rw [← h16, ← hcap (9 / 10) hden9.ne' (by
        rw [capGauge, capShift_of_ge (by norm_num)]; norm_num), hρdef,
        div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hends : g = 1 → ρ = e := fun h1 => by
      have : r = (planeGauge σ v)⁻¹ := by
        rw [hrdef, h1, cellRadius, rimShare, smoothTransition.one_of_one_le (by norm_num)]
        ring
      rw [hρ, this, ← hend, ← hvw]
      field_simp
    obtain ⟨τ, hτ, m, hm, hX, hτe⟩ : ∃ τ ∈ Icc (0 : ℝ) (1 / 2), ∃ m > (0 : ℝ),
        arcVector n (if b then τ else 1 - τ) =
          m • axisPoint (endLeg b n) ρ w.1 w.2 ∧ (ρ = e → τ = 1 / 2) := by
      by_cases hn : n = 1 ∨ n = 5
      · have he0 : e = 0 := by rw [he, if_pos hn]
        refine ⟨(32 - ρ) / 64, ⟨by linarith, by linarith⟩, 1, one_pos, ?_,
          fun h0 => by rw [h0, he0]; norm_num⟩
        rw [hM _ ⟨by linarith, by linarith⟩, one_smul, show 32 - 64 * ((32 - ρ) / 64) = ρ by ring]
        rcases hn with rfl | rfl <;> simp [hw]
      · obtain ⟨hn1, hn5⟩ := not_or.1 hn
        have he1 : e = 1 := by rw [he, if_neg hn]
        set R := fun τ => (arcFall τ + 1) / (arcFall (1 - τ) + 1) with hR
        have hden : ∀ τ, 0 < arcFall (1 - τ) + 1 := fun τ => by
          linarith [arcFall_nonneg (1 - τ)]
        have hcont : ContinuousOn R (Icc (9 / 28) (1 / 2)) :=
          ((contDiff_arcFall.continuous.add continuous_const).div
            ((contDiff_arcFall.continuous.comp (continuous_const.sub continuous_id)).add
              continuous_const) fun τ => (hden τ).ne').continuousOn
        have hR1 : R (1 / 2) = 1 := by
          rw [hR]; norm_num
          exact (hden (1 / 2)).ne' |> fun h => by norm_num at h; exact h
        have hR0 : R (9 / 28) = 80 / 7 := by
          simp only [hR]
          rw [arcFall_eq_line (by norm_num), arcFall_eq_zero (by norm_num)]
          norm_num
        obtain ⟨τ, hτ, hRτ⟩ := intermediate_value_Icc' (by norm_num) hcont
          (show ρ ∈ Icc (R (1 / 2)) (R (9 / 28)) by rw [hR0, hR1]; exact ⟨by linarith, hhigh⟩)
        refine ⟨τ, ⟨by linarith [hτ.1], hτ.2⟩, arcFall (1 - τ) + 1, hden τ, ?_, fun h1 => ?_⟩
        · rw [hM τ hτ, if_neg hn1, if_neg hn5, ← axisPoint_smul]
          have hL : (arcFall (1 - τ) + 1) * ρ = arcFall τ + 1 := by
            rw [← hRτ, hR]; field_simp [(hden τ).ne']
          simp [hw, hn1, hn5, hL, mul_comm]
        · rw [h1, he1, hR] at hRτ
          simp only [div_eq_one_iff_eq (hden τ).ne', add_left_inj] at hRτ
          by_contra hne
          have hlt : τ < 1 / 2 := lt_of_le_of_ne hτ.2 hne
          rcases le_or_gt (1 - τ) (33 / 50) with h' | h'
          · linarith [strictAntiOn_arcFall (a := τ) (b := 1 - τ) (mem_Iic.2 (by linarith))
              (mem_Iic.2 h') (by linarith)]
          · linarith [strictAntiOn_arcFall (a := τ) (b := 33 / 50) (mem_Iic.2 (by linarith))
              (mem_Iic.2 le_rfl) (by linarith), arcFall_eq_zero h'.le,
              arcFall_eq_zero (τ := 33 / 50) le_rfl]
    have heq : f x = h τ := by
      simp only [f]
      rw [hf, hP, hX, surfacePoint_smul hm, ← hvw]
    refine ⟨⟨τ, hτ, heq.symm⟩, fun h0 => ?_, fun h1 => ?_⟩
    · rw [hgdef, h0] at h9; norm_num at h9
    · rw [heq, hτe (hends (by rw [hgdef, h1]; norm_num))]

/-- Half an arc is the image of half its ring. -/
theorem image_ringPoint (b : Bool) (n : Fin 6) :
    blockMap true ''
        (ringPoint (blockFace true (endLeg b n)) (blockFace true (endLeg (!b) n)) ''
          Icc 0 (1 / 8)) =
      (fun τ => coreArc true n (if b then τ else 1 - τ)) '' Icc 0 (1 / 2) := by
  set i := blockFace true (endLeg b n)
  set d := blockFace true (endLeg (!b) n)
  have hid : i ≠ d := endLeg_ne b n
  set h := fun τ => coreArc true n (if b then τ else 1 - τ)
  set f := fun x => blockMap true (ringPoint i d x)
  have hsub : ∀ x ∈ Icc (0 : ℝ) (1 / 8), f x ∈ h '' Icc 0 (1 / 2) ∧
      (x = 0 → f x = h 0) ∧ (x = 1 / 8 → f x = h (1 / 2)) :=
    fun x hx => blockMap_ringPoint_mem b n hx
  -- and it runs through all of it
  rw [image_image]
  refine Subset.antisymm (fun _ ⟨x, hx, e⟩ => e ▸ (hsub x hx).1) ?_
  have hcont : ContinuousOn f (Icc 0 (1 / 8)) := by
    refine (continuousOn_blockMap true).comp (f := ringPoint i d) (Continuous.continuousOn ?_) ?_
    · refine continuous_pi fun l => ?_
      unfold ringPoint
      split_ifs <;> fun_prop
    · intro x hx
      obtain ⟨a', b', hab⟩ := exists_complement hid
      exact ((blockRing_eq_union hab).symm ▸ Or.inl (mem_image_of_mem _ hx) :
        ringPoint i d x ∈ blockRing a' b').1
  have hinj : InjOn h (Icc 0 (1 / 2)) := fun s _ t _ e => by
    have := coreArc_shadow_injective true n (a₁ := if b then s else 1 - s)
      (a₂ := if b then t else 1 - t) (congrArg (fun P : E3 => (P 0, P 1)) e)
    cases b <;> simpa using this
  have hh : Continuous h := by
    have := (contDiff_coreArc true n).continuous
    cases b <;> simp only [h, if_true, Bool.false_eq_true, if_false] <;> fun_prop
  rintro _ ⟨τ, hτ, rfl⟩
  -- the half ring is connected and reaches both sides of the point
  have hclosed : ∀ u v : ℝ, IsClosed (h '' Icc u v) := fun u v =>
    (isCompact_Icc.image hh).isClosed
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 8) := ⟨le_rfl, by norm_num⟩
  have h8 : (1 / 8 : ℝ) ∈ Icc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  obtain ⟨P, hP, ⟨s, hs, rfl⟩, ⟨t, ht, e⟩⟩ := isPreconnected_closed_iff.1
    (isPreconnected_Icc.image f hcont) (h '' Icc 0 τ) (h '' Icc τ (1 / 2)) (hclosed _ _)
    (hclosed _ _)
    (by
      rw [← image_union, Icc_union_Icc_eq_Icc hτ.1 hτ.2]
      rintro _ ⟨x, hx, rfl⟩
      exact (hsub x hx).1)
    ⟨f 0, mem_image_of_mem f h0, 0, ⟨le_rfl, hτ.1⟩, ((hsub 0 h0).2.1 rfl).symm⟩
    ⟨f (1 / 8), mem_image_of_mem f h8, 1 / 2, ⟨hτ.2, le_rfl⟩, ((hsub _ h8).2.2 rfl).symm⟩
  have hts : t = s := hinj ⟨hτ.1.trans ht.1, ht.2⟩ ⟨hs.1, hs.2.trans hτ.2⟩ e
  obtain rfl : s = τ := le_antisymm hs.2 (hts ▸ ht.1)
  exact hP

/-- An arc is the picture of the ring round its edge. -/
theorem coreArc_image_Icc (positive : Bool) (n : Fin 6) :
    coreArc positive n '' Icc 0 1 =
      blockMap positive '' blockRing (blockArcEdge positive n).1 (blockArcEdge positive n).2 := by
  have key : ∀ m, coreArc true m '' Icc 0 1 =
      blockMap true '' blockRing (blockArcEdge true m).1 (blockArcEdge true m).2 := fun m => by
    rw [blockRing_eq_union (i := blockFace true (endLeg true m))
      (d := blockFace true (endLeg false m)) (by revert m; decide), image_union]
    have hl := image_ringPoint true m
    have hr := image_ringPoint false m
    simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at hl hr
    rw [hl, hr, ← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num), image_union]
    congr 1
    rw [← image_image (coreArc true m) (fun τ => 1 - τ), image_const_sub_Icc]
    norm_num
  cases positive
  swap; · exact key n
  have e : ∀ τ, coreArc false n τ =
      mirrorPoint (coreArc true (mirrorArc n) (if mirrorReverse n then 1 - τ else τ)) :=
    fun τ => rfl
  have hedge : ∀ n, blockArcEdge false n = blockArcEdge true (mirrorArc n) := by decide
  have hrev : (fun τ : ℝ => if mirrorReverse n then 1 - τ else τ) '' Icc 0 1 = Icc 0 1 := by
    cases mirrorReverse n <;> simp [image_const_sub_Icc]
  rw [hedge, show blockMap false = mirrorPoint ∘ blockMap true from rfl, image_comp, ← key,
    funext e, ← image_image mirrorPoint, ← image_image (coreArc true (mirrorArc n)), hrev]

end Canon.ChainMail

end
