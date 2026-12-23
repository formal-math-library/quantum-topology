import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedTurn
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedWords

/-!
# The traced tangle of a conjugate by a generator of closed positions

With the word drawn in the middle band of the sector, half a turn of the two loops puts a
crossing above it and the inverse crossing below, up to the shape of these crossings. So the
traced tangle of a braid is carried to that of its conjugate, with the two labels exchanged.

## Main results

* `Canon.SlabTangle.tracedCarries_conj`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function
open Real (smoothTransition)
open Canon.BraidWord (strand strandX strandY layerBump box)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {κ : Type*} {p n : ℕ}

/-- The exchange of the two positions of a generator. -/
private def pairSwap (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (BraidGroup.left i) (BraidGroup.right i)

private theorem val_pairSwap (i : Fin (n - 1)) (q : Fin n) :
    ((pairSwap i q : Fin n) : ℕ) = Equiv.swap (i : ℕ) (i + 1) q := by
  simp only [pairSwap, Equiv.swap_apply_def, Fin.ext_iff, BraidGroup.left, BraidGroup.right]
  split_ifs <;> rfl

private theorem pairSwap_self (i : Fin (n - 1)) (q : Fin n) : pairSwap i (pairSwap i q) = q :=
  Equiv.swap_apply_self _ _ _

private theorem bottomPerm_letter (i : Fin (n - 1)) (o : Bool) :
    bottomPerm ([(i, o)] : BraidWord n) = pairSwap i := by
  rw [bottomPerm, BraidWord.toPerm_cons]
  simp [pairSwap]

/-! ### Two shapes of one crossing -/

/-- Two opposite points about the middle of a pair of positions, the others in their places. -/
private def spread (i : Fin (n - 1)) (X Y : ℝ) (q : Fin n) : ℝ × ℝ :=
  if q = BraidGroup.left i then (pairMiddle i + X, Y)
  else if q = BraidGroup.right i then (pairMiddle i - X, -Y) else ((q : ℝ) + 1, 0)

private theorem spread_left (i : Fin (n - 1)) (X Y : ℝ) :
    spread i X Y (BraidGroup.left i) = (pairMiddle i + X, Y) := if_pos rfl

private theorem spread_right (i : Fin (n - 1)) (X Y : ℝ) :
    spread i X Y (BraidGroup.right i) = (pairMiddle i - X, -Y) := by
  rw [spread, if_neg (by simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]), if_pos rfl]

/-- Blends of two spreads are the spread of the blends. -/
private theorem blend_spread (i : Fin (n - 1)) (X Y X' Y' t : ℝ) (q : Fin n) :
    ((1 - t) * (spread i X Y q).1 + t * (spread i X' Y' q).1,
      (1 - t) * (spread i X Y q).2 + t * (spread i X' Y' q).2) =
      spread i ((1 - t) * X + t * X') ((1 - t) * Y + t * Y') q := by
  simp only [spread]
  split_ifs <;> refine Prod.ext ?_ ?_ <;> simp <;> ring

private theorem spread_spec {i : Fin (n - 1)} {X Y : ℝ} (hX : |X| ≤ 1 / 2) (hY : |Y| ≤ 1 / 2)
    (hne : X ≠ 0 ∨ Y ≠ 0) :
    Injective (spread i X Y) ∧ ∀ q, (spread i X Y q).1 ∈ Ioo (0 : ℝ) (n + 1) ∧
      (spread i X Y q).2 ∈ Ioo (-1 : ℝ) 1 := by
  have hi : (i : ℝ) + 2 ≤ n := by exact_mod_cast (show (i : ℕ) + 2 ≤ n by omega)
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  rw [abs_le] at hX hY
  constructor
  · intro q r h
    have hcase : ∀ q : Fin n, q = BraidGroup.left i ∧ spread i X Y q = (pairMiddle i + X, Y) ∨
        q = BraidGroup.right i ∧ spread i X Y q = (pairMiddle i - X, -Y) ∨
        ((q : ℝ) + 1 ≤ i ∨ (i : ℝ) + 3 ≤ (q : ℝ) + 1) ∧ spread i X Y q = ((q : ℝ) + 1, 0) := by
      intro q
      by_cases h₁ : q = BraidGroup.left i
      · exact .inl ⟨h₁, if_pos h₁⟩
      by_cases h₂ : q = BraidGroup.right i
      · exact .inr (.inl ⟨h₂, by rw [spread, if_neg h₁, if_pos h₂]⟩)
      refine .inr (.inr ⟨?_, by rw [spread, if_neg h₁, if_neg h₂]⟩)
      simp only [BraidGroup.left, BraidGroup.right, Fin.ext_iff] at h₁ h₂
      rcases lt_or_ge (q : ℕ) i with hc | hc
      · exact .inl (by exact_mod_cast hc)
      · have : (i : ℝ) + 2 ≤ q := by exact_mod_cast (show (i : ℕ) + 2 ≤ q by omega)
        exact .inr (by linarith)
    have hopp : (pairMiddle i + X, Y) ≠ (pairMiddle i - X, -Y) := fun e => by
      simp only [Prod.mk.injEq] at e
      rcases hne with hne | hne <;> exact hne (by linarith [e.1, e.2])
    rcases hcase q with ⟨eq, hq⟩ | ⟨eq, hq⟩ | ⟨eq, hq⟩ <;>
      rcases hcase r with ⟨er, hr⟩ | ⟨er, hr⟩ | ⟨er, hr⟩ <;> rw [hq, hr] at h
    · exact eq.trans er.symm
    · exact absurd h hopp
    · simp only [Prod.mk.injEq, pairMiddle] at h
      rcases er with er | er <;> linarith [h.1]
    · exact absurd h.symm hopp
    · exact eq.trans er.symm
    · simp only [Prod.mk.injEq, pairMiddle] at h
      rcases er with er | er <;> linarith [h.1]
    · simp only [Prod.mk.injEq, pairMiddle] at h
      rcases eq with eq | eq <;> linarith [h.1]
    · simp only [Prod.mk.injEq, pairMiddle] at h
      rcases eq with eq | eq <;> linarith [h.1]
    · simp only [Prod.mk.injEq] at h
      exact Fin.ext (by exact_mod_cast (show (q : ℝ) = r by linarith [h.1]))
  · intro q
    have hq : (q : ℝ) + 1 ≤ n := by exact_mod_cast q.isLt
    simp only [spread]
    split_ifs <;> simp only [pairMiddle, mem_Ioo]
    all_goals
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [(Nat.cast_nonneg (q : ℕ) : (0 : ℝ) ≤ _)]

/-- The rotated and the drawn shape of one crossing, and their blends, keep the strands apart. -/
private theorem crossing_spec {u t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin (n - 1)) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    let s := smoothTransition u
    let Q := spread i ((1 - t) * (-Real.cos (Real.pi * s) / 2) + t * (s - 1 / 2))
      ((1 - t) * (σ * (Real.sin (Real.pi * s) / 2)) + t * (σ * (layerBump u / 2)))
    Injective Q ∧ ∀ q, (Q q).1 ∈ Ioo (0 : ℝ) (n + 1) ∧ (Q q).2 ∈ Ioo (-1 : ℝ) 1 := by
  intro s Q
  have hs0 : 0 ≤ s := smoothTransition.nonneg u
  have hs1 : s ≤ 1 := smoothTransition.le_one u
  have hsin0 : 0 ≤ Real.sin (Real.pi * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_right Real.pi_pos.le hs1)
  have hsin1 := Real.sin_le_one (Real.pi * s)
  have hcos1 := Real.cos_le_one (Real.pi * s)
  have hcos0 := Real.neg_one_le_cos (Real.pi * s)
  obtain ⟨hb0, hb1⟩ := BraidWord.layerBump_mem u
  obtain ⟨ht0, ht1⟩ := ht
  have ht' : 0 ≤ 1 - t := by linarith
  set y := (1 - t) * (Real.sin (Real.pi * s) / 2) + t * (layerBump u / 2) with hy
  have e : (1 - t) * (σ * (Real.sin (Real.pi * s) / 2)) + t * (σ * (layerBump u / 2)) = σ * y := by
    rw [hy]; ring
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  refine spread_spec (abs_le.2 ⟨by nlinarith, by nlinarith⟩) ?_ ?_
  · rw [e, abs_mul, hσ1, one_mul, abs_of_nonneg (by positivity)]
    nlinarith
  · by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · refine .inr ?_
      rw [e]
      have h1 : 0 < Real.sin (Real.pi * s) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos (smoothTransition.pos_of_pos hu.1))
        (mul_lt_of_lt_one_right Real.pi_pos (smoothTransition.lt_one_of_lt_one hu.2))
      have h2 := BraidWord.layerBump_pos hu.1 hu.2
      have : 0 < y := by
        rw [hy]
        rcases ht0.eq_or_lt with e | e
        · rw [← e]; simpa using h1
        · positivity
      exact mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) this.ne'
    · refine .inl ?_
      simp only [mem_Ioo, not_and_or, not_lt] at hu
      rcases hu with hu | hu
      · rw [show s = 0 from smoothTransition.zero_of_nonpos hu]
        simp
        intro e
        linarith
      · rw [show s = 1 from smoothTransition.one_of_one_le hu]
        simp
        intro e
        linarith

/-- The drawn crossing. -/
private theorem strand_letter (i : Fin (n - 1)) (o : Bool) (q : Fin n) (u : ℝ) :
    (strandX ([(i, o)] : BraidWord n) q u, strandY ([(i, o)] : BraidWord n) q u) =
      spread i (smoothTransition u - 1 / 2)
        ((if o then 1 else -1) * (layerBump u / 2)) q := by
  simp only [strandX, strandY, spread, Equiv.swap_apply_def, pairMiddle]
  by_cases h₁ : q = BraidGroup.left i
  · subst h₁
    simp [BraidGroup.left, BraidGroup.right]
    ring
  by_cases h₂ : q = BraidGroup.right i
  · subst h₂
    simp [h₁]
    simp [BraidGroup.left, BraidGroup.right]
    constructor
    · ring
    · cases o <;> simp
  · simp [h₁, h₂]

/-- The turned crossing. -/
private theorem turn_pair (i : Fin (n - 1)) (a : ℝ) (q : Fin n) :
    (turnX i a ((q : ℝ) + 1) 0, turnY i a ((q : ℝ) + 1) 0) =
      spread i (-Real.cos a / 2) (Real.sin a / 2) q := by
  by_cases h₁ : q = BraidGroup.left i
  · subst h₁
    rw [spread_left]
    have hb : discBump (pairDistance i (((BraidGroup.left i : Fin n) : ℝ) + 1) 0) = 1 :=
      discBump_of_le (by simp [pairDistance, pairMiddle, BraidGroup.left]; ring_nf; norm_num)
    rw [turnX, turnY, hb]
    simp [pairMiddle, BraidGroup.left]
    constructor <;> ring
  by_cases h₂ : q = BraidGroup.right i
  · subst h₂
    rw [spread_right]
    have hb : discBump (pairDistance i (((BraidGroup.right i : Fin n) : ℝ) + 1) 0) = 1 :=
      discBump_of_le (by simp [pairDistance, pairMiddle, BraidGroup.right]; ring_nf; norm_num)
    rw [turnX, turnY, hb]
    simp [pairMiddle, BraidGroup.right]
    constructor <;> ring
  · rw [spread, if_neg h₁, if_neg h₂]
    simp only [BraidGroup.left, BraidGroup.right, Fin.ext_iff] at h₁ h₂
    have hb : discBump (pairDistance i ((q : ℝ) + 1) 0) = 0 := by
      refine discBump_of_far _ (le_abs.2 ?_)
      rw [pairMiddle]
      rcases lt_or_ge (q : ℕ) i with hc | hc
      · have : (q : ℝ) + 1 ≤ i := by exact_mod_cast hc
        exact .inr (by linarith)
      · have : (i : ℝ) + 2 ≤ q := by exact_mod_cast (show (i : ℕ) + 2 ≤ q by omega)
        exact .inl (by linarith)
    simp [turnX, turnY, hb]

/-- The turned crossing seen from the position above it. -/
private theorem turn_pair_swap (i : Fin (n - 1)) (a : ℝ) (q : Fin n) :
    (turnX i a (((pairSwap i q : Fin n) : ℝ) + 1) 0,
        turnY i a (((pairSwap i q : Fin n) : ℝ) + 1) 0) =
      spread i (Real.cos a / 2) (-(Real.sin a / 2)) q := by
  rw [turn_pair]
  by_cases h₁ : q = BraidGroup.left i
  · subst h₁
    rw [show pairSwap i (BraidGroup.left i) = BraidGroup.right i from Equiv.swap_apply_left _ _,
      spread_left, spread_right]
    simp
    ring
  by_cases h₂ : q = BraidGroup.right i
  · subst h₂
    rw [show pairSwap i (BraidGroup.right i) = BraidGroup.left i from Equiv.swap_apply_right _ _,
      spread_left, spread_right]
    simp
    ring
  · rw [show pairSwap i q = q from Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    simp [spread, h₁, h₂]

/-! ### The turned word -/

/-- The turn carries the word in the middle band to the conjugate, up to a diffeomorphism
supported in the box. -/
private theorem exists_conjugated (i : Fin (n - 1)) (v : BraidWord n) :
    ∃ (R D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V), (∀ x ∉ box n, R x = x) ∧ (∀ x ∉ box n, D x = x) ∧
      ∀ q z, D (sectorTurn i 1 (R (strand v q z))) =
        strand ([(i, false)] ++ v ++ [(i, true)] : BraidWord n) (pairSwap i q) z := by
  set w : BraidWord n := [(i, false)] ++ v ++ [(i, true)] with hw
  set φ := blockProfile [] v ([] : BraidWord n) with hφ
  set ψ := blockProfile [(i, false)] v ([(i, true)] : BraidWord n) with hψ
  have hφp : IsProfile v φ := by simpa using isProfile_blockProfile [] v ([] : BraidWord n)
  have hψp : IsProfile w ψ := isProfile_blockProfile _ _ _
  obtain ⟨R, hR, hRs⟩ := exists_retime (isProfile_linear v) hφp
  obtain ⟨R', hR', hR's⟩ := exists_retime hψp (isProfile_linear w)
  set P : ℝ → Fin n → ℝ → V := fun t q z =>
    (1 - smoothTransition t) • sectorTurn i 1 (timedStrand v φ (pairSwap i q) z) +
      smoothTransition t • timedStrand w ψ q z with hP
  have htimed : ∀ (u : BraidWord n) {χ : ℝ → ℝ}, IsProfile u χ → ∀ q,
      ContDiff ℝ ∞ (timedStrand u χ q) := fun u χ hχ q => by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [timedStrand]
    exacts [(contDiff_strandXY u q).1.comp hχ.contDiff, (contDiff_strandXY u q).2.comp hχ.contDiff,
      contDiff_id]
  have hvz : ∀ q z, timedStrand v φ q z = timedStrand ([] ++ v ++ [] : BraidWord n) φ q z :=
    fun q z => by simp
  have hP2 : ∀ t q z, P t q z 2 = z := fun t q z => by
    simp [P, sectorTurn, timedStrand]
    ring
  have hnil : ∀ (r : Fin n) (a : ℝ), strandX ([] : BraidWord n) r a = (r : ℝ) + 1 ∧
      strandY ([] : BraidWord n) r a = 0 := fun r a => ⟨rfl, rfl⟩
  -- the two coordinates of the blend in the plane
  set pt : ℝ → Fin n → ℝ → ℝ × ℝ := fun t q z => (P t q z 0, P t q z 1) with hpt
  have htop : ∀ t q z, 5 / 9 ≤ z → pt t q z =
      spread i ((1 - smoothTransition t) *
          (-Real.cos (Real.pi * smoothTransition (smoothTransition (3 - 3 * z))) / 2) +
          smoothTransition t * (smoothTransition (smoothTransition (3 - 3 * z)) - 1 / 2))
        ((1 - smoothTransition t) *
          (-1 * (Real.sin (Real.pi * smoothTransition (smoothTransition (3 - 3 * z))) / 2)) +
          smoothTransition t * (-1 * (layerBump (smoothTransition (3 - 3 * z)) / 2))) q := by
    intro t q z hz
    set u := smoothTransition (3 - 3 * z)
    have e1 := timedStrand_block_top [] v ([] : BraidWord n) (pairSwap i q) hz
    rw [← hvz] at e1
    have e2 : timedStrand w ψ q z = timedStrand [(i, false)]
        (fun z => (([(i, false)] : BraidWord n).length : ℝ) * smoothTransition (3 - 3 * z)) q z :=
      timedStrand_block_top [(i, false)] v [(i, true)] q hz
    have hl := strand_letter i false q u
    simp only [Bool.false_eq_true, if_false, neg_one_mul] at hl
    have ha := turn_pair_swap i (bandAngle z) q
    have hc : Real.cos (bandAngle z) = -Real.cos (Real.pi * smoothTransition u) := by
      rw [bandAngle_of_ge (by linarith), mul_sub, mul_one, Real.cos_pi_sub]
    have hs : Real.sin (bandAngle z) = Real.sin (Real.pi * smoothTransition u) := by
      rw [bandAngle_of_ge (by linarith), mul_sub, mul_one, Real.sin_pi_sub]
    rw [hc, hs] at ha
    rw [neg_one_mul, neg_one_mul, ← blend_spread, ← hl, ← ha]
    simp only [pt, P]
    rw [e1, e2]
    simp [sectorTurn, timedStrand, hnil, u]
  have hbot : ∀ t q z, z ≤ 4 / 9 → pt t q z =
      spread i ((1 - smoothTransition t) *
          (-Real.cos (Real.pi * smoothTransition (smoothTransition (1 - 3 * z))) / 2) +
          smoothTransition t * (smoothTransition (smoothTransition (1 - 3 * z)) - 1 / 2))
        ((1 - smoothTransition t) *
          (1 * (Real.sin (Real.pi * smoothTransition (smoothTransition (1 - 3 * z))) / 2)) +
          smoothTransition t * (1 * (layerBump (smoothTransition (1 - 3 * z)) / 2)))
        (bottomPerm v (pairSwap i q)) := by
    intro t q z hz
    set u := smoothTransition (1 - 3 * z)
    set r := bottomPerm v (pairSwap i q) with hr
    have e1 := timedStrand_block_bottom [] v ([] : BraidWord n) (pairSwap i q) hz
    rw [← hvz, show bottomPerm ([] : BraidWord n) = 1 by simp [bottomPerm], Equiv.Perm.one_apply,
      ← hr] at e1
    have e2 : timedStrand w ψ q z = timedStrand [(i, true)]
        (fun z => (([(i, true)] : BraidWord n).length : ℝ) * smoothTransition (1 - 3 * z)) r z := by
      rw [hr, ← bottomPerm_letter i false]
      exact timedStrand_block_bottom [(i, false)] v ([(i, true)] : BraidWord n) q hz
    have hl := strand_letter i true r u
    simp only [if_true, one_mul] at hl
    have ha := turn_pair i (bandAngle z) r
    have hc : Real.cos (bandAngle z) = Real.cos (Real.pi * smoothTransition u) := by
      rw [bandAngle_of_le (by linarith)]
    have hs : Real.sin (bandAngle z) = Real.sin (Real.pi * smoothTransition u) := by
      rw [bandAngle_of_le (by linarith)]
    rw [hc, hs] at ha
    rw [one_mul, one_mul, ← blend_spread, ← hl, ← ha]
    simp only [pt, P]
    rw [e1, e2]
    simp [sectorTurn, timedStrand, hnil, u]
  have hmid : ∀ t q z, z ∈ Icc (1 / 3 : ℝ) (2 / 3) → P t q z =
      bandHeight (timedStrand v (fun ζ => v.length * smoothTransition (1 - ζ)) (pairSwap i q)
        (9 * z - 4)) := by
    intro t q z hz
    have e1 := timedStrand_block_band [] v ([] : BraidWord n) (pairSwap i q) hz
    rw [← hvz, show bottomPerm ([] : BraidWord n) = 1 by simp [bottomPerm],
      Equiv.Perm.one_apply] at e1
    have e2 := timedStrand_block_band [(i, false)] v ([(i, true)] : BraidWord n) q hz
    rw [bottomPerm_letter] at e2
    have hA : bandAngle z = 0 := by
      rw [bandAngle_of_le hz.2,
        smoothTransition.zero_of_nonpos (show 1 - 3 * z ≤ 0 by linarith [hz.1]),
        smoothTransition.zero, mul_zero]
    have hfix : ∀ x : V, x 2 = z → sectorTurn i 1 x = x := fun x hx => by
      obtain ⟨hX, hY⟩ := turn_of_zero (l := (i : ℕ)) (a := 1 * bandAngle (x 2)) (x := x 0)
        (y := x 1) (by rw [hx, hA]; ring)
      rw [sectorTurn, hX, hY]
      ext j
      fin_cases j <;> simp
    show (1 - smoothTransition t) • sectorTurn i 1 (timedStrand v φ (pairSwap i q) z) +
      smoothTransition t • timedStrand w ψ q z = _
    rw [hfix _ (by simp [timedStrand]), e1, e2, ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨D, hD, hDs⟩ : ∃ D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ box n, D x = x) ∧
      ∀ q z, D (P 0 q z) = P 1 q z := by
    refine exists_boxDiffeo_of_graphs (P := P) (fun q => ?_) hP2 (fun t q z hz => ?_)
      fun t _ z _ => ?_
    · exact ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).smul
        (((contDiff_sectorTurn _ 1).comp (htimed v hφp _)).comp contDiff_snd)).add
        ((smoothTransition.contDiff.comp contDiff_fst).smul
          ((htimed w hψp q).comp contDiff_snd))
    · have hxy : pt t q z = pt 0 q z := by
        simp only [mem_Ioo, not_and_or, not_lt] at hz
        rcases hz with hz | hz
        · rw [hbot t q z (by linarith), hbot 0 q z (by linarith),
            smoothTransition.one_of_one_le (show 1 ≤ 1 - 3 * z by linarith)]
          simp [BraidWord.layerBump_outside (u := 1) (.inr le_rfl)]
          congr 1
          ring
        · rw [htop t q z (by linarith), htop 0 q z (by linarith),
            smoothTransition.zero_of_nonpos (show 3 - 3 * z ≤ 0 by linarith)]
          simp [BraidWord.layerBump_outside (u := 0) (.inl le_rfl)]
          congr 1
          ring
      simp only [pt, Prod.ext_iff] at hxy
      ext j
      fin_cases j
      exacts [hxy.1, hxy.2, by simp [hP2]]
    · have hspec : ∀ {Q : Fin n → ℝ × ℝ}, (Injective Q ∧ ∀ q, (Q q).1 ∈ Ioo (0 : ℝ) (n + 1) ∧
          (Q q).2 ∈ Ioo (-1 : ℝ) 1) → (∀ q, pt t q z = Q q) →
          Injective (fun q => P t q z) ∧
            ∀ q, P t q z 0 ∈ Ioo (0 : ℝ) (n + 1) ∧ P t q z 1 ∈ Ioo (-1 : ℝ) 1 := fun hQ hq =>
        ⟨fun q r e => hQ.1 (by
          rw [← hq, ← hq]
          exact congrArg (fun x : V => (x 0, x 1)) e), fun q => by
          have := hQ.2 q
          rwa [← hq] at this⟩
      have hst : smoothTransition t ∈ Icc (0 : ℝ) 1 :=
        ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩
      rcases le_or_gt (5 / 9 : ℝ) z with h | h
      · exact hspec (crossing_spec hst i (.inr rfl)) fun q => htop t q z h
      rcases le_or_gt z (4 / 9 : ℝ) with h' | h'
      · obtain ⟨hinj, hin⟩ := crossing_spec (u := smoothTransition (1 - 3 * z)) hst i
          (.inl (rfl : (1 : ℝ) = 1))
        exact hspec (Q := fun q => _)
          ⟨hinj.comp ((bottomPerm v).injective.comp (pairSwap i).injective), fun q => hin _⟩
          fun q => hbot t q z h'
      have hz : z ∈ Icc (1 / 3 : ℝ) (2 / 3) := ⟨by linarith, by linarith⟩
      refine ⟨fun q r e => ?_, fun q => ?_⟩
      · simp only [hmid t _ z hz] at e
        have h0 := congrArg (fun x : V => x 0) (bandHeight.injective e)
        have h1 := congrArg (fun x : V => x 1) (bandHeight.injective e)
        exact (pairSwap i).injective (BraidWord.strandXY_injective v
          (by simpa [timedStrand] using h0)
          (by simpa [timedStrand] using h1))
      · obtain ⟨⟨h1, h2⟩, h3⟩ := BraidWord.strand_mem_box v (pairSwap i q)
          (v.length * smoothTransition (1 - (9 * z - 4)))
        rw [abs_le] at h3
        simp [hmid t _ z hz, bandHeight_apply, timedStrand]
        exact ⟨⟨by linarith, by linarith⟩, by linarith [h3.1], by linarith [h3.2]⟩
  refine ⟨R, D.trans R', hR, fun x hx => trans_eq_self hD hR' hx, fun q z => ?_⟩
  have h0 : P 0 (pairSwap i q) z = sectorTurn i 1 (timedStrand v φ q z) := by
    simp [P, pairSwap_self]
  have h1 : P 1 (pairSwap i q) z = timedStrand w ψ (pairSwap i q) z := by simp [P]
  rw [strand_eq_timed, hRs, Diffeomorph.coe_trans, comp_apply, ← h0, hDs, h1, hR's,
    ← strand_eq_timed]

/-- The traced tangle of a braid is carried to that of its conjugate by a generator of closed
positions, the labels of the two positions exchanged. -/
theorem tracedCarries_conj {l : ℕ} (hl : p ≤ l) (v w : BraidWord n) (f : ℕ → κ)
    (hw : BraidGroup.ofWord w =
      (TracedBraid.gen n l)⁻¹ * BraidGroup.ofWord v * TracedBraid.gen n l) :
    TracedCarries p v f w
      (f ∘ (TracedBraid.strandPerm n (TracedBraid.gen n l) : Equiv.Perm ℕ)) := by
  rcases le_or_gt n (l + 1) with hn | hn
  · have h1 := TracedBraid.gen_eq_one (n := n) (i := l) (by omega)
    simp only [h1, inv_one, one_mul, mul_one, map_one] at hw ⊢
    exact tracedCarries_of_ofWord_eq hw.symm f
  set i : Fin (n - 1) := ⟨l, by omega⟩ with hi
  have hg : TracedBraid.gen n l = BraidGroup.σ i := TracedBraid.gen_of_lt hn
  set u : BraidWord n := [(i, false)] ++ v ++ [(i, true)] with hu
  have hou : BraidGroup.ofWord u = BraidGroup.ofWord w := by
    simp [u, hw, hg, mul_assoc]
  refine TracedCarries.trans ?_ (tracedCarries_of_ofWord_eq hou _)
  obtain ⟨R, D, hR, hD, hRD⟩ := exists_conjugated i v
  obtain ⟨ΦR, hRout, hΦR, hRfix⟩ := exists_traced p hR
  obtain ⟨ΦD, hDout, hΦD, hDfix⟩ := exists_traced p hD
  refine ⟨(ΦR.trans (loopTurn hl 1)).trans ΦD, fun x hx => ?_, fun s => ?_⟩
  · exact trans_eq_self (fun y hy => trans_eq_self hRout (fun _ h => loopTurn_eq_self hl 1 h) hy)
      hDout hx
  set σ := TracedBraid.strandPerm n (TracedBraid.gen n l) with hσ
  have hσswap : σ = Equiv.swap l (l + 1) := TracedBraid.strandPerm_gen hn
  have hval : ∀ q : Fin n, ((pairSwap i q : Fin n) : ℕ) = σ q := fun q => by
    rw [hσswap, val_pairSwap]
  have hσσ : ∀ x, σ (σ x) = x := fun x => TracedBraid.strandPerm_gen_apply_self x
  have hlabel : ∀ q, (f ∘ σ) (TracedBraid.strandPerm n (BraidGroup.ofWord u) q) =
      f (TracedBraid.strandPerm n (BraidGroup.ofWord v) (σ q)) := fun q => by
    rw [hou, hw, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hσ]
    simp [Equiv.Perm.inv_def]
  have hchart : ∀ q : Fin n, ∀ z ∈ Icc (0 : ℝ) 1,
      ΦD (loopTurn hl 1 (ΦR (tracedChart p (strand v q z)))) =
        tracedChart p (strand u (pairSwap i q) z) := fun q z hz => by
    rw [hΦR, loopTurn_tracedChart hl 1 ?_, hΦD, hRD]
    by_cases hb : strand v q z ∈ box n
    · exact (show R (strand v q z) ∈ box n from mapsTo_support hR hb).2.2
    · rw [hR _ hb, BraidWord.strand_two]
      exact hz
  have hlines : ∀ q : Fin n, (q : ℕ) < p →
      loopTurn hl 1 '' upperLine p q = upperLine p q ∧
        loopTurn hl 1 '' lowerLine p q = lowerLine p q := fun q hq => by
    constructor
    all_goals
      simp only [upperLine, lowerLine, image_image]
      exact image_congr fun z _ => loopTurn_open hl 1 hq z
  rw [tracedPart_eq, tracedPart_eq, Diffeomorph.coe_trans, Diffeomorph.coe_trans, image_comp,
    image_comp, image_union, image_tracedEnds hRfix, image_union, image_union]
  have hends : loopTurn hl 1 ''
      tracedEnds p n f (fun q => f (TracedBraid.strandPerm n (BraidGroup.ofWord v) q)) s =
      tracedEnds p n (f ∘ σ)
        (fun q => (f ∘ σ) (TracedBraid.strandPerm n (BraidGroup.ofWord u) q)) s := by
    have hopen : ∀ q : Fin n, (q : ℕ) < p → σ q = q := fun q hq => by
      rw [hσswap, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp only [tracedEnds, image_union, image_iUnion₂]
    congr 1
    · congr 1
      · refine iUnion_congr fun q => ?_
        by_cases hq : (q : ℕ) < p
        · simp [hq, hopen q hq, (hlines q hq).1]
        · simp [hq]
      · refine iUnion_congr fun q => ?_
        by_cases hq : (q : ℕ) < p
        · have e : f (σ (TracedBraid.strandPerm n (BraidGroup.ofWord u) q)) =
              f (TracedBraid.strandPerm n (BraidGroup.ofWord v) q) :=
            (hlabel q).trans (by rw [hopen q hq])
          simp [hq, e, (hlines q hq).2]
        · simp [hq]
    · ext x
      simp only [mem_iUnion, exists_prop, comp_apply]
      constructor
      · rintro ⟨q, ⟨hq, hs⟩, hx⟩
        rw [loopTurn_image_returnLoop hl hq] at hx
        refine ⟨pairSwap i q, ⟨?_, ?_⟩, ?_⟩
        · rw [hval]
          exact (TracedBraid.strandPerm_gen_mem hl hq q.isLt).1
        · rwa [hval, hσσ]
        · rwa [hval, hσswap]
      · rintro ⟨q, ⟨hq, hs⟩, hx⟩
        refine ⟨pairSwap i q, ⟨?_, ?_⟩, ?_⟩
        · rw [hval]
          exact (TracedBraid.strandPerm_gen_mem hl hq q.isLt).1
        · rwa [hval]
        · rw [loopTurn_image_returnLoop hl, hval, ← hσswap, hσσ]
          · exact hx
          · rw [hval]
            exact (TracedBraid.strandPerm_gen_mem hl hq q.isLt).1
  rw [hends, image_tracedEnds hDfix]
  congr 1
  simp only [image_iUnion₂, image_image]
  rw [← (pairSwap i).surjective.iUnion_comp]
  refine iUnion_congr fun q => ?_
  simp only [comp_apply]
  by_cases hs : f (σ q) ∈ s
  · simp only [hval, hs, iUnion_true]
    refine image_congr fun z hz => ?_
    rw [hchart _ z hz, pairSwap_self]
  · simp [hval, hs]

end Canon.SlabTangle
