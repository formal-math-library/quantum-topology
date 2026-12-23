import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReparamCurves
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.BlockRow
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.SideLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubePieces
import Canon.Other.Proofs.Lemmas.Knot.Framing.BlackboardHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Framing.HomotopicNumber

/-!
# The tubes of the picture

The ribbons of the arcs, the tubes of the strands along the sides and the tubes of the meridians
in the coordinates of the arches fit together to tubes of the link of a row of blocks. Their real
axes are everywhere to the left of the shadow, so their framings are the blackboard ones.

## Main definitions

* `Canon.CraneYetter.ringPoint`: a point of the tube of a meridian.

## Main results

* `Canon.CraneYetter.exists_picturedTubes`
-/

open Set Real Topology Filter Function
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Canon.CraneYetter

open ChainMail Link

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type} [DecidableEq σ]

/-- The point of the tube of the meridian round the left side at a place: the real direction away
from the axis of the arch, the imaginary one along it. -/
def ringPoint (L' : List (σ × Bool)) (q : ℕ) (s : ℝ) (e : ℂ) : E :=
  archCoord L' q (((1 + e.re / 3 : ℝ) : ℂ) * unitPoint s, e.im / 3)

omit [DecidableEq σ] in
/-- In the coordinates of space the point has the angle of the meridian, run backwards. -/
theorem ringPoint_eq (L' : List (σ × Bool)) (q : ℕ) (s : ℝ) (e : ℂ) :
    ringPoint L' q s e = !₂[16 * (q : ℝ) + 3 / 40 * ((1 + e.re / 3) * cos (2 * π * s)),
      joinHeight L' - 3 / 40 * ((1 + e.re / 3) * sin (2 * π * s)) / 4 + e.im / 3 / 16,
      -(3 / 40 * ((1 + e.re / 3) * sin (2 * π * s)))] := by
  simp [ringPoint, archCoord, unitPoint, Circle.coe_exp, Complex.exp_re, Complex.exp_im]

omit [DecidableEq σ] in
theorem ringPoint_zero (L' : List (σ × Bool)) (q : ℕ) (s : ℝ) :
    ringPoint L' q s 0 = pairMeridian L' q (-(2 * π * s)) := by
  rw [ringPoint_eq]
  ext i
  fin_cases i <;> simp [pairMeridian]
  ring

omit [DecidableEq σ] in
theorem hasFDerivAt_ringPoint (L' : List (σ × Bool)) (q : ℕ) (s : ℝ) (e : ℂ) :
    ∃ D : ℝ × ℂ →L[ℝ] E, HasFDerivAt (fun p : ℝ × ℂ => ringPoint L' q p.1 p.2) D (s, e) ∧
      ∀ a : ℝ, ∀ w : ℂ, D (a, w) =
        !₂[3 / 40 * (w.re / 3 * cos (2 * π * s) - (1 + e.re / 3) * sin (2 * π * s) * (2 * π * a)),
          -(3 / 40 *
            (w.re / 3 * sin (2 * π * s) + (1 + e.re / 3) * cos (2 * π * s) * (2 * π * a))) /
            4 + w.im / 3 / 16,
          -(3 / 40 * (w.re / 3 * sin (2 * π * s) +
            (1 + e.re / 3) * cos (2 * π * s) * (2 * π * a)))] := by
  have hcd : ContDiff ℝ 1 fun p : ℝ × ℂ => ringPoint L' q p.1 p.2 := by
    simp only [ringPoint_eq]
    have h1 : ContDiff ℝ 1 fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ 1 fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hd := hcd.differentiable (by simp) (s, e)
  refine ⟨_, hd.hasFDerivAt, fun a w => ?_⟩
  have hline : HasDerivAt (fun r : ℝ => ((s, e) : ℝ × ℂ) + r • (a, w)) (a, w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, w) : ℝ × ℂ)).const_add (s, e)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  ext i
  have hi := (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 (f := ringPoint L' q s e) i
    ).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcomp (by simp)
  have hS : HasDerivAt (fun r : ℝ => 2 * π * (s + r * a)) (2 * π * a) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).const_add s).const_mul (2 * π)
  have hA : HasDerivAt (fun r : ℝ => 1 + (e.re + r * w.re) / 3) (w.re / 3) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const w.re).const_add e.re).div_const 3).const_add 1
  have hB : HasDerivAt (fun r : ℝ => (e.im + r * w.im) / 3 / 16) (w.im / 3 / 16) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const w.im).const_add e.im).div_const 3).div_const 16
  have hc := (hA.fun_mul hS.cos).const_mul (3 / 40 : ℝ)
  have hs := (hA.fun_mul hS.sin).const_mul (3 / 40 : ℝ)
  simp only [zero_mul, add_zero] at hc hs
  fin_cases i <;> simp [ringPoint_eq, Function.comp_def] at hi ⊢
  · exact hi.unique (hc.congr_deriv (by ring))
  · exact hi.unique
      ((((hs.div_const 4).const_sub (joinHeight L')).fun_add hB).congr_deriv (by ring))
  · exact hi.unique (hs.fun_neg.congr_deriv (by ring))

/-- A left side and its meridian: the coordinates in the side of a point of the tube. -/
def ringOffset (L' : List (σ × Bool)) (s : ℝ) (e : ℂ) : E :=
  !₂[3 / 40 * ((1 + e.re / 3) * cos (2 * π * s)),
    joinHeight L' - 3 / 40 * ((1 + e.re / 3) * sin (2 * π * s)) / 4 + e.im / 3 / 16,
    -(3 / 40 * ((1 + e.re / 3) * sin (2 * π * s)))]

variable {L L' : List (σ × Bool)}

/-- The tube of a meridian lies in the disc of its side, round the strands. -/
theorem ringPoint_eq_sideCurve (hp : L.Perm L') (x : σ × Bool) (s : ℝ) {e : ℂ}
    (he : ‖e‖ ≤ 3 / 2) :
    ringPoint L' (L'.idxOf x) s e = sideCurve L L' x (ringOffset L' s e) ∧
      ringOffset L' s e ∈ sideDomain L' ∧
      (3 / 80) ^ 2 ≤ ringOffset L' s e 0 ^ 2 + ringOffset L' s e 2 ^ 2 ∧
      stepStart L'.length + 1 / 2 < ringOffset L' s e 1 := by
  set ρ := 1 + e.re / 3 with hρ
  obtain ⟨a0, a1⟩ := abs_le.1 ((Complex.abs_re_le_norm e).trans he)
  obtain ⟨b0, b1⟩ := abs_le.1 ((Complex.abs_im_le_norm e).trans he)
  have hc : |ρ * cos (2 * π * s)| ≤ 3 / 2 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < ρ)]
    nlinarith [abs_cos_le_one (2 * π * s), abs_nonneg (cos (2 * π * s))]
  have hs : |ρ * sin (2 * π * s)| ≤ 3 / 2 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < ρ)]
    nlinarith [abs_sin_le_one (2 * π * s), abs_nonneg (sin (2 * π * s))]
  obtain ⟨c0, c1⟩ := abs_le.1 hc
  obtain ⟨d0, d1⟩ := abs_le.1 hs
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  have hJ : joinHeight L' = stepStart L'.length + 1 := rfl
  have hsq := sin_sq_add_cos_sq (2 * π * s)
  set y := joinHeight L' - 3 / 40 * (ρ * sin (2 * π * s)) / 4 + e.im / 3 / 16 with hy
  have hd : ringOffset L' s e ∈ sideDomain L' := by
    simp only [sideDomain, mem_ofPred_eq, ringOffset, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← hρ, ← hy]
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith,
      abs_lt.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨?_, hd, ?_, by simp only [ringOffset, Matrix.cons_val_one, Matrix.cons_val_zero, ← hρ]
                         linarith⟩
  · have h0 := hd.1.le
    obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) h0
    have e1 : ringOffset L' s e 1 = y := by simp [ringOffset, ← hρ, ← hy]
    rw [sideCurve_eq_rowLeg hp x h0 (by rw [e1]; linarith), rowLeg_eq_legPoint x
      (by rw [e1]; linarith [twentyFive_le_stepStart L'.length]),
      legPoint_final hp x (by rw [e1]; linarith), ringPoint_eq]
    simp [ringOffset]
  · simp only [ringOffset, Matrix.cons_val_zero, Matrix.cons_val, ← hρ]
    have : (1 / 2) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith

/-- The index of a piece: a strand along a side, a meridian, or an arc of a block. -/
private abbrev TubePiece (σ ν : Type*) := ((σ × Bool) × Fin 4) ⊕ σ ⊕ (ν × Fin 10)

variable {ν : Type*}

private def span (L' : List (σ × Bool)) : TubePiece σ ν → Set ℝ :=
  Sum.elim (fun _ => strandSpan L') (Sum.elim (fun _ => univ) fun _ => Ioo (-1) 2)

private def point (L L' : List (σ × Bool)) (dir : Fin 4 → Bool) (place : ν → ℕ)
    (B : ν → BlockArcs) : TubePiece σ ν → ℝ → ℂ → E :=
  Sum.elim (fun z => strandPoint L L' dir z.1 z.2)
    (Sum.elim (fun c => ringPoint L' (L'.idxOf (c, true))) fun z => blockPoint place B z)

variable {dir : Fin 4 → Bool} {place : ν → ℕ} {B : ν → BlockArcs} {side : ν → Fin 5 → σ × Bool}

section Meet

variable (h : IsPairedRow L L') (R : IsBlockRow L L' dir place B side)
include h

private theorem strand_ne_ring {x : σ × Bool} {m : Fin 4} {s : ℝ} (hs : s ∈ strandSpan L')
    {e e' : ℂ} (he : ‖e‖ ≤ 3 / 2) (he' : ‖e'‖ ≤ 3 / 2) (c : σ) (t : ℝ) :
    strandPoint L L' dir x m s e ≠ ringPoint L' (L'.idxOf (c, true)) t e' := fun eq => by
  obtain ⟨e1, hd, hfar, -⟩ := ringPoint_eq_sideCurve (L := L) h.perm (c, true) t he'
  have hnear := strandOffset_sq_lt (dir := dir) x m s he
  rcases sideCurve_meet h.perm h.nodup (h.mem x) (h.mem (c, true))
    (strandOffset_mem (dir := dir) x m hs he) hd (eq.trans e1) with
    ⟨-, ep⟩ | ⟨-, -, -, -, e0, -, e2⟩
  · rw [ep] at hnear
    nlinarith
  · rw [e0, e2, neg_sq] at hfar
    nlinarith

omit h in
private theorem low_of_strand {x : σ × Bool} {m : Fin 4} {s : ℝ} (hs : s ∈ strandSpan L') {e : ℂ}
    (he : ‖e‖ ≤ 3 / 2) (hy : strandPoint L L' dir x m s e 1 < 47 / 2) : s < 47 / 2 := by
  have hd := strandOffset_mem (dir := dir) x m hs he
  rcases le_or_gt s (stepStart L'.length) with h' | h'
  · rw [strandPoint, sideCurve_of_le x (by simpa using h'), rowLeg_apply_one] at hy
    simpa using hy
  · have := stepStart_lt_sideCurve (L := L) x hd (by simpa [strandOffset] using h')
    change stepStart L'.length < strandPoint L L' dir x m s e 1 at this
    have := twentyFive_le_stepStart L'.length
    linarith

omit h in
private theorem ringPoint_high (c : σ) (t : ℝ) {e : ℂ} (he : ‖e‖ ≤ 3 / 2) (hp : L.Perm L') :
    25 < ringPoint L' (L'.idxOf (c, true)) t e 1 := by
  obtain ⟨e1, hd, -, hy⟩ := ringPoint_eq_sideCurve (L := L) hp (c, true) t he
  have := twentyFive_le_stepStart L'.length
  rw [e1]
  linarith [stepStart_lt_sideCurve (L := L) (c, true) hd (by linarith)]

include R

omit h in
/-- A point of an arc's tube is a point of a strand's or lies between the ends. -/
private theorem normalise (z : ν × Fin 10) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 2) :
    (∃ x m, ∃ u ∈ strandSpan L', ∀ w,
      blockPoint place B z s w = strandPoint L L' dir x m u w) ∨ s ∈ Icc (0 : ℝ) 1 := by
  have h25 := twentyFive_le_stepStart L'.length
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  rcases lt_or_ge s 0 with h0 | h0
  · exact .inl ⟨_, _, 45 / 2 - s, ⟨by linarith, by linarith [hs.1]⟩,
      fun w => (R.blockPoint_eq_strandPoint z w).1 ⟨hs.1, h0⟩⟩
  rcases le_or_gt s 1 with h1 | h1
  · exact .inr ⟨h0, h1⟩
  · exact .inl ⟨_, _, 43 / 2 + s, ⟨by linarith, by linarith [hs.2]⟩,
      fun w => (R.blockPoint_eq_strandPoint z w).2 ⟨h1, hs.2⟩⟩

omit h in
private theorem strand_ne_middle {x : σ × Bool} {m : Fin 4} {s : ℝ} (hs : s ∈ strandSpan L')
    {e e' : ℂ} (he : ‖e‖ ≤ 3 / 2) (he' : ‖e'‖ ≤ 3 / 2) (z : ν × Fin 10) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : strandPoint L L' dir x m s e ≠ blockPoint place B z t e' := by
  intro eq
  have hlow := blockPoint_apply_one_le (place := place) (B := B) z ht he'
  have hs' := low_of_strand hs he (by rw [eq]; linarith)
  obtain ⟨z', u, hu, hz'⟩ := R.exists_blockPoint_eq x m ⟨hs.1, hs'⟩
  have hu' : u ∈ Ioo (-1 : ℝ) 2 := by
    rcases hu with hu | hu <;> exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨-, rfl, -⟩ := R.blockPoint_meet hu' ⟨by linarith [ht.1], by linarith [ht.2]⟩ he he'
    ((hz' e).symm.trans eq)
  rcases hu with hu | hu <;> linarith [hu.1, hu.2, ht.1, ht.2]

/-- **Tubes of pieces meet only in cross sections they share.** -/
private theorem point_meet {a b : TubePiece σ ν} {s t : ℝ} (hs : s ∈ span L' a)
    (ht : t ∈ span L' b) {e e' : ℂ} (he : ‖e‖ ≤ 3 / 2) (he' : ‖e'‖ ≤ 3 / 2)
    (eq : point L L' dir place B a s e = point L L' dir place B b t e') :
    e = e' ∧ ∀ w, point L L' dir place B a s w = point L L' dir place B b t w := by
  -- the normal forms of a point of a piece
  have normal : ∀ (a : TubePiece σ ν) (s : ℝ), s ∈ span L' a →
      ∃ b : TubePiece σ ν, ∃ t, (∀ w, point L L' dir place B a s w = point L L' dir place B b t w) ∧
        match b with
        | .inl _ => t ∈ strandSpan L'
        | .inr (.inl _) => True
        | .inr (.inr _) => t ∈ Icc (0 : ℝ) 1 := by
    rintro (z | c | z) s hs
    · exact ⟨.inl z, s, fun _ => rfl, hs⟩
    · exact ⟨.inr (.inl c), s, fun _ => rfl, trivial⟩
    · rcases normalise R z hs with ⟨x, m, u, hu, hw⟩ | h'
      · exact ⟨.inl (x, m), u, hw, hu⟩
      · exact ⟨.inr (.inr z), s, fun _ => rfl, h'⟩
  obtain ⟨a', s', ea, hs'⟩ := normal a s hs
  obtain ⟨b', t', eb, ht'⟩ := normal b t ht
  rw [ea, eb] at eq
  suffices key : e = e' ∧ ∀ w, point L L' dir place B a' s' w = point L L' dir place B b' t' w from
    ⟨key.1, fun w => by rw [ea, eb, key.2]⟩
  have low : ∀ (z : ν × Fin 10) {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ∀ {v : ℂ}, ‖v‖ ≤ 3 / 2 →
      ∀ c r {v' : ℂ},
      ‖v'‖ ≤ 3 / 2 → blockPoint place B z u v ≠ ringPoint L' (L'.idxOf (c, true)) r v' :=
    fun z u hu v hv c r v' hv' e0 => by
      have := blockPoint_apply_one_le (place := place) (B := B) z hu hv
      rw [e0] at this
      linarith [ringPoint_high c r hv' h.perm]
  rcases a' with ⟨x, m⟩ | c | z <;> rcases b' with ⟨y, n⟩ | d | z'
  · exact h.strandPoint_meet hs' ht' he he' eq
  · exact absurd eq (strand_ne_ring h hs' he he' d t')
  · exact absurd eq (strand_ne_middle R hs' he he' z' ht')
  · exact absurd eq.symm (strand_ne_ring h ht' he' he c s')
  · -- two meridians
    simp only [point, Sum.elim_inr, Sum.elim_inl, ringPoint] at eq ⊢
    obtain ⟨e1, hd1, -, -⟩ := ringPoint_eq_sideCurve (L := L) h.perm (c, true) s' he
    obtain ⟨e2, hd2, -, -⟩ := ringPoint_eq_sideCurve (L := L) h.perm (d, true) t' he'
    simp only [ringPoint] at e1 e2
    obtain ⟨hcd, -⟩ | ⟨hne, hpair, -⟩ := sideCurve_meet h.perm h.nodup (h.mem _) (h.mem _) hd1 hd2
      (e1.symm.trans (eq.trans e2))
    · simp only [Prod.mk.injEq, and_true] at hcd
      subst hcd
      have hin := (isOpenEmbedding_archCoord L' _).injective eq
      simp only [Prod.mk.injEq] at hin
      obtain ⟨hz, hi⟩ := hin
      have hn := congrArg norm hz
      obtain ⟨r0, -⟩ := abs_le.1 ((Complex.abs_re_le_norm e).trans he)
      obtain ⟨r1, -⟩ := abs_le.1 ((Complex.abs_re_le_norm e').trans he')
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, unitPoint, Circle.norm_coe,
        mul_one] at hn
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hn
      obtain rfl : e = e' := Complex.ext (by linarith) (by linarith)
      have hu : unitPoint s' = unitPoint t' :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) hz
      exact ⟨rfl, fun w => by rw [hu]⟩
    · have := congrArg Prod.snd (h.eq_other hne hpair)
      simp at this
  · exact absurd eq.symm (low z' ht' he' c s' he)
  · exact absurd eq.symm (strand_ne_middle R ht' he' he z hs')
  · exact absurd eq (low z hs' he d t' he')
  · simp only [point, Sum.elim_inr] at eq ⊢
    obtain ⟨rfl, rfl, rfl⟩ := R.blockPoint_meet ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ he he' eq
    exact ⟨rfl, fun _ => rfl⟩

end Meet

/-! ### The derivatives of the tubes -/

omit [DecidableEq σ] in
private theorem bijective_of_ker {D : ℝ × ℂ →L[ℝ] E} (hD : ∀ a w, D (a, w) = 0 → a = 0 ∧ w = 0) :
    Bijective D := by
  have hi : Injective D := (injective_iff_map_eq_zero _).2 fun v hv => Prod.ext
    (hD v.1 v.2 hv).1 (hD v.1 v.2 hv).2
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) (by
    simp [Module.finrank_prod, Complex.finrank_real_complex])).1 hi⟩

theorem strandPoint_deriv (hp : L.Perm L') (x : σ × Bool) (m : Fin 4) {s : ℝ}
    (hs : s ∈ strandSpan L') {e : ℂ} (he : ‖e‖ ≤ 3 / 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => strandPoint L L' dir x m p.1 p.2) (s, e) ∧
      ∃ D : ℝ × ℂ →L[ℝ] E,
        HasFDerivAt (fun p : ℝ × ℂ => strandPoint L L' dir x m p.1 p.2) D (s, e) ∧ Bijective D ∧
        0 < dirSign (sideForward dir x m) *
          (D (1, 0) 0 * D (0, 1) 1 - D (1, 0) 1 * D (0, 1) 0) := by
  set k := dirSign (sideForward dir x m) with hk
  have hk2 : k * k = 1 := dirSign_mul_self _
  have hoff : (fun p : ℝ × ℂ => strandPoint L L' dir x m p.1 p.2) =
      sideCurve L L' x ∘ fun p => strandOffset dir x m p.1 p.2 := rfl
  have haff : (fun p : ℝ × ℂ => strandOffset dir x m p.1 p.2) = fun p =>
      (!₂[(strandPlace m).1, 0, (strandPlace m).2] : E) +
        (p.1 • !₂[0, 1, 0] + Complex.reCLM p.2 • !₂[-(k * tubeRadius), 0, 0] +
          Complex.imCLM p.2 • !₂[0, 0, tubeRadius]) := by
    funext p
    ext i
    fin_cases i <;> simp [strandOffset, strandShift_eq, ← hk] <;> ring
  set M : ℝ × ℂ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight !₂[0, 1, 0] +
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight !₂[-(k * tubeRadius), 0, 0] +
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight !₂[0, 0, tubeRadius] with hM
  have hMd : HasFDerivAt (fun p : ℝ × ℂ => strandOffset dir x m p.1 p.2) M (s, e) := by
    rw [haff]
    exact (M.hasFDerivAt.const_add _)
  have hd := strandOffset_mem (dir := dir) x m hs he
  obtain ⟨D, hD, hz, hu2, hC⟩ := exists_hasFDerivAt_sideCurve (L := L) hp x hd
  set u := D !₂[1, 0, 0] with hu
  set g := D !₂[0, 1, 0] with hg
  have happ : ∀ a w, D.comp M (a, w) =
      a • g + (-(k * tubeRadius) * w.re) • u + (tubeRadius * w.im) • !₂[0, 0, 1] := fun a w => by
    rw [hg, hu, ← hz, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    refine congrArg D ?_
    ext i
    fin_cases i <;> simp [hM] <;> ring
  refine ⟨?_, D.comp M, hoff ▸ hD.comp (s, e) hMd, bijective_of_ker fun a w h0 => ?_, ?_⟩
  · rw [hoff]
    refine (contDiffAt_sideCurve hp x hd).comp (s, e) ?_
    rw [haff]
    exact (contDiff_const.add M.contDiff).contDiffAt
  · rw [happ] at h0
    have e0 := congrArg (fun q : E => q 0) h0
    have e1 := congrArg (fun q : E => q 1) h0
    have e2 := congrArg (fun q : E => q 2) h0
    simp at e0 e1 e2
    have hC' : g 1 * u 0 - g 0 * u 1 ≠ 0 := hC.ne'
    have hd0 : tubeRadius ≠ 0 := by norm_num [tubeRadius]
    have ha : a = 0 := by
      refine (mul_eq_zero.1 (?_ : a * (g 1 * u 0 - g 0 * u 1) = 0)).resolve_right hC'
      linear_combination u 0 * e1 - u 1 * e0
    subst ha
    have hw : k * tubeRadius * w.re = 0 := by
      refine (mul_eq_zero.1 (?_ : k * tubeRadius * w.re * (g 1 * u 0 - g 0 * u 1) = 0)
        ).resolve_right hC'
      linear_combination g 0 * e1 - g 1 * e0
    have hre : w.re = 0 := by simpa [hk, dirSign_ne_zero, hd0] using hw
    refine ⟨rfl, Complex.ext hre ?_⟩
    simpa [hre, hd0] using e2
  · simp only [happ]
    simp
    have : 0 < tubeRadius * (g 1 * u 0 - g 0 * u 1) :=
      mul_pos (by norm_num [tubeRadius]) hC
    linear_combination this + tubeRadius * (g 0 * u 1 - g 1 * u 0) * hk2

omit [DecidableEq σ] in
theorem ringPoint_deriv (q : ℕ) (s : ℝ) {e : ℂ} (he : ‖e‖ ≤ 3 / 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => ringPoint L' q p.1 p.2) (s, e) ∧
      ∃ D : ℝ × ℂ →L[ℝ] E, HasFDerivAt (fun p : ℝ × ℂ => ringPoint L' q p.1 p.2) D (s, e) ∧
        Bijective D ∧ 0 < D (1, 0) 0 * D (0, 1) 1 - D (1, 0) 1 * D (0, 1) 0 := by
  obtain ⟨D, hD, happ⟩ := hasFDerivAt_ringPoint L' q s e
  set ρ := 1 + e.re / 3 with hρ
  have hρ0 : 0 < ρ := by linarith [(abs_le.1 ((Complex.abs_re_le_norm e).trans he)).1]
  have hsq := sin_sq_add_cos_sq (2 * π * s)
  refine ⟨?_, D, hD, bijective_of_ker fun a w h0 => ?_, ?_⟩
  · simp only [ringPoint_eq]
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    refine ContDiff.contDiffAt (contDiff_piLp' 2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · rw [happ] at h0
    have e0 := congrArg (fun q : E => q 0) h0
    have e1 := congrArg (fun q : E => q 1) h0
    have e2 := congrArg (fun q : E => q 2) h0
    simp [-mul_eq_zero] at e0 e1 e2
    have hre : w.re = 0 := by
      linear_combination 40 * cos (2 * π * s) * e0 + 40 * sin (2 * π * s) * e2 - w.re * hsq
    have ha : ρ * (2 * π * a) = 0 := by
      linear_combination -(40 / 3) * sin (2 * π * s) * e0 + (40 / 3) * cos (2 * π * s) * e2 -
        ρ * (2 * π * a) * hsq
    refine ⟨by simpa [hρ0.ne', pi_ne_zero] using ha, Complex.ext hre ?_⟩
    simp only [Complex.zero_im]
    linarith
  · simp [happ]
    have : 0 < (3 / 40 : ℝ) ^ 2 * ρ * π / 6 := by positivity
    linear_combination this - (3 / 40 : ℝ) ^ 2 * ρ * π / 6 * hsq

theorem ribbonTube_deriv (B : BlockArcs) (a : Fin 10) (s : ℝ) {e : ℂ} (he : ‖e‖ ≤ 3 / 2) :
    ContDiffAt ℝ ∞ (ribbonTube (B.arc a)) (s, e) ∧
      ∃ D : ℝ × ℂ →L[ℝ] E, HasFDerivAt (ribbonTube (B.arc a)) D (s, e) ∧ Bijective D ∧
        (e = 0 → 0 < D (1, 0) 0 * D (0, 1) 1 - D (1, 0) 1 * D (0, 1) 0) := by
  set γ := B.arc a
  have hγ' : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 (B.contDiff_arc a)).2
  have hpos : ∀ v, 0 < deriv γ v 0 ^ 2 + deriv γ v 1 ^ 2 := fun v => by
    rcases B.shadow_regular a v with h | h <;> positivity
  have hN : ContDiff ℝ ∞ fun v => shadowNormal (deriv γ v) := by
    have hi : ∀ i, ContDiff ℝ ∞ fun v => deriv γ v i := fun i => (contDiff_piLp_apply 2).comp hγ'
    unfold shadowNormal
    refine (((((hi 0).pow 2).add ((hi 1).pow 2)).sqrt fun v => (hpos v).ne').inv fun v =>
      (sqrt_pos.2 (hpos v)).ne').smul (contDiff_piLp' 2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hs : ContDiff ℝ ∞ (ribbonTube γ) := by
    unfold ribbonTube
    exact (((B.contDiff_arc a).comp contDiff_fst).add
      ((contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd)).smul
        (hN.comp contDiff_fst))).add
      ((contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)).smul contDiff_const)
  have hd := hs.differentiable (by simp) (s, e)
  refine ⟨hs.contDiffAt, _, hd.hasFDerivAt, B.deriv_bijective_ribbonTube a (s, e) he, ?_⟩
  rintro rfl
  have hg : fderiv ℝ (ribbonTube γ) (s, 0) (1, 0) = deriv γ s := by
    have := hd.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ)))
    rw [show ribbonTube γ ∘ (fun x => (id x, (0 : ℂ))) = γ from
      funext fun x => ribbonTube_zero γ x] at this
    exact this.deriv.symm
  have hv : fderiv ℝ (ribbonTube γ) (s, 0) (0, 1) = tubeRadius • shadowNormal (deriv γ s) := by
    have hl : HasDerivAt (fun r : ℝ => ((s, (r : ℂ)) : ℝ × ℂ)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    refine h1.unique ?_
    refine (((hasDerivAt_id (0 : ℝ)).const_mul tubeRadius |>.smul_const
      (shadowNormal (deriv γ s))).const_add (γ s)).congr_of_eventuallyEq (.of_forall fun r => ?_)
      |>.congr_deriv (by simp)
    simp [ribbonTube]
  rw [hg, hv]
  simp [shadowNormal]
  have h1 : 0 < tubeRadius * (√(deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2))⁻¹ *
      (deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2) :=
    mul_pos (mul_pos (by norm_num [tubeRadius]) (inv_pos.2 (sqrt_pos.2 (hpos s)))) (hpos s)
  linarith

/-- Whether a piece is run with its parameter. -/
private def pointForward (dir : Fin 4 → Bool) : TubePiece σ ν → Bool :=
  Sum.elim (fun z => sideForward dir z.1 z.2) fun _ => true

private theorem point_deriv (hp : L.Perm L') (a : TubePiece σ ν) {s : ℝ} (hs : s ∈ span L' a)
    {e : ℂ} (he : ‖e‖ ≤ 3 / 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => point L L' dir place B a p.1 p.2) (s, e) ∧
      ∃ D : ℝ × ℂ →L[ℝ] E,
        HasFDerivAt (fun p : ℝ × ℂ => point L L' dir place B a p.1 p.2) D (s, e) ∧ Bijective D ∧
        (e = 0 → 0 < dirSign (pointForward dir a) *
          (D (1, 0) 0 * D (0, 1) 1 - D (1, 0) 1 * D (0, 1) 0)) := by
  rcases a with ⟨x, m⟩ | c | z
  · obtain ⟨h1, D, h2, h3, h4⟩ := strandPoint_deriv (dir := dir) hp x m hs he
    exact ⟨h1, D, h2, h3, fun _ => h4⟩
  · obtain ⟨h1, D, h2, h3, h4⟩ := ringPoint_deriv (L' := L') (L'.idxOf (c, true)) s he
    exact ⟨h1, D, h2, h3, fun _ => by simpa [pointForward, dirSign] using h4⟩
  · obtain ⟨h1, D, h2, h3, h4⟩ := ribbonTube_deriv (B z.1) z.2 s he
    exact ⟨contDiffAt_const.add h1, D, h2.const_add _, h3,
      fun h => by simpa [pointForward, dirSign] using h4 h⟩

/-- **Tubes along the picture.** A link of a row of blocks with its sides has tubes as pictured,
with the blackboard framing. -/
theorem exists_picturedTubes [Finite σ] [Finite ν] (R : IsBlockRow L L' dir place B side) :
    ∃ (K : Link) (tube : Fin K.numComponents → ℝ × ℂ → E) (ring : σ → Fin K.numComponents)
      (comp : (σ × Bool) × Fin 4 → Fin K.numComponents),
      R.rowArcs.IsRowLink K ∧ (∀ c, K.curve (ring c) =
          fun s => pairMeridian L' (L'.idxOf (c, true)) (-(2 * π * s))) ∧
      IsPicturedTubes L L' dir place B side K tube ring comp ∧
      ∃ hK : ∀ i t, deriv (K.shadow i) t ≠ 0,
        K.HasTubeFramings tube (K.blackboard hK).framingNumber := by
  have h := R.paired
  -- a link with the meridians in the given parameters
  obtain ⟨K₀, hK₀⟩ := RowArcs.exists_rowLink R.rowArcs h
  set μ : σ → ℝ → E := fun c s => pairMeridian L' (L'.idxOf (c, true)) (-(2 * π * s)) with hμ
  have hμd : ∀ c s, HasDerivAt (μ c)
      (-(2 * π) • deriv (pairMeridian L' (L'.idxOf (c, true))) (-(2 * π * s))) s := fun c s =>
    (((contDiff_pairMeridian _).differentiable (by simp) _).hasDerivAt).scomp s
      (by simpa using ((hasDerivAt_id s).const_mul (2 * π)).fun_neg)
  have hμ0 : ∀ c s, μ c s = point L L' dir place B (.inr (.inl c) : TubePiece σ ν) s 0 := fun c s =>
    (ringPoint_zero _ _ _).symm
  obtain ⟨K, himage, hcurve, hruns⟩ := K₀.exists_curves_eq μ
    (fun c => (contDiff_pairMeridian _).comp (contDiff_const.mul contDiff_id).neg)
    (fun c s => by
      simp only [μ, pairMeridian]
      rw [show -(2 * π * (s + 1)) = -(2 * π * s) - 2 * π by ring, cos_sub_two_pi, sin_sub_two_pi])
    (fun c s => by
      rw [(hμd c s).deriv]
      exact smul_ne_zero (by simp [pi_ne_zero]) (deriv_pairMeridian_ne_zero _ _))
    (fun c d s t e => by
      have e' : point L L' dir place B (.inr (.inl c) : TubePiece σ ν) s 0 =
          point L L' dir place B (.inr (.inl d) : TubePiece σ ν) t 0 := by rwa [← hμ0, ← hμ0]
      simp only [point, Sum.elim_inr, Sum.elim_inl, ringPoint_zero] at e'
      have hs := congrArg (fun p : E => (p 0, p 1)) e'
      simp only [← meridianShadow_eq] at hs
      obtain ⟨hidx, n, hn⟩ := (meridianShadow_eq_iff L').1 hs
      refine ⟨congrArg Prod.fst ((List.idxOf_inj (h.mem_cap _)).1 hidx), -n, ?_⟩
      have : t = s - n := by
        field_simp at hn
        linarith
      push_cast
      linarith)
    (fun c => range_subset_iff.2 fun s => by
      rw [hK₀.image_eq]
      exact .inl (.inr (mem_iUnion.2 ⟨c, _, rfl⟩)))
    (fun c => by
      obtain ⟨i, u, hu⟩ : ∃ i u, K₀.curve i u = μ c 0 := by
        have : μ c 0 ∈ K₀.image := by
          rw [hK₀.image_eq]
          exact .inl (.inr (mem_iUnion.2 ⟨c, _, rfl⟩))
        exact ⟨_, (mem_iUnion.1 this).choose_spec⟩
      obtain ⟨r, hr, hv⟩ := hK₀.runsAlong_meridian c i u _ trivial hu
      simp only [Bool.false_eq_true, if_false] at hr
      refine ⟨i, u, 0, hu, r / -(2 * π), div_pos_of_neg_of_neg hr (by linarith [pi_pos]), ?_⟩
      rw [(hμd c 0).deriv, smul_smul, div_mul_cancel₀ _ (by simp [pi_ne_zero]), hv])
  have hK : R.rowArcs.IsRowLink K :=
    ⟨himage.trans hK₀.image_eq, fun x m => hruns _ _ _ (hK₀.runsAlong_leg x m),
      fun c m => hruns _ _ _ (hK₀.runsAlong_arch c m), fun c =>
        hruns _ _ _ (hK₀.runsAlong_meridian c),
      fun a => hruns _ _ _ (hK₀.runsAlong_arc a)⟩
  choose ring hring using hcurve
  -- the cores of the pieces
  set γ : TubePiece σ ν → ℝ → E := fun a s => point L L' dir place B a s 0 with hγ
  have hsub : ∀ a, γ a '' span L' a ⊆ K.image := by
    rintro (⟨x, m⟩ | c | z) q ⟨s, hs, rfl⟩
    · exact hK.sideStrand_mem h x m ⟨s, hs, (strandPoint_zero x m s).symm⟩
    · exact mem_iUnion.2 ⟨ring c, s, by rw [hring]; exact hμ0 c s⟩
    · rw [hK.image_eq]
      exact .inr (mem_iUnion.2 ⟨z, s, hs, (blockPoint_zero place B z s).symm⟩)
  have hcover : ∀ q ∈ K.image, ∃ a, ∃ s ∈ span L' a, γ a s = q := fun q hq => by
    rcases hK.pieces_sideStrand h hq with ⟨x, m, s, hs, rfl⟩ | ⟨c, θ, rfl⟩ | ⟨z, t, ht, rfl⟩
    · exact ⟨.inl (x, m), s, hs, strandPoint_zero x m s⟩
    · refine ⟨.inr (.inl c), -(θ / (2 * π)), trivial, ?_⟩
      show ringPoint L' _ _ 0 = _
      rw [ringPoint_zero]
      congr 1
      field_simp
    · exact ⟨.inr (.inr z), t, ht, blockPoint_zero place B z t⟩
  have hγd : ∀ a, ∀ s ∈ span L' a, ∃ D : ℝ × ℂ →L[ℝ] E,
      HasFDerivAt (fun p : ℝ × ℂ => point L L' dir place B a p.1 p.2) D (s, 0) ∧ Bijective D ∧
      HasDerivAt (γ a) (D (1, 0)) s ∧ 0 < dirSign (pointForward dir a) *
        (D (1, 0) 0 * D (0, 1) 1 - D (1, 0) 1 * D (0, 1) 0) := fun a s hs => by
    obtain ⟨-, D, h2, h3, h4⟩ := point_deriv (dir := dir) (place := place) (B := B) h.perm a hs
      (e := 0) (by norm_num)
    refine ⟨D, h2, h3, ?_, h4 rfl⟩
    exact h2.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ)))
  have hrun : ∀ a, K.RunsAlong (γ a) (span L' a) (pointForward dir a) := by
    rintro (⟨x, m⟩ | c | z)
    · rw [show γ (.inl (x, m)) = sideStrand L L' x m from funext (strandPoint_zero x m)]
      exact hK.runsAlong_sideStrand h x m
    · intro i u s hs e
      rw [show γ (.inr (.inl c)) = μ c from funext fun s => (hμ0 c s).symm] at e ⊢
      obtain ⟨r, hr, hv⟩ := hK.runsAlong_meridian c i u _ trivial e
      simp only [Bool.false_eq_true, if_false] at hr
      refine ⟨r / -(2 * π), div_pos_of_neg_of_neg hr (by linarith [pi_pos]), ?_⟩
      rw [(hμd c s).deriv, smul_smul, div_mul_cancel₀ _ (by simp [pi_ne_zero]), hv]
    · rw [show γ (.inr (.inr z)) = R.rowArcs.arc z from funext (blockPoint_zero place B z)]
      exact hK.runsAlong_arc z
  -- the tubes
  obtain ⟨q, hq, hqi, hqb, hqlt, hqid⟩ := exists_discSquash
  have hq0 : q 0 = 0 := hqid 0 (by simp)
  obtain ⟨τ, hτ, hspec⟩ := K.exists_openTubes_of_pieces (span L') γ
    (fun a p => point L L' dir place B a p.1 (q p.2))
    (by rintro (z | c | z); exacts [isOpen_Ioo, isOpen_univ, isOpen_Ioo]) hsub
    (fun p hp => by
      obtain ⟨a, s, hs, rfl⟩ := hcover p hp
      exact mem_iUnion.2 ⟨a, s, hs, rfl⟩)
    (fun a s _ => by simp [hq0, γ])
    (fun a s hs e => by
      obtain ⟨D, -, hD, hd, -⟩ := hγd a s hs
      rw [hd.deriv] at e
      simpa using hD.1 (e.trans (map_zero D).symm))
    (fun a p hp => ContDiffAt.contDiffWithinAt
      ((point_deriv h.perm a hp.1 (hqlt p.2).le).1.comp p
        (f := fun p : ℝ × ℂ => (p.1, q p.2))
        (contDiff_fst.prodMk (hq.comp contDiff_snd)).contDiffAt))
    (fun a p hp => by
      obtain ⟨-, D, h2, h3, -⟩ := point_deriv (dir := dir) (place := place) (B := B) h.perm a hp.1
        (hqlt p.2).le
      have hd := h2.comp p (f := fun p : ℝ × ℂ => (p.1, q p.2)) (hasFDerivAt_fst.prodMk
        ((hq.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd))
      erw [hd.fderiv]
      exact h3.comp ⟨fun v w e => Prod.ext (congrArg Prod.fst e :)
          ((hqb p.2).1 (congrArg Prod.snd e :)),
        fun v => ⟨(v.1, ((hqb p.2).2 v.2).choose), Prod.ext rfl ((hqb p.2).2 v.2).choose_spec⟩⟩)
    (fun a b s hs t ht e w => (point_meet h R hs ht (e := 0) (e' := 0) (by norm_num) (by norm_num)
      e).2 _)
    (fun a b s hs t ht e e' eq => by
      obtain ⟨h1, h2⟩ := point_meet h R hs ht (hqlt e).le (hqlt e').le eq
      exact ⟨h2 0, hqi h1⟩)
  -- the components
  have hon : ∀ a, ∀ s ∈ span L' a, ∀ i u, K.curve i u = γ a s → ∀ e : ℂ, ‖e‖ ≤ 1 →
      onSolidTorus (τ i) (tubeCover (u, e)) = point L L' dir place B a s e :=
    fun a s hs i u e w hw => by
    rw [onSolidTorus_tubeCover (hτ.periodic i), hspec i u a s hs e, hqid w hw]
  have hz : ∀ z : (σ × Bool) × Fin 4, ∃ i, γ (.inl z) '' strandSpan L' ⊆ range (K.curve i) :=
    fun z => K.exists_subset_range (isPreconnected_Ioo.image _ fun s hs => by
      obtain ⟨D, -, -, hd, -⟩ := hγd (.inl z) s hs
      exact hd.continuousAt.continuousWithinAt)
      (Nonempty.image _ ⟨23, by norm_num, by
        have := twentyFive_le_stepStart L'.length
        simp only [archHeight]
        linarith⟩) (hsub (.inl z))
  choose comp hcomp using hz
  have hinj : Injective ring := fun c d e => by
    have eq : γ (.inr (.inl c)) 0 = γ (.inr (.inl d) : TubePiece σ ν) 0 := by
      simp only [γ, ← hμ0]
      rw [← hring, ← hring, e]
    simp only [γ, point, Sum.elim_inr, Sum.elim_inl, ringPoint_zero] at eq
    have hs := congrArg (fun p : E => (p 0, p 1)) eq
    simp only [← meridianShadow_eq] at hs
    exact congrArg Prod.fst ((List.idxOf_inj (h.mem_cap _)).1 ((meridianShadow_eq_iff L').1 hs).1)
  have hnotMem : ∀ z, comp z ∉ range ring := by
    rintro ⟨x, m⟩ ⟨c, hc⟩
    have hs : (23 : ℝ) ∈ strandSpan L' := ⟨by norm_num, by
      have := twentyFive_le_stepStart L'.length
      simp only [archHeight]
      linarith⟩
    obtain ⟨u, hu⟩ := hcomp (x, m) ⟨23, hs, rfl⟩
    rw [← hc, hring] at hu
    exact strand_ne_ring h hs (e := 0) (e' := 0) (by norm_num) (by norm_num) c u
      (((hμ0 c u).symm.trans hu).symm)
  have hblock : ∀ z, ∀ s ∈ Ioo (-1 : ℝ) 2, ∃ u,
      K.curve (comp (blockEnd B side z false)) u = γ (.inr (.inr z)) s := fun z s hs => by
    obtain ⟨i, hi⟩ := K.exists_subset_range
      (isPreconnected_Ioo.image _ fun v hv => by
        obtain ⟨D, -, -, hd, -⟩ := hγd (.inr (.inr z)) v hv
        exact hd.continuousAt.continuousWithinAt)
      ((nonempty_Ioo.2 (by norm_num : (-1 : ℝ) < 2)).image _) (hsub (.inr (.inr z)))
    have h2 : (-1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 0 := ⟨by norm_num, by norm_num⟩
    obtain ⟨u, hu⟩ := hi ⟨-1 / 2, ⟨h2.1, by norm_num⟩, rfl⟩
    obtain ⟨v, hv⟩ := hcomp (blockEnd B side z false) ⟨45 / 2 - -1 / 2, ⟨by norm_num, by
      have := twentyFive_le_stepStart L'.length
      simp only [archHeight]
      linarith⟩, rfl⟩
    have e := hu.trans (((R.blockPoint_eq_strandPoint z 0).1 h2).trans hv.symm)
    obtain ⟨rfl, -⟩ := K.eq_imp _ _ _ _ e
    exact hi ⟨s, hs, rfl⟩
  -- the framing
  have hside : ∀ i u, 0 < ⟪tubeVector τ i u, blackboardField (K.curve i) u⟫ := fun i u => by
    obtain ⟨a, s, hs, e⟩ := hcover _ (mem_iUnion.2 ⟨i, u, rfl⟩)
    obtain ⟨D, hD, -, hd, hpos⟩ := hγd a s hs
    obtain ⟨r, hr, hv⟩ := hrun a i u s hs e.symm
    rw [hd.deriv] at hv
    have hl : HasDerivAt (fun x : ℝ => ((u, (x : ℂ)) : ℝ × ℂ)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h0 := ((hτ.smooth i).differentiable (by simp) (u, (0 : ℂ))).hasFDerivAt
    have h1 := h0.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hl' : HasDerivAt (fun x : ℝ => ((s, (x : ℂ)) : ℝ × ℂ)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h2 := hD.comp_hasDerivAt_of_eq 0 hl' (by simp)
    have hev : (τ i ∘ fun x : ℝ => (u, (x : ℂ))) =ᶠ[𝓝 0]
        ((fun p : ℝ × ℂ => point L L' dir place B a p.1 p.2) ∘ fun x : ℝ => (s, (x : ℂ))) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
      simp only [Function.comp_apply]
      rw [hspec i u a s hs e.symm, hqid]
      simpa using (mem_ball_zero_iff.1 hx).le
    have hvec : tubeVector τ i u = D (0, 1) := h1.unique (h2.congr_of_eventuallyEq hev)
    rw [hvec, PiLp.inner_apply, Fin.sum_univ_three]
    simp [blackboardField, hv]
    have hsgn : 0 < dirSign (pointForward dir a) * r := by
      cases hf : pointForward dir a <;> simp [hf, dirSign] at hr ⊢ <;> linarith
    have hprod := mul_pos hsgn hpos
    linear_combination hprod + r * (D (1, 0) 0 * D (0, 1) 1 - D (1, 0) 1 * D (0, 1) 0) *
      dirSign_mul_self (pointForward dir a)
  have hKs : ∀ i t, deriv (K.shadow i) t ≠ 0 := fun i t h0 => by
    rw [K.deriv_shadow] at h0
    have := hside i t
    rw [PiLp.inner_apply, Fin.sum_univ_three] at this
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
    simp [blackboardField, h0.1, h0.2] at this
  have hfr : K.HasTubeFramings τ (K.blackboard hKs).framingNumber := by
    refine hasTubeFramings_of_hasPushOffLinking hτ fun i => ?_
    have := SpatialFramedLink.hasPushOffLinking_framingNumber
      ⟨K, tubeVector τ, hτ.isFraming_tubeVector⟩ i
    rwa [SpatialFramedLink.framingNumber_eq_of_areFramingsHomotopic (G := K)
      (w := fun i => blackboardField (K.curve i)) (hw := (K.blackboard hKs).isFraming)
      (areFramingsHomotopic_of_segment (hτ.isFraming_tubeVector i)
        ((K.blackboard hKs).isFraming i) fun s hs t c e => ?_)] at this
    have hb := congrArg (fun x => ⟪x, blackboardField (K.curve i) t⟫) e
    have horth : ⟪deriv (K.curve i) t, blackboardField (K.curve i) t⟫ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [blackboardField]
      ring
    simp only [inner_add_left, real_inner_smul_left, horth, mul_zero] at hb
    have hpos := hside i t
    have hn : 0 < ⟪blackboardField (K.curve i) t, blackboardField (K.curve i) t⟫ :=
      real_inner_self_pos.2 fun h0 => by simp [h0] at hpos
    change (1 - s) * _ + s * ⟪blackboardField (K.curve i) t, _⟫ = 0 at hb
    rcases hs.1.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hpos.le, mul_pos h0 hn]
  refine ⟨K, τ, ring, comp, hK, hring, ⟨hτ, hinj, fun c b e he => ?_, hnotMem,
    fun x m s hs e he => ?_, fun ξ a s hs e he => ?_, fun j hj b e he => ?_⟩, hKs, hfr⟩
  · set u := Complex.arg b / (2 * π) with hu
    show τ (ring c) (u, e) = _
    rw [hspec (ring c) u (.inr (.inl c)) u trivial (by rw [hring]; exact hμ0 c u), hqid e he]
    show ringPoint L' _ u e = _
    rw [ringPoint, show unitPoint u = (b : ℂ) by
      rw [unitPoint, hu, mul_div_cancel₀ _ (by positivity), Circle.exp_arg]]
  · obtain ⟨u, hu⟩ := hcomp (x, m) ⟨s, hs, rfl⟩
    exact ⟨(tubeCover (u, e)).1, hon (.inl (x, m)) s hs _ u hu e he⟩
  · obtain ⟨u, hu⟩ := hblock (ξ, a) s hs
    exact ⟨(tubeCover (u, e)).1, hon (.inr (.inr (ξ, a))) s hs _ u hu e he⟩
  · set u := Complex.arg b / (2 * π) with hu
    obtain ⟨p, s, hs, hp⟩ := hcover _ (mem_iUnion.2 ⟨j, u, rfl⟩)
    have hτu : onSolidTorus (τ j) (b, e) = point L L' dir place B p s e := by
      show τ j (u, e) = _
      rw [hspec j u p s hs hp.symm, hqid e he]
    rcases p with ⟨x, m⟩ | c | ⟨ξ, a⟩
    · obtain ⟨v, hv⟩ := hcomp (x, m) ⟨s, hs, rfl⟩
      exact .inl ⟨x, m, (K.eq_imp _ _ _ _ (hv.trans hp)).1, s, hs, hτu⟩
    · refine absurd ⟨c, ((K.eq_imp (ring c) j s u ?_).1)⟩ hj
      rw [hring]
      exact (hμ0 c s).trans hp
    · obtain ⟨v, hv⟩ := hblock (ξ, a) s hs
      exact .inr ⟨ξ, a, (K.eq_imp _ _ _ _ (hv.trans hp)).1, s, hs, hτu⟩

end Canon.CraneYetter

end
