import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.Word

/-!
# The satellite of a torus pattern word as a cable pattern

The torus word is the row repeated, so its closed motion is that of the row run faster, and the row
deforms to the motion round the circle. So the satellite word by a torus word runs as the pattern
`exp (2 π i p t)` in the coordinates along the closed companion.

## Main results

* `Canon.CableFormula.isPatternModel_torusSatellite`: the satellite word is a cable.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Real Topology
open Real (smoothTransition)

namespace Canon

namespace BraidWord

open BraidGroup StrandSystem

variable {n : ℕ} (v : BraidWord n)

/-- The track of a power of a word repeats the track of the word. -/
lemma track_replicate_point (hv : (0 : ℝ) < v.length) :
    ∀ (p : ℕ) (i : Fin n) (s : ℝ), 0 ≤ s → s ≤ p * v.length →
      (track (List.replicate p v).flatten).point i s =
        ((track v).close v.length le_rfl hv).point i (s / v.length) ∧
      (track (List.replicate p v).flatten).perm = (track v).perm ^ p
  | 0, i, s, h0, h1 => by
    obtain rfl : s = 0 := le_antisymm (by simpa using h1) h0
    refine ⟨?_, by simp [track]⟩
    simp [track, Track.close, repeatPoint, strandX, strandY, strandX_above, strandY_above]
  | p + 1, i, s, h0, h1 => by
    set P := (track v).close v.length le_rfl hv
    have hperm : (track (List.replicate (p + 1) v).flatten).perm = (track v).perm ^ (p + 1) := by
      rw [List.replicate_succ, List.flatten_cons, track_append_perm, pow_succ,
        (track_replicate_point hv p i 0 le_rfl (by positivity)).2]
    refine ⟨?_, hperm⟩
    rw [List.replicate_succ, List.flatten_cons, track_append_point]
    rcases le_or_gt s v.length with h | h
    · refine ((track v).appendAt_point_of_le _ le_rfl h i).trans ?_
      rcases h.eq_or_lt with e | e
      · rw [e, div_self hv.ne', show P.point i 1 = P.point (P.perm i) 0 by
          rw [← P.point_add_one, zero_add],
          (track v).after _ _ (show (v.length : ℝ) ≤ _ from le_rfl)]
        simp [repeatPoint, (track v).before, P, Track.close]
      · have e1 : ⌊s / (v.length : ℝ)⌋ = 0 := Int.floor_eq_iff.2
          ⟨by simp; positivity, by simpa using (div_lt_one hv).2 e⟩
        simp [repeatPoint, Int.fract, e1, hv.ne', P, Track.close]
    · refine ((track v).appendAt_point_of_ge _ le_rfl h.le i).trans ?_
      rw [show (track v).len = (v.length : ℝ) from rfl,
        (track_replicate_point hv p _ (s - v.length) (by linarith)
          (by push_cast at h1; linarith)).1]
      show P.point (P.perm i) _ = _
      rw [← P.point_add_one, sub_div, div_self hv.ne', sub_add_cancel]

/-- The closed power of a word runs as the closed word, faster. -/
lemma close_replicate_point (hv : (0 : ℝ) < v.length) {p : ℕ} (hp : 0 < p) {L : ℝ}
    (hL : L = p * v.length) (hle : (track (List.replicate p v).flatten).len ≤ L) (hL₀ : 0 < L)
    (i : Fin n) (t : ℝ) :
    ((track (List.replicate p v).flatten).close L hle hL₀).point i t =
      ((track v).close v.length le_rfl hv).point i (p * t) := by
  subst hL
  set P := (track v).close v.length le_rfl hv
  have hf0 := Int.fract_nonneg t
  have hf1 := (Int.fract_lt_one t).le
  simp only [Track.close, repeatPoint]
  rw [(track_replicate_point v hv p _ (Int.fract t * (p * v.length))
    (by positivity) (mul_le_of_le_one_left (by positivity) hf1)).1,
    (track_replicate_point v hv p i 0 le_rfl (by positivity)).2, ← zpow_natCast (track v).perm,
    ← zpow_mul]
  show P.point ((P.perm ^ ((p : ℤ) * ⌊t⌋)) i) _ = _
  rw [← P.point_add_intCast]
  congr 1
  simp only [Int.fract]
  push_cast
  field_simp
  ring

end BraidWord

namespace CableFormula

open BraidGroup BraidWord StrandSystem SatelliteClosure

variable {q : ℕ}

/-- The torus word is the row repeated. -/
lemma toWord_torusLetters : ∀ p : ℕ,
    toWord q (torusLetters q p) = (List.replicate p (rowWord q)).flatten
  | 0 => by simp [torusLetters, toWord]
  | p + 1 => by
    rw [torusLetters_succ, toWord_append, toWord_torusLetters p, List.replicate_succ,
      List.flatten_cons]

variable (hq : 2 ≤ q) {p : ℕ} (hp : Nat.Coprime p q)

include hq hp in
lemma pos_of_coprime : 0 < p := Nat.pos_of_ne_zero fun h => by
  subst h
  simp at hp
  omega

include hq hp in
lemma minimalPeriod_torusWord :
    minimalPeriod (track (toWord q (torusLetters q p))).perm (lastPos hq) = q := by
  have hl : (0 : ℝ) < (rowWord q).length := by rw [length_rowWord]; exact rowPeriod_pos hq
  rw [toWord_torusLetters,
    (track_replicate_point (rowWord q) hl p (lastPos hq) 0 le_rfl (by positivity)).2]
  set σ := (track (rowWord q)).perm
  have hσ : minimalPeriod σ (lastPos hq) = q := minimalPeriod_rowSystem hq
  refine le_antisymm (minimalPeriod_le_card.trans_eq (Fintype.card_fin q)) ?_
  set k := minimalPeriod (⇑(σ ^ p)) (lastPos hq)
  have hk0 : 0 < k :=
    minimalPeriod_pos_of_mem_periodicPts ((σ ^ p).injective.mem_periodicPts _)
  have hk : IsPeriodicPt σ (p * k) (lastPos hq) := by
    rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, pow_mul, ← Equiv.Perm.iterate_eq_pow]
    exact iterate_minimalPeriod
  have hd := hk.minimalPeriod_dvd
  rw [hσ] at hd
  exact Nat.le_of_dvd hk0 ((Nat.Coprime.symm hp).dvd_of_dvd_mul_left hd)

include hq hp in
/-- The satellite word by a torus word runs as a cable pattern along the closed companion. -/
theorem isPatternModel_torusSatellite {n : ℕ} (w : BraidWord n)
    (hw : w.closureDiagram.IsKnotDiagram) (hn : 0 < n) :
    IsPatternModel ((closedSystem w).frameAlong ⟨0, hn⟩) q
      (circlePattern p)
      (closedLink (toWord (n * q) (satelliteLetters q (torusLetters q p) (natLetters w)))) := by
  have hp₀ := pos_of_coprime hq hp
  set u := toWord q (torusLetters q p) with hu
  have huper := minimalPeriod_torusWord hq hp
  have hsat := isPatternModel_satelliteWord u w hn huper
    (minimalPeriod_track_perm hw ⟨0, hn⟩)
  rw [hu, natLetters_toWord fun a ha => (mem_torusLetters ha).1, ← hu] at hsat
  set G := (closedSystem w).frameAlong ⟨0, hn⟩
  have hGf : ∀ v ∈ Icc (0 : ℝ) 1, IsFrameMap ((fun _ : ℝ => G) v) := fun _ _ =>
    isFrameMap_frameAlong _ (minimalPeriod_track_perm hw _)
  have hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.2.1 y.2.2 :=
    (isFrameMap_frameAlong _ (minimalPeriod_track_perm hw ⟨0, hn⟩)).contDiff.comp contDiff_snd
  have hq₀ : 0 < q := by omega
  have hl : (0 : ℝ) < (rowWord q).length := by rw [length_rowWord]; exact rowPeriod_pos hq
  have hst : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hS : ∀ v, smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨smoothTransition.nonneg v, smoothTransition.le_one v⟩
  -- the period shortened
  have hlen : (u.length : ℝ) = p * (rowWord q).length := by
    rw [hu, toWord_torusLetters]
    simp
  have hrow : ∀ t, (rowSystem hq).pattern (lastPos hq) (p * t) = Complex.equivRealProdCLM.symm
      (((track (rowWord q)).close (rowWord q).length le_rfl hl).point (lastPos hq)
        (p * ((q : ℝ) * t))) := fun t => by
    simp only [StrandSystem.pattern, rowSystem, length_rowWord]
    congr 2
    ring
  set L' : ℝ → ℝ := fun v => smoothTransition v + (u.length : ℝ)
  have hu₀ : 0 < (u.length : ℝ) := by rw [hlen]; positivity
  have hL'u : ∀ v, (track u).len ≤ L' v := fun v =>
    le_add_of_nonneg_left (smoothTransition.nonneg v)
  have hL'₀ : ∀ v, 0 < L' v := fun v => hu₀.trans_le (hL'u v)
  let U : ℝ → StrandSystem q := fun v => (track u).close (L' v) (hL'u v) (hL'₀ v)
  have hUs : ContDiff ℝ ∞ fun y : ℝ × ℝ => (U y.1).pattern (lastPos hq) y.2 := by
    have h : ContDiff ℝ ∞ fun y : ℝ × ℝ => (U y.1).point (lastPos hq) y.2 := by
      simp only [U, Track.close]
      refine contDiff_repeatPoint (E := ℝ) (f := fun v i s => (track u).point i (s * L' v))
        (track u).perm (fun i => ((track u).contDiff i).comp ?_)
        (fun v i s hs => (track u).before_scale (hL'₀ v) i hs)
        (fun v i s hs => (track u).after_scale (hL'u v) (hL'₀ v) i hs) _
      simp only [L']
      fun_prop
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      (h.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
  have h₁ : IsPatternModel G q (fun t => (rowSystem hq).pattern (lastPos hq) (p * t))
      (closedLink (toWord (n * q) (satelliteLetters q (torusLetters q p) (natLetters w)))) := by
    have e0 : (U 0).pattern (lastPos hq) =
        fun t => (rowSystem hq).pattern (lastPos hq) (p * t) := funext fun t => by
      rw [hrow]
      simp only [StrandSystem.pattern, U]
      refine congrArg _ ?_
      have hL0 : L' 0 = p * (rowWord q).length := by simp [L', hlen, smoothTransition.zero]
      have := close_replicate_point (rowWord q) hl hp₀ hL0
        (by rw [← toWord_torusLetters]; exact hL'u 0) (hL'₀ 0) (lastPos hq) (q * t)
      simp only [hu, toWord_torusLetters]
      exact this
    have e1 : (U 1).pattern (lastPos hq) = (closedSystem u).pattern (lastPos hq) := by
      simp [U, L', closedSystem, smoothTransition.one, add_comm]
    rw [← e0]
    refine IsPatternModel.of_family (G := fun _ => G)
      (w := fun v => (U v).pattern (lastPos hq)) hG hUs hGf
      (fun v _ => isSeparatedPattern_pattern (U v) huper) hq₀ ?_
    rw [e1]
    exact hsat
  -- the row to the circle of its centre
  set a := ((q - 1 : ℕ) : ℝ) / q with ha
  obtain ⟨hc, -⟩ := rowCentre_spec hq
  have hpt : ContDiff ℝ ∞ fun y : ℝ × ℝ => (p : ℝ) * y.2 := contDiff_const.mul contDiff_snd
  have h₂ : IsPatternModel G q (fun t => moebiusPattern (rowCentre q) (a / 2) (p * t))
      (closedLink (toWord (n * q) (satelliteLetters q (torusLetters q p) (natLetters w)))) := by
    set f : ℝ → ℝ → ℂ := fun v t =>
      smoothTransition v • (rowSystem hq).pattern (lastPos hq) (p * t) +
        (1 - smoothTransition v) • moebiusPattern (rowCentre q) (a / 2) (p * t)
    have e0 : f 0 = fun t => moebiusPattern (rowCentre q) (a / 2) (p * t) := by
      simp [f, smoothTransition.zero]
    have e1 : f 1 = fun t => (rowSystem hq).pattern (lastPos hq) (p * t) := by
      simp [f, smoothTransition.one]
    have hfs : ContDiff ℝ ∞ fun y : ℝ × ℝ => f y.1 y.2 := by
      refine ((hst.comp contDiff_fst).smul (((rowSystem hq).contDiff_pattern _).comp hpt)).add
        ((contDiff_const.sub (hst.comp contDiff_fst)).smul ?_)
      exact ContDiff.comp
        (g := fun y : ℝ × ℝ => moebiusPattern (rowCentre q) (a / 2) y.2)
        (f := fun y : ℝ × ℝ => (y.1, (p : ℝ) * y.2))
        (contDiff_moebiusPattern (c := fun _ => rowCentre q) (φ := fun _ => a / 2)
          contDiff_const contDiff_const fun _ => hc) (contDiff_fst.prodMk hpt)
    rw [← e0]
    refine IsPatternModel.of_family (G := fun _ => G) (w := f) hG hfs hGf (fun v _ => ?_)
      hq₀ (by rw [e1]; exact h₁)
    have := (isSeparatedPattern_rowFamily hq (u := 1 - smoothTransition v)
      ⟨sub_nonneg.2 (hS v).2, sub_le_self _ (hS v).1⟩).comp_mul hp
    simpa [f] using this
  -- the moved circle to the circle
  set f : ℝ → ℝ → ℂ := fun v t => moebiusPattern (smoothTransition v * rowCentre q)
    ((1 - smoothTransition v) / 4 + smoothTransition v * (a / 2)) (p * t)
  have hcv : ∀ v, |smoothTransition v * rowCentre q| < 1 := fun v => by
    rw [abs_mul, abs_of_nonneg (hS v).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hS v).2).trans_lt hc
  have e0 : f 0 = circlePattern p := funext fun t => by
    simp only [circlePattern]
    simp only [f, smoothTransition.zero, zero_mul, sub_zero, add_zero, moebiusPattern]
    push_cast
    rw [show 2 * (π : ℂ) * (p * t - 1 / 4) * Complex.I =
      2 * π * (p * t) * Complex.I + -(π / 2 * Complex.I) by ring, Complex.exp_add, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I]
    simp [Complex.inv_I]
    rw [← mul_assoc, mul_comm Complex.I, mul_assoc, Complex.I_mul_I]
    ring
  have e1 : f 1 = fun t => moebiusPattern (rowCentre q) (a / 2) (p * t) := by
    simp [f, smoothTransition.one]
  have hfs : ContDiff ℝ ∞ fun y : ℝ × ℝ => f y.1 y.2 :=
    ContDiff.comp
      (g := fun y : ℝ × ℝ => moebiusPattern (smoothTransition y.1 * rowCentre q)
        ((1 - smoothTransition y.1) / 4 + smoothTransition y.1 * (a / 2)) y.2)
      (f := fun y : ℝ × ℝ => (y.1, (p : ℝ) * y.2))
      (contDiff_moebiusPattern (c := fun v => smoothTransition v * rowCentre q)
        (φ := fun v => (1 - smoothTransition v) / 4 + smoothTransition v * (a / 2))
        (hst.mul contDiff_const)
        (((contDiff_const.sub hst).div_const 4).add (hst.mul contDiff_const)) hcv)
      (contDiff_fst.prodMk hpt)
  rw [← e0]
  exact IsPatternModel.of_family (G := fun _ => G) (w := f) hG hfs hGf
    (fun v _ => (isSeparatedPattern_moebiusPattern hq₀ (hcv v) _).comp_mul hp) hq₀
    (by rw [e1]; exact h₂)

end CableFormula

end Canon
