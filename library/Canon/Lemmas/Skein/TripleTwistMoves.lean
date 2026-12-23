/-
The moves of the three strips between the turn round the axis and the two twists of pairs.
-/
import Canon.Lemmas.Skein.TripleTwistPicture
import Canon.Lemmas.Skein.TripleTwistSplit

/-!
# The full twist of three strips: from the turn round the axis to two twists of pairs

In the computation of the full twist of three parallel strips `out`, `far`, `inn`, after the
pair `out`, `far` has been untwisted the strip `inn` still goes once round the axis of the
cylinder.  This file shows that the framed link with this picture has the same class in the
skein module as the framed link in which the pair `out`, `inn` is twisted about its midpoint
over one zone of heights and the pair `far`, `inn` about its midpoint over the next zone.

The isotopy has two parts, each a family of strip data of three strands
(`Skein.TripleTwist.IsTripleSetting.mk_eq_of_family`): the loop of `inn` round the axis is
split into a loop round `out` followed by a loop round `far`
(`Skein.TripleTwist.exists_loopSplit`), and then the centres of the two turns are moved from
`out` and `far` to the midpoints of the pairs (`Skein.TripleTwist.le_norm_shift`).  The band
angles play no role: they are interpolated linearly between the two ends
(`Skein.TripleTwist.IsTripleSetting.mk_eq_of_centres`).

## Main results

* `Skein.TripleTwist.IsTripleSetting.mk_eq_of_centres`: the framed links at the two ends of a
  family of centre lines, with any band angles of the same total turns, have the same class.
* `Skein.TripleTwist.IsTripleSetting.mk_axis_eq_mk_pair`: the turn of `inn` round the axis and
  the two twists of pairs give the same class.
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TripleTwist

open StripTube

variable {s a δ : ℝ}

/-- **The loop split as strip data.**  A centre line of `inn` which is static outside the
heights `(-a, a)`, keeps the distance `s` from `out` and from `far` and stays in the disc of
radius `14 s` gives, with the static strips `out` and `far`, strip data of three strands. -/
theorem isTripleData_loop (hs : 0 < s) (haδ : a < δ) {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hγe : ∀ y, y ∉ Ioo (-a) a → γ y = innPos s)
    (hγb : ∀ y, s ≤ ‖γ y - outPos s‖ ∧ s ≤ ‖γ y - farPos s‖ ∧ ‖γ y‖ ≤ 14 * s) :
    IsTripleData s δ ![fun _ => outPos s, fun _ => farPos s, γ] fun _ _ => 0 := by
  refine ⟨fun k => ?_, fun _ => contDiff_const, fun k y hy => ⟨?_, by simp⟩, fun k y => ?_,
    forall_le_norm_sub_of (fun y => ?_) (fun y => ?_) fun y => ?_⟩
  · fin_cases k
    · exact contDiff_const
    · exact contDiff_const
    · exact hγ
  · fin_cases k
    · rfl
    · rfl
    · exact hγe y fun hy' => hy ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  · fin_cases k
    · exact (norm_outPos hs.le).le.trans (by linarith)
    · exact (norm_farPos hs.le).le.trans (by linarith)
    · exact (hγb y).2.2.trans (by linarith)
  · exact le_trans (by linarith) (norm_outPos_sub_farPos hs.le).ge
  · rw [norm_sub_rev]
    exact (hγb y).1
  · rw [norm_sub_rev]
    exact (hγb y).2.1

/-- **The centre shift as strip data.**  While the centres of the turns of the two zones are
moved from `out` and `far` to the midpoints of the pairs, the three centre lines are strip data
of three strands. -/
theorem isTripleData_shift (hs : 0 < s) (ha : 0 < a) (haδ : a < δ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsTripleData s δ ![shiftOut s a u, shiftFar s a u, shiftInn s a u] fun _ _ => 0 := by
  have hsm : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun y => f (u, y) := fun hf =>
    hf.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun k => ?_, fun _ => contDiff_const, fun k y hy => ⟨?_, by simp⟩, fun k y => ?_,
    forall_le_norm_sub_of (fun y => ?_) (fun y => ?_) fun y => ?_⟩
  · fin_cases k
    · exact hsm (contDiff_shiftOut s a)
    · exact hsm (contDiff_shiftFar s a)
    · exact hsm (contDiff_shiftInn s a)
  · have hy' : 5 * a / 8 ≤ |y| := by
      rcases le_or_gt (-δ) y with h1 | h1
      · have h2 : δ < y := not_le.1 fun h2 => hy ⟨h1, h2⟩
        rw [abs_of_pos (by linarith)]
        linarith
      · rw [abs_of_neg (by linarith)]
        linarith
    obtain ⟨k1, k2, k3⟩ := shift_of_le_abs (s := s) (u := u) ha hy'
    fin_cases k
    · exact k1
    · exact k2
    · exact k3
  · obtain ⟨k1, k2, k3⟩ := norm_shift_le hs ha hu.1 hu.2 y
    fin_cases k
    · exact k1.trans (by linarith)
    · exact k2.trans (by linarith)
    · exact k3.trans (by linarith)
  · exact (le_norm_shift hs ha hu.1 hu.2 y).1
  · exact (le_norm_shift hs ha hu.1 hu.2 y).2.1
  · exact (le_norm_shift hs ha hu.1 hu.2 y).2.2

/-- The band angles of the picture with `inn` round the axis and of the picture with the two
pairs twisted in turn are the same multiples of `2π` outside the heights `[-δ, δ]`. -/
theorem exists_axisAngle_pairAngle_eq (ha : 0 < a) (haδ : a < δ) (k : Fin 3) {y : ℝ}
    (hy : y ∉ Icc (-δ) δ) :
    ∃ m : ℤ, axisAngle a δ ![0, 0, 1] (fun _ => 1) k y = m * (2 * Real.pi) ∧
      pairAngle a 1 1 (angA a) (angB a) k y = m * (2 * Real.pi) := by
  rcases lt_or_ge y (-δ) with h | h
  · refine ⟨0, ?_, ?_⟩
    · simp [axisAngle, Surface.twistAngle_of_le ha (by linarith : y ≤ -a),
        angBot_of_le haδ (by linarith : y ≤ -((3 * a + 5 * δ) / 8))]
    · have h1 : bumpA a y = 0 := bumpA_of_le ha (by linarith)
      have h2 : bumpB a y = 0 := bumpB_of_le ha (by linarith)
      have h3 : angA a y = 0 := angA_of_le ha (by linarith)
      have h4 : angB a y = 0 := angB_of_le ha (by linarith)
      fin_cases k <;> simp [pairAngle, h1, h2, h3, h4]
  · have h' : δ < y := not_le.1 fun h2 => hy ⟨h, h2⟩
    have h0 : Surface.twistAngle a y = 2 * Real.pi := Surface.twistAngle_of_ge ha (by linarith)
    have h5 : angBot a δ y = 2 * Real.pi := angBot_of_ge haδ (by linarith)
    have h1 : bumpA a y = 0 := bumpA_of_ge ha (by linarith)
    have h2 : bumpB a y = 0 := bumpB_of_ge ha (by linarith)
    have h3 : angA a y = 2 * Real.pi := angA_of_ge ha (by linarith)
    have h4 : angB a y = 2 * Real.pi := angB_of_ge ha (by linarith)
    fin_cases k
    · exact ⟨1, by simp [axisAngle, h5], by simp [pairAngle, h1, h3]⟩
    · exact ⟨1, by simp [axisAngle, h5], by simp [pairAngle, h2, h4]⟩
    · exact ⟨2, by simp [axisAngle, h0, h5]; ring, by simp [pairAngle, h1, h2, h3, h4]; ring⟩

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {O : Set U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} {w : ℝ}

namespace IsTripleSetting

/-- **The isotopy of a family of centre lines.**  Let centre lines `q u` depend smoothly on `u`
and be, with flat bands, strip data of three strands for every `u` in `[0, 1]`, and let `φa`,
`φb` be smooth band angles which outside the heights `[-δ, δ]` are the same multiples of `2π`.
Then the framed links of `(q 0, φa)` and of `(q 1, φb)` have the same class in the skein
module: the band angles are interpolated along the family. -/
theorem mk_eq_of_centres (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R]
    (A : Rˣ) {q : ℝ → Fin 3 → ℝ → ℂ} (hq : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => q p.1 k p.2)
    (hD : ∀ u ∈ Icc (0 : ℝ) 1, IsTripleData s δ (q u) fun _ _ => 0)
    {φa φb : Fin 3 → ℝ → ℝ} (hφa : ∀ k, ContDiff ℝ ∞ (φa k)) (hφb : ∀ k, ContDiff ℝ ∞ (φb k))
    (hends : ∀ k y, y ∉ Icc (-δ) δ →
      ∃ m : ℤ, φa k y = m * (2 * Real.pi) ∧ φb k y = m * (2 * Real.pi))
    {L₀ L₁ : FramedLink (𝓡 3) U} (h0 : (L₀ : Set U) = O ∪ c '' triPic w δ (q 0) φa)
    (h1 : (L₁ : Set U) = O ∪ c '' triPic w δ (q 1) φb) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L₀ =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L₁ := by
  refine hS.mk_eq_of_family R A (q := q) (φ := fun u k y => (1 - u) * φa k y + u * φb k y) hq
    (fun k => ?_) (fun u hu => ?_) ?_ ?_
  · exact ((contDiff_const.sub contDiff_fst).mul ((hφa k).comp contDiff_snd)).add
      (contDiff_fst.mul ((hφb k).comp contDiff_snd))
  · refine ⟨(hD u hu).contDiff_pos, fun k => (contDiff_const.mul (hφa k)).add
      (contDiff_const.mul (hφb k)), fun k y hy => ⟨((hD u hu).ends k y hy).1, ?_⟩,
      (hD u hu).norm_le, (hD u hu).sep⟩
    obtain ⟨m, hm0, hm1⟩ := hends k y hy
    have e : (((1 - u) * φa k y + u * φb k y : ℝ) : ℂ) * I = (m : ℂ) * (2 * Real.pi * I) := by
      rw [hm0, hm1]
      push_cast
      ring
    rw [e]
    exact Complex.exp_int_mul_two_pi_mul_I m
  · rw [h0]
    simp
  · rw [h1]
    simp

/-- **From the turn of `inn` round the axis to the two twists of pairs.**  In the setting of
the full twist of three strands, the framed link in which `inn` goes once round the axis, past
the static pair `out`, `far`, each band making one full turn below the twist, and the framed
link in which the pair `out`, `inn` is twisted about its midpoint over the zone `A` and the
pair `far`, `inn` about its midpoint over the zone `B`, the bands tilted into the planes of the
pairs, have the same class in the skein module. -/
theorem mk_axis_eq_mk_pair (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R]
    (A : Rˣ) {a : ℝ} (ha : 0 < a) (haδ : a < δ) {L L' : FramedLink (𝓡 3) U}
    (hL : (L : Set U) = O ∪ c '' triPic w δ (axisPos s a ![0, 0, 1])
      (axisAngle a δ ![0, 0, 1] fun _ => 1))
    (hL' : (L' : Set U) = O ∪ c '' triPic w δ (pairPos s (angA a) (angB a))
      (pairAngle a 1 1 (angA a) (angB a))) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L' := by
  have hs := hS.s_pos
  obtain ⟨Γ, hΓ, hΓ0, hΓ1, hΓe, hΓb⟩ := exists_loopSplit hs ha
  have hDa := isTripleData_axis hs ha haδ (e := ![0, 0, 1])
    (by intro k; fin_cases k <;> simp) rfl fun _ => 1
  have hDb := isTripleData_pair hs ha haδ 1 1 (contDiff_angA a) (contDiff_angB a)
    (fun y hy => by
      rcases le_or_gt y (-a) with h | h
      · rw [angA_of_le ha (by linarith)]
        simp
      · rw [angA_of_ge ha (by linarith [not_lt.1 fun h2 => hy ⟨h, h2⟩])]
        push_cast
        exact Complex.exp_two_pi_mul_I)
    (fun y hy => by
      rcases le_or_gt y 0 with h | h
      · rw [angB_of_le ha (by linarith)]
        simp
      · rw [angB_of_ge ha (by linarith [not_lt.1 fun h2 => hy ⟨h, h2⟩])]
        push_cast
        exact Complex.exp_two_pi_mul_I)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the two families of centre lines
  set q₁ : ℝ → Fin 3 → ℝ → ℂ := fun u => ![fun _ => outPos s, fun _ => farPos s, fun y => Γ (u, y)]
    with hq₁
  set q₂ : ℝ → Fin 3 → ℝ → ℂ := fun u => ![shiftOut s a u, shiftFar s a u, shiftInn s a u]
    with hq₂
  have e0 : q₁ 0 = axisPos s a ![0, 0, 1] := by
    funext k y
    fin_cases k
    · simp [hq₁, axisPos]
    · simp [hq₁, axisPos]
    · simp [hq₁, axisPos, hΓ0]
  have e1 : q₁ 1 = q₂ 0 := by
    funext k y
    fin_cases k
    · exact (shiftOut_zero s a y).symm
    · exact (shiftFar_zero s a y).symm
    · exact (hΓ1 y).trans (shiftInn_zero s a y).symm
  have e2 : q₂ 1 = pairPos s (angA a) (angB a) := by
    funext k y
    fin_cases k
    · exact shiftOut_one s a y
    · exact shiftFar_one s a y
    · exact shiftInn_one s a y
  -- the framed link between: `inn` goes round `out` and then round `far`
  have hD0 := isTripleData_shift hs ha haδ h01
  obtain ⟨Lm, hLm⟩ := hS.exists_framedLink (q := q₂ 0) (φ := pairAngle a 1 1 (angA a) (angB a))
    ⟨hD0.contDiff_pos, hDb.contDiff_angle, fun k y hy => ⟨(hD0.ends k y hy).1,
      (hDb.ends k y hy).2⟩, hD0.norm_le, hD0.sep⟩
  have hq₁s : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => q₁ p.1 k p.2 := by
    intro k
    fin_cases k
    · exact contDiff_const
    · exact contDiff_const
    · exact hΓ
  have hq₂s : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => q₂ p.1 k p.2 := by
    intro k
    fin_cases k
    · exact contDiff_shiftOut s a
    · exact contDiff_shiftFar s a
    · exact contDiff_shiftInn s a
  have step₁ := hS.mk_eq_of_centres R A hq₁s
    (fun u _ => isTripleData_loop hs haδ (hΓ.comp (contDiff_const.prodMk contDiff_id))
      (hΓe u) (hΓb u)) hDa.contDiff_angle hDb.contDiff_angle
    (fun k y hy => exists_axisAngle_pairAngle_eq ha haδ k hy) (by rw [e0]; exact hL)
    (by rw [e1]; exact hLm)
  have step₂ := hS.mk_eq_of_centres R A hq₂s (fun u hu => isTripleData_shift hs ha haδ hu)
    hDb.contDiff_angle hDb.contDiff_angle
    (fun k y hy => by
      obtain ⟨m, -, hm⟩ := exists_axisAngle_pairAngle_eq ha haδ k hy
      exact ⟨m, hm, hm⟩) hLm (by rw [e2]; exact hL')
  exact step₁.trans step₂

end IsTripleSetting

end Skein.TripleTwist
