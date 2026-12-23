import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tracks and their closures

A track is a motion of `n` distinct points in a plane which starts and ends at the standard
positions on a line and is at rest outside an interval of time. Repeating it gives a strand system,
the closure of the track. Closures of tracks joined by a smooth family of tracks have isotopic
links, a track may be stretched in time, and two tracks run one after the other may be exchanged.

## Main definitions

* `Canon.StrandSystem.Track`: the tracks.
* `Canon.StrandSystem.Track.appendAt`: one track run after another from a given time.
* `Canon.StrandSystem.Track.close`: the strand system that repeats a track.

## Main results

* `Canon.StrandSystem.Track.isIsotopicMatching_close_of_family`: families of tracks.
* `Canon.StrandSystem.Track.isIsotopic_close`: the period of repetition does not matter.
* `Canon.StrandSystem.Track.isIsotopicMatching_close_rotate`: two tracks in a row may be exchanged.
* `Canon.StrandSystem.Track.isIsotopic_close_replace`: a family inside a row of three tracks.

The forms `isIsotopicMatching_…` say which component goes to which.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon.StrandSystem

variable {n : ℕ}

/-- The standard position of a point. -/
def base (p : Fin n) : ℝ × ℝ := ((p : ℝ) + 1, 0)

lemma base_injective : Injective (base (n := n)) := fun p q h => by
  simpa [base, Fin.val_inj] using congrArg Prod.fst h

/-- A motion of distinct points that starts and ends at the standard positions and moves only
during the time from `0` to `len`. -/
structure Track (n : ℕ) where
  /-- The final position of each point. -/
  perm : Equiv.Perm (Fin n)
  /-- A time after which nothing moves. -/
  len : ℝ
  /-- The position of each point at each time. -/
  point : Fin n → ℝ → ℝ × ℝ
  len_nonneg : 0 ≤ len
  contDiff : ∀ p, ContDiff ℝ ∞ (point p)
  injective : ∀ t, Injective fun p => point p t
  before : ∀ p t, t ≤ 0 → point p t = base p
  after : ∀ p t, len ≤ t → point p t = base (perm p)

/-- The periodic motion obtained by repeating a motion that takes one unit of time. -/
def repeatPoint (σ : Equiv.Perm (Fin n)) (f : Fin n → ℝ → ℝ × ℝ) (p : Fin n) (t : ℝ) : ℝ × ℝ :=
  f ((σ ^ ⌊t⌋) p) (Int.fract t)

lemma repeatPoint_add_one (σ : Equiv.Perm (Fin n)) (f : Fin n → ℝ → ℝ × ℝ) (p : Fin n) (t : ℝ) :
    repeatPoint σ f p (t + 1) = repeatPoint σ f (σ p) t := by
  simp [repeatPoint, zpow_add_one, Equiv.Perm.mul_apply]

/-- A repeated motion with a parameter is smooth if it rests outside the unit of time. -/
lemma contDiff_repeatPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Equiv.Perm (Fin n)) {f : E → Fin n → ℝ → ℝ × ℝ}
    (hf : ∀ p, ContDiff ℝ ∞ fun x : E × ℝ => f x.1 p x.2)
    (hb : ∀ e p t, t ≤ 0 → f e p t = base p) (ha : ∀ e p t, 1 ≤ t → f e p t = base (σ p))
    (p : Fin n) : ContDiff ℝ ∞ fun x : E × ℝ => repeatPoint σ (f x.1) p x.2 := by
  refine contDiff_iff_contDiffAt.2 fun ⟨e, t⟩ => ?_
  rcases eq_or_ne t (⌊t⌋ : ℝ) with ht | ht
  · set k := ⌊t⌋ with hk
    refine ContDiffAt.congr_of_eventuallyEq (f := fun x : E × ℝ =>
      f x.1 ((σ ^ (k - 1)) p) (x.2 - k + 1) + f x.1 ((σ ^ k) p) (x.2 - k) - base ((σ ^ k) p))
      ?_ ?_
    · exact ((((hf _).comp (by fun_prop : ContDiff ℝ ∞ fun x : E × ℝ => (x.1, x.2 - k + 1))).add
        ((hf _).comp (by fun_prop : ContDiff ℝ ∞ fun x : E × ℝ => (x.1, x.2 - k)))).sub
          contDiff_const).contDiffAt
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show (k : ℝ) - 1 < t by linarith) (show t < k + 1 by linarith))] with x hx
      have hσ : σ ((σ ^ (k - 1)) p) = (σ ^ k) p := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
      rcases lt_or_ge x.2 (k : ℝ) with h | h
      · have hfl : ⌊x.2⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hx.1], by
          push_cast; linarith⟩
        simp only [repeatPoint, hfl, Int.fract]
        rw [hb _ ((σ ^ k) p) _ (by linarith)]
        push_cast
        rw [add_sub_cancel_right, sub_add]
      · have hfl : ⌊x.2⌋ = k := Int.floor_eq_iff.2 ⟨h, hx.2⟩
        simp only [repeatPoint, hfl, Int.fract]
        rw [ha _ ((σ ^ (k - 1)) p) _ (by linarith), hσ, add_sub_cancel_left]
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun x : E × ℝ =>
      f x.1 ((σ ^ ⌊t⌋) p) (x.2 - ⌊t⌋)) ?_ ?_
    · exact ((hf _).comp (by fun_prop :
        ContDiff ℝ ∞ fun x : E × ℝ => (x.1, x.2 - ⌊t⌋))).contDiffAt
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (lt_of_le_of_ne (Int.floor_le t) (Ne.symm ht))
          (Int.lt_floor_add_one t))] with x hx
      simp [repeatPoint, Int.fract, Int.floor_eq_iff.2 ⟨le_of_lt hx.1, hx.2⟩]

namespace Track

variable (T S : Track n) {L a b : ℝ}

lemma before_scale (hL : 0 < L) (p : Fin n) {t : ℝ} (ht : t ≤ 0) :
    T.point p (t * L) = base p := T.before p _ (mul_nonpos_of_nonpos_of_nonneg ht hL.le)

lemma after_scale (hTL : T.len ≤ L) (hL : 0 < L) (p : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    T.point p (t * L) = base (T.perm p) :=
  T.after p _ (hTL.trans (le_mul_of_one_le_left hL.le ht))

/-- The strand system that repeats a track with period `L` of its time. -/
def close (L : ℝ) (hTL : T.len ≤ L) (hL : 0 < L) : StrandSystem n where
  perm := T.perm
  point := repeatPoint T.perm fun p t => T.point p (t * L)
  contDiff p :=
    (contDiff_repeatPoint (E := ℝ) T.perm (f := fun _ p t => T.point p (t * L))
      (fun p => (T.contDiff p).comp (by fun_prop)) (fun _ p _ h => T.before_scale hL p h)
      (fun _ p _ h => T.after_scale hTL hL p h) p).comp
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t))
  point_add_one := repeatPoint_add_one _ _
  injective _ := (T.injective _).comp (T.perm ^ _).injective

/-- The closure only depends on the motion. -/
lemma close_congr {T S : Track n} (hperm : T.perm = S.perm)
    (hpt : ∀ p t, T.point p t = S.point p t) {L : ℝ} (hTL : T.len ≤ L) (hSL : S.len ≤ L)
    (hL : 0 < L) : T.close L hTL hL = S.close L hSL hL := by
  simp only [close, hperm, hpt]

/-- Tracks joined by a family of motions in one unit of time have isotopic closures, the
component through each point kept. -/
theorem isIsotopicMatching_close_of_family {T S : Track n} {L L' : ℝ} {hTL : T.len ≤ L} {hL : 0 < L}
    {hSL : S.len ≤ L'} {hL' : 0 < L'} (H : ℝ → Fin n → ℝ → ℝ × ℝ)
    (hH : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, t ≤ 0 → H u p t = base p)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, 1 ≤ t → H u p t = base (T.perm p))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun p => H u p t)
    (h₀ : ∀ p t, H 0 p t = T.point p (t * L)) (h₁ : ∀ p t, H 1 p t = S.point p (t * L')) :
    (T.close L hTL hL).toLink.IsIsotopicMatching (S.close L' hSL hL').toLink
      (T.close L hTL hL).componentOf (S.close L' hSL hL').componentOf := by
  have hperm : S.perm = T.perm := Equiv.ext fun p => base_injective <| by
    rw [← S.after_scale hSL hL' p le_rfl, ← h₁, ha 1 (by simp) p 1 le_rfl]
  have hmem : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine StrandSystem.isIsotopicMatching_of_family
    (H := fun u => repeatPoint T.perm (H (Real.smoothTransition u)))
    (fun p => contDiff_repeatPoint T.perm (f := fun u => H (Real.smoothTransition u))
      (fun p => (hH p).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        contDiff_snd)) (fun u => hb _ (hmem u)) (fun u => ha _ (hmem u)) p)
    (fun _ _ => repeatPoint_add_one _ _)
    (fun u _ t => (hinj _ (hmem u) _).comp (T.perm ^ _).injective) (fun p t => ?_) (fun p t => ?_)
    hperm
  · simp [close, repeatPoint, h₀]
  · simp [close, repeatPoint, h₁, hperm]

/-- The period of repetition does not matter, nor does it move the components. -/
theorem isIsotopicMatching_close {L L' : ℝ} (hTL : T.len ≤ L) (hL : 0 < L) (hTL' : T.len ≤ L')
    (hL' : 0 < L') : (T.close L hTL hL).toLink.IsIsotopicMatching (T.close L' hTL' hL').toLink
      (T.close L hTL hL).componentOf (T.close L' hTL' hL').componentOf :=
  isIsotopicMatching_close_of_family (fun u p t => T.point p (t * ((1 - u) * L + u * L')))
    (fun p => (T.contDiff p).comp (by fun_prop))
    (fun u hu p t ht => T.before p _ <|
      mul_nonpos_of_nonpos_of_nonneg ht (by nlinarith [hu.1, hu.2]))
    (fun u hu p t ht => T.after p _ <| by
      have h₁ : T.len ≤ (1 - u) * L + u * L' := by nlinarith [hu.1, hu.2]
      exact h₁.trans (le_mul_of_one_le_left (T.len_nonneg.trans h₁) ht))
    (fun u _ t => T.injective _) (fun p t => by simp) (fun p t => by simp)

/-- The period of repetition does not matter. -/
theorem isIsotopic_close {L L' : ℝ} (hTL : T.len ≤ L) (hL : 0 < L) (hTL' : T.len ≤ L')
    (hL' : 0 < L') : (T.close L hTL hL).toLink.IsIsotopic (T.close L' hTL' hL').toLink :=
  (T.isIsotopicMatching_close hTL hL hTL' hL').isIsotopic

/-- The second track run after the first, starting at time `d`. -/
def appendAt (d : ℝ) (hd : T.len ≤ d) : Track n where
  perm := S.perm * T.perm
  len := d + S.len
  point p t := T.point p t + (S.point (T.perm p) (t - d) - base (T.perm p))
  len_nonneg := add_nonneg (T.len_nonneg.trans hd) S.len_nonneg
  contDiff p := (T.contDiff p).add (((S.contDiff _).comp (by fun_prop)).sub contDiff_const)
  injective t p q h := by
    simp only at h
    rcases le_or_gt t d with ht | ht
    · simp only [S.before _ _ (sub_nonpos.2 ht), sub_self, add_zero] at h
      exact T.injective t h
    · simp only [T.after _ _ (hd.trans ht.le), add_sub_cancel] at h
      exact T.perm.injective (S.injective _ h)
  before p t ht := by
    simp [T.before p t ht, S.before _ (t - d) (by linarith [T.len_nonneg])]
  after p t ht := by
    simp [T.after p t (by linarith [S.len_nonneg]), S.after _ (t - d) (by linarith)]

lemma appendAt_point_of_le {d t : ℝ} (hd : T.len ≤ d) (ht : t ≤ d) (p : Fin n) :
    (T.appendAt S d hd).point p t = T.point p t := by
  simp [appendAt, S.before _ _ (sub_nonpos.2 ht)]

lemma appendAt_point_of_ge {d t : ℝ} (hd : T.len ≤ d) (ht : d ≤ t) (p : Fin n) :
    (T.appendAt S d hd).point p t = S.point (T.perm p) (t - d) := by
  simp [appendAt, T.after _ _ (hd.trans ht)]

/-- Two tracks in a row may change places: the component through a point goes to the component
through the place where the first track leaves the point. -/
theorem isIsotopicMatching_close_rotate (ha : T.len ≤ a) (hb : S.len ≤ b) (hab : 0 < a + b) :
    ((T.appendAt S a ha).close (a + b) (add_le_add le_rfl hb) hab).toLink.IsIsotopicMatching
      ((S.appendAt T b hb).close (a + b) (by show b + T.len ≤ a + b; linarith) hab).toLink
      (((T.appendAt S a ha).close (a + b) (add_le_add le_rfl hb) hab).componentOf ∘ T.perm.symm)
      ((S.appendAt T b hb).close (a + b) (by show b + T.len ≤ a + b; linarith)
        hab).componentOf := by
  set P := (T.appendAt S a ha).close (a + b) (add_le_add le_rfl hb) hab
  have ha₀ := T.len_nonneg.trans ha
  have hb₀ := S.len_nonneg.trans hb
  have h0 : 0 ≤ a / (a + b) := div_nonneg ha₀ hab.le
  have h1 : a / (a + b) ≤ 1 := (div_le_one hab).2 (by linarith)
  have hmul : a / (a + b) * (a + b) = a := div_mul_cancel₀ _ hab.ne'
  refine ((P.isIsotopicMatching_shift (a / (a + b))).comp T.perm.symm).trans
    (isIsotopicMatching_relabel _ _ T.perm.symm fun p t => ?_)
  show repeatPoint (T.perm * S.perm)
      (fun q s => (S.appendAt T b hb).point q (s * (a + b))) p t =
    repeatPoint (S.perm * T.perm)
      (fun q s => (T.appendAt S a ha).point q (s * (a + b))) (T.perm⁻¹ p) (t + a / (a + b))
  have hsc : ∀ (k : ℤ) (q : Fin n),
      T.perm (((S.perm * T.perm) ^ k) (T.perm⁻¹ q)) = ((T.perm * S.perm) ^ k) q := by
    intro k q
    have h : SemiconjBy T.perm (S.perm * T.perm) (T.perm * S.perm) := (mul_assoc _ _ _).symm
    simpa [Equiv.Perm.mul_apply] using
      congrArg (fun f : Equiv.Perm (Fin n) => f (T.perm⁻¹ q)) (h.zpow_right k).eq
  have ht₀ := Int.fract_nonneg t
  have ht₁ := Int.fract_lt_one t
  rcases lt_or_ge (Int.fract t + a / (a + b)) 1 with h | h
  · have hfl : ⌊t + a / (a + b)⌋ = ⌊t⌋ := Int.floor_eq_iff.2
      ⟨by linarith [Int.floor_le t], by rw [Int.fract] at h; linarith⟩
    simp only [repeatPoint, Int.fract, hfl] at *
    have hle : (t - ⌊t⌋) * (a + b) ≤ b := by nlinarith
    rw [S.appendAt_point_of_le T hb hle,
      T.appendAt_point_of_ge S ha (by nlinarith), hsc]
    congr 1
    nlinarith
  · have hfl : ⌊t + a / (a + b)⌋ = ⌊t⌋ + 1 := Int.floor_eq_iff.2
      ⟨by rw [Int.fract] at h; push_cast; linarith,
        by push_cast; linarith [Int.lt_floor_add_one t]⟩
    simp only [repeatPoint, Int.fract, hfl] at *
    have hge : b ≤ (t - ⌊t⌋) * (a + b) := by nlinarith
    rw [S.appendAt_point_of_ge T hb hge,
      T.appendAt_point_of_le S ha (by push_cast; nlinarith)]
    congr 1
    · have hSc : ((S.perm * T.perm) ^ ⌊t⌋) (S.perm p) = S.perm (((T.perm * S.perm) ^ ⌊t⌋) p) :=
        congrArg (fun f : Equiv.Perm (Fin n) => f p)
          (SemiconjBy.zpow_right (mul_assoc S.perm T.perm S.perm).symm ⌊t⌋).eq.symm
      simp [zpow_add_one, Equiv.Perm.mul_apply, hSc, ← hsc]
    · push_cast; nlinarith

/-- A family of tracks in the middle of a row of three gives isotopic closures, the component
through each point kept; the last track may move along with it. -/
theorem isIsotopicMatching_close_replace {U U' : Track n} {e e' M M' : ℝ} (hTa : T.len ≤ a)
    (hUe : U.len ≤ e) (hUe' : U'.len ≤ e')
    (hM : a + e + S.len ≤ M) (hM₀ : 0 < M) (hM' : a + e' + S.len ≤ M') (hM₀' : 0 < M')
    (hperm : U'.perm = U.perm) (H : ℝ → Fin n → ℝ → ℝ × ℝ)
    (hH : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, t ≤ 0 → H u p t = base p)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, (1 - u) * e + u * e' ≤ t → H u p t = base (U.perm p))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun p => H u p t)
    (h₀ : ∀ p t, H 0 p t = U.point p t) (h₁ : ∀ p t, H 1 p t = U'.point p t) :
    (((T.appendAt U a hTa).appendAt S (a + e) (add_le_add le_rfl hUe)).close M hM
      hM₀).toLink.IsIsotopicMatching
      (((T.appendAt U' a hTa).appendAt S (a + e')
          (add_le_add le_rfl hUe')).close M' hM' hM₀').toLink
      (((T.appendAt U a hTa).appendAt S (a + e) (add_le_add le_rfl hUe)).close M hM hM₀).componentOf
      (((T.appendAt U' a hTa).appendAt S (a + e') (add_le_add le_rfl hUe')).close M' hM'
        hM₀').componentOf := by
  have ha₀ := T.len_nonneg.trans hTa
  have he₀ := U.len_nonneg.trans hUe
  have he₀' := U'.len_nonneg.trans hUe'
  refine isIsotopicMatching_close_of_family
    (fun u p t => T.point p (t * ((1 - u) * M + u * M')) +
      (H u (T.perm p) (t * ((1 - u) * M + u * M') - a) - base (T.perm p)) +
        (S.point (U.perm (T.perm p)) (t * ((1 - u) * M + u * M') - (a + ((1 - u) * e + u * e'))) -
          base (U.perm (T.perm p))))
    (fun p => (((T.contDiff p).comp (by fun_prop)).add (((hH _).comp (by fun_prop : ContDiff ℝ ∞
      fun x : ℝ × ℝ => (x.1, x.2 * ((1 - x.1) * M + x.1 * M') - a))).sub contDiff_const)).add
        (((S.contDiff _).comp (by fun_prop)).sub contDiff_const))
    (fun u hu p t ht => ?_) (fun u hu p t ht => ?_) (fun u hu t p q h => ?_)
    (fun p t => ?_) (fun p t => ?_)
  · have hs : t * ((1 - u) * M + u * M') ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ht (by nlinarith [hu.1, hu.2])
    have : 0 ≤ (1 - u) * e + u * e' := by nlinarith [hu.1, hu.2]
    simp [T.before _ _ hs, hb u hu _ _ (by linarith : t * ((1 - u) * M + u * M') - a ≤ 0),
      S.before _ _ (by linarith : t * ((1 - u) * M + u * M') - (a + ((1 - u) * e + u * e')) ≤ 0)]
  · have hs : a + ((1 - u) * e + u * e') + S.len ≤ t * ((1 - u) * M + u * M') := by
      have h₁ : a + ((1 - u) * e + u * e') + S.len ≤ (1 - u) * M + u * M' := by
        nlinarith [hu.1, hu.2]
      exact h₁.trans (le_mul_of_one_le_left (by nlinarith [hu.1, hu.2]) ht)
    have : 0 ≤ (1 - u) * e + u * e' := by nlinarith [hu.1, hu.2]
    simp [T.after p _ (by linarith [S.len_nonneg] : T.len ≤ t * ((1 - u) * M + u * M')),
      ha u hu _ _ (by linarith [S.len_nonneg] :
        (1 - u) * e + u * e' ≤ t * ((1 - u) * M + u * M') - a),
      S.after _ _ (by linarith : S.len ≤
        t * ((1 - u) * M + u * M') - (a + ((1 - u) * e + u * e'))), appendAt]
  · have hd : 0 ≤ (1 - u) * e + u * e' := by nlinarith [hu.1, hu.2]
    simp only at h
    generalize t * ((1 - u) * M + u * M') = s at h
    rcases le_or_gt s a with hs | hs
    · have hS : ∀ r, S.point r (s - (a + ((1 - u) * e + u * e'))) = base r :=
        fun r => S.before r _ (by linarith)
      simp only [hb u hu _ (s - a) (by linarith), hS, sub_self, add_zero] at h
      exact T.injective s h
    simp only [T.after _ s (by linarith), add_sub_cancel] at h
    rcases le_or_gt s (a + ((1 - u) * e + u * e')) with hs' | hs'
    · simp only [S.before _ _ (sub_nonpos.2 hs'), sub_self, add_zero] at h
      exact T.perm.injective (hinj u hu _ h)
    · simp only [ha u hu _ (s - a) (by linarith), add_sub_cancel] at h
      exact T.perm.injective (U.perm.injective (S.injective _ h))
  · simp [appendAt, h₀]
  · simp [appendAt, h₁, hperm]

/-- A family of tracks in the middle of a row of three gives isotopic closures; the last track may
move along with it. -/
theorem isIsotopic_close_replace {U U' : Track n} {e e' M M' : ℝ} (hTa : T.len ≤ a)
    (hUe : U.len ≤ e) (hUe' : U'.len ≤ e')
    (hM : a + e + S.len ≤ M) (hM₀ : 0 < M) (hM' : a + e' + S.len ≤ M') (hM₀' : 0 < M')
    (hperm : U'.perm = U.perm) (H : ℝ → Fin n → ℝ → ℝ × ℝ)
    (hH : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, t ≤ 0 → H u p t = base p)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, (1 - u) * e + u * e' ≤ t → H u p t = base (U.perm p))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun p => H u p t)
    (h₀ : ∀ p t, H 0 p t = U.point p t) (h₁ : ∀ p t, H 1 p t = U'.point p t) :
    (((T.appendAt U a hTa).appendAt S (a + e)
        (add_le_add le_rfl hUe)).close M hM hM₀).toLink.IsIsotopic
      (((T.appendAt U' a hTa).appendAt S (a + e')
          (add_le_add le_rfl hUe')).close M' hM' hM₀').toLink :=
  (T.isIsotopicMatching_close_replace S hTa hUe hUe' hM hM₀ hM' hM₀' hperm H hH hb ha hinj h₀
    h₁).isIsotopic

end Track

end Canon.StrandSystem
