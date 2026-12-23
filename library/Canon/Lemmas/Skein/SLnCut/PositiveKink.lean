/-
A positive kink of a strand is a full positive twist of its framing.
-/
import Canon.Lemmas.Skein.SLnCut.Descent
import Canon.Lemmas.Skein.SLnCut.KinkCurve
import Canon.Lemmas.Skein.SLnCut.WallRelations

/-!
# Positive kinks and twists of the framing

One of the relations between `n`-webs gives the value of a positive kink with vertical framing.
`Skein.FramedWeb.interiorRelators` has instead the relation of a straight strand whose framing
makes a full positive turn.  Webs with such a kink and webs with such a turn in a coordinate ball
are isotopic, so the two relations are the same.

## Main definitions

* `Skein.WebPicture.positiveKink`: a positive kink.

## Main results

* `Skein.WebPicture.positiveKink_crossing`: the kink has one crossing, and it is positive.
* `Skein.FramedWeb.positiveKink_relation_iff`: an isotopy invariant of webs satisfies the relation
  of the kink exactly when it satisfies that of the twist.
* `Skein.StatedSLnSkein.mk_positiveKink`: the relation of the kink in the stated skein algebra.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Skein

open SLnCut

namespace WebPicture

/-- The path of a positive kink: along the first axis, once around a loop, and on along the axis.
For `b = 1` the loop runs counterclockwise and rises, for `b = -1` clockwise and falls. -/
def kinkPath (b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[kinkShift t - (1 - cos (kinkAngle t)), b * sin (kinkAngle t), b * (1 - cos (kinkAngle t))]

/-- A positive kink with upward vertical framing. -/
def positiveKink (b : ℝ) : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  framedPoints (spaceCurve (kinkPath b)) univ

/-- The kink is the strand with a loop and the vertical framing. -/
theorem positiveKink_eq_arcPicture (b : ℝ) :
    positiveKink b = arcPicture (kinkCurve b 1) (kinkFraming b 1) :=
  framedPoints_eq_arcPicture
    (fun t => by simp [kinkPath, kinkCurve, TangleB.tripleOfEuclid_apply])
    fun t => by simp [kinkFraming, TangleB.tripleOfEuclid_apply]

/-- The twist is the straight strand with the framing perpendicular to it. -/
theorem twist_eq_arcPicture (b : ℝ) : twist = arcPicture (kinkCurve b 0) (kinkFraming b 0) :=
  framedPoints_eq_arcPicture (fun t => by simp [kinkCurve, TangleB.tripleOfEuclid_apply])
    fun t => by simp [kinkFraming, kinkAngle, TangleB.tripleOfEuclid_apply]

/-- **The kink has exactly one crossing, and it is positive.**  The projection to the plane has one
double point, of the times `-2` and `0`, and there the direction of the upper strand followed by
that of the lower one is a positive basis. -/
theorem positiveKink_crossing {b : ℝ} (hb : b ^ 2 = 1) :
    (∀ t t' : ℝ, t < t' → (kinkPath b t 0 = kinkPath b t' 0 ∧ kinkPath b t 1 = kinkPath b t' 1 ↔
      t = -2 ∧ t' = 0)) ∧
    0 < (deriv (kinkPath b) (-2) 0 * deriv (kinkPath b) 0 1 -
      deriv (kinkPath b) (-2) 1 * deriv (kinkPath b) 0 0) *
        (kinkPath b (-2) 2 - kinkPath b 0 2) := by
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at hb
  obtain ⟨h1, h2, h3⟩ := kink_of_notMem (t := -2) fun h => by linarith [h.1]
  have h4 : kinkShift 0 = 0 := zero_mul _
  constructor
  · intro t t' htt'
    constructor
    · rintro ⟨he, hs⟩
      change kinkShift t - (1 - cos (kinkAngle t)) = kinkShift t' - (1 - cos (kinkAngle t')) at he
      replace hs : sin (kinkAngle t) = sin (kinkAngle t') := mul_left_cancel₀ hb0 hs
      have hsq : cos (kinkAngle t) ^ 2 = cos (kinkAngle t') ^ 2 := by rw [cos_sq', cos_sq', hs]
      have hne : cos (kinkAngle t) ≠ cos (kinkAngle t') := fun hc => by
        obtain h | ⟨h, h'⟩ := eq_or_notMem_of_kinkAngle hc hs
        · exact htt'.ne h
        · rw [(kink_of_notMem h).2.2, (kink_of_notMem h').2.2, hc] at he
          linarith
      have hc := (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_left hne
      rcases lt_trichotomy 0 (cos (kinkAngle t)) with h | h | h
      · exact eq_of_kink_crossing h (by rw [hc, neg_neg]) he
      · exact absurd (by linarith) hne
      · obtain ⟨h5, h6⟩ := eq_of_kink_crossing (by linarith) hc he.symm
        linarith
    · rintro ⟨rfl, rfl⟩
      simp [kinkPath, h1, h2, h3, h4, kinkAngle_zero]
      norm_num
  · have hk : kinkPath b = TangleB.tripleOfEuclid.symm ∘ kinkCurve b 1 := funext fun t =>
      TangleB.tripleOfEuclid.eq_symm_apply.2
        (by simp [kinkPath, kinkCurve, TangleB.tripleOfEuclid_apply])
    have hd : ∀ t, HasDerivAt (kinkPath b) _ t := fun t => hk ▸
      TangleB.tripleOfEuclid.symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_kinkCurve b 1 t)
    have h5 := deriv_kinkAngle_pos (t := 0) (by norm_num)
    have h6 := deriv_kinkShift_eq_one (t := -2) fun h => by linarith [h.1]
    have h7 := deriv_kinkShift_eq_zero (t := 0) (by norm_num)
    rw [(hd (-2)).deriv, (hd 0).deriv]
    have h8 : 0 < 2 * b ^ 2 * deriv kinkAngle 0 := by rw [hb]; linarith
    convert h8 using 1
    simp [TangleB.tripleOfEuclid, kinkPath, h1, h2, h6, h7, kinkAngle_zero]
    ring

end WebPicture

open WebPicture

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {W : FramedWeb (𝓡∂ 2) S n} {b : ℝ}

namespace FramedWeb

/-- **A positive kink is a full positive twist of the framing**: a web with a positive kink in a
ball is isotopic to the same web with a twisted straight strand in the ball. -/
theorem HasPicture.exists_isotopic_twist (hb : b ^ 2 = 1)
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hW : W.HasPicture φ standardBall (positiveKink b) ∅ fun _ => ∅) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧
      W'.HasPicture φ standardBall twist ∅ (fun _ => ∅) ∧
      AgreeOutside (φ '' standardBall) W W' := by
  rw [positiveKink_eq_arcPicture] at hW
  obtain ⟨W₁, h1, h2, h3⟩ := (isMovingArc_kinkFraming hb).exists_isotopic hφ (W := W)
    (by simpa using hW)
  obtain ⟨W₂, h4, h5, h6⟩ := (isMovingArc_kinkCurve hb).exists_isotopic hφ (W := W₁)
    (by simpa using h2)
  refine ⟨W₂, .trans _ _ _ h1 h4, ?_, by simpa using h3.trans h6⟩
  rw [twist_eq_arcPicture b]
  simpa using h5

/-- A twisted straight strand in a ball is isotopic to a positive kink. -/
theorem HasPicture.exists_isotopic_positiveKink (hb : b ^ 2 = 1)
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hW : W.HasPicture φ standardBall twist ∅ fun _ => ∅) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧
      W'.HasPicture φ standardBall (positiveKink b) ∅ (fun _ => ∅) ∧
      AgreeOutside (φ '' standardBall) W W' := by
  rw [twist_eq_arcPicture b] at hW
  obtain ⟨W₁, h1, h2, h3⟩ := (isMovingArc_kinkCurve hb).reverse.exists_isotopic hφ (W := W)
    (by simpa using hW)
  obtain ⟨W₂, h4, h5, h6⟩ := (isMovingArc_kinkFraming hb).reverse.exists_isotopic hφ (W := W₁)
    (by simpa using h2)
  refine ⟨W₂, .trans _ _ _ h1 h4, ?_, by simpa using h3.trans h6⟩
  rw [positiveKink_eq_arcPicture b]
  simpa using h5

/-- **The relation of the kink is the relation of the twist.**  Let `F` be an invariant of webs up
to isotopy with values in a module.  A positive kink in a ball is `c` times a straight strand, for
the values of `F`, exactly when a full positive twist of the framing is. -/
theorem positiveKink_relation_iff {R M : Type*} [SMul R M] {F : FramedWeb (𝓡∂ 2) S n → M}
    (hF : ∀ W W', W.Isotopic W' → F W = F W') (hb : b ^ 2 = 1) (c : R) :
    (∀ W : Fin 2 → FramedWeb (𝓡∂ 2) S n, IsBallMove o W ![positiveKink b, straight] (fun _ => ∅) →
      F (W 0) = c • F (W 1)) ↔
    ∀ W : Fin 2 → FramedWeb (𝓡∂ 2) S n, IsBallMove o W ![twist, straight] (fun _ => ∅) →
      F (W 0) = c • F (W 1) := by
  have key : ∀ {A A' B : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))},
      (∀ {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {W : FramedWeb (𝓡∂ 2) S n},
        IsOrientedBall (thickenedOrientation o) φ →
        W.HasPicture φ standardBall A ∅ (fun _ => ∅) → ∃ W' : FramedWeb (𝓡∂ 2) S n,
          W.Isotopic W' ∧ W'.HasPicture φ standardBall A' ∅ (fun _ => ∅) ∧
            AgreeOutside (φ '' standardBall) W W') →
      (∀ W : Fin 2 → FramedWeb (𝓡∂ 2) S n, IsBallMove o W ![A', B] (fun _ => ∅) →
        F (W 0) = c • F (W 1)) →
      ∀ W : Fin 2 → FramedWeb (𝓡∂ 2) S n, IsBallMove o W ![A, B] (fun _ => ∅) →
        F (W 0) = c • F (W 1) := fun {A A' B} hA h W ⟨φ, hφ, hpic, hout⟩ => by
    obtain ⟨W', h1, h2, h3⟩ := hA hφ (hpic 0)
    have h4 : AgreeOutside (φ '' standardBall) W' (W 1) := by
      simpa using h3.symm.trans (hout 0 1)
    rw [hF _ _ h1]
    refine h ![W', W 1] ⟨φ, hφ, fun i => ?_, fun i j => ?_⟩
    · fin_cases i
      exacts [h2, hpic 1]
    · fin_cases i <;> fin_cases j
      exacts [⟨rfl, rfl, fun _ => rfl⟩, h4, h4.symm, ⟨rfl, rfl, fun _ => rfl⟩]
  exact ⟨key (HasPicture.exists_isotopic_positiveKink hb),
    key (HasPicture.exists_isotopic_twist hb)⟩

end FramedWeb

/-- **The relation of the positive kink in the stated `SLₙ` skein algebra.** -/
theorem StatedSLnSkein.mk_positiveKink {R : Type*} [CommRing R] {v : Rˣ} (hb : b ^ 2 = 1)
    {W : Fin 2 → FramedWeb (𝓡∂ 2) S n}
    (h : FramedWeb.IsBallMove o W ![positiveKink b, straight] (fun _ => ∅)) :
    mk o R v (W 0) = ((-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R)) • mk o R v (W 1) :=
  (FramedWeb.positiveKink_relation_iff (fun _ _ => mk_eq_of_isotopic) hb _).2
    (fun _ => mk_twist) W h

end Skein
