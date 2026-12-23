/-
The twists and half twists of the standard marked spheres as turns of their models.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.HalfTurnMotion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.ModelCoordinates
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.ModelMotions

/-!
# Moves of the standard spheres in the model

The twist at a point after the first of a standard marked sphere is isotopic to a diffeomorphism
which fixes every disc of the model and is homotopic through such bijections to the full turn of
the collar of its hole.  The half twist of two such points is isotopic to one which translates
their two discs onto each other and is homotopic in the same way to the half twist of the holes.
Counterclockwise moves become counterclockwise turns, so neither needs an inverse.

## Main definitions and results

* `FarTopology.ConformalBlocks.Skein.markModel l`: the model point of a mark.
* `FarTopology.ConformalBlocks.Skein.exists_pointTurn_model`: the twist at a point.
* `FarTopology.ConformalBlocks.Skein.exists_halfTurn_model`: the half twist.
-/

open Set Filter Function BordismB BordismB.MarkedSurface
open FarTopology.ConformalBlocks.PlanarMotion
open scoped Manifold ContDiff Topology

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

variable {m : ℕ}

/-- The point of the model over the standard point after the `l`-th. -/
def markModel (l : Fin m) : ℂ :=
  2 * ((m - 1 - (l : ℕ) : ℕ) : ℂ)

/-- The real part of a model point. -/
theorem markModel_re (l : Fin m) : (markModel l).re = 2 * ((m - 1 - (l : ℕ) : ℕ) : ℝ) := by
  rw [markModel, Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
  simp

/-- The model points are real. -/
theorem markModel_im (l : Fin m) : (markModel l).im = 0 := by
  simp [markModel]

/-- The model points are left of the last one. -/
theorem markModel_re_lt (l : Fin m) : (markModel l).re < 2 * m := by
  rw [markModel_re]
  have : ((m - 1 - (l : ℕ) : ℕ) : ℝ) < m := by
    exact_mod_cast (by have := l.isLt; omega : m - 1 - (l : ℕ) < m)
  linarith

/-- Two different even numbers are at least two apart. -/
theorem two_le_norm_two_mul_sub {a b : ℕ} (h : a ≠ b) : 2 ≤ ‖(2 * a : ℂ) - 2 * b‖ := by
  rw [show (2 * a : ℂ) - 2 * b = ((2 * ((a : ℤ) - b) : ℤ) : ℂ) by push_cast; ring,
    Complex.norm_intCast]
  have h' : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (by omega)
  rw [Int.cast_mul, abs_mul]
  have : (1 : ℝ) ≤ |(((a : ℤ) - b : ℤ) : ℝ)| := by exact_mod_cast h'
  simp at this ⊢
  linarith

variable {f : ℝ → ℝ} {Φ : OnePoint ℂ ≃ₜ (ClosedOrientedManifold.sphere 2).carrier}

section Family

variable (hf : ContDiff ℝ ∞ f) (hfd : ∀ t, 0 < deriv f t)
  (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k)
  (hΦ : ∀ z : ℂ, Φ (z : OnePoint ℂ) = equatorChart (middleAngle (m + 1)) (modelCoord f z))

include hfd hfk hΦ in
/-- The place of a model point is its mark. -/
theorem modelPlace_markModel (hm : 1 ≤ m) (l : Fin m) :
    modelPlace m f (markModel l) = markPoint m l :=
  modelPlace_two_mul hΦ hm hfd hfk (k := ⟨m - 1 - l, by omega⟩) (Fin.ext (by
    simp [Fin.val_rev]
    omega))

variable (hΦl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z : ℂ => Φ (z : OnePoint ℂ)))

include hf hfd hfk hΦ hΦl in
/-- **The end of a motion of the model which permutes the model points by translations** is a
diffeomorphism of the standard marked sphere, with the motion read in the chart. -/
theorem exists_modelDiffeo (hm : 1 ≤ m) {R : ℝ → ℂ → ℂ} (hR : IsPlaneFamily R)
    (hR0 : ∀ z, R 0 z = z) (hfix : ∀ τ z, 2 * (m : ℝ) - 1 / 2 ≤ z.re → R τ z = z)
    (σ : _root_.Equiv.Perm (Fin m))
    (h1 : ∀ l, R 1 (markModel l) = markModel (σ l) ∧
      HasFDerivAt (R 1) (ContinuousLinearMap.id ℝ ℂ) (markModel l)) :
    ∃ (d : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)))
      (F : ℝ → ℂ → ℂ), IsPlaneFamily F ∧ (∀ z, F 0 z = z) ∧ Extends d (F 1) ∧
      (∀ z : ℂ, d.1 (Φ (z : OnePoint ℂ)) = Φ ((R 1 z : ℂ) : OnePoint ℂ)) ∧
      d.1 (Φ OnePoint.infty) = Φ OnePoint.infty ∧
      (∀ τ l, F τ (markPoint m l) = modelPlace m f (R τ (markModel l)) ∧
        (R τ (markModel l)).re < 2 * m) ∧
      ∀ τ l (L : ℂ →L[ℝ] ℂ), HasFDerivAt (R τ) L (markModel l) → ∃ r : ℝ, 0 < r ∧
        fderiv ℝ (F τ) (markPoint m l) Complex.I * -Complex.I =
          r * (modelSlope m f (R τ (markModel l)) *
            (modelCoordDeriv f (R τ (markModel l)) (L (-Complex.I)) * -Complex.I)) := by
  obtain ⟨Ψ, F, hF, hΨ, hΨe, hΨi, hΨ0, hΨF, hrel, hid⟩ :=
    exists_modelFamily hΦ hm hfd hfk hΦl hR hfix
  obtain ⟨hF0, hΨr⟩ := hid 0 hR0
  have hpl := modelPlace_markModel hfd hfk hΦ hm
  have hframe : ∀ τ l (L : ℂ →L[ℝ] ℂ), HasFDerivAt (R τ) L (markModel l) → ∃ r : ℝ, 0 < r ∧
      fderiv ℝ (F τ) (markPoint m l) Complex.I * -Complex.I =
        r * (modelSlope m f (R τ (markModel l)) *
          (modelCoordDeriv f (R τ (markModel l)) (L (-Complex.I)) * -Complex.I)) :=
    fun τ l L hL => hpl l ▸ exists_pos_fderiv_modelFamily hm hf hfd hfk (hF.differentiable τ _)
      (hrel τ) (markModel_re_lt l) (markModel_im l) hL
  have htrack : ∀ τ l, F τ (markPoint m l) = modelPlace m f (R τ (markModel l)) ∧
      (R τ (markModel l)).re < 2 * m := fun τ l => by
    obtain ⟨h₁, h₂⟩ := hrel τ _ (markModel_re_lt l)
    exact ⟨hpl l ▸ h₂, h₁⟩
  have hcar : Carries (markPoint m) (fun l => markPoint m (σ l)) (fun _ => 0) (F 1) := fun l => by
    refine ⟨by rw [(htrack 1 l).1, (h1 l).1, hpl], ?_⟩
    obtain ⟨r, hr, he⟩ := hframe 1 l _ (h1 l).2
    rw [(h1 l).1, ContinuousLinearMap.id_apply, modelCoordDeriv_neg_I, mul_neg Complex.I,
      Complex.I_mul_I, neg_neg, mul_one] at he
    obtain ⟨q, hq, hsl⟩ := exists_modelSlope_eq hm hfd hfk (markModel_re_lt (σ l))
      (markModel_im (σ l))
    refine ⟨r * q, mul_pos hr hq, ?_⟩
    rw [hsl] at he
    have h := congrArg (· * Complex.I) he
    simp only [mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, mul_one] at h
    rw [h, Complex.real_smul]
    simp [mul_assoc]
  refine ⟨⟨Ψ 1, isMarkedDiffeo_of_carries σ (fun _ => by simp) hcar
    (fun l => hF.differentiable 1 _) (Ψ 1)
    ((Manifold.sphereOrientation 2).preserves_of_diffeomorph_family Ψ hΨ hΨr 1) (hΨF 1)
    (hΨ0 1)⟩, F, hF, hF0, ⟨(hΨ0 1).self_of_nhds, hΨF 1⟩, hΨe 1, hΨi 1, htrack, hframe⟩

include hf hfd hfk hΦ hΦl in
/-- **The twist at a point in the model.**  It is isotopic to a diffeomorphism which is homotopic,
through bijections fixing every disc of the model, to the full turn of the collar of its hole. -/
theorem exists_pointTurn_model (l : Fin m) :
    ∃ d : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      Morphism.Isotopic (pointTurn (m + 1) l.succ 1) d ∧
      ∃ H : C(unitInterval × (ClosedOrientedManifold.sphere 2).carrier,
          (ClosedOrientedManifold.sphere 2).carrier),
        (∀ t, Bijective fun x => H (t, x)) ∧
        (∀ z : ℂ, H (0, Φ (z : OnePoint ℂ)) = Φ ((Surface.Planar.turn
          (2 * ((m - 1 - (l : ℕ) : ℕ) : ℂ)) (2 * Real.pi) (1 / 2) (3 / 5) z : ℂ) : OnePoint ℂ)) ∧
        (∀ x, H (1, x) = d.1 x) ∧ (∀ t, H (t, Φ OnePoint.infty) = Φ OnePoint.infty) ∧
        ∀ t (a : Fin (m + 1)) (w : ℂ), ‖w‖ ≤ 1 / 2 →
          H (t, Φ ((2 * (a : ℕ) + w : ℂ) : OnePoint ℂ)) =
            Φ ((2 * (a : ℕ) + w : ℂ) : OnePoint ℂ) := by
  have hm : 1 ≤ m := by have := l.isLt; omega
  set p := m - 1 - (l : ℕ) with hp
  set c : ℂ := 2 * (p : ℂ) with hc
  have hcm : markModel l = c := rfl
  have hother : ∀ k : Fin m, k ≠ l → 2 ≤ ‖markModel k - c‖ := fun k hk =>
    two_le_norm_two_mul_sub (fun h => hk (Fin.ext (by omega)))
  have hfix : ∀ τ z, 2 * (m : ℝ) - 1 / 2 ≤ z.re → modelTurn c 1 τ z = z := fun τ z hz => by
    refine modelTurn_of_ge 1 τ (le_trans ?_ (Complex.re_le_norm _))
    rw [hc, Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
    have : (p : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : p + 1 ≤ m)
    simp
    linarith
  have hR0 : ∀ z, modelTurn c 1 0 z = z := fun z => by
    rw [modelTurn, mul_zero, Surface.DiscHalfTwist.turn_zero]
  -- the derivatives of the turn at the model points
  have hL : ∀ τ k, HasFDerivAt (modelTurn c 1 τ) (ContinuousLinearMap.mul ℝ ℂ (Complex.exp
      (((if k = l then 2 * Real.pi * ((1 : ℤ) : ℝ) * τ else 0 : ℝ) : ℂ) * Complex.I)))
        (markModel k) ∧ modelTurn c 1 τ (markModel k) = markModel k := fun τ k => by
    by_cases hk : k = l
    · subst hk
      rw [if_pos rfl, Int.cast_one, mul_one]
      refine ⟨?_, by rw [hcm, modelTurn_of_le 1 τ (by simp)]; simp⟩
      have hev : modelTurn c 1 τ =ᶠ[𝓝 c] fun z =>
          c + (z - c) * Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I) := by
        filter_upwards [Metric.closedBall_mem_nhds c (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
        exact modelTurn_of_le 1 τ (by rwa [← dist_eq_norm])
      refine hcm ▸ HasFDerivAt.congr_of_eventuallyEq ?_ hev
      have hd := ((((hasDerivAt_id c).sub_const c).mul_const
        (Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I))).const_add c).hasFDerivAt
      refine (hd.restrictScalars ℝ).congr_fderiv ?_
      ext w
      simp [mul_comm]
    · rw [if_neg hk]
      have hev : modelTurn c 1 τ =ᶠ[𝓝 (markModel k)] id := by
        filter_upwards [(isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm :
          Continuous fun z : ℂ => ‖z - c‖)).mem_nhds
            (show (3 / 5 : ℝ) < ‖markModel k - c‖ by linarith [hother k hk])] with z hz
        exact modelTurn_of_ge 1 τ (le_of_lt hz)
      refine ⟨((hasFDerivAt_id _).congr_of_eventuallyEq hev).congr_fderiv ?_, hev.eq_of_nhds⟩
      ext w
      simp
  obtain ⟨d, F, hF, hF0, hd, hde, hdi, htrack, hframe⟩ := exists_modelDiffeo hf hfd hfk hΦ hΦl hm
    (isPlaneFamily_modelTurn c) hR0 hfix (_root_.Equiv.refl _) fun k => ⟨(hL 1 k).2, by
      refine (hL 1 k).1.congr_fderiv ?_
      by_cases hk : k = l
      · ext w
        simp [if_pos hk, Complex.exp_two_pi_mul_I]
      · ext w
        simp [if_neg hk]⟩
  obtain ⟨G, hG, hGx, -, hGe⟩ := exists_pointTurn_motion l 1
  have hFx : ∀ τ k, F τ (markPoint m k) = markPoint m k := fun τ k => by
    rw [(htrack τ k).1, (hL τ k).2, modelPlace_markModel hfd hfk hΦ hm]
  refine ⟨d, isotopic_of_tracks hG hF hF0 (fun k => by rw [hFx, hGx])
    (θ := fun k τ => if k = l then 2 * Real.pi * ((1 : ℤ) : ℝ) * τ else 0)
    (fun k => by split_ifs <;> fun_prop) (fun k => by simp) (fun k => rfl) (fun k τ _ => ?_)
    (fun s _ t _ => ?_) hGe hd, ?_⟩
  · obtain ⟨r, hr, he⟩ := hframe τ k _ (hL τ k).1
    rw [(hL τ k).2] at he
    obtain ⟨q, hq, hsl⟩ := exists_modelSlope_eq hm hfd hfk (markModel_re_lt k) (markModel_im k)
    rw [he, hsl]
    generalize (if k = l then 2 * Real.pi * ((1 : ℤ) : ℝ) * τ else 0 : ℝ) = φ
    refine Complex.mem_slitPlane_iff.2 (.inl ?_)
    have hre : ((r : ℂ) * ((q : ℂ) * (modelCoordDeriv f (markModel k)
        (ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((φ : ℂ) * Complex.I)) (-Complex.I)) *
          -Complex.I)) * Complex.exp (-((φ : ℂ) * Complex.I))).re =
        r * q * (Real.cos φ ^ 2 + deriv f (markModel k).re * Real.sin φ ^ 2) := by
      have e₁ : Complex.exp ((φ : ℂ) * Complex.I) =
          (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have e₂ : Complex.exp (-((φ : ℂ) * Complex.I)) =
          (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
        rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
          Complex.ofReal_sin, neg_mul, sub_eq_add_neg]
      rw [e₁, e₂]
      generalize Real.cos φ = x
      generalize Real.sin φ = y
      simp [modelCoordDeriv]
      ring
    rw [hre]
    have hf' := hfd (markModel k).re
    refine mul_pos (mul_pos hr hq) ?_
    rcases eq_or_ne (Real.cos φ) 0 with h | h
    · have h1 := Real.sin_sq_add_cos_sq φ
      rw [h] at h1 ⊢
      nlinarith
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (Real.sin φ)]
  · intro k k' h
    simp only [hFx, hGx, ← add_smul, sub_add_cancel, one_smul] at h
    exact (strictMono_markCoord m).injective (Complex.ofReal_injective h)
  obtain ⟨H, hHb, hHz, hHi⟩ := exists_modelHomotopy Φ (P := fun t => modelTurn c (t : ℝ) 1)
    (R := ‖c‖ + 3 / 5)
    (continuous_turn_turnProfile c _ (continuous_subtype_val.comp continuous_fst) continuous_snd)
    (fun t => bijective_iff_has_inverse.2 ⟨modelTurn c (t : ℝ) (-1),
      fun z => by simp [modelTurn, Surface.DiscHalfTwist.turn_turn,
        Surface.DiscHalfTwist.turn_zero],
      fun z => by simp [modelTurn, Surface.DiscHalfTwist.turn_turn,
        Surface.DiscHalfTwist.turn_zero]⟩)
    fun t z hz => modelTurn_of_ge _ 1 (by linarith [norm_sub_norm_le z c])
  refine ⟨H, hHb, fun z => ?_, fun x => ?_, hHi, fun t a w hw => ?_⟩
  · rw [hHz, modelTurn, mul_one, Set.Icc.coe_zero, turn_turnProfile_zero]
  · obtain ⟨y, rfl⟩ := Φ.surjective x
    induction y using OnePoint.rec with
    | infty => exact (hHi 1).trans hdi.symm
    | coe z => exact (hHz 1 z).trans (hde z).symm
  · rw [hHz]
    congr 2
    rcases eq_or_ne (a : ℕ) p with e | e
    · rw [e]
      exact modelTurn_one_of_le _ (by rwa [hc, add_sub_cancel_left])
    · refine modelTurn_of_ge _ 1 ?_
      have h2 := two_le_norm_two_mul_sub e
      have h3 := norm_sub_norm_le ((2 * (a : ℕ) : ℂ) - 2 * p) (-w)
      rw [norm_neg, sub_neg_eq_add] at h3
      rw [hc, show (2 * (a : ℕ) : ℂ) + w - 2 * p = 2 * (a : ℕ) - 2 * p + w by ring]
      linarith

/-- Straight segments between two tracks of an exchange which keep the same sides of the axis
keep the points apart. -/
theorem injective_segment_of_im {i : Fin (m - 1)} {P Q : Fin m → ℝ → ℂ}
    (hP : IsPairTrack (markCoord m) i P)
    (hrest : ∀ l, l ≠ leftMark i → l ≠ rightMark i → ∀ t, Q l t = markCoord m l)
    (hleft : ∀ t ∈ Ioo (0 : ℝ) 1, (Q (leftMark i) t).im < 0)
    (hright : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (Q (rightMark i) t).im)
    (hstart : ∀ l, Q l 0 = P l 0) (hfinish : ∀ l, Q l 1 = P l 1)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Injective fun l => (1 - s) • P l t + s • Q l t := by
  have hone : ∀ z : ℂ, (1 - s) • z + s • z = z := fun z => by
    rw [← add_smul, sub_add_cancel, one_smul]
  intro l l' h
  simp only at h
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [hstart, hstart, hone, hone, hP.start, hP.start] at h
    exact (strictMono_markCoord m).injective (Complex.ofReal_injective h)
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [hfinish, hfinish, hone, hone, hP.finish, hP.finish] at h
    exact (_root_.Equiv.swap _ _).injective
      ((strictMono_markCoord m).injective (Complex.ofReal_injective h))
  set g : Fin m → ℂ := fun k => (1 - s) • P k t + s • Q k t
  have hconv : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - s) * x + s * y := fun x y hx hy => by
    rcases hs.1.eq_or_lt with rfl | h2
    · simpa using hx
    · nlinarith [hs.2]
  have him : ∀ k, (g k).im = (1 - s) * (P k t).im + s * (Q k t).im := fun k => by simp [g]
  have hL : (g (leftMark i)).im < 0 := by
    have := hconv _ _ (neg_pos.2 (hP.left_im t ⟨h0, h1⟩)) (neg_pos.2 (hleft t ⟨h0, h1⟩))
    rw [him]
    linarith
  have hR : 0 < (g (rightMark i)).im := by
    rw [him]
    exact hconv _ _ (hP.right_im t ⟨h0, h1⟩) (hright t ⟨h0, h1⟩)
  have hO : ∀ k, k ≠ leftMark i → k ≠ rightMark i → g k = markCoord m k := fun k h₁ h₂ => by
    show (1 - s) • P k t + s • Q k t = _
    rw [hP.rest k h₁ h₂, hrest k h₁ h₂, hone]
  have key : ∀ a b, g a = g b → a = leftMark i → b = leftMark i := fun a b hab ha => by
    subst ha
    by_contra hb
    by_cases hb' : b = rightMark i
    · subst hb'
      rw [hab] at hL
      linarith
    · rw [hab, hO b hb hb', Complex.ofReal_im] at hL
      exact lt_irrefl _ hL
  have key' : ∀ a b, g a = g b → a = rightMark i → b = rightMark i := fun a b hab ha => by
    subst ha
    by_contra hb
    by_cases hb' : b = leftMark i
    · subst hb'
      rw [hab] at hR
      linarith
    · rw [hab, hO b hb' hb, Complex.ofReal_im] at hR
      exact lt_irrefl _ hR
  by_cases hl : l = leftMark i
  · exact hl.trans (key l l' h hl).symm
  by_cases hr : l = rightMark i
  · exact hr.trans (key' l l' h hr).symm
  have hl' : l' ≠ leftMark i := fun e => hl (key l' l h.symm e)
  have hr' : l' ≠ rightMark i := fun e => hr (key' l' l h.symm e)
  have h' : g l = g l' := h
  rw [hO l hl hr, hO l' hl' hr'] at h'
  exact (strictMono_markCoord m).injective (Complex.ofReal_injective h')

include hf hfd hfk hΦ hΦl in
/-- **The half twist in the model.**  It is isotopic to a diffeomorphism which is homotopic,
through bijections translating each disc of the model to that of the exchanged hole, to the half
twist of the two holes. -/
theorem exists_halfTurn_model (hn : 2 ≤ m + 1) (i : Fin (m - 1)) :
    ∃ d : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      Morphism.Isotopic (halfTurn (m + 1) hn (leftMark i).succ) d ∧
      ∃ H : C(unitInterval × (ClosedOrientedManifold.sphere 2).carrier,
          (ClosedOrientedManifold.sphere 2).carrier),
        (∀ t, Bijective fun x => H (t, x)) ∧
        (∀ z : ℂ, H (0, Φ (z : OnePoint ℂ)) = Φ ((2 * ((m - 2 - (i : ℕ) : ℕ) : ℂ) + 1 +
          Surface.Planar.halfTwist (z - (2 * ((m - 2 - (i : ℕ) : ℕ) : ℂ) + 1)) : ℂ) :
            OnePoint ℂ)) ∧
        (∀ x, H (1, x) = d.1 x) ∧ (∀ t, H (t, Φ OnePoint.infty) = Φ OnePoint.infty) ∧
        ∀ t (a : Fin (m + 1)) (w : ℂ), ‖w‖ ≤ 1 / 2 →
          H (t, Φ ((2 * (a : ℕ) + w : ℂ) : OnePoint ℂ)) =
            Φ ((2 * ((_root_.Equiv.swap (m - 2 - (i : ℕ)) (m - 2 - (i : ℕ) + 1) a : ℕ) : ℂ) + w :
              ℂ) : OnePoint ℂ) := by
  have hi := i.isLt
  have hm : 1 ≤ m := by omega
  set k := m - 2 - (i : ℕ) with hk
  set c : ℂ := 2 * (k : ℂ) + 1 with hc
  have hne := leftMark_ne_rightMark i
  have hleft : markModel (leftMark i) = c + ((1 : ℝ) : ℂ) := by
    rw [markModel, hc, show m - 1 - (leftMark i : ℕ) = k + 1 by simp [leftMark]; omega]
    push_cast
    ring
  have hright : markModel (rightMark i) = c + ((-1 : ℝ) : ℂ) := by
    rw [markModel, hc, show m - 1 - (rightMark i : ℕ) = k by simp [rightMark]; omega]
    push_cast
    ring
  have hfar : ∀ a : ℕ, a ≠ k → a ≠ k + 1 → 3 ≤ ‖(2 * a : ℂ) - c‖ := fun a h₁ h₂ => by
    rw [hc, show (2 * a : ℂ) - (2 * k + 1) = ((2 * (a : ℤ) - (2 * k + 1) : ℤ) : ℂ) by
      push_cast; ring, Complex.norm_intCast]
    have : (3 : ℤ) ≤ |2 * (a : ℤ) - (2 * k + 1)| := le_abs.2 (by omega)
    exact_mod_cast this
  have hrestz : ∀ l, l ≠ leftMark i → l ≠ rightMark i → 3 ≤ ‖markModel l - c‖ :=
    fun l h₁ h₂ => hfar _ (fun h => h₂ (Fin.ext (by simp [rightMark]; omega)))
      fun h => h₁ (Fin.ext (by simp [leftMark]; omega))
  have hfix : ∀ τ z, 2 * (m : ℝ) - 1 / 2 ≤ z.re → modelHalfTwist c 1 τ z = z := fun τ z hz => by
    refine modelHalfTwist_of_ge 1 τ (le_trans ?_ (Complex.re_le_norm _))
    rw [hc, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im]
    have : (k : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : k + 2 ≤ m)
    simp
    linarith
  have hR0 : ∀ z, modelHalfTwist c 1 0 z = z := fun z => by
    simp only [modelHalfTwist, mul_zero, Surface.DiscHalfTwist.turn_zero]
  set E : ℝ → ℂ := fun τ => Complex.exp (((Real.pi * τ : ℝ) : ℂ) * Complex.I) with hE
  -- the motion of the model points
  have hval : ∀ τ, modelHalfTwist c 1 τ (markModel (leftMark i)) = c + E τ ∧
      modelHalfTwist c 1 τ (markModel (rightMark i)) = c - E τ := fun τ => by
    refine ⟨?_, ?_⟩
    · have := modelHalfTwist_add (c := c) (ε := 1) (.inl rfl) 1 τ (v := 0) (by simp)
      show _ = c + Complex.exp _
      simpa [hleft] using this
    · have := modelHalfTwist_add (c := c) (ε := -1) (.inr rfl) 1 τ (v := 0) (by simp)
      show _ = c - Complex.exp _
      simpa [hright, ← sub_eq_add_neg] using this
  have hother : ∀ τ l, l ≠ leftMark i → l ≠ rightMark i →
      modelHalfTwist c 1 τ =ᶠ[𝓝 (markModel l)] id := fun τ l h₁ h₂ => by
    filter_upwards [(isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm :
      Continuous fun z : ℂ => ‖z - c‖)).mem_nhds
        (show (2 : ℝ) < ‖markModel l - c‖ by linarith [hrestz l h₁ h₂])] with z hz
    exact modelHalfTwist_of_ge 1 τ (le_of_lt hz)
  have hL : ∀ τ l, HasFDerivAt (modelHalfTwist c 1 τ) (ContinuousLinearMap.id ℝ ℂ)
      (markModel l) := fun τ l => by
    have hpair : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
        HasFDerivAt (modelHalfTwist c 1 τ) (ContinuousLinearMap.id ℝ ℂ) (c + ε) := fun ε hε => by
      refine ((hasFDerivAt_id _).add_const (ε * E τ - ε)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds (c + (ε : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2)]
        with z hz
      have := modelHalfTwist_add (c := c) hε 1 τ (v := z - (c + ε)) (by rwa [← dist_eq_norm])
      rw [add_sub_cancel] at this
      rw [this]
      simp only [hE, id]
      ring
    by_cases h₁ : l = leftMark i
    · rw [h₁, hleft]
      exact hpair 1 (.inl rfl)
    by_cases h₂ : l = rightMark i
    · rw [h₂, hright]
      exact hpair (-1) (.inr rfl)
    exact (hasFDerivAt_id _).congr_of_eventuallyEq (hother τ l h₁ h₂)
  have hEim : ∀ τ, (E τ).im = Real.sin (Real.pi * τ) := fun τ => Complex.exp_ofReal_mul_I_im _
  have hE1 : E 1 = -1 := by simp [hE, Complex.exp_pi_mul_I]
  have hend : ∀ l, modelHalfTwist c 1 1 (markModel l) =
      markModel (_root_.Equiv.swap (leftMark i) (rightMark i) l) := fun l => by
    by_cases h₁ : l = leftMark i
    · rw [h₁, _root_.Equiv.swap_apply_left, (hval 1).1, hE1, hright]
      push_cast
      ring
    by_cases h₂ : l = rightMark i
    · rw [h₂, _root_.Equiv.swap_apply_right, (hval 1).2, hE1, hleft]
      push_cast
      ring
    rw [_root_.Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    exact (hother 1 l h₁ h₂).eq_of_nhds
  obtain ⟨d, F, hF, hF0, hd, hde, hdi, htrack, hframe⟩ := exists_modelDiffeo hf hfd hfk hΦ hΦl hm
    (isPlaneFamily_modelHalfTwist c) hR0 hfix (_root_.Equiv.swap (leftMark i) (rightMark i))
    fun l => ⟨hend l, hL 1 l⟩
  obtain ⟨G, a, hG, -, ha1, hP, hGe⟩ := exists_halfTurn_motion i hn
  have hpl := modelPlace_markModel hfd hfk hΦ hm
  have hF1 : ∀ l, F 1 (markPoint m l) = G 1 (markPoint m l) := fun l => by
    rw [(htrack 1 l).1, hend, hpl, markPoint_eq]
    exact (hP.finish l).symm
  refine ⟨d, isotopic_of_tracks hG hF hF0 hF1 (θ := fun _ _ => 0)
    (fun _ => continuous_const) (fun _ => rfl) ha1 (fun l τ _ => ?_)
    (fun s hs t ht => injective_segment_of_im (Q := fun l t => F t (markPoint m l)) hP
      (fun l h₁ h₂ t => ?_) (fun t ht => ?_)
      (fun t ht => ?_) (fun l => ?_) hF1 hs ht) hGe hd, ?_⟩
  · obtain ⟨r, hr, he⟩ := hframe τ l _ (hL τ l)
    rw [he, ContinuousLinearMap.id_apply, modelCoordDeriv_neg_I, mul_neg Complex.I,
      Complex.I_mul_I, neg_neg, mul_one, Complex.ofReal_zero, zero_mul, neg_zero,
      Complex.exp_zero, mul_one]
    have h := modelSlope_mem_slitPlane hm hfd hfk (htrack τ l).2
    rw [Complex.mem_slitPlane_iff] at h ⊢
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact h.imp (mul_pos hr) (mul_ne_zero hr.ne')
  · rw [(htrack t l).1, (hother t l h₁ h₂).eq_of_nhds]
    exact (hpl l).trans (markPoint_eq l)
  · have hsn := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * t) (by nlinarith [ht.1, Real.pi_pos])
      (by nlinarith [ht.2, Real.pi_pos])
    show (F t (markPoint m (leftMark i))).im < 0
    rw [(htrack t _).1, ← sign_eq_neg_one_iff,
      sign_im_modelPlace hm hfd hfk (htrack t _).2, sign_eq_neg_one_iff, (hval t).1]
    simp [hc, hEim]
    linarith
  · have hsn := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * t) (by nlinarith [ht.1, Real.pi_pos])
      (by nlinarith [ht.2, Real.pi_pos])
    show 0 < (F t (markPoint m (rightMark i))).im
    rw [(htrack t _).1, ← sign_eq_one_iff, sign_im_modelPlace hm hfd hfk (htrack t _).2,
      sign_eq_one_iff, (hval t).2]
    simp [hc, hEim]
    linarith
  · exact (hF0 _).trans (hG.apply_zero _).symm
  obtain ⟨H, hHb, hHz, hHi⟩ := exists_modelHomotopy Φ
    (P := fun t => modelHalfTwist c (t : ℝ) 1) (R := ‖c‖ + 2)
    (continuous_turn_turnProfile c _ (continuous_subtype_val.comp continuous_fst)
      (continuous_turn_turnProfile (c - 1) _ (continuous_subtype_val.comp continuous_fst)
        (continuous_turn_turnProfile (c + 1) _ (continuous_subtype_val.comp continuous_fst)
          continuous_snd)))
    (fun t => bijective_modelHalfTwist c _ 1)
    fun t z hz => modelHalfTwist_of_ge _ 1 (by linarith [norm_sub_norm_le z c])
  refine ⟨H, hHb, fun z => ?_, fun x => ?_, hHi, fun t b w hw => ?_⟩
  · rw [hHz, Set.Icc.coe_zero, modelHalfTwist_zero_one]
  · obtain ⟨y, rfl⟩ := Φ.surjective x
    induction y using OnePoint.rec with
    | infty => exact (hHi 1).trans hdi.symm
    | coe z => exact (hHz 1 z).trans (hde z).symm
  · rw [hHz]
    congr 2
    by_cases e₁ : (b : ℕ) = k
    · rw [e₁, _root_.Equiv.swap_apply_left,
        show (2 * (k : ℂ) + w) = c + ((-1 : ℝ) : ℂ) + w by rw [hc]; push_cast; ring,
        modelHalfTwist_add (.inr rfl) _ 1 hw, mul_one, Complex.exp_pi_mul_I, hc]
      push_cast
      ring
    by_cases e₂ : (b : ℕ) = k + 1
    · rw [e₂, _root_.Equiv.swap_apply_right,
        show (2 * ((k + 1 : ℕ) : ℂ) + w) = c + ((1 : ℝ) : ℂ) + w by rw [hc]; push_cast; ring,
        modelHalfTwist_add (.inl rfl) _ 1 hw, mul_one, Complex.exp_pi_mul_I, hc]
      push_cast
      ring
    rw [_root_.Equiv.swap_apply_of_ne_of_ne e₁ e₂]
    refine modelHalfTwist_of_ge _ 1 ?_
    have h2 := hfar _ e₁ e₂
    have h3 := norm_sub_norm_le ((2 * (b : ℕ) : ℂ) - c) (-w)
    rw [norm_neg, sub_neg_eq_add] at h3
    rw [show (2 * (b : ℕ) : ℂ) + w - c = 2 * (b : ℕ) - c + w by ring]
    linarith

end Family

end FarTopology.ConformalBlocks.Skein

end
