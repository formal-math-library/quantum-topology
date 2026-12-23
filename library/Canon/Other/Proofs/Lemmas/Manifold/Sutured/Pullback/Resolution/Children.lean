import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution.Level
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SignedLevel

/-!
# A resolution in the children

If the level function is the suture function below the profile number, then in every child of a
thin cut the resolution is a signed level: on the edge of the cut it has the sign of the suture
function of the cut.

## Main results

* `Canon.Sutured.Piece.CrossingFrame.IsFine.eventually_isSignedLevel_child`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {g : N → ℝ} {F : P.CrossingFrame φ g}
  {B η ε : ℝ}

/-- A small multiple less a large one has the sign of the second negated. -/
private theorem sign_mul_sub {D s m u M : ℝ} (hD : 0 ≤ D) (hs : |s| ≤ M) (hεm : ε ≤ m)
    (hlt : D * M < ε * |u|) : D * s - m * u ≠ 0 ∧ (0 < D * s - m * u ↔ u < 0) := by
  have hDs : |D * s| < ε * |u| := by
    rw [abs_mul, abs_of_nonneg hD]
    exact (mul_le_mul_of_nonneg_left hs hD).trans_lt hlt
  obtain ⟨h1, h2⟩ := abs_lt.1 hDs
  rcases lt_trichotomy u 0 with hu | hu | hu
  · rw [abs_of_neg hu] at h1 h2
    have : 0 < D * s - m * u := by nlinarith
    exact ⟨this.ne', iff_of_true this hu⟩
  · rw [hu, abs_zero, mul_zero] at hDs
    exact absurd hDs (abs_nonneg _).not_gt
  · rw [abs_of_pos hu] at h1 h2
    have : D * s - m * u < 0 := by nlinarith
    exact ⟨this.ne, iff_of_false this.not_gt hu.not_gt⟩

namespace CrossingFrame.IsFine

variable (hF : F.IsFine B η ε)
include hF

/-- In every child of a thin cut the resolution is a signed level. -/
theorem eventually_isSignedLevel_child (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hcol : ∀ x ∈ P.side, P.height x ≤ ε → g x = P.sign x) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C : Piece N, P.IsChildOfWidth φ δ C →
      C.IsSignedLevel (P.resolution φ g ε) := by
  have hε := hF.eps_pos
  obtain ⟨b, hb, hbD⟩ := hF.exists_pos_le_gauge hφ hg
  obtain ⟨a₁, ha₁⟩ := P.isCompact_side.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨a₂, ha₂⟩ :=
    P.isCompact_side.exists_bound_of_continuousOn P.contMDiff_sign.continuous.continuousOn
  set M := max 1 (max a₁ a₂)
  have hM : 1 ≤ M := le_max_left _ _
  filter_upwards [Ioo_mem_nhdsGT (lt_min (mul_pos hb hF.height_pos)
    (lt_min hε (show 0 < ε * (ε ^ 2 / (2 * M ^ 2)) by positivity)))] with δ hδ C hC
  obtain ⟨hδb, hδε, hδM⟩ := And.imp id lt_min_iff.1 (lt_min_iff.1 hδ.2)
  obtain ⟨-, -, ⟨U, hU, hCU, heq⟩, hsign, -⟩ := id hC
  have hres := contMDiff_resolution (ε := ε) hφ hg
  have hH := P.isCompactSide.contMDiff
  have hpos : ∀ x ∈ C.side, 0 < P.height x ∧ 0 < cutGauge φ x := fun x hx => by
    obtain ⟨h1, h2⟩ := hC.side_subset hx
    exact ⟨h1, Complex.normSq_pos.2
      (sub_ne_zero.2 fun h => h2 ⟨(show 0 < P.height x from h1).le, h⟩)⟩
  have hedge : ∀ x, C.height x = 0 → x ∈ C.side ∧ cutGauge φ x * P.height x = δ := fun x hx =>
    ⟨hx.ge, sub_eq_zero.1 ((hC.height_eq hx.ge).symm.trans hx)⟩
  -- on the edge of the cut the two signs agree
  have hagree : ∀ x, C.height x = 0 → (P.resolution φ g ε x = 0 ↔ P.cutSign φ x = 0) ∧
      (0 < P.resolution φ g ε x ↔ 0 < P.cutSign φ x) := fun x hx => by
    obtain ⟨hxC, hprod⟩ := hedge x hx
    obtain ⟨hH0, hD0⟩ := hpos x hxC
    have hxs : x ∈ P.side := hH0.le
    rcases le_or_gt (P.height x) ε with hle | hgt
    · have : P.resolution φ g ε x = P.cutSign φ x := by
        rw [resolution, cutSign, heightProfile_of_le hε hle, hcol x hxs hle]
      rw [this]
      exact ⟨Iff.rfl, Iff.rfl⟩
    set D := cutGauge φ x
    have hDε : D * ε < δ := hprod ▸ mul_lt_mul_of_pos_left hgt hD0
    have hD1 : D < 1 := by
      by_contra! h
      nlinarith
    have hDM : D < ε ^ 2 / (2 * M ^ 2) :=
      lt_of_mul_lt_mul_left (by linarith : ε * D < ε * (ε ^ 2 / (2 * M ^ 2))) hε.le
    rw [lt_div_iff₀ (by positivity)] at hDM
    have e := normSq_sub_one_eq (hφ.norm_eq_one x hxs)
    change D = 2 * (1 - (φ x).re) at e
    have hu : D / 2 ≤ (φ x).im ^ 2 := by
      have h1 : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one x hxs, one_pow]
      nlinarith
    have hlt : D * M < ε * |(φ x).im| := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, mul_pow, sq_abs]
      nlinarith [mul_lt_mul_of_pos_left hDM hD0, mul_le_mul_of_nonneg_left hu (sq_nonneg ε)]
    obtain ⟨p1, p2⟩ := sign_mul_sub (s := g x) (m := heightProfile ε (P.height x)) hD0.le
      ((ha₁ x hxs).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_min hgt.le le_rfl).trans (min_le_heightProfile hε)) hlt
    obtain ⟨q1, q2⟩ := sign_mul_sub (s := P.sign x) (m := P.height x) hD0.le
      ((ha₂ x hxs).trans ((le_max_right _ _).trans (le_max_right _ _))) hgt.le hlt
    exact ⟨iff_of_false p1 q1, p2.trans q2.symm⟩
  refine ⟨hres, fun x hx h0 he => ?_, fun x hx h0 => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨v, hv, -⟩ := hF.regular hφ hg (hpos x hx).1 (hpos x hx).2 h0
    simp [mvfderiv, he] at hv
  · obtain ⟨hxC, hprod⟩ := hedge x hx
    obtain ⟨hH0, hD0⟩ := hpos x hxC
    have hle : P.height x ≤ η := le_of_not_gt fun hgt =>
      (mul_le_mul (hbD x hH0.le hgt.le hD0 h0) hgt.le hF.height_pos.le hD0.le).not_gt
        (hprod.trans_lt hδb)
    obtain ⟨-, v, hv0, -, hvc⟩ := hF.exists_descent hφ hg hH0 hD0 h0 hle δ
    obtain ⟨w, hw, -⟩ := hF.regular hφ hg hH0 hD0 h0
    have hcut := contMDiff_cutHeight (P := P) hφ.contMDiff δ
    rw [((heq.eventuallyEq_of_mem (hU.mem_nhds (hCU hxC))).prodMk
      (EventuallyEq.refl (𝓝 x) (P.resolution φ g ε))).mfderiv_eq]
    refine (surjective_mfderiv_pair_iff ((hcut x).mdifferentiableAt (by simp))
      ((hres x).mdifferentiableAt (by simp))).2 fun a c => ?_
    let Cc : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) (P.cutHeight φ δ) x
    let R : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) (P.resolution φ g ε) x
    let v' : EuclideanSpace ℝ (Fin 3) := v
    let w' : EuclideanSpace ℝ (Fin 3) := w
    refine ⟨((a - c / R w' * Cc w') / Cc v') • v' + (c / R w') • w', ?_, ?_⟩
    · show Cc _ = a
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        div_mul_cancel₀ _ (show Cc v' ≠ 0 from hvc.ne')]
      ring
    · show R _ = c
      rw [map_add, map_smul, map_smul, show R v' = 0 from hv0, smul_zero, zero_add, smul_eq_mul,
        div_mul_cancel₀ _ (show R w' ≠ 0 from hw.ne')]
  · exact (hagree x hx).1.trans (hsign x hx).2.symm
  · exact (hagree x hx).2.trans (hsign x hx).1.symm

end CrossingFrame.IsFine

end Canon.Sutured.Piece

end
