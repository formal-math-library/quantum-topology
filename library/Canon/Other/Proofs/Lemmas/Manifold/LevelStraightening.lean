import Canon.Other.Proofs.Lemmas.Analysis.ArcExtension
import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Lemmas.Manifold.LevelMotions
import Canon.Other.Proofs.Lemmas.Manifold.TransverseHomotopy
import Canon.Other.Proofs.Lemmas.Topology.ArcWinding

/-!
# Plane arcs straightened through levels

Two systems of arcs of the plane `y = 0` inside a region, with the same germs at the ends and no
winding gap of the velocities, are carried onto each other with their framings by a motion of the
region, as soon as each arc of the one is homotopic to that of the other avoiding the ends of the
arcs that are to lie beyond it. The arcs are sheared into separate levels, where they rise and so
are moved along the homotopies by motions that keep the levels.

## Main results

* `Canon.exists_levelStraightening`
-/

noncomputable section

open Set Function Topology Metric Filter Complex
open scoped Manifold ContDiff

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The differential of a diffeomorphism of space is injective. -/
private theorem injective_fderiv (Φ : E3 ≃ₘ^∞⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) (p : E3) :
    Injective (fderiv ℝ Φ p) := by
  have h : Injective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) Φ p) :=
    (Φ.mfderivToContinuousLinearEquiv (by simp) p).injective
  rwa [mfderiv_eq_fderiv] at h

/-- The differential in space of a jointly smooth family depends continuously on both. -/
private theorem continuous_fderiv_family {Φ : ℝ → E3 → E3}
    (h : ContDiff ℝ ∞ fun p : ℝ × E3 ↦ Φ p.1 p.2) :
    Continuous fun p : ℝ × E3 ↦ fderiv ℝ (Φ p.1) p.2 := by
  have e : ∀ p : ℝ × E3, fderiv ℝ (Φ p.1) p.2 =
      (fderiv ℝ (fun q : ℝ × E3 ↦ Φ q.1 q.2) p).comp (ContinuousLinearMap.inr ℝ ℝ E3) :=
    fun ⟨u, x⟩ ↦ by
      exact ((h.differentiable (by simp) (u, x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right u x)).fderiv
  simp_rw [e]
  exact (h.continuous_fderiv (by simp)).clm_comp continuous_const

/-- A map that keeps levels has horizontal differentials on horizontal vectors. -/
private theorem slicePoint_sliceCoord_fderiv {Φ : E3 → E3} (hΦ : ∀ p, Φ p 1 = p 1) {p : E3}
    (hd : DifferentiableAt ℝ Φ p) (n : ℂ) :
    slicePoint (sliceCoord (fderiv ℝ Φ p (slicePoint n))) = fderiv ℝ Φ p (slicePoint n) := by
  refine slicePoint_sliceCoord ?_
  have h := ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp p
    hd.hasFDerivAt).unique
    (((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ hΦ q))
  simpa using congrArg (fun f : E3 →L[ℝ] ℝ ↦ f (slicePoint n)) h

/-- A map that shears the plane by `h` near a point has the sheared differential there. -/
private theorem fderiv_shear {S : E3 → E3} {h : ℂ → ℝ} {η : ℝ} (hh : ContDiff ℝ ∞ h)
    (hS : Differentiable ℝ S)
    (hshear : ∀ q, |h q| < η → S (slicePoint q) = slicePoint q + h q • sliceNormal) {q : ℂ}
    (hq : |h q| < η) (n : ℂ) :
    fderiv ℝ S (slicePoint q) (slicePoint n) = slicePoint n + fderiv ℝ h q n • sliceNormal := by
  have hev : (fun q ↦ slicePoint q + h q • sliceNormal) =ᶠ[𝓝 q] fun q ↦ S (slicePoint q) := by
    filter_upwards [(isOpen_lt hh.continuous.abs continuous_const).mem_nhds hq] with p hp
    exact (hshear p hp).symm
  have h1 := ((hS _).hasFDerivAt.comp q slicePoint.hasFDerivAt).unique
    ((slicePoint.hasFDerivAt.fun_add
      ((hh.differentiable (by simp) q).hasFDerivAt.smul_const sliceNormal)).congr_of_eventuallyEq
      hev.symm)
  simpa using congrArg (fun f : ℂ →L[ℝ] E3 ↦ f n) h1

/-- A vector and a quarter turn of it, lifted anyhow, are independent. -/
theorem linearIndependent_turn {v : ℂ} (hv : v ≠ 0) (a b : ℝ) :
    LinearIndependent ℝ ![slicePoint v + a • sliceNormal,
      slicePoint (I * v) + b • sliceNormal] := by
  refine LinearIndependent.pair_iff.2 fun x y h ↦ ?_
  have h1 := congrArg sliceCoord h
  simp only [map_add, map_smul, sliceCoord_slicePoint, sliceCoord_sliceNormal, smul_zero, add_zero,
    map_zero, real_smul] at h1
  have h2 : ((x : ℂ) + y * I) * v = 0 := by linear_combination h1
  have h3 := (mul_eq_zero.1 h2).resolve_right hv
  exact ⟨by simpa using congrArg Complex.re h3, by simpa using congrArg Complex.im h3⟩

/-- A vector that leaves the plane and one in it are independent. -/
theorem linearIndependent_level {v w : ℂ} {a : ℝ} (ha : a ≠ 0) (hw : w ≠ 0) :
    LinearIndependent ℝ ![slicePoint v + a • sliceNormal, slicePoint w] := by
  refine LinearIndependent.pair_iff.2 fun x y h ↦ ?_
  have h1 : x * a = 0 := by
    simpa using congrArg (fun p : E3 ↦ p 1) h
  obtain rfl := (mul_eq_zero.1 h1).resolve_right ha
  have h2 := congrArg sliceCoord h
  simp only [zero_smul, zero_add, map_smul, sliceCoord_slicePoint, map_zero] at h2
  exact ⟨rfl, (smul_eq_zero.1 h2).resolve_right hw⟩

/-- The rise of an arc to its level: from zero near the ends to the affine profile between `τ`
and `1 - τ`. -/
private def levelProfile (τ μ κ t : ℝ) : ℝ :=
  μ * (Real.smoothTransition ((t - τ / 2) / (τ / 2)) *
    Real.smoothTransition ((1 - τ / 2 - t) / (τ / 2)) * (1 + κ * (t - 1 / 2)))

/-- The parameter that an affine profile gives the level `y`. -/
private def levelParameter (μ κ y : ℝ) : ℝ := 1 / 2 + (y / μ - 1) / κ

private theorem contDiff_levelProfile (τ μ κ : ℝ) : ContDiff ℝ ∞ (levelProfile τ μ κ) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_const.mul (((hs.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (hs.comp ((contDiff_const.sub contDiff_id).div_const _))).mul
      (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))))

private theorem levelProfile_of_mem {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc τ (1 - τ)) (μ κ : ℝ) :
    levelProfile τ μ κ t = μ * (1 + κ * (t - 1 / 2)) := by
  have h2 : 0 < τ / 2 := by linarith
  rw [levelProfile, Real.smoothTransition.one_of_one_le ((one_le_div h2).2 (by linarith [ht.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div h2).2 (by linarith [ht.2])), one_mul, one_mul]

private theorem levelProfile_of_notMem {τ t : ℝ} (hτ : 0 < τ)
    (ht : t ∉ Icc (τ / 2) (1 - τ / 2)) (μ κ : ℝ) : levelProfile τ μ κ t = 0 := by
  have h2 : 0 < τ / 2 := by linarith
  rcases not_and_or.1 ht with h | h
  · rw [levelProfile, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) h2.le)]
    ring
  · rw [levelProfile, Real.smoothTransition.zero_of_nonpos (x := (1 - τ / 2 - t) / (τ / 2))
      (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) h2.le)]
    ring

private theorem abs_affine_le {κ δ t : ℝ} (hκ : |κ| = δ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |κ * (t - 1 / 2)| ≤ δ / 2 := by
  rw [abs_mul, hκ]
  calc δ * |t - 1 / 2| ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left
        (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (hκ ▸ abs_nonneg κ)
    _ = δ / 2 := by ring

private theorem abs_levelProfile_le {τ μ κ t : ℝ} (hκ : |κ| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |levelProfile τ μ κ t| ≤ 2 * |μ| := by
  have h1 := abs_le.1 (abs_affine_le rfl ht (κ := κ))
  rw [levelProfile, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_nonneg (Real.smoothTransition.nonneg _), mul_comm 2 |μ|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg μ)
  calc _ ≤ 1 * 2 := mul_le_mul (mul_le_one₀ (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) zero_le_one
    _ = 2 := one_mul 2

private theorem levelProfile_parameter {μ κ : ℝ} (hμ : μ ≠ 0) (hκ : κ ≠ 0) (y : ℝ) :
    μ * (1 + κ * (levelParameter μ κ y - 1 / 2)) = y := by
  unfold levelParameter
  field_simp
  ring

private theorem levelParameter_profile {τ μ κ t : ℝ} (hτ : 0 < τ) (hμ : μ ≠ 0) (hκ : κ ≠ 0)
    (ht : t ∈ Icc τ (1 - τ)) : levelParameter μ κ (levelProfile τ μ κ t) = t := by
  rw [levelProfile_of_mem hτ ht, levelParameter]
  field_simp
  ring

/-- A risen arc meets the band of another only in its own rises or, if it is the same arc with the
rise that passes the band, at the parameter itself. -/
private theorem levelProfile_band {τ δ μ μ' κ κ' t : ℝ} (hτ : 0 < τ) (hδ : δ ≤ 1)
    (hμ : μ ≠ 0) (hκ : |κ| = δ) (hκ0 : κ ≠ 0) (hκ' : |κ'| = δ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hsep : |μ'| < |μ| → (1 + δ) * |μ'| < (1 - δ) * |μ|)
    (hsep' : |μ| < |μ'| → (1 + δ) * |μ| < (1 - δ) * |μ'|)
    (hsame : μ' = μ → κ' = κ)
    (hu : levelParameter μ κ (levelProfile τ μ' κ' t) ∈ Icc τ (1 - τ)) :
    (μ' = μ ∧ t ∈ Icc τ (1 - τ) ∧ levelParameter μ κ (levelProfile τ μ' κ' t) = t) ∨
      (t ∉ Icc τ (1 - τ) ∧ ((0 < μ * μ' ∧ |μ| < |μ'|) ∨
        (μ' = μ ∧ ((0 < κ → 1 - τ < t) ∧ (κ < 0 → t < τ))))) := by
  set u := levelParameter μ κ (levelProfile τ μ' κ' t) with hu'
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hτ.le.trans hu.1, hu.2.trans (by linarith)⟩
  set β := Real.smoothTransition ((t - τ / 2) / (τ / 2)) *
    Real.smoothTransition ((1 - τ / 2 - t) / (τ / 2)) with hβ
  have hβ0 : 0 ≤ β := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hβ1 : β ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have key : μ' * (β * (1 + κ' * (t - 1 / 2))) = μ * (1 + κ * (u - 1 / 2)) :=
    (levelProfile_parameter hμ hκ0 (levelProfile τ μ' κ' t)).symm
  have hA' := abs_le.1 (abs_affine_le hκ' ht)
  have hA := abs_le.1 (abs_affine_le hκ huI)
  have hApos : 0 < 1 + κ * (u - 1 / 2) := by linarith
  have hApos' : 0 < 1 + κ' * (t - 1 / 2) := by linarith
  have habs : |μ'| * (β * (1 + κ' * (t - 1 / 2))) = |μ| * (1 + κ * (u - 1 / 2)) := by
    have h := congrArg abs key
    rwa [abs_mul μ', abs_mul μ, abs_of_nonneg (mul_nonneg hβ0 hApos'.le), abs_of_pos hApos] at h
  have hsign : 0 < μ * μ' := by
    have h1 : 0 < μ * (μ * (1 + κ * (u - 1 / 2))) := by
      rw [← mul_assoc]; exact mul_pos (mul_self_pos.2 hμ) hApos
    rw [← key, ← mul_assoc] at h1
    exact pos_of_mul_pos_left h1 (mul_nonneg hβ0 hApos'.le)
  have hμ0 := abs_pos.2 hμ
  rcases lt_trichotomy |μ'| |μ| with hlt | heq | hgt
  · exfalso
    have h1 : |μ'| * (β * (1 + κ' * (t - 1 / 2))) ≤ |μ'| * (1 + δ) :=
      mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hApos'.le hβ1).trans (by linarith))
        (abs_nonneg _)
    have h2 : |μ| * (1 - δ) ≤ |μ| * (1 + κ * (u - 1 / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0.le
    linarith [hsep hlt]
  · obtain rfl : μ' = μ := by
      rcases abs_eq_abs.1 heq with h | h
      · exact h
      · exfalso; rw [h] at hsign; linarith [mul_self_pos.2 hμ]
    obtain rfl := hsame rfl
    have hβA := mul_left_cancel₀ hμ key
    by_cases htm : t ∈ Icc τ (1 - τ)
    · exact Or.inl ⟨rfl, htm, levelParameter_profile hτ hμ hκ0 htm⟩
    refine Or.inr ⟨htm, Or.inr ⟨rfl, fun hpos ↦ ?_, fun hneg ↦ ?_⟩⟩
    all_goals
      have hle : κ' * (u - 1 / 2) ≤ κ' * (t - 1 / 2) := by
        linarith [mul_le_of_le_one_left hApos'.le hβ1]
    · rcases not_and_or.1 htm with h | h
      · exfalso; linarith [le_of_mul_le_mul_left hle hpos, not_le.1 h, hu.1]
      · exact not_le.1 h
    · rcases not_and_or.1 htm with h | h
      · exact not_le.1 h
      · exfalso
        have : t - 1 / 2 ≤ u - 1 / 2 := le_of_mul_le_mul_left (by linarith : (-κ') * (t - 1 / 2) ≤
          (-κ') * (u - 1 / 2)) (neg_pos.2 hneg)
        linarith [not_le.1 h, hu.2]
  · by_cases htm : t ∈ Icc τ (1 - τ)
    · exfalso
      have hb : β = 1 := by
        have h2 : 0 < τ / 2 := by linarith
        rw [hβ, Real.smoothTransition.one_of_one_le ((one_le_div h2).2 (by linarith [htm.1])),
          Real.smoothTransition.one_of_one_le ((one_le_div h2).2 (by linarith [htm.2])), mul_one]
      rw [hb, one_mul] at habs
      have h1 : |μ'| * (1 - δ) ≤ |μ'| * (1 + κ' * (t - 1 / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h2 : |μ| * (1 + κ * (u - 1 / 2)) ≤ |μ| * (1 + δ) :=
        mul_le_mul_of_nonneg_left (by linarith) hμ0.le
      linarith [hsep' hgt]
    · exact Or.inr ⟨htm, Or.inl ⟨hsign, hgt⟩⟩

/-- A field on the slice at parameters of levels: the velocity of a homotopy run by a smooth
step. -/
private theorem exists_stepVelocity {Γ : ℝ × ℝ → ℂ} (hΓ : ContDiff ℝ ∞ Γ) {γ : ℝ → ℂ} {L : ℝ}
    (hΓr : ∀ s t, t ∉ Ioo L (1 - L) → Γ (s, t) = γ t) :
    ∃ V : ℝ × ℝ → ℂ, ContDiff ℝ ∞ V ∧
      (∀ s t, HasDerivAt (fun s ↦ Γ (Real.smoothTransition s, t)) (V (s, t)) s) ∧
      (∀ s t, t ∉ Ioo L (1 - L) → V (s, t) = 0) ∧ ∀ s t, s ∉ Icc (0 : ℝ) 1 → V (s, t) = 0 := by
  set σ := Real.smoothTransition
  have hF : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ Γ (σ p.1, p.2) :=
    hΓ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hd : ∀ s t, HasDerivAt (fun s ↦ Γ (σ s, t))
      (fderiv ℝ (fun q : ℝ × ℝ ↦ Γ (σ q.1, q.2)) (s, t) (1, 0)) s := fun s t ↦ by
    have h := (hF.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    exact h
  refine ⟨fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ Γ (σ q.1, q.2)) p (1, 0),
    (hF.fderiv_right (by simp)).clm_apply contDiff_const, hd, fun s t ht ↦ ?_, fun s t hs ↦ ?_⟩
  · refine (hd s t).unique ?_
    rw [show (fun s ↦ Γ (σ s, t)) = fun _ ↦ γ t from funext fun s ↦ hΓr _ t ht]
    exact hasDerivAt_const s _
  · refine (hd s t).unique ((hasDerivAt_const s (Γ (σ s, t))).congr_of_eventuallyEq ?_)
    rcases not_and_or.1 hs with h | h
    · filter_upwards [Iio_mem_nhds (not_le.1 h)] with u hu
      simp [σ, Real.smoothTransition.zero_of_nonpos (le_of_lt hu),
        Real.smoothTransition.zero_of_nonpos (not_le.1 h).le]
    · filter_upwards [Ioi_mem_nhds (not_le.1 h)] with u hu
      simp [σ, Real.smoothTransition.one_of_one_le (le_of_lt hu),
        Real.smoothTransition.one_of_one_le (not_le.1 h).le]

/-- The framing of one lifted arc under a motion that keeps levels and rests near its straight
parts. -/
private theorem isTransverselyHomotopic_levels {γ γ' : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (hd' : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ' t ≠ 0) {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1 / 2)
    (heq : EqOn γ' γ (Icc 0 L ∪ Icc (1 - L) 1)) {ρ a a' : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρd : ∀ t ∈ Icc L (1 - L), deriv ρ t ≠ 0) (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a')
    (ha0 : ∀ t ∈ ({0, 1} : Set ℝ), a t = 0 ∧ a' t = 0)
    {M : ℝ → (E3 ≃ₘ^∞⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3)}
    (hM : ContDiff ℝ ∞ fun p : ℝ × E3 ↦ M p.1 p.2) (hM0 : ∀ p, M 0 p = p)
    (hMlev : ∀ u p, M u p 1 = p 1)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc L (1 - L) → ∀ u,
      M u =ᶠ[𝓝 (slicePoint (γ t) + ρ t • sliceNormal)] id)
    (hMc : ∀ t ∈ Icc (0 : ℝ) 1, M 1 (slicePoint (γ t) + ρ t • sliceNormal) =
      slicePoint (γ' t) + ρ t • sliceNormal)
    (hturn : HasWindingGap (deriv γ) (deriv γ') 0 1 0) :
    IsTransverselyHomotopic (fun t ↦ slicePoint (γ' t) + ρ t • sliceNormal)
      (fun t ↦ fderiv ℝ (M 1) (slicePoint (γ t) + ρ t • sliceNormal)
        (slicePoint (I * deriv γ t) + a t • sliceNormal))
      (fun t ↦ slicePoint (I * deriv γ' t) + a' t • sliceNormal) := by
  set c : ℝ → E3 := fun t ↦ slicePoint (γ t) + ρ t • sliceNormal with hc
  set c' : ℝ → E3 := fun t ↦ slicePoint (γ' t) + ρ t • sliceNormal with hc'
  have hcs : ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ c' :=
    ⟨(slicePoint.contDiff.comp hγ).add (hρ.smul contDiff_const),
      (slicePoint.contDiff.comp hγ').add (hρ.smul contDiff_const)⟩
  have hMd : ∀ u, Differentiable ℝ (M u) := fun u ↦
    (M u).contMDiff.contDiff.differentiable (by simp)
  have hv : ContDiff ℝ ∞ fun t ↦ I * deriv γ t :=
    contDiff_const.mul ((contDiff_infty_iff_deriv.1 hγ).2)
  have hv' : ContDiff ℝ ∞ fun t ↦ I * deriv γ' t :=
    contDiff_const.mul ((contDiff_infty_iff_deriv.1 hγ').2)
  set n : ℝ → ℂ := fun t ↦ I * deriv γ t with hn
  set n' : ℝ → ℂ := fun t ↦ I * deriv γ' t with hn'
  have hcd : ∀ t, deriv c t = slicePoint (deriv γ t) + deriv ρ t • sliceNormal ∧
      deriv c' t = slicePoint (deriv γ' t) + deriv ρ t • sliceNormal := fun t ↦
    ⟨((slicePoint.hasFDerivAt.comp_hasDerivAt t (hγ.differentiable (by simp) t).hasDerivAt).add
        ((hρ.differentiable (by simp) t).hasDerivAt.smul_const _)).deriv,
      ((slicePoint.hasFDerivAt.comp_hasDerivAt t (hγ'.differentiable (by simp) t).hasDerivAt).add
        ((hρ.differentiable (by simp) t).hasDerivAt.smul_const _)).deriv⟩
  -- the horizontal field carried by the levels
  let B : ℝ → ℝ → ℂ := fun u t ↦ sliceCoord (fderiv ℝ (M u) (c t) (slicePoint (n t)))
  have hBc : Continuous (uncurry B) := sliceCoord.continuous.comp
    (((continuous_fderiv_family (Φ := fun u ↦ ⇑(M u)) hM).comp
      (continuous_fst.prodMk (hcs.1.continuous.comp continuous_snd))).clm_apply
      (slicePoint.continuous.comp (hv.continuous.comp continuous_snd)))
  have hBp : ∀ u t, slicePoint (B u t) = fderiv ℝ (M u) (c t) (slicePoint (n t)) := fun u t ↦
    slicePoint_sliceCoord_fderiv (hMlev u) (hMd u _) _
  have hnne : ∀ t ∈ Icc (0 : ℝ) 1, n t ≠ 0 ∧ n' t ≠ 0 := fun t ht ↦
    ⟨mul_ne_zero I_ne_zero (hd t ht), mul_ne_zero I_ne_zero (hd' t ht)⟩
  have hBne : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, B u t ≠ 0 := fun u t ht h ↦ (hnne t ht).1 <|
    slicePoint_injective (injective_fderiv (M u) (c t) (by
      rw [map_zero, map_zero, ← hBp, h, map_zero]))
  have hBout : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo L (1 - L) → B u t = n t := by
    intro u
    have hBrest : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc L (1 - L) → B u t = n t := fun t ht htn ↦ by
      simp only [B]
      rw [(hrest t ht htn u).fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply,
        sliceCoord_slicePoint]
    have hcu : Continuous fun t ↦ B u t - n t :=
      (hBc.comp (Continuous.prodMk continuous_const continuous_id)).sub hv.continuous
    intro t ht htn
    have hcl : ∀ x, x ∈ closure (Ico (0 : ℝ) L ∪ Ioc (1 - L) 1) → B u x - n x = 0 := by
      intro x hx
      refine (isClosed_singleton.preimage hcu).closure_subset_iff.2 (fun y hy ↦ ?_) hx
      rcases hy with hy | hy
      · exact sub_eq_zero.2 (hBrest y ⟨hy.1, by linarith [hy.2]⟩ fun h ↦ absurd h.1 (not_le.2 hy.2))
      · exact sub_eq_zero.2 (hBrest y ⟨by linarith [hy.1], hy.2⟩ fun h ↦ absurd h.2 (not_le.2 hy.1))
    refine sub_eq_zero.1 (hcl t ?_)
    rw [closure_union, closure_Ico hL0.ne, closure_Ioc (by linarith : 1 - L ≠ (1 : ℝ))]
    rcases not_and_or.1 htn with h | h
    · exact Or.inl ⟨ht.1, not_lt.1 h⟩
    · exact Or.inr ⟨not_lt.1 h, ht.2⟩
  have hn'out : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo L (1 - L) → n' t = n t := fun t ht htn ↦ by
    simp only [hn, hn']
    rcases not_and_or.1 htn with h | h
    · rw [deriv_eqOn_of_eqOn_Icc hL0 (hγ'.differentiable (by simp))
        (hγ.differentiable (by simp)) (heq.mono subset_union_left) ⟨ht.1, not_lt.1 h⟩]
    · rw [deriv_eqOn_of_eqOn_Icc (by linarith : 1 - L < 1) (hγ'.differentiable (by simp))
        (hγ.differentiable (by simp)) (heq.mono subset_union_right) ⟨not_lt.1 h, ht.2⟩]
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hout0 : (0 : ℝ) ∉ Ioo L (1 - L) := fun h ↦ by linarith [h.1]
  have hout1 : (1 : ℝ) ∉ Ioo L (1 - L) := fun h ↦ by linarith [h.2]
  -- no gap, so a logarithm
  obtain ⟨ℓ, hℓ, hℓe, hℓ0, hℓ1⟩ : HasWindingGap (B 1) n' 0 1 0 := by
    have h1 := hasWindingGap_of_homotopy zero_le_one hBc.continuousOn
      (fun p hp ↦ hBne p.1 p.2 hp.2)
      (fun s _ ↦ by rw [uncurry_apply_pair, uncurry_apply_pair, hBout s 0 h0I hout0,
        hBout 0 0 h0I hout0])
      (fun s _ ↦ by rw [uncurry_apply_pair, uncurry_apply_pair, hBout s 1 h1I hout1,
        hBout 0 1 h1I hout1])
    have h2 : HasWindingGap n n' 0 1 0 := hturn.of_ratio hd fun t _ ↦ by
      simp only [hn, hn']; ring
    have h3 : EqOn n (B 0) (Icc 0 1) := fun t _ ↦ by
      simp only [B]
      rw [show ⇑(M 0) = id from funext hM0, fderiv_id, ContinuousLinearMap.id_apply,
        sliceCoord_slicePoint]
    simpa using ((h1.congr h3 fun _ _ ↦ rfl).symm.trans h2)
  have hℓout : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo L (1 - L) → ℓ t = 0 := fun t ht htn ↦ by
    have key : ∀ u v w, u ≤ v → Icc u v ⊆ Icc (0 : ℝ) 1 → (∀ x ∈ Icc u v, x ∉ Ioo L (1 - L)) →
        w ∈ Icc u v → t ∈ Icc u v → ℓ w = 0 → ℓ t = 0 := fun u v w huv hs hno hw ht' hw0 ↦ by
      have := sub_eq_sub_of_exp_eqOn isPreconnected_Icc (hℓ.mono hs)
        (continuousOn_const (c := (0 : ℂ))) (fun x hx ↦ ?_) hw ht'
      · simpa [hw0] using this
      · have h4 := hℓe x (hs hx)
        rw [hBout 1 x (hs hx) (hno x hx), hn'out x (hs hx) (hno x hx)] at h4
        rw [exp_zero]
        exact mul_right_cancel₀ (hnne x (hs hx)).1 (h4.trans (one_mul _).symm)
    rcases not_and_or.1 htn with h | h
    · exact key 0 L 0 hL0.le (Icc_subset_Icc le_rfl (by linarith))
        (fun x hx h' ↦ absurd h'.1 (not_lt.2 hx.2)) (left_mem_Icc.2 hL0.le)
        ⟨ht.1, not_lt.1 h⟩ hℓ0
    · exact key (1 - L) 1 1 (by linarith) (Icc_subset_Icc (by linarith) le_rfl)
        (fun x hx h' ↦ absurd h'.2 (not_lt.2 hx.1)) (right_mem_Icc.2 (by linarith))
        ⟨not_lt.1 h, ht.2⟩ (by simpa using hℓ1)
  have hB1 : ContDiff ℝ ∞ (B 1) := sliceCoord.contDiff.comp
    ((((M 1).contMDiff.contDiff.fderiv_right (by simp)).comp hcs.1).clm_apply
      (slicePoint.contDiff.comp hv))
  have hℓd : ContDiffOn ℝ ∞ ℓ (Icc 0 1) := contDiffOn_of_exp_eq (f := fun t ↦ n' t * (B 1 t)⁻¹) hℓ
    (hv'.contDiffOn.mul (hB1.contDiffOn.inv fun t ht ↦ hBne 1 t ht))
    fun t ht ↦ (eq_mul_inv_iff_mul_eq₀ (hBne 1 t ht)).2 (hℓe t ht)
  -- upstairs
  have H1 : IsTransverselyHomotopic c (fun t ↦ slicePoint (n t) + a t • sliceNormal)
      (fun t ↦ slicePoint (n t)) := by
    refine .of_linear ((slicePoint.contDiff.comp hv).add (ha.smul contDiff_const)).contDiffOn
      (slicePoint.contDiff.comp hv).contDiffOn (fun u _ t ht ↦ ?_) fun t ht ↦ ⟨1, one_pos, ?_⟩
    · rw [(hcd t).1, show (1 - u) • (slicePoint (n t) + a t • sliceNormal) + u • slicePoint (n t) =
          slicePoint (n t) + ((1 - u) * a t) • sliceNormal by module]
      exact linearIndependent_turn (hd t ht) _ _
    · simp [(ha0 t ht).1]
  have H3 : IsTransverselyHomotopic c' (fun t ↦ slicePoint (n' t))
      (fun t ↦ slicePoint (n' t) + a' t • sliceNormal) := by
    refine .of_linear (slicePoint.contDiff.comp hv').contDiffOn
      ((slicePoint.contDiff.comp hv').add (ha'.smul contDiff_const)).contDiffOn
      (fun u _ t ht ↦ ?_) fun t ht ↦ ⟨1, one_pos, ?_⟩
    · rw [(hcd t).2, show (1 - u) • slicePoint (n' t) +
          u • (slicePoint (n' t) + a' t • sliceNormal) =
          slicePoint (n' t) + (u * a' t) • sliceNormal by module]
      exact linearIndependent_turn (hd' t ht) _ _
    · simp [(ha0 t ht).2]
  have H2 : IsTransverselyHomotopic c' (fun t ↦ slicePoint (B 1 t))
      (fun t ↦ slicePoint (n' t)) := by
    have hmul : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo L (1 - L) → ∀ u : ℝ,
        exp ((u : ℂ) * ℓ t) * B 1 t = n' t := fun t ht htn u ↦ by
      rw [hℓout t ht htn, mul_zero, exp_zero, one_mul, hBout 1 t ht htn, hn'out t ht htn]
    refine ⟨fun p ↦ slicePoint (exp ((p.1 : ℂ) * ℓ p.2) * B 1 p.2), ?_, fun u _ t ht ↦ ?_,
      fun t ht ↦ ⟨by simp, ?_⟩, fun u _ t ht ↦ ⟨1, one_pos, ?_⟩⟩
    · exact slicePoint.contDiff.comp_contDiffOn
        (((ofRealCLM.contDiff.comp contDiff_fst).contDiffOn.mul
          (hℓd.comp contDiffOn_snd fun p hp ↦ hp.2)).cexp.mul
          (hB1.comp contDiff_snd).contDiffOn)
    · rw [(hcd t).2]
      show LinearIndependent ℝ ![_, slicePoint (exp ((u : ℂ) * ℓ t) * B 1 t)]
      by_cases htm : t ∈ Icc L (1 - L)
      · exact linearIndependent_level (hρd t htm) (mul_ne_zero (exp_ne_zero _) (hBne 1 t ht))
      · rw [hmul t ht (fun h ↦ htm (Ioo_subset_Icc_self h)) u]
        simpa using linearIndependent_turn (hd' t ht) (deriv ρ t) 0
    · show slicePoint (exp (((1 : ℝ) : ℂ) * ℓ t) * B 1 t) = _
      rw [ofReal_one, one_mul, hℓe t ht]
    · have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
      have htn : t ∉ Ioo L (1 - L) := by rcases ht with rfl | rfl <;> assumption
      show slicePoint (exp ((u : ℂ) * ℓ t) * B 1 t) = (1 : ℝ) • slicePoint (B 1 t)
      rw [hmul t htI htn u, hBout 1 t htI htn, hn'out t htI htn, one_smul]
  -- downstairs
  have hMc' : EqOn (fun t ↦ M 1 (c t)) c' (Icc 0 1) := fun t ht ↦ hMc t ht
  have hdMc := deriv_eqOn_of_eqOn_Icc one_pos
    ((hMd 1).comp (hcs.1.differentiable (by simp))) (hcs.2.differentiable (by simp)) hMc'
  have HM : IsTransverselyHomotopic c'
      (fun t ↦ fderiv ℝ (M 1) (c t) (slicePoint (n t) + a t • sliceNormal))
      (fun t ↦ slicePoint (B 1 t)) :=
    (H1.map (M 1).contMDiff.contDiff (injective_fderiv (M 1)) hcs.1).congr
      (fun t ht ↦ (hdMc ht).symm) (fun _ _ ↦ rfl) fun t _ ↦ hBp 1 t
  exact (HM.trans H2).trans H3

/-- Two systems of arcs in the slice of a region with the same germs are carried onto each other,
framings included, by a motion of the region. The arc `i` is to lie at levels near a multiple of
`lev i`; its homotopy avoids one of its own ends and the ends of the arcs beyond it, and the
velocities have no winding gap. -/
theorem exists_levelStraightening {D : Set E3} (hD : IsClosed D) {U : Set ℂ} (hU : IsOpen U)
    (hUD : ∀ q ∈ U, slicePoint q ∈ interior D ∧ 0 < q.im) {ι : Type*} [Finite ι]
    {γ γ' : ι → ℝ → ℂ} (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hγ' : ∀ i, ContDiff ℝ ∞ (γ' i))
    (hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ i) t ≠ 0)
    (hd' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ' i) t ≠ 0)
    (hinj : InjOn (fun p : ι × ℝ ↦ γ p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ) 1})
    (hinj' : InjOn (fun p : ι × ℝ ↦ γ' p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ) 1})
    {Z : Set ℂ} (hZ : IsClosed Z)
    (hmem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∈ U \ Z ∧ γ' i t ∈ U \ Z)
    (hend : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), γ i t ∉ U \ Z)
    {L : ℝ} (hL : L ∈ Ioo (0 : ℝ) (1 / 2))
    (heq : ∀ i, EqOn (γ' i) (γ i) (Icc 0 L ∪ Icc (1 - L) 1))
    {Γ : ι → ℝ × ℝ → ℂ} (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (hΓ0 : ∀ i t, Γ i (0, t) = γ i t)
    (hΓ1 : ∀ i, ∀ t ∈ Icc L (1 - L), Γ i (1, t) = γ' i t)
    (hΓr : ∀ i s t, t ∉ Ioo L (1 - L) → Γ i (s, t) = γ i t)
    (hΓU : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc L (1 - L), Γ i (s, t) ∈ U)
    {lev : ι → ℝ} (hlev : Injective lev) (hlev0 : ∀ i, lev i ≠ 0) {own : ι → Fin 2}
    (hown : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc L (1 - L),
      Γ i (s, t) ≠ γ i ((own i : ℕ) : ℝ))
    (havoid : ∀ i j, 0 < lev i * lev j → |lev i| < |lev j| → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc L (1 - L), Γ i (s, t) ≠ γ j 0 ∧ Γ i (s, t) ≠ γ j 1)
    (hturn : ∀ i, HasWindingGap (deriv (γ i)) (deriv (γ' i)) 0 1 0) :
    ∃ Φ : E3 → E3, IsHalfSpaceMotion D Φ ∧ (∀ q ∈ Z, Φ (slicePoint q) = slicePoint q) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Φ (slicePoint (γ i t)) = slicePoint (γ' i t)) ∧
      ∀ i, IsTransverselyHomotopic (fun t ↦ slicePoint (γ' i t))
        (fun t ↦ fderiv ℝ Φ (slicePoint (γ i t)) (slicePoint (I * deriv (γ i) t)))
        (fun t ↦ slicePoint (I * deriv (γ' i) t)) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨hL0, hL1⟩ := hL
  set σ := Real.smoothTransition
  have hσI : ∀ x, σ x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  -- the ends that the homotopy of an arc avoids
  let e : Fin 2 → ℝ → ℝ := fun b u ↦ if b = 1 then 1 - u else u
  have hec : ∀ b, Continuous (e b) := fun b ↦ by
    rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with h | h <;> simp [e, h] <;> fun_prop
  let Rel : ι → ι × Fin 2 → Prop := fun i jb ↦
    (0 < lev i * lev jb.1 ∧ |lev i| < |lev jb.1|) ∨ (jb.1 = i ∧ jb.2 = own i)
  let Km : ι → Set ℂ := fun i ↦ Γ i '' (Icc 0 1 ×ˢ Icc L (1 - L))
  have hKm : ∀ i, IsCompact (Km i) := fun i ↦
    (isCompact_Icc.prod isCompact_Icc).image (hΓ i).continuous
  have hKmU : ∀ i, Km i ⊆ U := fun i ↦ image_subset_iff.2 fun p hp ↦
    hΓU i p.1 hp.1 p.2 hp.2
  -- how short the rises are
  obtain ⟨τ, hτ0, hτL, hτE⟩ : ∃ τ, 0 < τ ∧ τ < L / 2 ∧ ∀ i jb, Rel i jb →
      ∀ u ∈ Icc 0 τ, γ jb.1 (e jb.2 u) ∉ Km i := by
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i jb, Rel i jb → γ jb.1 (e jb.2 τ) ∉ Km i := by
      refine eventually_all.2 fun i ↦ eventually_all.2 fun jb ↦ ?_
      by_cases hr : Rel i jb
      swap
      · exact Eventually.of_forall fun _ h ↦ absurd h hr
      refine (((hγ jb.1).continuous.comp (hec jb.2)).continuousAt.eventually
        ((hKm i).isClosed.isOpen_compl.mem_nhds ?_)).mono fun u hu _ ↦ hu
      rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, hst⟩
      obtain ⟨j, b⟩ := jb
      rcases hr with ⟨hsign, habs⟩ | ⟨h1, h2⟩
      · rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with rfl | rfl
        · exact (havoid i j hsign habs s hs t ht).1 (by simpa [e] using hst)
        · exact (havoid i j hsign habs s hs t ht).2 (by simpa [e] using hst)
      · simp only at h1 h2
        subst h1 h2
        refine hown j s hs t ht (hst.trans ?_)
        rcases Fin.exists_fin_two.1 ⟨own j, rfl⟩ with h | h <;> simp [e, h]
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (ε / 2) (L / 4), lt_min (half_pos hε) (by linarith),
      (min_le_right _ _).trans_lt (by linarith), fun i jb hr u hu ↦ hεP ?_ i jb hr⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    linarith [hu.2.trans (min_le_left (ε / 2) (L / 4))]
  let E : ι → Set ℂ := fun i ↦
    ⋃ jb : ι × Fin 2, ⋃ _ : Rel i jb, (fun u ↦ γ jb.1 (e jb.2 u)) '' Icc 0 τ
  have hE : ∀ i, IsClosed (E i) := fun i ↦
    (isCompact_iUnion fun (jb : ι × Fin 2) ↦ isCompact_iUnion fun (_ : Rel i jb) ↦
      isCompact_Icc.image ((hγ jb.1).continuous.comp (hec jb.2))).isClosed
  -- one compact plane set holds all that moves
  set J : Set ℝ := Icc (τ / 2) (1 - τ / 2)
  have hJ : ∀ t ∈ J, t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hS₀ : IsCompact (⋃ i, (Km i ∪ γ i '' J ∪ γ' i '' J)) := isCompact_iUnion fun i ↦
    ((hKm i).union (isCompact_Icc.image (hγ i).continuous)).union
      (isCompact_Icc.image (hγ' i).continuous)
  obtain ⟨C, hC, hSC, hCU⟩ := exists_compact_between hS₀ hU (iUnion_subset fun i ↦
    union_subset (union_subset (hKmU i) (image_subset_iff.2 fun t ht ↦ (hmem i t (hJ t ht)).1.1))
      (image_subset_iff.2 fun t ht ↦ (hmem i t (hJ t ht)).2.1))
  have hsub : ∀ i, Km i ∪ γ i '' J ∪ γ' i '' J ⊆ interior C := fun i ↦
    (subset_iUnion (fun i ↦ Km i ∪ γ i '' J ∪ γ' i '' J) i).trans hSC
  obtain ⟨η₁, hη₁, hshear⟩ := exists_shearMotion hD hUD hC hCU
  obtain ⟨η₂, hη₂, hlevel⟩ := exists_levelMotion hD hUD hC hCU
  -- the spread of the levels
  obtain ⟨δ, hδ0, hδ1, hδsep⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ i j, |lev i| < |lev j| →
      (1 + δ) * |lev i| < (1 - δ) * |lev j| := by
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i j, |lev i| < |lev j| →
        (1 + δ) * |lev i| < (1 - δ) * |lev j| := by
      refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
      by_cases h : |lev i| < |lev j|
      · exact ((by fun_prop : Continuous fun δ : ℝ ↦ (1 + δ) * |lev i|).continuousAt.eventually_lt
          (by fun_prop : Continuous fun δ : ℝ ↦ (1 - δ) * |lev j|).continuousAt
          (by simpa using h)).mono fun δ hδ _ ↦ hδ
      · exact Eventually.of_forall fun _ h' ↦ absurd h' h
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _, hεP ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hε) one_pos)]
    linarith [min_le_left (ε / 2) (1 : ℝ)]
  obtain ⟨ε, hε0, hεη⟩ : ∃ ε > 0, ∀ i, 2 * |ε * lev i| < min η₁ η₂ := by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, 2 * |ε * lev i| < min η₁ η₂ :=
      eventually_all.2 fun i ↦
        (by fun_prop : Continuous fun ε : ℝ ↦ 2 * |ε * lev i|).continuousAt.eventually
          (Iio_mem_nhds (by simpa using lt_min hη₁ hη₂))
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ε / 2, half_pos hε, hεP (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)⟩
  let κ : ι → ℝ := fun i ↦ if own i = 1 then δ else -δ
  have hκ : ∀ i, |κ i| = δ ∧ κ i ≠ 0 := fun i ↦ by
    rcases Fin.exists_fin_two.1 ⟨own i, rfl⟩ with h | h <;>
      simp [κ, h, abs_of_pos hδ0, hδ0.ne']
  let μ : ι → ℝ := fun i ↦ ε * lev i
  have hμ : ∀ i, μ i ≠ 0 := fun i ↦ mul_ne_zero hε0.ne' (hlev0 i)
  let ρ : ι → ℝ → ℝ := fun i ↦ levelProfile τ (μ i) (κ i)
  have hρ : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i ↦ contDiff_levelProfile _ _ _
  have hρlt : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |ρ i t| < min η₁ η₂ := fun i t ht ↦
    (abs_levelProfile_le ((hκ i).1.le.trans hδ1) ht).trans_lt (hεη i)
  -- the two shears
  have hZU : ∀ i, γ i '' J ⊆ interior C \ Z ∧ γ' i '' J ⊆ interior C \ Z := fun i ↦
    ⟨fun x hx ↦ ⟨hsub i (Or.inl (Or.inr hx)), by
      obtain ⟨t, ht, rfl⟩ := hx; exact (hmem i t (hJ t ht)).1.2⟩,
    fun x hx ↦ ⟨hsub i (Or.inr hx), by
      obtain ⟨t, ht, rfl⟩ := hx; exact (hmem i t (hJ t ht)).2.2⟩⟩
  obtain ⟨h, hh, ⟨Ch, hChc, hChO, hh0⟩, hhγ⟩ := exists_contDiff_extension_arcs hγ hd hinj hρ
    (fun _ ↦ isCompact_Icc) (fun _ ↦ hJ) (fun i _ ht ↦ levelProfile_of_notMem hτ0 ht _ _)
    (isOpen_interior.sdiff hZ) fun i ↦ (hZU i).1
  obtain ⟨h', hh', ⟨Ch', hChc', hChO', hh0'⟩, hhγ'⟩ := exists_contDiff_extension_arcs hγ' hd'
    hinj' hρ (fun _ ↦ isCompact_Icc) (fun _ ↦ hJ)
    (fun i _ ht ↦ levelProfile_of_notMem hτ0 ht _ _) (isOpen_interior.sdiff hZ) fun i ↦ (hZU i).2
  obtain ⟨S, hSm, hSh, hS0⟩ := hshear h hh fun q hq ↦
    hh0 q fun hq' ↦ hq (interior_subset (hChO hq').1)
  obtain ⟨S', hSm', hSh', hS0'⟩ := hshear h' hh' fun q hq ↦
    hh0' q fun hq' ↦ hq (interior_subset (hChO' hq').1)
  obtain ⟨R, hRm, hRS, -⟩ := hSm'.exists_inverse
  -- the field of the levels
  choose χ hχE hχK hχI using fun i ↦ exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ)
    (n := (⊤ : ℕ∞)) ((hE i).union isOpen_interior.isClosed_compl) (hKm i).isClosed
    (s := E i ∪ (interior C)ᶜ) (t := Km i) (disjoint_left.2 fun x hx hxK ↦ by
      rcases hx with hx | hx
      · obtain ⟨jb, hjb, u, hu, rfl⟩ := mem_iUnion₂.1 hx
        exact hτE i jb hjb u hu hxK
      · exact hx (hsub i (Or.inl (Or.inl hxK))))
  choose V hV hVd hVt hVs using fun i ↦ exists_stepVelocity (hΓ i) (hΓr i)
  let Y : ℝ → ℝ → ℂ → ℂ := fun s y q ↦
    ∑ i, χ i q • V i (s, levelParameter (μ i) (κ i) y)
  have hY : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ ↦ Y p.1 p.2.1 p.2.2 := by
    refine ContDiff.sum fun i _ ↦ ?_
    exact ((χ i).contMDiff.contDiff.comp (contDiff_snd.comp contDiff_snd)).smul
      ((hV i).comp (contDiff_fst.prodMk (contDiff_const.add
        ((((contDiff_fst.comp contDiff_snd).div_const _).sub contDiff_const).div_const _))))
  have hmid : Icc L (1 - L) ⊆ Icc τ (1 - τ) := Icc_subset_Icc (by linarith) (by linarith)
  have hI : Icc L (1 - L) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hL0.le (by linarith)
  have hYsupp : ∀ s y q, ¬(s ∈ Icc (-1 : ℝ) 2 ∧ |y| ≤ η₂ ∧ q ∈ C) → Y s y q = 0 := by
    intro s y q hn
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_contra hne
    obtain ⟨h1, h2⟩ := smul_ne_zero_iff.1 hne
    have hs : s ∈ Icc (0 : ℝ) 1 := not_not.1 fun hs ↦ h2 (hVs i s _ hs)
    have ht : levelParameter (μ i) (κ i) y ∈ Icc L (1 - L) :=
      Ioo_subset_Icc_self (not_not.1 fun ht ↦ h2 (hVt i s _ ht))
    refine hn ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_, ?_⟩
    · have h3 := abs_levelProfile_le (τ := τ) (μ := μ i) ((hκ i).1.le.trans hδ1) (hI ht)
      rw [levelProfile_of_mem hτ0 (hmid ht), levelProfile_parameter (hμ i) (hκ i).2] at h3
      linarith [hεη i, min_le_right η₁ η₂]
    · by_contra hq
      exact h1 ((hχE i).self_of_nhdsSet q (Or.inr fun h ↦ hq (interior_subset h)))
  obtain ⟨M, hM, hM0, hMm, hMlev, hMfix, hMmove⟩ := hlevel Y hY (-1) 2 hYsupp
  -- where the bands meet the risen arcs
  have hband : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1,
      levelParameter (μ i) (κ i) (ρ j t) ∈ Icc τ (1 - τ) →
      (j = i ∧ t ∈ Icc τ (1 - τ) ∧ levelParameter (μ i) (κ i) (ρ j t) = t) ∨
        (t ∉ Icc τ (1 - τ) ∧ γ j t ∈ E i) := by
    intro i j t ht hu
    have hμi : ∀ {a b}, μ a = μ b → a = b := fun h ↦ hlev (mul_left_cancel₀ hε0.ne' h)
    have hs : ∀ a b, |μ a| < |μ b| → (1 + δ) * |μ a| < (1 - δ) * |μ b| := fun a b hab ↦ by
      simp only [μ, abs_mul, abs_of_pos hε0] at hab ⊢
      nlinarith [hδsep a b (lt_of_mul_lt_mul_left hab hε0.le)]
    rcases levelProfile_band hτ0 hδ1 (hμ i) (hκ i).1 (hκ i).2 (hκ j).1 ht (hs j i) (hs i j)
        (fun h ↦ by rw [hμi h]) hu with ⟨h, h1, h2⟩ | ⟨htn, h⟩
    · exact Or.inl ⟨hμi h, h1, h2⟩
    refine Or.inr ⟨htn, ?_⟩
    have hside : ∃ b : Fin 2, Rel i (j, b) ∧ e b t ∈ Icc 0 τ := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · have hrel : 0 < lev i * lev j ∧ |lev i| < |lev j| := by
          simp only [μ, abs_mul, abs_of_pos hε0] at h1 h2
          exact ⟨by nlinarith [mul_pos hε0 hε0], lt_of_mul_lt_mul_left h2 hε0.le⟩
        rcases not_and_or.1 htn with h | h
        · exact ⟨0, Or.inl hrel, by simpa [e] using And.intro ht.1 (not_le.1 h).le⟩
        · exact ⟨1, Or.inl hrel, by simp [e]; exact ⟨ht.2, by linarith [not_le.1 h]⟩⟩
      · obtain rfl := hμi h1
        refine ⟨own j, Or.inr ⟨rfl, rfl⟩, ?_⟩
        rcases Fin.exists_fin_two.1 ⟨own j, rfl⟩ with ho | ho
        · have := h3 (by simp [κ, ho, hδ0] : κ j < 0)
          simpa [e, ho] using And.intro ht.1 this.le
        · have := h2 (by simp [κ, ho, hδ0] : 0 < κ j)
          simp only [e, ho, if_true]
          exact ⟨by linarith [ht.2], by linarith⟩
    obtain ⟨b, hb, hbt⟩ := hside
    refine mem_iUnion₂.2 ⟨(j, b), hb, e b t, hbt, ?_⟩
    rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with rfl | rfl <;> simp [e]
  let c : ι → ℝ → E3 := fun j t ↦ slicePoint (γ j t) + ρ j t • sliceNormal
  let c' : ι → ℝ → E3 := fun j t ↦ slicePoint (γ' j t) + ρ j t • sliceNormal
  have hrest : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc L (1 - L) → ∀ u, M u =ᶠ[𝓝 (c j t)] id := by
    intro j t ht htn u
    have hp1 : c j t 1 = ρ j t := by simp [c]
    have hp2 : sliceCoord (c j t) = γ j t := by simp [c]
    have hcoord : Tendsto (fun p : E3 ↦ p 1) (𝓝 (c j t)) (𝓝 (ρ j t)) :=
      hp1 ▸ ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).continuous.tendsto (c j t))
    have key : ∀ i, ∀ᶠ p in 𝓝 (c j t),
        ∀ s, χ i (sliceCoord p) • V i (s, levelParameter (μ i) (κ i) (p 1)) = 0 := fun i ↦ by
      by_cases hu : levelParameter (μ i) (κ i) (ρ j t) ∈ Icc L (1 - L)
      · rcases hband i j t ht (hmid hu) with ⟨-, -, h⟩ | ⟨-, hE'⟩
        · exact absurd (h ▸ hu) htn
        · have h1 : ∀ᶠ q in 𝓝 (γ j t), χ i q = 0 :=
            eventually_nhdsSet_iff_forall.1 (hχE i) _ (Or.inl hE')
          filter_upwards [(hp2 ▸ sliceCoord.continuous.tendsto (c j t)).eventually h1] with p hp s
          rw [hp, zero_smul]
      · have hcont : Continuous (levelParameter (μ i) (κ i)) := by
          unfold levelParameter; fun_prop
        filter_upwards [((hcont.tendsto _).comp hcoord).eventually
          (isClosed_Icc.isOpen_compl.mem_nhds hu)] with p hp s
        rw [hVt i s (levelParameter (μ i) (κ i) (p 1)) fun h ↦ hp (Ioo_subset_Icc_self h),
          smul_zero]
    filter_upwards [eventually_all.2 key] with p hp
    exact hMfix p (fun s ↦ Finset.sum_eq_zero fun i _ ↦ hp i s) u
  have hMc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, M 1 (c j t) = c' j t := by
    intro j t ht
    by_cases htm : t ∈ Icc L (1 - L)
    · have hY1 : ∀ s q, Y s (ρ j t) q = χ j q • V j (s, t) := fun s q ↦ by
        show ∑ i, _ = _
        rw [Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp),
          levelParameter_profile hτ0 (hμ j) (hκ j).2 (hmid htm)]
        rw [hVt i s _ fun hu ↦ ?_, smul_zero]
        rcases hband i j t ht (hmid (Ioo_subset_Icc_self hu)) with ⟨h, -, -⟩ | ⟨h, -⟩
        exacts [hij h.symm, h (hmid htm)]
      have := hMmove (ρ j t) (fun s ↦ Γ j (σ s, t)) fun s ↦ by
        rw [hY1, (hχK j).self_of_nhdsSet _ ⟨(σ s, t), ⟨hσI s, htm⟩, rfl⟩, one_smul]
        exact hVd j s t
      simpa [c, c', σ, hΓ0, hΓ1 j t htm] using this
    · rw [(hrest j t ht htm 1).eq_of_nhds]
      have : γ' j t = γ j t := heq j (by
        rcases not_and_or.1 htm with h | h
        · exact Or.inl ⟨ht.1, (not_le.1 h).le⟩
        · exact Or.inr ⟨(not_le.1 h).le, ht.2⟩)
      simp [c, c', this]
  have hSd : Differentiable ℝ S := hSm.contDiff.differentiable (by simp)
  have hSd' : Differentiable ℝ S' := hSm'.contDiff.differentiable (by simp)
  have hRd : Differentiable ℝ R := hRm.contDiff.differentiable (by simp)
  have hMd : Differentiable ℝ (M 1) := (M 1).contMDiff.contDiff.differentiable (by simp)
  have hhlt : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, |h (γ j t)| < η₁ ∧ |h' (γ' j t)| < η₁ := fun j t ht ↦
    ⟨hhγ j t ht ▸ (hρlt j t ht).trans_le (min_le_left _ _),
      hhγ' j t ht ▸ (hρlt j t ht).trans_le (min_le_left _ _)⟩
  have hSc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      S (slicePoint (γ j t)) = c j t ∧ S' (slicePoint (γ' j t)) = c' j t := fun j t ht ↦
    ⟨by rw [hSh _ (hhlt j t ht).1, hhγ j t ht], by rw [hSh' _ (hhlt j t ht).2, hhγ' j t ht]⟩
  have hRc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, R (c' j t) = slicePoint (γ' j t) := fun j t ht ↦ by
    rw [← (hSc j t ht).2, hRS]
  refine ⟨R ∘ M 1 ∘ S, hRm.comp (hMm.comp hSm), fun q hq ↦ ?_, fun j t ht ↦ ?_, fun j ↦ ?_⟩
  · have h1 : h q = 0 := hh0 q fun h ↦ (hChO h).2 hq
    have h2 : h' q = 0 := hh0' q fun h ↦ (hChO' h).2 hq
    show R (M 1 (S (slicePoint q))) = slicePoint q
    rw [hS0 q h1, hMfix _ (fun s ↦ ?_) 1]
    · conv_lhs => rw [← hS0' q h2]
      exact hRS _
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hVt i s _ fun hu ↦ ?_, smul_zero]
      rw [slicePoint_one] at hu
      have h3 := abs_le.1 (abs_affine_le (hκ i).1 (hI (Ioo_subset_Icc_self hu)))
      have h4 : 1 + κ i * (levelParameter (μ i) (κ i) 0 - 1 / 2) = 0 :=
        (mul_eq_zero.1 (levelProfile_parameter (hμ i) (hκ i).2 0)).resolve_left (hμ i)
      linarith
  · show R (M 1 (S (slicePoint (γ j t)))) = _
    rw [(hSc j t ht).1, hMc j t ht, hRc j t ht]
  -- the framings
  have hv : ContDiff ℝ ∞ fun t ↦ I * deriv (γ j) t :=
    contDiff_const.mul ((contDiff_infty_iff_deriv.1 (hγ j)).2)
  have hv' : ContDiff ℝ ∞ fun t ↦ I * deriv (γ' j) t :=
    contDiff_const.mul ((contDiff_infty_iff_deriv.1 (hγ' j)).2)
  have hρd : ∀ t ∈ Icc L (1 - L), deriv (ρ j) t ≠ 0 := fun t ht ↦ by
    have hev : ρ j =ᶠ[𝓝 t] fun u ↦ μ j * (1 + κ j * (u - 1 / 2)) := by
      filter_upwards [Ioo_mem_nhds (lt_of_lt_of_le (by linarith : τ < L) ht.1)
        (lt_of_le_of_lt ht.2 (by linarith : 1 - L < 1 - τ))] with u hu
      exact levelProfile_of_mem hτ0 (Ioo_subset_Icc_self hu) _ _
    rw [hev.deriv_eq]
    simp [hμ j, (hκ j).2]
  have ha0 : ∀ t ∈ ({0, 1} : Set ℝ), fderiv ℝ h (γ j t) (I * deriv (γ j) t) = 0 ∧
      fderiv ℝ h' (γ' j t) (I * deriv (γ' j) t) = 0 := by
    intro t ht
    have he : γ' j t = γ j t := heq j (by
      rcases ht with rfl | rfl
      · exact Or.inl ⟨le_rfl, hL0.le⟩
      · exact Or.inr ⟨by linarith, le_rfl⟩)
    have hev : h =ᶠ[𝓝 (γ j t)] fun _ ↦ 0 := eventually_of_mem
      (hChc.isClosed.isOpen_compl.mem_nhds fun hc ↦
        hend j t ht ⟨hCU (interior_subset (hChO hc).1), (hChO hc).2⟩) hh0
    have hev' : h' =ᶠ[𝓝 (γ' j t)] fun _ ↦ 0 := eventually_of_mem
      (hChc'.isClosed.isOpen_compl.mem_nhds fun hc ↦
        hend j t ht (he ▸ ⟨hCU (interior_subset (hChO' hc).1), (hChO' hc).2⟩)) hh0'
    simp [hev.fderiv_eq, hev'.fderiv_eq]
  have H := isTransverselyHomotopic_levels (hγ j) (hγ' j) (hd j) (hd' j) hL0 hL1 (heq j) (hρ j)
    hρd (((hh.fderiv_right (by simp)).comp (hγ j)).clm_apply hv)
    (((hh'.fderiv_right (by simp)).comp (hγ' j)).clm_apply hv') ha0 hM hM0 hMlev (hrest j)
    (hMc j) (hturn j)
  have hRinj : ∀ p, Injective (fderiv ℝ R p) := fun p ↦ by
    obtain ⟨φ, hφ⟩ := hRm.1.exists_diffeomorph
    exact hφ ▸ injective_fderiv φ p
  have hcs' : ContDiff ℝ ∞ (c' j) :=
    (slicePoint.contDiff.comp (hγ' j)).add ((hρ j).smul contDiff_const)
  have hdRc := deriv_eqOn_of_eqOn_Icc one_pos (hRd.comp (hcs'.differentiable (by simp)))
    (slicePoint.differentiable.comp ((hγ' j).differentiable (by simp))) fun t ht ↦ hRc j t ht
  refine (H.map hRm.contDiff hRinj hcs').congr
    (fun t ht ↦ (hdRc ht).symm) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · show fderiv ℝ (R ∘ M 1 ∘ S) (slicePoint (γ j t)) (slicePoint (I * deriv (γ j) t)) = _
    rw [fderiv_comp _ (hRd _) (hMd.comp hSd _), fderiv_comp _ (hMd _) (hSd _)]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    rw [fderiv_shear hh hSd hSh (hhlt j t ht).1, (hSc j t ht).1, hMc j t ht]
  · have h1 := DFunLike.congr_fun ((hRd (S' (slicePoint (γ' j t)))).hasFDerivAt.comp
      (slicePoint (γ' j t)) (hSd' _).hasFDerivAt |>.unique
        ((hasFDerivAt_id _).congr_of_eventuallyEq (Eventually.of_forall hRS)))
      (slicePoint (I * deriv (γ' j) t))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      fderiv_shear hh' hSd' hSh' (hhlt j t ht).2, (hSc j t ht).2] at h1
    exact h1.symm

end Canon

end
