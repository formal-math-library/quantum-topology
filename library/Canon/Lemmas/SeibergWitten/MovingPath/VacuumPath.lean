/-
Vacua of moving fields near a point.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.NearVacuum
import Canon.Lemmas.SeibergWitten.MovingPath.BoxStokes

/-!
# Vacua of moving fields

Off its zeros, a moving field has a smooth path of vacua near each point. The path solves the Dirac
equation of each slice, but not that of the product: the difference is given by the motion of the
field.

## Main results

* `SeibergWitten.MovingPath.motion`: the motion of a field.
* `SeibergWitten.MovingPath.exists_vacuumPath`: the vacua.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath


variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

/-- The motion of the field `w` in time, divided by the function `l`. -/
def motion (l : ℝ → Y → ℝ) (w : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) : Fin 3 → ℝ :=
  (l t y)⁻¹ • deriv (fun s => w s y) t

include hdir hn in
/-- Vacua near a point, with bounds: the term of the phase from the Dirac operator is given by the
motion of the field. -/
theorem exists_vacuumPath {w : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w)
    (hdiv : ∀ t y, FrameHodge.codifferential he (fun k y => w t y k) y = 0) {l₀ : ℝ → Y → ℝ}
    (hl₀ : IsSmoothFunctionFamily l₀) (hl₀' : ∀ t y, 0 < l₀ t y) {x : ℝ × Y}
    (hx : ∀ᶠ p in 𝓝 x, l₀ p.1 p.2 = √(w p.1 p.2 ⬝ᵥ w p.1 p.2)) :
    ∃ (z : ℝ → MonopoleFloer.Field Y) (f : ℝ → Y → ℝ) (O : Set (ℝ × Y)), O ∈ 𝓝 x ∧ IsCompact O ∧
      IsSmoothFunctionFamily f ∧ (∀ q ∈ O, w q.1 q.2 ≠ 0 ∧
        IsVacuumAt he u (w q.1) (z q.1) q.2) ∧ ∀ D K : ℝ, ∃ S, 0 ≤ S ∧ ∀ l v, ∀ q ∈ O,
          IsFieldAt e D l v q.1 q.2 → let δ := ‖l q.1 q.2 • v q.1 q.2 - w q.1 q.2‖
          IsNearVacuumAt he u l v S (S * δ) z q.1 q.2 ∧
            ∀ (Φ : ℂ × ℂ → ℝ × Y) (p : ℂ × ℂ), Φ p = q → ‖boxQuaternion he Φ p‖ ≤ K → ∀ x,
              |2 * diracPhase he u l v z Φ x p - boxOneForm he f (motion l₀ w) Φ p x| ≤
                S * δ * ‖x‖ := by
  have hx0 : w x.1 x.2 ≠ 0 := fun h0 => by
    have h1 := hx.self_of_nhds
    rw [h0, dotProduct_zero, Real.sqrt_zero] at h1
    exact (hl₀' _ _).ne' h1
  obtain ⟨a, φ, ha, hφ, hvac⟩ := exists_isVacuumAt (W := ℝ) (e := fun _ => e) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (LargeField.isSmoothFunctionFamily_const hdir)
      (fun _ => hn) hw hdiv hx0
  obtain ⟨O, hO, hOP, hOc⟩ := local_compact_nhds (hvac.and hx).eventually_nhds
  have h1 (q) (hq : q ∈ O) := (hOP hq).self_of_nhds
  have h2 (q) (hq : q ∈ O) : spinorVector (direction he u q.2) (φ q.1 q.2) = w q.1 q.2 :=
    (h1 q hq).1.spinorVector_eq.self_of_nhds
  have h3 (q) (hq : q ∈ O) : l₀ q.1 q.2 = ‖φ q.1 q.2‖ ^ 2 := by
    rw [(h1 q hq).2, ← h2 q hq, ← norm_imQ_eq, norm_imQ_spinorVector (hn q.2)]
  have h4 (q) (hq : q ∈ O) : φ q.1 q.2 ≠ 0 := fun h0 => by
    have e1 := h3 q hq
    rw [h0, norm_zero] at e1
    linarith [hl₀' q.1 q.2]
  have hφN : IsSmoothFunctionFamily fun t y => φ t y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hφ
      (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  let f (t : ℝ) (y : Y) : ℝ := (l₀ t y)⁻¹ *
    (2 * ⟪φ t y * imQ (direction he u y), deriv (fun s => φ s y) t⟫)
  have hf : IsSmoothFunctionFamily f :=
    (hl₀.inv₀ fun p => (hl₀' p.1 p.2).ne').mul
      (contMDiff_const.mul (isSmoothFunctionFamily_bilin (innerSL ℝ) hφN hφ.deriv))
  obtain ⟨B, hB⟩ : ∃ B, ∀ q ∈ O, ‖φ q.1 q.2‖ ≤ B ∧
      (∀ i, ‖covariantPath he u a i φ q.1 q.2‖ ≤ B) ∧ ‖φ q.1 q.2‖⁻¹ ≤ B := by
    have c1 := hφ.continuous.continuousOn (s := O)
    have c2 (i : Option (Fin 3)) := (isSmoothFunctionFamily_covariantPath (he := he) (u := u) hdir
      ha i hφ).continuous.continuousOn (s := O)
    obtain ⟨B, hB⟩ := hOc.exists_bound_of_continuousOn ((c1.norm.add
      (continuousOn_finsetSum Finset.univ fun i _ => (c2 i).norm)).add
        (c1.norm.inv₀ fun q hq => norm_ne_zero_iff.2 (h4 q hq)))
    refine ⟨B, fun q hq => ?_⟩
    have e1 := (le_abs_self _).trans (hB q hq)
    have e2 (i : Option (Fin 3)) := Finset.single_le_sum
      (f := fun i => ‖covariantPath he u a i φ q.1 q.2‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)
    have e3 := norm_nonneg (φ q.1 q.2)
    have e4 := inv_nonneg.2 e3
    have e5 := (norm_nonneg _).trans (e2 none)
    simp only [Pi.add_apply, Pi.inv_apply] at e1 e2
    exact ⟨by linarith, fun i => by linarith [e2 i], by linarith⟩
  refine ⟨fun t => (a t, φ t), f, O, hO, hOc, hf, fun q hq => ⟨fun h0 => (hl₀' q.1 q.2).ne' (by
    rw [(h1 q hq).2, h0, dotProduct_zero, Real.sqrt_zero]), (h1 q hq).1⟩, fun D K => ?_⟩
  obtain ⟨S₁, C₁, hC₁, k1⟩ := exists_isNearVacuumAt (he := he) hdir hn D B
  obtain ⟨C₂, hC₂, k2⟩ := exists_abs_inner_alphaField_sub_le (he := he) hn D B
  refine ⟨|S₁| + C₁ + 2 * C₂ * (|K| * |B|), by positivity, fun l v q hq hv => ?_⟩
  intro δ
  obtain ⟨b1, b2, b3⟩ := hB q hq
  have hδ : 0 ≤ δ := norm_nonneg _
  have hKB : 0 ≤ 2 * C₂ * (|K| * |B|) := by positivity
  refine ⟨?_, ?_⟩
  · have e1 := k1 l v (fun t => (a t, φ t)) q.1 q.2 hv ⟨ha, hφ⟩ b1 b2
    rw [h2 q hq] at e1
    exact e1.mono (by linarith [le_abs_self S₁]) (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg S₁]) hδ)
  rintro Φ p rfl hK y
  set χ := deriv (fun s => φ s (Φ p).2) (Φ p).1
  -- the Dirac equation of the vacua
  have e1 : ∑ i, star (pathUnit i) * covariantPath he u a i φ (Φ p).1 (Φ p).2 = χ := by
    have e2 := (h1 _ hq).1.dirac_eq_zero.self_of_nhds
    have e3 : ∑ k : Fin 3, star (pathUnit (some k)) *
        covariantPath he u a (some k) φ (Φ p).1 (Φ p).2 = 0 := by
      simp only [covariantPath_some, pathUnit, star_imQ, neg_mul, Finset.sum_neg_distrib]
      exact neg_eq_zero.2 e2
    rw [Fintype.sum_option, e3, LargeField.covariantPath_none, pathUnit, star_one, one_mul,
      add_zero]
  have e3 : deriv (fun s => w s (Φ p).2) (Φ p).1 = fun k =>
      2 * ⟪φ (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2), imQ (Pi.single k 1) * χ⟫ := by
    have e2 : (fun s => w s (Φ p).2) =ᶠ[𝓝 (Φ p).1]
        fun s => spinorVector (direction he u (Φ p).2) (φ s (Φ p).2) :=
      ((Continuous.prodMk_left (Φ p).2).continuousAt.eventually (hOP hq)).mono fun s hs =>
        hs.1.spinorVector_eq.self_of_nhds.symm
    exact e2.deriv_eq.trans (hasDerivAt_pi.2 fun k => hasDerivAt_spinorVector
      (hφ.differentiableAt (Φ p).2 (Φ p).1).hasDerivAt _ k).deriv
  have e4 : boxOneForm he f (motion l₀ w) Φ p y = 2 *
      (⟪φ (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2), boxQuaternion he Φ p y * χ⟫ /
        ‖φ (Φ p).1 (Φ p).2‖ ^ 2) := by
    rw [boxOneForm, boxQuaternion, ← h3 _ hq]
    simp only [motion, e3, f, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, Pi.smul_apply, Fintype.sum_option, add_mul,
      Finset.sum_mul, smul_mul_assoc, inner_add_right, inner_sum, real_inner_smul_right, pathUnit,
      one_mul, add_div, mul_add, Finset.sum_div, Finset.mul_sum]
    exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun k _ => by ring)
  have e5 : diracPhase he u l v (fun t => (a t, φ t)) Φ y p =
      ⟪alphaField he u v (fun t => (a t, φ t)) (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2),
        boxQuaternion he Φ p y * χ⟫ / l (Φ p).1 (Φ p).2 := by
    rw [← e1]
    rfl
  have e6 := k2 l v (fun t => (a t, φ t)) (Φ p).1 (Φ p).2 (boxQuaternion he Φ p y * χ) hv b1
    ((inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (h4 _ hq))).1 b3)
  have e7 : ‖boxQuaternion he Φ p y * χ‖ ≤ |K| * |B| * ‖y‖ := by
    rw [norm_mul]
    have e8 : ‖χ‖ ≤ |B| := (LargeField.covariantPath_none (he := he) (u := u) (a := a) (f := φ)
      (Φ p).1 (Φ p).2 ▸ b2 none).trans (le_abs_self B)
    calc _ ≤ |K| * ‖y‖ * |B| := mul_le_mul (((boxQuaternion he Φ p).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (hK.trans (le_abs_self K)) (norm_nonneg y))) e8
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [e4, e5, ← mul_sub, abs_mul, abs_two]
  rw [h2 _ hq] at e6
  calc _ ≤ 2 * (C₂ * δ * (|K| * |B| * ‖y‖)) := by gcongr; exact e6.trans (by gcongr)
    _ = 2 * C₂ * (|K| * |B|) * δ * ‖y‖ := by ring
    _ ≤ _ := by
      gcongr
      linarith [abs_nonneg S₁]

end SeibergWitten.MovingPath
