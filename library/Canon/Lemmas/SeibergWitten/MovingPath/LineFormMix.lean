/-
Functions that fall along the lines of an exact field, joined to each other.
-/
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.MovingPath.LineForm

/-!
# Joined one-forms near lines

Along the lines of an exact field we join two functions that fall along the field, if the first is
larger than the second by more than the difference of their primitives. On two open sets they are
joined if they agree where the sets meet.

## Main results

* `SeibergWitten.MovingPath.IsLineForm.exists_mix`: one after the other.
* `SeibergWitten.MovingPath.IsLineForm.exists_union`: on two sets.
-/

open Filter Manifold Set SeibergWitten.VortexSurface Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- Squares of the lengths of sums. -/
private theorem dotProduct_add_le (u v : Fin 3 → ℝ) :
    (u + v) ⬝ᵥ (u + v) ≤ 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
  have h1 : 0 ≤ (u - v) ⬝ᵥ (u - v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h1 ⊢
  linarith

/-- Squares of the lengths of convex combinations. -/
private theorem dotProduct_mix_le (u v : Fin 3 → ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s • u + (1 - s) • v) ⬝ᵥ (s • u + (1 - s) • v) ≤ s * (u ⬝ᵥ u) + (1 - s) * (v ⬝ᵥ v) := by
  have h1 : 0 ≤ (u - v) ⬝ᵥ (u - v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2)) h1
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm v u] at h2 ⊢
  linarith

/-- Two functions that fall along `w` are joined by one that does so. -/
private theorem mix_le {w g₁ g₂ a₁ a₂ : Fin 3 → ℝ} {s p P D D₀ k C : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc 0 P) (hD : D ∈ Icc 0 D₀) (hk : |k| ≤ D) (hC : 0 < C)
    (h₁ : g₁ ⬝ᵥ g₁ + a₁ ⬝ᵥ a₁ + |a₁ ⬝ᵥ w| ≤ -(C * (g₁ ⬝ᵥ w)))
    (h₂ : g₂ ⬝ᵥ g₂ + a₂ ⬝ᵥ a₂ + |a₂ ⬝ᵥ w| ≤ -(C * (g₂ ⬝ᵥ w))) :
    let g := -(p * D) • w + (s • g₁ + (1 - s) • g₂)
    let a := (p * k) • w + (s • a₁ + (1 - s) • a₂)
    g ⬝ᵥ g + a ⬝ᵥ a + |a ⬝ᵥ w| ≤ -((2 * C + 4 * P * D₀ + 1) * (g ⬝ᵥ w)) := by
  intro g a
  have h0 (u : Fin 3 → ℝ) : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs' : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have hw0 := h0 w
  have hpD : 0 ≤ p * D := mul_nonneg hp.1 hD.1
  have hPD : p * D ≤ P * D₀ := mul_le_mul hp.2 hD.2 hD.1 (hp.1.trans hp.2)
  have hpk : |p * k| ≤ p * D := by
    rw [abs_mul, abs_of_nonneg hp.1]
    exact mul_le_mul_of_nonneg_left hk hp.1
  have h3 : g ⬝ᵥ g ≤ _ := dotProduct_add_le (-(p * D) • w) (s • g₁ + (1 - s) • g₂)
  have h4 : a ⬝ᵥ a ≤ _ := dotProduct_add_le ((p * k) • w) (s • a₁ + (1 - s) • a₂)
  have h5 := dotProduct_mix_le g₁ g₂ hs
  have h6 := dotProduct_mix_le a₁ a₂ hs
  have h7 : |a ⬝ᵥ w| ≤ p * D * (w ⬝ᵥ w) + (s * |a₁ ⬝ᵥ w| + (1 - s) * |a₂ ⬝ᵥ w|) := by
    have h7 : a ⬝ᵥ w = p * k * (w ⬝ᵥ w) + (s * (a₁ ⬝ᵥ w) + (1 - s) * (a₂ ⬝ᵥ w)) := by
      simp [a, add_dotProduct]
    rw [h7]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans_eq ?_))
    · rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_right hpk hw0
    · rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg hs']
  have h8 : g ⬝ᵥ w = -(p * D) * (w ⬝ᵥ w) + (s * (g₁ ⬝ᵥ w) + (1 - s) * (g₂ ⬝ᵥ w)) := by
    simp [g, add_dotProduct]
  have h9 : (-(p * D) • w) ⬝ᵥ (-(p * D) • w) ≤ P * D₀ * (p * D * (w ⬝ᵥ w)) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_right hPD (mul_nonneg hpD hw0)
    linarith
  have h10 : ((p * k) • w) ⬝ᵥ ((p * k) • w) ≤ P * D₀ * (p * D * (w ⬝ᵥ w)) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, ← sq_abs]
    have h10 := mul_le_mul hpk hpk (abs_nonneg _) hpD
    have h11 := mul_le_mul_of_nonneg_right hPD hpD
    have := mul_le_mul_of_nonneg_right (h10.trans h11) hw0
    rw [sq]
    linarith
  have h11 := mul_le_mul_of_nonneg_left h₁ hs.1
  have h12 := mul_le_mul_of_nonneg_left h₂ hs'
  have h13 {g a : Fin 3 → ℝ} (h : g ⬝ᵥ g + a ⬝ᵥ a + |a ⬝ᵥ w| ≤ -(C * (g ⬝ᵥ w))) : 0 ≤ -(g ⬝ᵥ w) :=
    nonneg_of_mul_nonneg_right (by linarith [h0 g, h0 a, abs_nonneg (a ⬝ᵥ w)]) hC
  have h14 := mul_nonneg hs.1 (h13 h₁)
  have h15 := mul_nonneg hs' (h13 h₂)
  have h16 : 0 ≤ (4 * P * D₀ + 1) * (s * -(g₁ ⬝ᵥ w) + (1 - s) * -(g₂ ⬝ᵥ w)) :=
    mul_nonneg (by linarith) (add_nonneg h14 h15)
  have h17 := mul_nonneg hC.le (mul_nonneg hpD hw0)
  have h18 := mul_nonneg hs.1 (abs_nonneg (a₁ ⬝ᵥ w))
  have h19 := mul_nonneg hs' (abs_nonneg (a₂ ⬝ᵥ w))
  rw [h8]
  linarith

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {V X : Set Y} {C : ℝ} {f₁ f₂ ψ k : Y → ℝ}
  {α₁ α₂ : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of a mixed function. -/
private theorem frameDeriv_mix {y : Y} (hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) ψ y)
    (h₁ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f₁ y) (h₂ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f₂ y)
    (i : Fin 3) : frameDeriv e i (fun y => ψ y * f₁ y + (1 - ψ y) * f₂ y) y =
      (f₁ y - f₂ y) * frameDeriv e i ψ y +
        (ψ y * frameDeriv e i f₁ y + (1 - ψ y) * frameDeriv e i f₂ y) := by
  have h3 := ((hψ.hasMFDerivAt.mul h₁.hasMFDerivAt).add
    (((hasMFDerivAt_const (1 : ℝ) y).sub hψ.hasMFDerivAt).mul h₂.hasMFDerivAt)).mfderiv
  refine (DFunLike.congr_fun h3 (e i y)).trans ?_
  let A (f : Y → ℝ) : ℝ := frameDeriv e i f y
  change ψ y * A f₁ + f₁ y * A ψ + ((1 - ψ y) * A f₂ + f₂ y * (0 - A ψ)) =
    (f₁ y - f₂ y) * A ψ + (ψ y * A f₁ + (1 - ψ y) * A f₂)
  ring

/-- **Line forms are mixed**: `f₁` on one side of a layer across the lines and `f₂` on the other, if
`f₁` is larger than `f₂` and the difference of the primitives is the differential of a small
function. -/
theorem IsLineForm.exists_mix (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (h₁ : IsLineForm e V X C f₁ α₁) (h₂ : IsLineForm e V X C f₂ α₂) (hC : 0 < C)
    (hα : IsSmoothFormOn (𝓡 3) V α₁)
    (h : ∀ y ∈ V, extDeriv (𝓡 3) α₂ y = extDeriv (𝓡 3) α₁ y)
    (hw : ∀ y ∈ V, curlField e α₁ y ⬝ᵥ curlField e α₁ y ≤ 1) (hψ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ V)
    (hψ1 : ∀ y ∈ V, ψ y ∈ Icc 0 1) {P : ℝ} (hP : 0 ≤ P)
    (hψP : ∀ y ∈ V, ∃ p ∈ Icc 0 P, ∀ i, frameDeriv e i ψ y = -(p * curlField e α₁ y i))
    (hk : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ k V) (hkf : ∀ y ∈ V, |k y| ≤ f₁ y - f₂ y)
    (hkα : ∀ y ∈ V, ∀ i, frameDeriv e i k y = formField e α₂ y i - formField e α₁ y i) :
    let α := α₁ + differential (𝓡 3) fun y => (1 - ψ y) * k y
    (∀ y ∈ V, extDeriv (𝓡 3) α y = extDeriv (𝓡 3) α₁ y) ∧
      ∃ C' > 0, IsLineForm e V X C' (fun y => ψ y * f₁ y + (1 - ψ y) * f₂ y) α := by
  intro α
  set φ : Y → ℝ := fun y => (1 - ψ y) * k y with hφ
  have hV := h₁.isOpen
  have hφs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ V := (contMDiffOn_const.sub hψ).mul hk
  have h3 : IsSmoothFormOn (𝓡 3) V (functionForm (𝓡 3) φ) := fun y hy =>
    CircleLattice.contDiffWithinAt_formInChart_const (hφs.contMDiffAt (hV.mem_nhds hy))
  have h4 : ∀ y ∈ V, extDeriv (𝓡 3) α y = extDeriv (𝓡 3) α₁ y := fun y hy => by
    refine (hα.extDeriv_add (h3.extDeriv hV) hy).trans ?_
    rw [extDeriv_extDeriv_apply hV h3 hy, add_zero]
  have hα' (y : Y) (hy : y ∈ V) (i : Fin 3) :
      formField e α y i = formField e α₁ y i + frameDeriv e i φ y := by
    refine congrArg (formField e α₁ y i + ·) (Eq.trans ?_ (differential_apply
      ((hφs.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)) (e i y)))
    exact congrArg (differential (𝓡 3) φ y) (funext fun j => by rw [Subsingleton.elim j 0]; rfl)
  have hφf (y : Y) (hy : y ∈ V) : ∃ p ∈ Icc 0 P,
      (fun i => frameDeriv e i (fun y => ψ y * f₁ y + (1 - ψ y) * f₂ y) y) =
        -(p * (f₁ y - f₂ y)) • curlField e α₁ y + (ψ y • (fun i => frameDeriv e i f₁ y) +
          (1 - ψ y) • fun i => frameDeriv e i f₂ y) ∧
      formField e α y = (p * k y) • curlField e α₁ y +
        (ψ y • formField e α₁ y + (1 - ψ y) • formField e α₂ y) := by
    obtain ⟨p, hp, hp'⟩ := hψP y hy
    have d {f : Y → ℝ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f V) :
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y :=
      (hf.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)
    refine ⟨p, hp, funext fun i => ?_, funext fun i => ?_⟩
    · rw [frameDeriv_mix (d hψ) (d h₁.smooth_function) (d h₂.smooth_function), hp']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have h6 := frameDeriv_mix (e := e) (f₁ := fun _ => 0) (d hψ)
        (mdifferentiableAt_const (c := (0 : ℝ))) (d hk) i
      have h7 : frameDeriv e i (fun _ : Y => (0 : ℝ)) y = 0 := by
        rw [frameDeriv, mfderiv_const]
        rfl
      simp only [mul_zero, zero_add, h7, hkα y hy, hp'] at h6
      rw [hα' y hy, show frameDeriv e i φ y = _ from h6]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have h5 (y : Y) (hy : y ∈ V) : curlField e α y = curlField e α₁ y := by
    unfold curlField
    rw [h4 y hy]
  have h6 (y : Y) (hy : y ∈ V) : curlField e α₂ y = curlField e α₁ y := by
    unfold curlField
    rw [h y hy]
  have h7 (y : Y) (hy : y ∈ V) : |f₂ y| + ‖formField e α₂ y‖ ≤
      C * (curlField e α₁ y ⬝ᵥ curlField e α₁ y) := h6 y hy ▸ h₂.abs_le y hy
  have h8 (y : Y) (hy : y ∈ V) : f₁ y - f₂ y ≤
      2 * C * (curlField e α₁ y ⬝ᵥ curlField e α₁ y) := by
    linarith [h7 y hy, h₁.abs_le y hy, norm_nonneg (formField e α₁ y), le_abs_self (f₁ y),
      norm_nonneg (formField e α₂ y), neg_abs_le (f₂ y)]
  refine ⟨h4, 2 * C + 4 * P * (2 * C) + 1, by positivity, hV,
    (hψ.mul h₁.smooth_function).add ((contMDiffOn_const.sub hψ).mul h₂.smooth_function), ?_,
    fun y hy => ?_, fun y hy => ?_, fun y hy hX => ?_⟩
  · refine contMDiffOn_pi_space.2 fun i y hy => ?_
    have h9 := FurtherProofs.InstantonKnot.contMDiffAt_frameDeriv (X := e) (i := i)
      (contMDiffOn_univ.1 (he.contMDiffOn i) y) (hφs.contMDiffAt (hV.mem_nhds hy))
    exact ((contMDiffOn_pi_space.1 h₁.smooth_form i y hy).add h9.contMDiffWithinAt).congr
      (fun y hy => hα' y hy i) (hα' y hy i)
  · obtain ⟨p, hp, -, h9⟩ := hφf y hy
    rw [h5 y hy]
    set w := curlField e α₁ y
    have hw1 : ‖w‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, sq]
      exact (Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i)).trans (hw y hy)
    have hs := hψ1 y hy
    have hs' : 0 ≤ 1 - ψ y := sub_nonneg.2 hs.2
    have h10 : ‖formField e α y‖ ≤ P * (2 * C * (w ⬝ᵥ w)) +
        (ψ y * ‖formField e α₁ y‖ + (1 - ψ y) * ‖formField e α₂ y‖) := by
      rw [h9]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans_eq ?_))
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp.1]
        refine (mul_le_of_le_one_right (mul_nonneg hp.1 (abs_nonneg _)) hw1).trans ?_
        exact mul_le_mul hp.2 ((hkf y hy).trans (h8 y hy)) (abs_nonneg _) hP
      · rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hs']
    have h11 : |ψ y * f₁ y + (1 - ψ y) * f₂ y| ≤ ψ y * |f₁ y| + (1 - ψ y) * |f₂ y| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg hs']
    have h12 := mul_le_mul_of_nonneg_left (h₁.abs_le y hy) hs.1
    have h13 := mul_le_mul_of_nonneg_left (h7 y hy) hs'
    have h14 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h15 := mul_nonneg hC.le h14
    have h16 := mul_nonneg hP h15
    linarith
  · obtain ⟨p, hp, h9, h10⟩ := hφf y hy
    intro g
    rw [h5 y hy, show g = _ from h9, h10]
    have h11 := h₂.le_fall y hy
    rw [h6 y hy] at h11
    exact mix_le (hψ1 y hy) hp ⟨(abs_nonneg _).trans (hkf y hy),
      (h8 y hy).trans (mul_le_of_le_one_right (by positivity) (hw y hy))⟩ (hkf y hy) hC
        (h₁.le_fall y hy) h11
  · obtain ⟨p, hp, h9, -⟩ := hφf y hy
    rw [h5 y hy, h9]
    have h10 := h₁.fall_pos y hy hX
    have h11 := h₂.fall_pos y hy hX
    rw [h6 y hy] at h11
    have hs := hψ1 y hy
    have h12 : 0 ≤ curlField e α₁ y ⬝ᵥ curlField e α₁ y :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h13 := mul_nonneg (mul_nonneg hp.1 ((abs_nonneg _).trans (hkf y hy))) h12
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rcases hs.1.eq_or_lt with h14 | h14
    · rw [← h14]
      linarith
    · have h15 := mul_neg_of_pos_of_neg h14 h10
      have h16 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) h11.le
      linarith

/-- **Line forms on two sets** that agree where the sets meet. -/
theorem IsLineForm.exists_union {V₁ V₂ : Set Y} {C₁ C₂ : ℝ} (h₁ : IsLineForm e V₁ X C₁ f₁ α₁)
    (h₂ : IsLineForm e V₂ X C₂ f₂ α₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h : ∀ y ∈ V₁ ∩ V₂, f₁ y = f₂ y ∧ α₁ y = α₂ y) :
    ∃ f α, IsLineForm e (V₁ ∪ V₂) X (max C₁ C₂) f α ∧ (∀ y ∈ V₁, f y = f₁ y ∧ α y = α₁ y) ∧
      ∀ y ∈ V₂, f y = f₂ y ∧ α y = α₂ y := by
  classical
  obtain ⟨f, α, h3, h4⟩ : ∃ f : Y → ℝ, ∃ α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ,
      (∀ y ∈ V₁, f y = f₁ y ∧ α y = α₁ y) ∧ ∀ y ∈ V₂, f y = f₂ y ∧ α y = α₂ y := by
    refine ⟨fun y => if y ∈ V₁ then f₁ y else f₂ y, fun y => if y ∈ V₁ then α₁ y else α₂ y,
      fun y hy => ⟨if_pos hy, if_pos hy⟩, fun y hy => ?_⟩
    by_cases hy' : y ∈ V₁
    · exact ⟨(if_pos hy').trans (h y ⟨hy', hy⟩).1, (if_pos hy').trans (h y ⟨hy', hy⟩).2⟩
    · exact ⟨if_neg hy', if_neg hy'⟩
  -- near each point the fields are those of one of the two
  have key {V : Set Y} {C : ℝ} {f' : Y → ℝ} {α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
      (h' : IsLineForm e V X C f' α') (hC : 0 < C) (hC' : C ≤ max C₁ C₂)
      (h5 : ∀ y ∈ V, f y = f' y ∧ α y = α' y) : IsLineForm e V X (max C₁ C₂) f α := by
    have h6 {y : Y} (hy : y ∈ V) : ∀ᶠ z in 𝓝 y, f z = f' z ∧ α z = α' z :=
      (h'.isOpen.eventually_mem hy).mono h5
    have h7 {y : Y} (hy : y ∈ V) (k : Fin 3) : frameDeriv e k f y = frameDeriv e k f' y :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (e k y))
        (EventuallyEq.mfderiv_eq ((h6 hy).mono fun z hz => hz.1))
    have h8 {y : Y} (hy : y ∈ V) : formField e α y = formField e α' y := by
      unfold formField
      rw [(h5 y hy).2]
    have h9 {y : Y} (hy : y ∈ V) : curlField e α y = curlField e α' y := by
      unfold curlField
      rw [extDeriv_congr_of_eventuallyEq ((h6 hy).mono fun z hz => hz.2)]
    refine ⟨h'.isOpen, h'.smooth_function.congr fun y hy => (h5 y hy).1,
      h'.smooth_form.congr fun y hy => h8 hy, fun y hy => ?_, fun y hy => ?_, fun y hy hX => ?_⟩
    · rw [h8 hy, h9 hy, (h5 y hy).1]
      exact (h'.abs_le y hy).trans (mul_le_mul_of_nonneg_right hC'
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
    · simp only [h7 hy, h8 hy, h9 hy]
      refine (h'.le_fall y hy).trans (neg_le_neg ?_)
      exact mul_le_mul_of_nonpos_right hC' (h'.fall_nonpos hC hy)
    · simp only [h7 hy, h9 hy]
      exact h'.fall_pos y hy hX
  have h5 := key h₁ hC₁ (le_max_left _ _) h3
  have h6 := key h₂ hC₂ (le_max_right _ _) h4
  refine ⟨f, α, ⟨h₁.isOpen.union h₂.isOpen, h5.smooth_function.union_of_isOpen h6.smooth_function
    h₁.isOpen h₂.isOpen, h5.smooth_form.union_of_isOpen h6.smooth_form h₁.isOpen h₂.isOpen,
    fun y hy => hy.elim (h5.abs_le y) (h6.abs_le y), fun y hy => hy.elim (h5.le_fall y)
      (h6.le_fall y), fun y hy => hy.elim (h5.fall_pos y) (h6.fall_pos y)⟩, h3, h4⟩

end SeibergWitten.MovingPath
