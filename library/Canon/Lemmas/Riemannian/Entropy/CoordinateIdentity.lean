/-
Perelman's pointwise entropy identity in coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.OperatorRules
import Canon.Lemmas.Riemannian.Entropy.EntropyAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Perelman's pointwise entropy identity in coordinates

For a positive density `u` the potential is `f = −log u − (n/2) log (4πτ)`. The entropy integrand
`w = τ (|du|²/u + R u) − u log u − ((n/2) log (4πτ) + n) u` and
`v = w − 2τ Δu = (τ (2Δf − |df|² + R) + f − n) u` have the same integral. If the metric evolves
by Ricci flow, `τ` decreases at unit speed and `u` solves the conjugate heat equation, then
`∂v + Δv − R v = 2τ u |Ric + Hess f − g/(2τ)|²`.

The evolutions of the scalar curvature, of the Laplacian and of the squared gradient, and
Bochner's formula are taken as hypotheses in the form in which they are used.
-/

open scoped ContDiff Topology
open Filter Set

namespace Riemannian.Entropy

open Coord

variable {n : ℕ}

/-- The normalising constant `(n/2) log (4πτ)` of the potential. -/
noncomputable def logScale (n : ℕ) (τ : ℝ) : ℝ := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)

/-- The entropy integrand in coordinates, in terms of the density `u`. -/
noncomputable def densityW (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (τ : ℝ)
    (u : Space n → ℝ) (y : Space n) : ℝ :=
  τ * (gradInner g u u y / u y + scal g y * u y) - u y * Real.log (u y)
    - (logScale n τ + n) * u y

/-- Perelman's function `v`: the entropy integrand less `2τ Δu`. -/
noncomputable def densityV (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (τ : ℝ)
    (u : Space n → ℝ) (y : Space n) : ℝ :=
  densityW g τ u y - 2 * τ * lap g u y

/-- The potential `f = −log u − (n/2) log (4πτ)` of a positive density. -/
noncomputable def potential (τ : ℝ) (u : Space n → ℝ) (y : Space n) : ℝ :=
  -Real.log (u y) - logScale n τ

/-- The bracket `q = 2Δf − |df|² + R` of Perelman's function. -/
noncomputable def bracket (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (f : Space n → ℝ) (y : Space n) : ℝ :=
  2 * lap g f y - gradInner g f f y + scal g y

/-- The soliton tensor `Ric + Hess f − g/(2τ)`. -/
noncomputable def solitonTensor (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (τ : ℝ)
    (f : Space n → ℝ) (i j : Fin n) (y : Space n) : ℝ :=
  ric g i j y + hess g f i j y - gram g y i j / (2 * τ)

section fixedTime

variable {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {u f : Space n → ℝ} {τ : ℝ}

/-- The potential of a smooth positive density is smooth. -/
theorem contDiffOn_potential (hu : ContDiffOn ℝ ∞ u U) (hpos : ∀ z ∈ U, 0 < u z) :
    ContDiffOn ℝ ∞ (potential τ u) U :=
  ((hu.log fun z hz => (hpos z hz).ne').neg).sub contDiffOn_const

/-- The bracket of a smooth potential is smooth. -/
theorem contDiffOn_bracket (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (bracket g f) U :=
  ((contDiffOn_const.mul (contDiffOn_lap hg hf)).sub (contDiffOn_gradInner hg hf hf)).add
    (contDiffOn_scal hg)

/-- The derivative of `s ↦ −log s − c`. -/
theorem hasDerivAt_neg_log_sub {s : ℝ} (hs : s ≠ 0) (c : ℝ) :
    HasDerivAt (fun s => -Real.log s - c) (-s⁻¹) s :=
  ((Real.hasDerivAt_log hs).neg).sub_const c

/-- The differential of the potential is `−du/u`. -/
theorem gradInner_potential_left (hg : IsMetricOn g U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ z ∈ U, 0 < u z) (hy : y ∈ U) (h : Space n → ℝ) :
    gradInner g (potential τ u) h y = -(u y)⁻¹ * gradInner g u h y :=
  gradInner_comp_left (φ := fun s => -Real.log s - logScale n τ)
    (differentiableAt_of_contDiffOn hg.isOpen hu hy)
    (hasDerivAt_neg_log_sub (hpos y hy).ne' _)

/-- The squared gradient of the potential. -/
theorem gradInner_potential_self (hg : IsMetricOn g U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ z ∈ U, 0 < u z) (hy : y ∈ U) :
    gradInner g (potential τ u) (potential τ u) y = gradInner g u u y / u y ^ 2 := by
  rw [gradInner_potential_left hg hu hpos hy, gradInner_comm hg,
    gradInner_potential_left hg hu hpos hy]
  field_simp

/-- The Laplacian of the potential. -/
theorem lap_potential (hg : IsMetricOn g U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ z ∈ U, 0 < u z) (hy : y ∈ U) :
    lap g (potential τ u) y = -lap g u y / u y + gradInner g u u y / u y ^ 2 := by
  have h1 : ∀ᶠ s in 𝓝 (u y),
      HasDerivAt (fun s => -Real.log s - logScale n τ) ((fun s : ℝ => -s⁻¹) s) s :=
    (eventually_ne_nhds (hpos y hy).ne').mono fun s hs => hasDerivAt_neg_log_sub hs _
  have h2 : HasDerivAt (fun s : ℝ => -s⁻¹) ((u y ^ 2)⁻¹) (u y) := by
    simpa using (hasDerivAt_inv (hpos y hy).ne').fun_neg
  show lap g ((fun s => -Real.log s - logScale n τ) ∘ u) y = _
  rw [lap_comp hg.isOpen hu hy h1 h2]
  ring

/-- Perelman's function in terms of the potential. -/
theorem densityV_eq (hg : IsMetricOn g U) (hu : ContDiffOn ℝ ∞ u U) (hpos : ∀ z ∈ U, 0 < u z)
    (hy : y ∈ U) :
    densityV g τ u y = (τ * bracket g (potential τ u) y + potential τ u y - n) * u y := by
  have := (hpos y hy).ne'
  rw [bracket, lap_potential hg hu hpos hy, gradInner_potential_self hg hu hpos hy, densityV,
    densityW, potential]
  field_simp
  ring

/-- The Laplacian depends only on the germ of the function. -/
theorem lap_congr {h : Space n → ℝ} (hfh : f =ᶠ[𝓝 y] h) : lap g f y = lap g h y := by
  have e : ∀ j : Fin n, pd j f =ᶠ[𝓝 y] pd j h := fun j =>
    (eventually_eventually_nhds.2 hfh).mono fun z hz => pd_congr hz j
  simp only [lap, hess, cov1, fun i j : Fin n => pd_congr (e j) i, fun j : Fin n => pd_congr hfh j]

/-- The tensor inner product is additive in the first tensor. -/
theorem tensorInner_add_left (S S' T : Fin n → Fin n → Space n → ℝ) :
    tensorInner g (fun i j z => S i j z + S' i j z) T y =
      tensorInner g S T y + tensorInner g S' T y := by
  simp only [tensorInner, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The tensor inner product is symmetric. -/
theorem tensorInner_comm (hg : IsMetricOn g U) (S T : Fin n → Fin n → Space n → ℝ) :
    tensorInner g S T y = tensorInner g T S y := by
  simp only [tensorInner]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [ginv_symm hg y k i, ginv_symm hg y l j]
  ring

/-- The tensor inner product respects multiples in the first tensor. -/
theorem tensorInner_const_mul_left (c : ℝ) (S T : Fin n → Fin n → Space n → ℝ) :
    tensorInner g (fun i j z => c * S i j z) T y = c * tensorInner g S T y := by
  simp only [tensorInner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The inner product of the metric with a tensor is the trace of the tensor. -/
theorem tensorInner_gram_left (hg : IsMetricOn g U) (hy : y ∈ U)
    (T : Fin n → Fin n → Space n → ℝ) :
    tensorInner g (fun i j z => gram g z i j) T y = ∑ k, ∑ l, ginv g k l y * T k l y := by
  simp only [tensorInner]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun l _ => ?_
  calc ∑ i, ∑ j, ginv g i k y * ginv g j l y * (gram g y i j * T k l y)
      = ∑ i, ginv g i k y * (∑ j, gram g y i j * ginv g j l y) * T k l y := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ginv g k l y * T k l y := by
        simp [sum_gram_mul_ginv hg hy, ginv_symm hg y k l]

/-- The squared norm of the soliton tensor, expanded. -/
theorem tensorInner_solitonTensor (hg : IsMetricOn g U) (hy : y ∈ U) (hτ : τ ≠ 0) :
    tensorInner g (solitonTensor g τ f) (solitonTensor g τ f) y =
      tensorInner g (ric g) (ric g) y + 2 * tensorInner g (ric g) (hess g f) y +
          tensorInner g (hess g f) (hess g f) y
        - (scal g y + lap g f y) / τ + n / (4 * τ ^ 2) := by
  set R := ric g
  set H := hess g f
  set G : Fin n → Fin n → Space n → ℝ := fun i j z => gram g z i j
  set c := -(2 * τ)⁻¹ with hc
  have e : solitonTensor g τ f =
      fun i j z => (fun i j z => R i j z + H i j z) i j z + (fun i j z => c * G i j z) i j z := by
    funext i j z
    simp only [solitonTensor, hc, R, H, G]
    ring
  have hl : ∀ T, tensorInner g (solitonTensor g τ f) T y =
      tensorInner g R T y + tensorInner g H T y + c * tensorInner g G T y := fun T => by
    rw [e, tensorInner_add_left, tensorInner_add_left, tensorInner_const_mul_left]
  have hr : ∀ T, tensorInner g T (solitonTensor g τ f) y =
      tensorInner g T R y + tensorInner g T H y + c * tensorInner g T G y := fun T => by
    rw [tensorInner_comm hg T, hl, tensorInner_comm hg R, tensorInner_comm hg H,
      tensorInner_comm hg G]
  have hGG : tensorInner g G G y = n := by
    rw [tensorInner_gram_left hg hy]
    have hk : ∀ k, ∑ l, ginv g k l y * gram g y k l = 1 := fun k => by
      simp_rw [gram_symm hg y k]
      simpa using sum_ginv_mul_gram hg hy k k
    simp [G, hk]
  have hGR : tensorInner g G R y = scal g y := tensorInner_gram_left hg hy _
  have hGH : tensorInner g G H y = lap g f y := tensorInner_gram_left hg hy _
  rw [hl, hr R, hr H, hr G, tensorInner_comm hg H R, tensorInner_comm hg R G,
    tensorInner_comm hg H G, hGG, hGR, hGH, hc]
  field_simp
  ring

end fixedTime

section evolution

variable {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {u : ℝ → Space n → ℝ} {I : Set ℝ} {a t : ℝ}

/-- The right-hand side of the evolution of the potential under the conjugate heat equation. -/
noncomputable def potentialRate (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (τ : ℝ)
    (f : Space n → ℝ) (y : Space n) : ℝ :=
  -lap g f y + gradInner g f f y - scal g y + n / (2 * τ)

/-- Along the conjugate heat equation the potential moves at `potentialRate`. -/
theorem hasDerivWithinAt_potential (hg : IsMetricOn (G t) U) (hu : ContDiffOn ℝ ∞ (u t) U)
    (hpos : ∀ z ∈ U, 0 < u t z) (hy : y ∈ U) (hta : t < a)
    (hut : HasDerivWithinAt (fun s => u s y) (-lap (G t) (u t) y + scal (G t) y * u t y) I t) :
    HasDerivWithinAt (fun s => potential (a - s) (u s) y)
      (potentialRate (G t) (a - t) (potential (a - t) (u t)) y) I t := by
  have hu0 := (hpos y hy).ne'
  have hτ : 0 < a - t := sub_pos.2 hta
  have h1 : HasDerivWithinAt (fun s => 4 * Real.pi * (a - s)) (4 * Real.pi * -1) I t :=
    ((hasDerivWithinAt_id t I).const_sub a).const_mul _
  have h2 := ((hut.log hu0).neg).sub ((h1.log (by positivity)).const_mul ((n : ℝ) / 2))
  refine h2.congr_deriv ?_
  rw [potentialRate, lap_potential hg hu hpos hy, gradInner_potential_self hg hu hpos hy]
  field_simp
  ring

/-- The Laplacian of the rate of the potential. -/
theorem lap_potentialRate {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {τ : ℝ}
    {f : Space n → ℝ} (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) :
    lap g (potentialRate g τ f) y =
      -lap g (lap g f) y + lap g (gradInner g f f) y - lap g (scal g) y := by
  have hL := contDiffOn_lap hg hf
  have hP := contDiffOn_gradInner hg hf hf
  have hR := contDiffOn_scal hg
  have hL' : ContDiffOn ℝ ∞ ((-1 : ℝ) • lap g f) U := hL.const_smul (-1 : ℝ)
  have e : potentialRate g τ f = ((-1 : ℝ) • lap g f + gradInner g f f - scal g) +
      fun _ => (n : ℝ) / (2 * τ) := by
    funext z
    simp [potentialRate]
  have hLP : ContDiffOn ℝ ∞ ((-1 : ℝ) • lap g f + gradInner g f f) U := hL'.add hP
  have hLPR : ContDiffOn ℝ ∞ ((-1 : ℝ) • lap g f + gradInner g f f - scal g) U := hLP.sub hR
  rw [e, lap_add hg.isOpen hLPR contDiffOn_const hy, lap_const,
    lap_sub hg.isOpen hLP hR hy, lap_add hg.isOpen hL' hP hy,
    lap_const_smul hg.isOpen hL hy]
  ring

/-- The inner product of a differential with that of the rate of the potential. -/
theorem gradInner_potentialRate {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {τ : ℝ}
    {f : Space n → ℝ} (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) :
    gradInner g f (potentialRate g τ f) y =
      -gradInner g f (lap g f) y + gradInner g f (gradInner g f f) y -
        gradInner g f (scal g) y := by
  have hd := fun {e : Space n → ℝ} (he : ContDiffOn ℝ ∞ e U) =>
    differentiableAt_of_contDiffOn hg.isOpen he hy
  have hL := hd (contDiffOn_lap hg hf)
  have hP := hd (contDiffOn_gradInner hg hf hf)
  have hR := hd (contDiffOn_scal hg)
  have hL' : DifferentiableAt ℝ ((-1 : ℝ) • lap g f) y := hL.const_smul (-1 : ℝ)
  have e : potentialRate g τ f = ((-1 : ℝ) • lap g f + gradInner g f f - scal g) +
      fun _ => (n : ℝ) / (2 * τ) := by
    funext z
    simp [potentialRate]
  rw [e, gradInner_add_right ((hL'.add hP).sub hR) (differentiableAt_const _),
    gradInner_const_right, gradInner_sub_right (hL'.add hP) hR, gradInner_add_right hL' hP,
    gradInner_const_smul_right hL]
  ring

/-- Perelman's pointwise identity: `∂v = 2τ u |S|² − Δv + R v`, given the evolutions of `R`, `Δf`
and `|df|²` and Bochner's formula at the point. -/
theorem hasDerivWithinAt_densityV (hgI : ∀ s ∈ I, IsMetricOn (G s) U)
    (huI : ∀ s ∈ I, ContDiffOn ℝ ∞ (u s) U) (hposI : ∀ s ∈ I, ∀ z ∈ U, 0 < u s z)
    (ht : t ∈ I) (hy : y ∈ U) (hta : t < a)
    (hut : HasDerivWithinAt (fun s => u s y) (-lap (G t) (u t) y + scal (G t) y * u t y) I t)
    (hR : HasDerivWithinAt (fun s => scal (G s) y)
      (lap (G t) (scal (G t)) y + 2 * tensorInner (G t) (ric (G t)) (ric (G t)) y) I t)
    (hL : HasDerivWithinAt (fun s => lap (G s) (potential (a - s) (u s)) y)
      (lap (G t) (potentialRate (G t) (a - t) (potential (a - t) (u t))) y +
        2 * tensorInner (G t) (ric (G t)) (hess (G t) (potential (a - t) (u t))) y) I t)
    {ricdf : ℝ}
    (hP : HasDerivWithinAt
      (fun s => gradInner (G s) (potential (a - s) (u s)) (potential (a - s) (u s)) y)
      (2 * ricdf + 2 * gradInner (G t) (potential (a - t) (u t))
        (potentialRate (G t) (a - t) (potential (a - t) (u t))) y) I t)
    (hboch : lap (G t) (gradInner (G t) (potential (a - t) (u t)) (potential (a - t) (u t))) y =
      2 * tensorInner (G t) (hess (G t) (potential (a - t) (u t)))
          (hess (G t) (potential (a - t) (u t))) y +
        2 * gradInner (G t) (potential (a - t) (u t))
          (lap (G t) (potential (a - t) (u t))) y + 2 * ricdf) :
    HasDerivWithinAt (fun s => densityV (G s) (a - s) (u s) y)
      (2 * (a - t) * u t y *
          tensorInner (G t) (solitonTensor (G t) (a - t) (potential (a - t) (u t)))
            (solitonTensor (G t) (a - t) (potential (a - t) (u t))) y
        - lap (G t) (densityV (G t) (a - t) (u t)) y
        + scal (G t) y * densityV (G t) (a - t) (u t) y) I t := by
  set g := G t
  set τ := a - t
  set f := potential τ (u t) with hfdef
  have hg : IsMetricOn g U := hgI t ht
  have hu := huI t ht
  have hpos := hposI t ht
  have hU := hg.isOpen
  have hτ : τ ≠ 0 := (sub_pos.2 hta).ne'
  have hf : ContDiffOn ℝ ∞ f U := contDiffOn_potential hu hpos
  have hq := contDiffOn_bracket hg hf
  have hd := fun {e : Space n → ℝ} (he : ContDiffOn ℝ ∞ e U) =>
    differentiableAt_of_contDiffOn hU he hy
  -- `h = τ q + f − n`, with `v = h u`
  set h : Space n → ℝ := τ • bracket g f + f - fun _ => (n : ℝ) with hhdef
  have hτq : ContDiffOn ℝ ∞ (τ • bracket g f) U := hq.const_smul τ
  have hh : ContDiffOn ℝ ∞ h U := (hτq.add hf).sub contDiffOn_const
  have hV : densityV g τ (u t) =ᶠ[𝓝 y] h * u t :=
    (hU.eventually_mem hy).mono fun z hz => by
      rw [densityV_eq hg hu hpos hz]
      simp [hhdef, hfdef]
  -- the time derivatives
  have hf' := hasDerivWithinAt_potential (a := a) hg hu hpos hy hta hut
  have hq' := ((hL.const_mul 2).sub hP).add hR
  have hτ' : HasDerivWithinAt (fun s => a - s) (-1) I t := (hasDerivWithinAt_id t I).const_sub a
  have hh' := ((hτ'.mul hq').add hf').sub_const (n : ℝ)
  have hv' := hh'.mul hut
  refine (hv'.congr (fun s hs => densityV_eq (hgI s hs) (huI s hs) (hposI s hs) hy)
    (densityV_eq hg hu hpos hy)).congr_deriv ?_
  -- the spatial derivatives
  have hbr : bracket g f = ((2 : ℝ) • lap g f - gradInner g f f) + scal g := by
    funext z
    simp [bracket]
  have hL2 : ContDiffOn ℝ ∞ ((2 : ℝ) • lap g f) U := (contDiffOn_lap hg hf).const_smul (2 : ℝ)
  have hPc := contDiffOn_gradInner hg hf hf
  have hLP : ContDiffOn ℝ ∞ ((2 : ℝ) • lap g f - gradInner g f f) U := hL2.sub hPc
  have hτf : ContDiffOn ℝ ∞ (τ • bracket g f + f) U := hτq.add hf
  have hlapq : lap g (bracket g f) y =
      2 * lap g (lap g f) y - lap g (gradInner g f f) y + lap g (scal g) y := by
    rw [hbr, lap_add hU hLP (contDiffOn_scal hg) hy, lap_sub hU hL2 hPc hy,
      lap_const_smul hU (contDiffOn_lap hg hf) hy]
  have hipq : gradInner g f (bracket g f) y = 2 * gradInner g f (lap g f) y -
      gradInner g f (gradInner g f f) y + gradInner g f (scal g) y := by
    rw [hbr, gradInner_add_right ((hd hL2).sub (hd hPc)) (hd (contDiffOn_scal hg)),
      gradInner_sub_right (hd hL2) (hd hPc), gradInner_const_smul_right (hd (contDiffOn_lap hg hf))]
  have hlaph : lap g h y = τ * lap g (bracket g f) y + lap g f y := by
    rw [hhdef, lap_sub hU hτf contDiffOn_const hy, lap_add hU hτq hf hy,
      lap_const_smul hU hq hy, lap_const]
    ring
  have hiph : gradInner g f h y = τ * gradInner g f (bracket g f) y + gradInner g f f y := by
    rw [hhdef, gradInner_sub_right ((hd hτq).add (hd hf)) (differentiableAt_const _),
      gradInner_add_right (hd hτq) (hd hf), gradInner_const_smul_right (hd hq),
      gradInner_const_right]
    ring
  have hipuh : gradInner g h (u t) y = -(u t y * gradInner g f h y) := by
    rw [gradInner_comm hg h, gradInner_potential_left hg hu hpos hy]
    field_simp [(hpos y hy).ne']
  have heat := heat_operator_q (qt := 2 * _ - _ + _) (lapq := lap g (bracket g f) y)
    (sSq := tensorInner g (ric g) (ric g) y + 2 * tensorInner g (ric g) (hess g f) y +
      tensorInner g (hess g f) (hess g f) y) (ipq := gradInner g f (bracket g f) y)
    rfl hlapq rfl rfl rfl hboch (lap_potentialRate (τ := τ) hg hf hy)
    (gradInner_potentialRate (τ := τ) hg hf hy) hipq rfl
  have key := heat_operator_h (n := (n : ℝ)) (ht := _) (laph := lap g h y)
    (iph := gradInner g f h y) hτ (rfl : bracket g f y = _) heat
    (rfl : potentialRate g τ f y = _) rfl hlaph hiph
  have main := conjugate_operator_mul (u := u t y) (h := h y) (vt := _)
    (lapv := lap g (h * u t) y) (lapu := lap g (u t) y) (R := scal g y)
    (ht := -bracket g f y + τ * (2 * (lap g (potentialRate g τ f) y +
      2 * tensorInner g (ric g) (hess g f) y) - (2 * ricdf +
      2 * gradInner g f (potentialRate g τ f) y) + (lap g (scal g) y +
      2 * tensorInner g (ric g) (ric g) y)) + potentialRate g τ f y)
    rfl rfl (lap_mul hg hh hu hy) hipuh
  rw [key, ← tensorInner_solitonTensor hg hy hτ] at main
  rw [lap_congr hV, densityV_eq hg hu hpos hy]
  have e : h y = τ * bracket g f y + f y - n := by simp [hhdef]
  simp only [e, Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at main ⊢
  rw [bracket] at main ⊢
  simp only [hfdef, g, τ] at main ⊢
  linear_combination main

end evolution

end Riemannian.Entropy
