/-
The Laplacian of the spinor of a solution with a large perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LowerOrder
import Canon.Lemmas.SeibergWitten.LargeField.PathAt

/-!
# The Laplacian of the spinor

For a path `(a, φ)` that solves the Seiberg-Witten equations with the perturbation `r v - b` the
Laplacian of `φ` is `r (|φ|² φ + v φ n) / 2` up to a term of first order which does not depend on
`r`.  So the Laplacians of the parts `α` and `β` are `r (|φ|² - 1) α / 2` and `r (|φ|² + 1) β / 2`
up to such terms.

## Main definitions

* `SeibergWitten.LargeField.covariantLaplacian he u a f`: the Laplacian of a path of spinors.
* `SeibergWitten.LargeField.pathLaplacian e h`: the Laplacian of a path of functions.

## Main results

* `SeibergWitten.LargeField.pathLaplacian_norm_sq`: the Laplacian of the square of the length.
* `SeibergWitten.LargeField.covariantLaplacian_eq`: the Laplacian of the spinor.
* `SeibergWitten.LargeField.covariantLaplacian_part_eq`: those of its parts.
* `SeibergWitten.LargeField.isLowerOrderOn_partRemainder`: the remainders have first order, with the
  same bounds for all structures of a smooth family.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-! ### Algebra -/

/-- The vector of a spinor as an imaginary quaternion. -/
theorem imQ_spinorVector (n : Fin 3 → ℝ) (φ : ℍ[ℝ]) :
    imQ (spinorVector n φ) = φ * imQ n * star φ := by
  ext <;> simp only [spinorVector, Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> simp <;> ring

/-- The vector of a spinor acts on the spinor as `|φ|²` does. -/
theorem imQ_spinorVector_mul {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) :
    imQ (spinorVector n φ) * φ * imQ n = -(‖φ‖ ^ 2 • φ) := by
  have h : star φ * φ = ((‖φ‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
  rw [imQ_spinorVector, mul_assoc (φ * imQ n), h, mul_assoc, Quaternion.coe_mul_eq_smul,
    mul_smul_comm, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, smul_neg]

/-- The components of an imaginary quaternion. -/
theorem sum_smul_units (w : Fin 3 → ℝ) : ∑ k, w k • imQ (Pi.single k 1) = imQ w := by
  rw [Fin.sum_univ_three]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The sum of all products of two units with the elements of a matrix. -/
theorem sum_units_mul_add_trace (X : Fin 3 → Fin 3 → ℍ[ℝ]) :
    (∑ i, ∑ j, imQ (Pi.single i 1) * (imQ (Pi.single j 1) * X i j)) + ∑ i, X i i =
      ∑ k : Fin 3, imQ (Pi.single k 1) * (X (k + 1) (k + 2) - X (k + 2) (k + 1)) := by
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, zero_add, e11, e12, e21, e22]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Single

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The Laplacian of a path of spinors, in the time and along the frame. -/
def covariantLaplacian (a : ℝ → Y → Fin 3 → ℝ) (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  ∑ i, covariantPath he u a i (covariantPath he u a i f) t y

omit [IsManifold (𝓡 3) ∞ Y] in
variable (e) in
/-- The Laplacian of a path of functions, in the time and along the frame. -/
def pathLaplacian (h : ℝ → Y → ℝ) (t : ℝ) (y : Y) : ℝ :=
  ∑ i, pathDeriv e i (pathDeriv e i h) t y

variable {he u} {a : ℝ → Y → Fin 3 → ℝ} {f g : ℝ → Y → ℍ[ℝ]} {q v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The Laplacian of the square of the length.** -/
theorem pathLaplacian_norm_sq (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f)
    (t : ℝ) (y : Y) : pathLaplacian e (fun t y => ‖f t y‖ ^ 2) t y =
      2 * (∑ i, ‖covariantPath he u a i f t y‖ ^ 2) +
        2 * ⟪f t y, covariantLaplacian he u a f t y⟫ := by
  have h1 (i : Option (Fin 3)) : pathDeriv e i (pathDeriv e i fun t y => ‖f t y‖ ^ 2) t y =
      2 * ‖covariantPath he u a i f t y‖ ^ 2 +
        2 * ⟪f t y, covariantPath he u a i (covariantPath he u a i f) t y⟫ := by
    have hf' := isSmoothFunctionFamily_covariantPath hdir ha i hf
    have h2 : (pathDeriv e i fun t y => ‖f t y‖ ^ 2) =
        fun t y => 2 * ⟪f t y, covariantPath he u a i f t y⟫ := by
      simp only [← real_inner_self_eq_norm_sq]
      rw [pathDeriv_inner (a := a) hdir hn i hf hf]
      funext t y
      rw [real_inner_comm (f t y), two_mul]
    have h3 : IsSmoothFunctionFamily fun t y => ⟪f t y, covariantPath he u a i f t y⟫ :=
      isSmoothFunctionFamily_bilin (innerSL ℝ) hf hf'
    rw [h2, pathDeriv_const_mul 2 h3, pathDeriv_inner (a := a) hdir hn i hf hf']
    simp only [real_inner_self_eq_norm_sq, mul_add]
  simp only [pathLaplacian, h1, covariantLaplacian, inner_sum, Finset.mul_sum,
    Finset.sum_add_distrib]

/-- The part of the Laplacian of a solution that has lower order. -/
def laplacianRemainder (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (b : Y → Fin 3 → ℝ) (a : ℝ → Y → Fin 3 → ℝ)
    (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  (∑ k : Fin 3, imQ (Pi.single k 1) *
    ((∑ j : Fin 3, unitDeriv he (some k) (fun _ => imQ (Pi.single j 1)) y *
        covariantPath he u a (some j) f t y) +
      (∑ m, structureFunction he (k + 1) (k + 2) m y • covariantPath he u a (some m) f t y) +
      leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
        (fun i j => frameDeriv e i (spinCoeff he j) y) k * f t y)) +
    (-1 / 2 : ℝ) • (imQ (b y) * f t y * imQ (direction he u y))

/-- The Dirac equation of a solution. -/
theorem covariantPath_none_spinor {r : ℝ} {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}
    (h : IsPathAt he u v b r z t y) :
    covariantPath he u (fun t => (z t).1) none (fun t => (z t).2) t y =
      ∑ k : Fin 3, imQ (Pi.single k 1) *
        covariantPath he u (fun t => (z t).1) (some k) (fun t => (z t).2) t y := by
  rw [covariantPath_none, h.deriv_spinor.self_of_nhds, dirac_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [covariantPath_some]; rfl

include hdir hn in
/-- **The Laplacian of the spinor of a solution.** -/
theorem covariantLaplacian_eq {r : ℝ} {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}
    (h : IsPathAt he u v b r z t y) :
    covariantLaplacian he u (fun t => (z t).1) (fun t => (z t).2) t y =
      (r / 2) • (‖(z t).2 y‖ ^ 2 • (z t).2 y + imQ (v y) * (z t).2 y * imQ (direction he u y)) +
        laplacianRemainder he u b (fun t => (z t).1) (fun t => (z t).2) t y := by
  set a : ℝ → Y → Fin 3 → ℝ := fun t => (z t).1
  set φ : ℝ → Y → ℍ[ℝ] := fun t => (z t).2
  have ha : IsSmoothFunctionFamily a := h.smooth.1
  have hφ : IsSmoothFunctionFamily φ := h.smooth.2
  have hd (j : Option (Fin 3)) := isSmoothFunctionFamily_covariantPath hdir ha j hφ
  have hε (j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun _ : Y => imQ (Pi.single j 1) :=
    contMDiff_const
  have hεd (j k : Fin 3) : IsSmoothFunctionFamily
      fun t y => imQ (Pi.single j 1) * covariantPath he u a (some k) φ t y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_const (hε j)) (hd (some k))
  have h1 : ∀ᶠ p in 𝓝 (t, y), covariantPath he u a none φ p.1 p.2 =
      ∑ j : Fin 3, imQ (Pi.single j 1) * covariantPath he u a (some j) φ p.1 p.2 :=
    h.eventually.mono fun p hp => covariantPath_none_spinor hp
  have h2 : covariantPath he u a none (covariantPath he u a none φ) t y =
      ∑ k : Fin 3, imQ (Pi.single k 1) *
        covariantPath he u a none (covariantPath he u a (some k) φ) t y := by
    rw [covariantPath_congr (g := fun t y => ∑ j : Fin 3, imQ (Pi.single j 1) *
      covariantPath he u a (some j) φ t y) h1, covariantPath_sum _ _ fun j => hεd j j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [covariantPath_mul_left none (hε k) (hd (some k))]
    simp [unitDeriv]
  have h3 (k : Fin 3) : covariantPath he u a (some k) (covariantPath he u a none φ) t y =
      ∑ j : Fin 3, (unitDeriv he (some k) (fun _ => imQ (Pi.single j 1)) y *
        covariantPath he u a (some j) φ t y + imQ (Pi.single j 1) *
          covariantPath he u a (some k) (covariantPath he u a (some j) φ) t y) := by
    rw [covariantPath_congr (g := fun t y => ∑ j : Fin 3, imQ (Pi.single j 1) *
      covariantPath he u a (some j) φ t y) h1, covariantPath_sum _ _ fun j => hεd j j]
    exact Finset.sum_congr rfl fun j _ => by
      rw [covariantPath_mul_left (some k) (hε j) (hd (some j))]
  have h4 := sum_units_mul_add_trace
    fun i j => covariantPath he u a (some i) (covariantPath he u a (some j) φ) t y
  have h5 (k : Fin 3) := covariantPath_sub_comm hdir hn ha k hφ t y
  have h6 (k : Fin 3) := covariantPath_sub_comm_time (he := he) (u := u) ha k hφ t y
  have h7 (k : Fin 3) : deriv (fun s => a s y k) t + MonopoleFloer.starCurvature he u (a t) y k =
      r * (spinorVector (direction he u y) (φ t y) k - v y k) + b y k := by
    rw [h.deriv_form.self_of_nhds]
    ring
  have h8 : ∑ k, imQ (Pi.single k 1) * (((deriv (fun s => a s y k) t +
      MonopoleFloer.starCurvature he u (a t) y k) / 2) • (φ t y * imQ (direction he u y))) =
        -((r / 2) • (‖φ t y‖ ^ 2 • φ t y + imQ (v y) * φ t y * imQ (direction he u y)) +
          (-1 / 2 : ℝ) • (imQ (b y) * φ t y * imQ (direction he u y))) := by
    have h9 : ‖φ t y‖ ^ 2 • φ t y =
        -(imQ (spinorVector (direction he u y) (φ t y)) * φ t y * imQ (direction he u y)) := by
      rw [imQ_spinorVector_mul (hn y), neg_neg]
    simp only [h7]
    rw [h9, ← sum_smul_units (spinorVector (direction he u y) (φ t y)), ← sum_smul_units (v y),
      ← sum_smul_units (b y)]
    simp only [Fin.sum_univ_three, mul_smul_comm, smul_mul_assoc, add_mul, mul_assoc]
    module
  have h10 : (∑ i : Fin 3, ∑ j : Fin 3, imQ (Pi.single i 1) * (imQ (Pi.single j 1) *
      covariantPath he u a (some i) (covariantPath he u a (some j) φ) t y)) +
        ∑ i, covariantPath he u a (some i) (covariantPath he u a (some i) φ) t y =
      ∑ k : Fin 3, imQ (Pi.single k 1) *
        ((∑ m, structureFunction he (k + 1) (k + 2) m y • covariantPath he u a (some m) φ t y) +
        leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
          (fun i j => frameDeriv e i (spinCoeff he j) y) k * φ t y -
        (MonopoleFloer.starCurvature he u (a t) y k / 2) • (φ t y * imQ (direction he u y))) := by
    rw [h4]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h5]
    congr 1
    abel
  rw [covariantLaplacian, Fintype.sum_option, h2]
  simp only [h6, h3]
  simp only [add_div, add_smul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    at h8 h10 ⊢
  rw [laplacianRemainder]
  simp only [mul_add, Finset.sum_add_distrib]
  simp only [Finset.mul_sum] at h8 h10 ⊢
  linear_combination (norm := module) h10 - h8

include hdir hn in
/-- The Laplacian of `v f n`. -/
theorem covariantLaplacian_mul_mul (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f) (t : ℝ) (y : Y) :
    covariantLaplacian he u a (fun t y => imQ (v y) * f t y * imQ (direction he u y)) t y =
      imQ (v y) * covariantLaplacian he u a f t y * imQ (direction he u y) +
        ∑ i, (unitDeriv he i (unitDeriv he i fun y => imQ (v y)) y * f t y +
          (2 : ℝ) • (unitDeriv he i (fun y => imQ (v y)) y * covariantPath he u a i f t y)) *
            imQ (direction he u y) := by
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (v y) := imQCLM.contMDiff.comp hv
  have hm {q : Y → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) {f : ℝ → Y → ℍ[ℝ]}
      (hf : IsSmoothFunctionFamily f) : IsSmoothFunctionFamily fun t y => q y * f t y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_const hq) hf
  have hd (i : Option (Fin 3)) := isSmoothFunctionFamily_covariantPath hdir ha i hf
  have h1 (i : Option (Fin 3)) := contMDiff_unitDeriv (he := he) i hV
  simp only [covariantLaplacian, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariantPath_mul_direction hdir hn i (hm hV hf), covariantPath_mul_left i hV hf,
    covariantPath_mul_direction hdir hn i ((hm (h1 i) hf).add (hm hV (hd i))),
    covariantPath_add i (hm (h1 i) hf) (hm hV (hd i)), covariantPath_mul_left i (h1 i) hf,
    covariantPath_mul_left i hV (hd i), two_smul]
  noncomm_ring

include hdir in
/-- The Laplacian is linear. -/
theorem covariantLaplacian_smul_add_smul (ha : IsSmoothFunctionFamily a)
    (hf : IsSmoothFunctionFamily f) (hg : IsSmoothFunctionFamily g) (c d : ℝ) (t : ℝ) (y : Y) :
    covariantLaplacian he u a (fun t y => c • f t y + d • g t y) t y =
      c • covariantLaplacian he u a f t y + d • covariantLaplacian he u a g t y := by
  have hd {f : ℝ → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f) (i : Option (Fin 3)) :=
    isSmoothFunctionFamily_covariantPath hdir ha i hf
  simp only [covariantLaplacian, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariantPath_add i (hf.const_smul c) (hg.const_smul d), covariantPath_const_smul c i hf,
    covariantPath_const_smul d i hg, covariantPath_add i ((hd hf i).const_smul c)
      ((hd hg i).const_smul d), covariantPath_const_smul c i (hd hf i),
    covariantPath_const_smul d i (hd hg i)]

/-- The part of lower order of the Laplacian of `(φ + s v φ n) / 2` for a solution. -/
def partRemainder (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (v b : Y → Fin 3 → ℝ) (s : ℝ) (a : ℝ → Y → Fin 3 → ℝ)
    (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • laplacianRemainder he u b a f t y +
    (s / 2) • (imQ (v y) * laplacianRemainder he u b a f t y * imQ (direction he u y) +
      ∑ i, (unitDeriv he i (unitDeriv he i fun y => imQ (v y)) y * f t y +
        (2 : ℝ) • (unitDeriv he i (fun y => imQ (v y)) y * covariantPath he u a i f t y)) *
          imQ (direction he u y))

include hdir hn in
/-- **The Laplacians of the two parts** `(φ + s v φ n) / 2` of the spinor of a solution,
`s = ± 1`. -/
theorem covariantLaplacian_part_eq (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {s r : ℝ} (hs : s ^ 2 = 1) {z : ℝ → MonopoleFloer.Field Y}
    {t : ℝ} {y : Y} (h : IsPathAt he u v b r z t y) :
    covariantLaplacian he u (fun t => (z t).1) (fun t y =>
      (1 / 2 : ℝ) • (z t).2 y + (s / 2) • (imQ (v y) * (z t).2 y * imQ (direction he u y))) t y =
      (r / 2 * (‖(z t).2 y‖ ^ 2 + s)) • ((1 / 2 : ℝ) • (z t).2 y +
        (s / 2) • (imQ (v y) * (z t).2 y * imQ (direction he u y))) +
          partRemainder he u v b s (fun t => (z t).1) (fun t => (z t).2) t y := by
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (v y) := imQCLM.contMDiff.comp hv
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := h.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := h.smooth.2
  have h1 := imQ_mul_self_of_dotProduct_self (hv1 y)
  have h2 := imQ_mul_self_of_dotProduct_self (hn y)
  have h3 : imQ (v y) * (imQ (v y) * (z t).2 y * imQ (direction he u y)) *
      imQ (direction he u y) = (z t).2 y := by
    calc _ = imQ (v y) * imQ (v y) * (z t).2 y * (imQ (direction he u y) *
          imQ (direction he u y)) := by noncomm_ring
      _ = _ := by
        rw [h1, h2]
        simp
  have h4 : IsSmoothFunctionFamily
      fun t y => imQ (v y) * (z t).2 y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (isSmoothFunctionFamily_const hV) hφ)
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  rw [covariantLaplacian_smul_add_smul hdir ha hφ h4,
    covariantLaplacian_mul_mul hdir hn hv ha hφ, covariantLaplacian_eq hdir hn h]
  simp only [partRemainder, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h3]
  rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs) with rfl | rfl <;> module

end Single

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)

include hE in
/-- The curvature of the spin connections is a smooth family. -/
theorem isSmoothFunctionFamily_leftCurvature (k : Fin 3) : IsSmoothFunctionFamily fun w y =>
    leftCurvature (fun i j m => structureFunction (he w) i j m y)
      (fun i => spinCoeff (he w) i y) (fun i j => frameDeriv (e w) i (spinCoeff (he w) j) y) k := by
  have hs (i : Fin 3) := hE.spinCoeff he i
  have hS (i j : Fin 3) := hE.frameDeriv (hs j) i
  have hm (i j : Fin 3) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hs i) (hs j)
  exact ((((hS (k + 1) (k + 2)).sub (hS (k + 2) (k + 1))).sub (.sum fun m =>
    (hE.structureFunction he (k + 1) (k + 2) m).smul (hs m))).const_smul (1 / 2)).add
      (((hm (k + 1) (k + 2)).sub (hm (k + 2) (k + 1))).const_smul (1 / 4))

variable [CompactSpace Y]

include hE hdir hM in
/-- The part of the curvature along the frame that does not depend on the path has first order. -/
theorem isLowerOrderOn_frameCurvature (k : Fin 3) : IsLowerOrderOn M he u 1 fun w a f t y =>
    (∑ m, structureFunction (he w) (k + 1) (k + 2) m y •
      covariantPath (he w) (u w) a (some m) f t y) +
    leftCurvature (fun i j m => structureFunction (he w) i j m y) (fun i => spinCoeff (he w) i y)
      (fun i j => frameDeriv (e w) i (spinCoeff (he w) j) y) k * f t y := by
  refine (IsLowerOrderOn.sum hdir hE hM _ fun m _ => ?_).add hdir
    ((isLowerOrderOn_id.mono zero_le_one).mul_left hdir hE hM
      (isSmoothFunctionFamily_leftCurvature hE k))
  simpa only [smul_mul_assoc, one_mul] using
    (isLowerOrderOn_id.covariantPath hdir (some m)).mul_left hdir hE hM
      (q := fun w y => structureFunction (he w) (k + 1) (k + 2) m y • (1 : ℍ[ℝ]))
      ((hE.structureFunction he (k + 1) (k + 2) m).smul contMDiff_const)

include hE hdir hn hM in
/-- The remainder of the Laplacian has first order. -/
theorem isLowerOrderOn_laplacianRemainder (hb : IsSmoothFunctionFamily b) :
    IsLowerOrderOn M he u 1 fun w => laplacianRemainder (he w) (u w) (b w) := by
  refine (IsLowerOrderOn.sum hdir hE hM _ fun k _ =>
    IsLowerOrderOn.mul_left hdir hE hM ?_ (q := fun _ _ => imQ (Pi.single k 1))
      contMDiff_const).add hdir
      ((((isLowerOrderOn_id.mono zero_le_one).mul_left hdir hE hM
        (hb.clm_comp imQCLM)).mul_direction hdir hn).const_smul hdir hE hM _)
  simpa only [add_assoc] using (IsLowerOrderOn.sum hdir hE hM _ fun j _ =>
    (isLowerOrderOn_id.covariantPath hdir (some j)).mul_left hdir hE hM
      (hE.unitDeriv he (q := fun _ _ => imQ (Pi.single j 1)) contMDiff_const (some k))).add hdir
        (isLowerOrderOn_frameCurvature hE hdir hM k)

include hE hdir hn hM in
/-- The parts of lower order have first order. -/
theorem isLowerOrderOn_partRemainder (hv : IsSmoothFunctionFamily v) (hb : IsSmoothFunctionFamily b)
    (s : ℝ) : IsLowerOrderOn M he u 1 fun w => partRemainder (he w) (u w) (v w) (b w) s := by
  have hV : IsSmoothFunctionFamily fun w y => imQ (v w y) := hv.clm_comp imQCLM
  have hR := isLowerOrderOn_laplacianRemainder hE hdir hn hM hb
  refine (hR.const_smul hdir hE hM _).add hdir ((((hR.mul_left hdir hE hM hV).mul_direction hdir
    hn).add hdir (IsLowerOrderOn.sum hdir hE hM _ fun i _ =>
      IsLowerOrderOn.mul_direction hdir hn ?_)).const_smul hdir hE hM _)
  exact ((isLowerOrderOn_id.mono zero_le_one).mul_left hdir hE hM
    (hE.unitDeriv he (hE.unitDeriv he hV i) i)).add hdir
      (((isLowerOrderOn_id.covariantPath hdir i).mul_left hdir hE hM
        (hE.unitDeriv he hV i)).const_smul hdir hE hM _)

end Family

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {b : Y → Fin 3 → ℝ}

/-- The curvature of the spin connection is smooth. -/
theorem contMDiff_leftCurvature (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
    leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
      (fun i j => frameDeriv e i (spinCoeff he j) y) k :=
  (isSmoothFunctionFamily_leftCurvature (W := ℝ) (he := fun _ => he)
    (isFrameFamily_const he) k).contMDiff 0

/-- The remainder of the Laplacian has first order. -/
theorem isLowerOrder_laplacianRemainder [CompactSpace Y]
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    IsLowerOrder he u 1 (laplacianRemainder he u b) :=
  (isLowerOrderOn_laplacianRemainder (W := ℝ) (he := fun _ => he) (u := fun _ => u)
    (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hb)).isLowerOrder (mem_singleton 0)

end SeibergWitten.LargeField
