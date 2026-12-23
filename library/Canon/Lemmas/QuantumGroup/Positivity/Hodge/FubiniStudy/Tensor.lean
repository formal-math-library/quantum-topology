/-
Fubini–Study forms of tensor products of powers of lines.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Global

/-!
# Tensor products of powers of lines

The tensor product of the `n g`-th powers of vectors `v g` has as its square norm the product of
the powers of theirs, so the Fubini–Study form of the product of lines is the combination of
their forms with the multiplicities.

* `HodgeRiemann.segre`: the coordinates of the tensor product.
* `HodgeRiemann.fsForm_segre`: the form of its line.
* `HodgeRiemann.ChartAtlas.LineFamily.tensor`: the product of families of lines over an atlas.
-/

open Filter
open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann

variable {d : ℕ} {φ : (Fin d → ℂ) → ℝ} {z : Fin d → ℂ}

/-- The form `dd^c` of a multiple of a function. -/
theorem ddForm_const_mul (c : ℝ) (hφ : ContDiffAt ℝ 2 φ z) :
    ddForm (fun w => c * φ w) z = c • ddForm φ z := by
  have h : fderiv ℝ (fun w => c * φ w) =ᶠ[𝓝 z] fun w => c • fderiv ℝ φ w := by
    filter_upwards [hφ.eventually (by simp)] with w hw
    exact fderiv_const_mul (hw.differentiableAt (by norm_num)) c
  have hL : leviBilin (fun w => c * φ w) z = c • leviBilin φ z := LinearMap.ext₂ fun u v => by
    simp only [leviBilin_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [h.fderiv_eq, fderiv_fun_const_smul (differentiableAt_fderiv_of_contDiffAt hφ)]
    simp
  rw [ddForm_eq_twoForm (contDiffAt_const.mul hφ), ddForm_eq_twoForm hφ, hL, map_smul]

/-- The form `dd^c` of a combination of functions. -/
theorem ddForm_sum_mul {G : Type*} (s : Finset G) (c : G → ℝ) {ψ : G → (Fin d → ℂ) → ℝ}
    (hψ : ∀ g ∈ s, ContDiffAt ℝ 2 (ψ g) z) :
    ddForm (fun w => ∑ g ∈ s, c g * ψ g w) z = ∑ g ∈ s, c g • ddForm (ψ g) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [ddForm_eq_twoForm contDiffAt_const,
      show leviBilin (fun _ => (0 : ℝ)) z = 0 from
        LinearMap.ext₂ fun u v => by simp [leviBilin_apply],
      map_zero]
  | insert g s hg ih =>
    have h1 : ContDiffAt ℝ 2 (ψ g) z := hψ g (Finset.mem_insert_self g s)
    have h2 : ∀ i ∈ s, ContDiffAt ℝ 2 (ψ i) z := fun i hi => hψ i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hg]
    rw [ddForm_add (contDiffAt_const.mul h1)
      (ContDiffAt.sum fun i hi => contDiffAt_const.mul (h2 i hi)), ddForm_const_mul _ h1, ih h2]

variable {G : Type*} [Fintype G] {m : G → Type*} (n : G → ℕ)

/-- The coordinates of the tensor product of the powers of a family of vectors. -/
def segre (v : ∀ g, m g → ℂ) (f : ∀ g, Fin (n g) → m g) : ℂ :=
  ∏ g, ∏ k, v g (f g k)

/-- Scaling the vectors scales the tensor product by the product of the powers. -/
theorem segre_smul (a : G → ℂ) (v : ∀ g, m g → ℂ) :
    segre n (fun g => a g • v g) = (∏ g, a g ^ n g) • segre n v := by
  funext f
  simp [segre, Finset.prod_mul_distrib]

/-- The tensor product of vectors that are not zero is not zero. -/
theorem segre_ne_zero {v : ∀ g, m g → ℂ} (hv : ∀ g, v g ≠ 0) : segre n v ≠ 0 := by
  choose a ha using fun g => Function.ne_iff.1 (hv g)
  refine Function.ne_iff.2 ⟨fun g _ => a g, ?_⟩
  simp only [segre, Pi.zero_apply, Finset.prod_ne_zero_iff]
  exact fun g _ k _ => ha g

variable [DecidableEq G] [∀ g, Fintype (m g)]

/-- The square norm of the tensor product is the product of the powers of the square norms. -/
theorem sumNormSq_segre (v : ∀ g, m g → ℂ) :
    sumNormSq (segre n v) = ∏ g, sumNormSq (v g) ^ n g := by
  simp only [sumNormSq, Fintype.sum_pow, segre, map_prod]
  rw [Fintype.prod_sum]

/-- The Fubini–Study form of the tensor product. -/
theorem fsForm_segre {v : ∀ g, (Fin d → ℂ) → m g → ℂ} (hv : ∀ g, ContDiffAt ℝ 2 (v g) z)
    (h0 : ∀ g, v g z ≠ 0) :
    fsForm (fun y => segre n fun g => v g y) z = ∑ g, (n g : ℝ) • fsForm (v g) z := by
  have hne : ∀ᶠ y in 𝓝 z, ∀ g, v g y ≠ 0 :=
    eventually_all.2 fun g => (hv g).continuousAt.eventually_ne (h0 g)
  refine (ddForm_congr (ψ := fun y => ∑ g, (n g : ℝ) * Real.log (sumNormSq (v g y))) ?_).trans
    (ddForm_sum_mul _ _ fun g _ => contDiffAt_potential (hv g) (h0 g))
  filter_upwards [hne] with y hy
  rw [sumNormSq_segre, Real.log_prod fun g _ => pow_ne_zero _ (sumNormSq_pos (hy g)).ne']
  simp [Real.log_pow]

end HodgeRiemann

namespace HodgeRiemann.ChartAtlas.LineFamily

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {G : Type} [Fintype G]
  [DecidableEq G] {m : G → Type} [∀ g, Fintype (m g)] (L : ∀ g, X.LineFamily (m g)) (n : G → ℕ)

/-- The tensor product of powers of families of lines. -/
def tensor : X.LineFamily (∀ g, Fin (n g) → m g) where
  vec σ z := segre n fun g => (L g).vec σ z
  contDiff_vec σ := contDiff_pi.2 fun f => contDiff_prod fun g _ => contDiff_prod fun l _ =>
    contDiff_pi.1 ((L g).contDiff_vec σ) (f g l)
  ne_zero σ z := segre_ne_zero n fun g => (L g).ne_zero σ z
  compatible σ τ z hz := by
    choose c hc using fun g => (L g).compatible σ τ z hz
    refine ⟨∏ g, c g ^ n g, ?_⟩
    rw [funext hc, segre_smul]

/-- The form of a tensor product is the combination of the forms. -/
theorem curvature_tensor : (tensor L n).curvature = ∑ g, (n g : ℝ) • (L g).curvature := by
  funext σ z
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact fsForm_segre n (fun g => ((L g).contDiffAt_two σ z).restrict_scalars ℝ)
    fun g => (L g).ne_zero σ z

end HodgeRiemann.ChartAtlas.LineFamily
