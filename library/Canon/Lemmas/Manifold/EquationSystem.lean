/-
Systems of local equations of submanifolds of codimension two.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Systems of local equations

A submanifold of codimension two is given near each of its points as the zeros of a complex function
with a surjective derivative.  In a system of local equations two functions differ on the overlap of
their domains by a smooth factor without zeros, or by such a factor and a conjugation.  Such a
system is what one needs to make the submanifold the singular set of an orbifold.

## Main definitions

* `Manifold.IsConformalAt`: two functions differ by a factor, or a factor and a conjugation.
* `Manifold.IsEquationSystem`: systems of local equations.
* `Manifold.IsEquation`: equations of the whole submanifold.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Near `x` the function `f` is `g` or its conjugate, times a smooth function without zeros. -/
def IsConformalAt (I : ModelWithCorners ℝ E H) (f g : M → ℂ) (x : M) : Prop :=
  ∃ a : M → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a y) ∧ a x ≠ 0 ∧
    ((∀ᶠ y in 𝓝 x, f y = a y * g y) ∨ ∀ᶠ y in 𝓝 x, f y = a y * conj (g y))

/-- The functions `f i` on the open sets `U i` are local equations of the submanifold `S` of
codimension two.  They agree up to factors and conjugation. -/
structure IsEquationSystem (I : ModelWithCorners ℝ E H) (S : Set M) {ι : Type*} (U : ι → Set M)
    (f : ι → M → ℂ) : Prop where
  isOpen (i : ι) : IsOpen (U i)
  contMDiffOn (i : ι) : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (f i) (U i)
  eq_zero_iff {i : ι} {x : M} : x ∈ U i → (f i x = 0 ↔ x ∈ S)
  surjective {i : ι} {x : M} : x ∈ U i → x ∈ S → Surjective (mfderiv I 𝓘(ℝ, ℂ) (f i) x)
  isConformalAt {i j : ι} {x : M} : x ∈ U i → x ∈ U j → IsConformalAt I (f i) (f j) x

/-- The function `f` has simple zeros.  They are the points of the submanifold `S` of codimension
two. -/
structure IsEquation (I : ModelWithCorners ℝ E H) (S : Set M) (f : M → ℂ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℂ) ∞ f
  eq_zero_iff (x : M) : f x = 0 ↔ x ∈ S
  surjective (x : M) : x ∈ S → Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)

variable {I : ModelWithCorners ℝ E H} {f g h : M → ℂ} {x : M}

theorem IsEquation.isClosed {S : Set M} (hf : IsEquation I S f) : IsClosed S := by
  have h : f ⁻¹' {0} = S := ext hf.eq_zero_iff
  exact h ▸ isClosed_singleton.preimage hf.contMDiff.continuous

theorem contMDiffAt_complex_conj (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => conj (f y)) x :=
  ContMDiffAt.comp x Complex.conjCLE.contDiff.contMDiff.contMDiffAt hf

theorem contMDiffAt_complex_mul (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x)
    (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => f y * g y) x :=
  ContMDiffAt.comp x (contDiff_mul.contMDiff.contMDiffAt (x := (f x, g x))) (hf.prodMk_space hg)

theorem contMDiffAt_complex_inv (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) (h0 : f x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => (f y)⁻¹) x :=
  ContMDiffAt.comp x (contDiffAt_inv ℝ h0).contMDiffAt hf

namespace IsConformalAt

protected theorem refl (f : M → ℂ) (x : M) : IsConformalAt I f f x :=
  ⟨fun _ => 1, .of_forall fun _ => contMDiffAt_const, one_ne_zero,
    .inl (.of_forall fun y => (one_mul (f y)).symm)⟩

/-- Functions without zeros differ by a factor. -/
theorem of_ne_zero (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y)
    (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y) (hfx : f x ≠ 0) (hgx : g x ≠ 0) :
    IsConformalAt I f g x := by
  have h0 : ∀ᶠ y in 𝓝 x, g y ≠ 0 := hg.self_of_nhds.continuousAt.eventually_ne hgx
  refine ⟨fun y => f y * (g y)⁻¹, ?_, mul_ne_zero hfx (inv_ne_zero hgx), .inl ?_⟩
  · filter_upwards [hf, hg, h0] with y hy hy' hy0
      using contMDiffAt_complex_mul hy (contMDiffAt_complex_inv hy' hy0)
  · filter_upwards [h0] with y hy0 using (inv_mul_cancel_right₀ hy0 _).symm

theorem symm (hf : IsConformalAt I f g x) : IsConformalAt I g f x := by
  obtain ⟨a, ha, h0, h1⟩ := hf
  have h2 : ∀ᶠ y in 𝓝 x, a y ≠ 0 := ha.self_of_nhds.continuousAt.eventually_ne h0
  have h3 : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => (a y)⁻¹) y := by
    filter_upwards [ha, h2] with y hy hy0 using contMDiffAt_complex_inv hy hy0
  rcases h1 with h1 | h1
  · refine ⟨_, h3, inv_ne_zero h0, .inl ?_⟩
    filter_upwards [h1, h2] with y hy hy0
    rw [hy, inv_mul_cancel_left₀ hy0]
  · refine ⟨_, h3.mono fun y hy => contMDiffAt_complex_conj hy, by simpa using h0, .inr ?_⟩
    filter_upwards [h1, h2] with y hy hy0
    rw [hy, ← map_mul, inv_mul_cancel_left₀ hy0, Complex.conj_conj]

theorem trans (hf : IsConformalAt I f g x) (hg : IsConformalAt I g h x) :
    IsConformalAt I f h x := by
  obtain ⟨a, ha, h0, h1⟩ := hf
  obtain ⟨b, hb, hb0, h2⟩ := hg
  rcases h1 with h1 | h1
  · refine ⟨fun y => a y * b y, ?_, mul_ne_zero h0 hb0, h2.imp ?_ ?_⟩
    · filter_upwards [ha, hb] with y hy hy' using contMDiffAt_complex_mul hy hy'
    · intro h2
      filter_upwards [h1, h2] with y hy hy'
      rw [hy, hy', mul_assoc]
    · intro h2
      filter_upwards [h1, h2] with y hy hy'
      rw [hy, hy', mul_assoc]
  · refine ⟨fun y => a y * conj (b y), ?_, mul_ne_zero h0 (by simpa using hb0), h2.symm.imp ?_ ?_⟩
    · filter_upwards [ha, hb] with y hy hy'
      using contMDiffAt_complex_mul hy (contMDiffAt_complex_conj hy')
    · intro h2
      filter_upwards [h1, h2] with y hy hy'
      rw [hy, hy', map_mul, Complex.conj_conj, mul_assoc]
    · intro h2
      filter_upwards [h1, h2] with y hy hy'
      rw [hy, hy', map_mul, mul_assoc]

end IsConformalAt

end Manifold
