/-
The coefficients of the linearised Seiberg-Witten operator are smooth.
-/
import Canon.Lemmas.SeibergWitten.Generic.FieldsOfMaps
import Canon.Lemmas.Manifold.SobolevEmbedding.Algebra
import Canon.Lemmas.SeibergWitten.Compactness.SpinorSquare
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.CompactResolvent
import Canon.Lemmas.SeibergWitten.Generic.Coefficients.Core

/-!
# Smooth coefficients of the linearised operator

For a smooth field without zeros the part of order zero of the linearised operator, the term
linear in the configuration and, for a smooth perturbation, the value of the Seiberg-Witten map
at the zero jet depend smoothly on the point.  The term linear in the configuration is symmetric;
so is its compression to pairs of a spinor and a one-form, the bilinear part of the equations.

## Main definitions

* `SeibergWitten.pairPotentialAt`: the compression of the term linear in the configuration.

## Main results

* `SeibergWitten.contMDiff_baseAt`, `SeibergWitten.contMDiff_potentialAt`: smoothness.
* `SeibergWitten.inner_potentialAt`: symmetry.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- The compression to pairs of a spinor and a one-form of the term linear in the configuration,
for the direction `n`. -/
def pairPotentialAt (n : Fin 3 → ℝ) : C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace :=
  (ContinuousLinearMap.compL ℝ V₈ V₈ TripleSpace
      ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L pairToTriple ∘L tripleToPair)) ∘L
    ((ContinuousLinearMap.compL ℝ V₈ V₈ V₈).flip (pairToTriple ∘L tripleToPair)) ∘L
      linearizationCross n

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
/-- The value of the compression. -/
theorem pairPotentialAt_apply (n : Fin 3 → ℝ) (c : C₇) (v : V₈) :
    pairPotentialAt n c v =
      tripleEquiv (pairToTriple (tripleToPair
        (linearizationCross n c (pairToTriple (tripleToPair v))))) := rfl

/-- On pairs the compression is symmetric in the two pairs. -/
theorem pairPotentialAt_comm (n : Fin 3 → ℝ) (p q : C₇) :
    pairPotentialAt n p (pairToTriple q) = pairPotentialAt n q (pairToTriple p) := by
  simp only [pairPotentialAt_apply, pairToTriple_apply, tripleToPair_apply]
  refine congrArg (fun r : C₇ => tripleEquiv ((r.1, r.2, 0) : V₈))
    (a₁ := tripleToPair (linearizationCross n p (pairToTriple q)))
    (a₂ := tripleToPair (linearizationCross n q (pairToTriple p))) ?_
  have h : ∀ r s : C₇, (1 / 2 : ℝ) • r + (1 / 2 : ℝ) • s = r → r = s := fun r s hrs => by
    have h2 : (1 / 2 : ℝ) • s = (1 / 2 : ℝ) • r := by
      rw [← sub_eq_zero]
      have := sub_eq_zero.2 hrs
      rw [← this]
      module
    exact (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h2).symm
  exact h _ _ (tripleToPair_cross_symm n p q)

section Smooth

variable (he : IsLocalFrameOn I E ∞ e univ)

variable (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
include hu in
/-- The part of order zero of the trivial configuration is smooth. -/
theorem contMDiff_baseAt : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] TripleSpace) ∞ (baseAt he u) :=
  contMDiff_clm_of_apply fun v =>
    ((tripleEquiv : V₈ →L[ℝ] TripleSpace).contMDiff.comp
      (contMDiff_linearizationSymbol_zero he hu (v, 0))).congr fun x => baseAt_apply he u x v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
include hu in
/-- The term linear in the configuration is smooth. -/
theorem contMDiff_potentialAt :
    ContMDiff I 𝓘(ℝ, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ fun x => potentialAt (direction he u x) :=
  (ContinuousLinearMap.compL ℝ C₇ (V₈ →L[ℝ] V₈) (V₈ →L[ℝ] TripleSpace)
    (ContinuousLinearMap.compL ℝ V₈ V₈ TripleSpace
      (tripleEquiv : V₈ →L[ℝ] TripleSpace))).contMDiff.comp
    (contMDiff_linearizationCross_direction he hu)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
include hu in
/-- The compressed term linear in the configuration is smooth. -/
theorem contMDiff_pairPotentialAt :
    ContMDiff I 𝓘(ℝ, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞
      fun x => pairPotentialAt (direction he u x) :=
  (ContinuousLinearMap.compL ℝ C₇ (V₈ →L[ℝ] V₈) (V₈ →L[ℝ] TripleSpace)
    ((ContinuousLinearMap.compL ℝ V₈ V₈ TripleSpace
        ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L pairToTriple ∘L tripleToPair)) ∘L
      ((ContinuousLinearMap.compL ℝ V₈ V₈ V₈).flip
        (pairToTriple ∘L tripleToPair)))).contMDiff.comp
    (contMDiff_linearizationCross_direction he hu)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
include hu in
/-- For a smooth perturbation the value of the Seiberg-Witten map at the zero jet is smooth. -/
theorem contMDiff_seibergWittenAt_zero {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) :
    ContMDiff I 𝓘(ℝ, C₇) ∞ fun x => seibergWittenAt he u η x 0 := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have hd : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (frameDeriv e i (direction he u)) := fun i =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hn
  have hcd : ContDiff ℝ ∞
      fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) => q.1 ⬝ᵥ crossProduct q.2.1 q.2.2 := by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    fun_prop
  refine ContMDiff.prodMk_space ((contMDiff_const (c := (0 : ℍ[ℝ]))).congr fun x => ?_)
    (contMDiff_pi_space.2 fun k => ?_)
  · simp [dirac, spinorDeriv, clifford]
  · refine ((hcd.comp_contMDiff (hn.prodMk_space ((hd (k + 1)).prodMk_space
      (hd (k + 2))))).sub (hη (k + 1) (k + 2))).congr fun x => ?_
    simp [curvature, quadratic, spinorInner, clifford]
    ring

end Smooth

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
/-- The term linear in the configuration is symmetric. -/
theorem inner_potentialAt (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (x : M) (c : C₇) (v w : V₈) :
    ⟪potentialAt (direction he u x) c v, tripleEquiv w⟫ =
      ⟪tripleEquiv v, potentialAt (direction he u x) c w⟫ := by
  have key : ∀ c : C₇, ⟪tripleEquiv (linearizationSymbol he u x c.1 c.2 (v, 0)), tripleEquiv w⟫ =
      ⟪tripleEquiv v, tripleEquiv (linearizationSymbol he u x c.1 c.2 (w, 0))⟫ +
        ∑ i, frameDivergence he i x *
          ⟪doubleFunction (frameClifford i (doubleFunction (tripleEquiv v))), tripleEquiv w⟫ := by
    intro c
    have h := linearizationSymbol_green he hu.2 (contMDiff_direction he u hu.1 hu.2) x c.1 c.2
      ((v, 0) : V₈ × (Fin 3 → V₈)) (w, 0)
    simp only [linearizationSymbol_principal, map_zero,
      Pi.zero_apply, inner_zero_left, inner_zero_right, zero_add] at h
    linarith
  have h1 := key c
  have h0 := key 0
  simp only [linearizationSymbol_eq_add_cross he u x c.1 c.2, map_add, inner_add_left,
    inner_add_right] at h1
  simp only [potentialAt_apply]
  simp only [Prod.fst_zero, Prod.snd_zero] at h0
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
/-- The compressed term linear in the configuration is symmetric. -/
theorem inner_pairPotentialAt (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (x : M) (c : C₇) (v w : V₈) :
    ⟪pairPotentialAt (direction he u x) c v, tripleEquiv w⟫ =
      ⟪tripleEquiv v, pairPotentialAt (direction he u x) c w⟫ := by
  have hP : ∀ a b : V₈, ⟪tripleEquiv (pairToTriple (tripleToPair a)), tripleEquiv b⟫ =
      ⟪tripleEquiv a, tripleEquiv (pairToTriple (tripleToPair b))⟫ := fun a b => by
    simp [inner_tripleEquiv 0, pairToTriple, tripleToPair]
  rw [pairPotentialAt_apply, pairPotentialAt_apply, hP, ← hP v]
  simp only [← potentialAt_apply]
  exact inner_potentialAt he hu x c _ _

end SeibergWitten
