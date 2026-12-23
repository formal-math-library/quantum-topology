/-
The linearised monopole operator at a constant spinor where the direction is parallel.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Triple
import Canon.Lemmas.SeibergWitten.Cylinder.Linearisation

/-!
# The operator at a constant spinor where the direction is parallel

Let `n` be the direction of the field and `W i` the connection vector of the frame along `e i`.
Where `|n| = 1`, `e i n = n × W i` and `n ⬝ W i = 0` the unit field is parallel and so is the
constant spinor for the base connection: the operator at the spinor `s` with zero gauge field is
the one of flat space with the complex structure of `n`, applied to covariant derivatives.  The
flux of the estimate of the neck is covariant in `n`, so the estimate holds for every unit `n`.
A frame turned about the normal of a flat collar is of this kind.

## Main definitions

* `SeibergWitten.Cylinder.spinVector`: the connection vectors of a frame.
* `SeibergWitten.Cylinder.IsParallelAt`: a parallel direction at a point.
* `SeibergWitten.Cylinder.covariantTriple`: the covariant derivatives of a triple.
* `SeibergWitten.Cylinder.parallelSymbol`: the operator of flat space with direction `n`.
* `SeibergWitten.Cylinder.parallelFlux`: the flux.

## Main results

* `SeibergWitten.Cylinder.linearizationSymbol_parallel`: the operator.
* `SeibergWitten.Cylinder.sq_mul_le_parallelSymbol`: the pointwise estimate.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold Matrix

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The connection vector along `e i`: the imaginary part of the spin connection. -/
def spinVector (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 3) (x : M) : Fin 3 → ℝ :=
  ![frameLeviCivitaCoeff he i 1 2 x, frameLeviCivitaCoeff he i 2 0 x,
    frameLeviCivitaCoeff he i 0 1 x]

/-- The unit direction of `u` and the constant spinor are parallel at `x`. -/
structure IsParallelAt (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) : Prop where
  dotProduct_self : direction he u x ⬝ᵥ direction he u x = 1
  mdifferentiableAt : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x
  frameDeriv_eq : ∀ i, frameDeriv e i (direction he u) x = direction he u x ⨯₃ spinVector he i x
  dotProduct_spinVector : ∀ i, direction he u x ⬝ᵥ spinVector he i x = 0

/-- The jet of covariant derivatives of a triple, for the connection vectors `W`. -/
def covariantTriple (W : Fin 3 → Fin 3 → ℝ) (J : V₈ × (Fin 3 → V₈)) : V₈ × (Fin 3 → V₈) :=
  (J.1, fun i => ((J.2 i).1 + (1 / 2 : ℝ) • (imQ (W i) * J.1.1 - J.1.1 * imQ (W i)),
    (J.2 i).2.1 + W i ⨯₃ J.1.2.1, (J.2 i).2.2))

/-- The operator at the spinor `s` of flat space with the complex structure of `n`. -/
def parallelSymbol (n : Fin 3 → ℝ) (s : ℝ) (J : V₈ × (Fin 3 → V₈)) : V₈ :=
  (∑ i, clifford (Pi.single i 1) (J.2 i).1
      + (1 / 2 : ℝ) • spinorSMul n Complex.I (clifford J.1.2.1 (s : ℍ[ℝ]))
      - J.1.2.2 • spinorSMul n Complex.I (s : ℍ[ℝ]),
    fun k => (quadraticPolar n (s : ℍ[ℝ]) J.1.1 (Pi.single k 1)).im
      - ((J.2 (k + 1)).2.1 (k + 2) - (J.2 (k + 2)).2.1 (k + 1)) + 2 * (J.2 k).2.2,
    -2 * ∑ i, (J.2 i).2.1 i - (spinorInner n J.1.1 (s : ℍ[ℝ])).im)

/-- The vector whose divergence, times the size of the spinor, is the defect in the estimate, for
the complex structure of `n`. -/
def parallelFlux (n : Fin 3 → ℝ) (h k : V₈) : Fin 3 → ℝ :=
  let w : Fin 3 → ℝ := -k.1.re • n + n ⨯₃ ![k.1.imI, k.1.imJ, k.1.imK]
  fun l => 2 * h.2.2 * w l + (n ⬝ᵥ ![h.1.imI, h.1.imJ, h.1.imK]) * k.2.1 l - (h.2.1 ⨯₃ w) l

private theorem imQ_cross_mul_imQ {n W : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hW : n ⬝ᵥ W = 0) :
    imQ (n ⨯₃ W) * imQ n = imQ W := by
  have q₀ : ∀ v, (imQ v).re = 0 := fun _ => rfl
  have q₁ : ∀ v, (imQ v).imI = v 0 := fun _ => rfl
  have q₂ : ∀ v, (imQ v).imJ = v 1 := fun _ => rfl
  have q₃ : ∀ v, (imQ v).imK = v 2 := fun _ => rfl
  simp only [dotProduct, Fin.sum_univ_three] at hn hW
  ext <;> simp [q₀, q₁, q₂, q₃, cross_apply]
  · ring
  · linear_combination W 0 * hn - n 0 * hW
  · linear_combination W 1 * hn - n 1 * hW
  · linear_combination W 2 * hn - n 2 * hW

/-- **The operator where the direction is parallel** is that of flat space on covariant
derivatives. -/
theorem linearizationSymbol_parallel (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x} {x : M} (h : IsParallelAt he u x) (s : ℝ)
    (J : V₈ × (Fin 3 → V₈)) :
    linearizationSymbol he u x (s : ℍ[ℝ]) 0 J =
      parallelSymbol (direction he u x) s (covariantTriple (fun i => spinVector he i x) J) := by
  have hc : ∀ i j k, structureFunction he i j k x = -structureFunction he j i k x :=
    fun i j k => by unfold structureFunction; rw [VectorField.mlieBracket_swap_apply, map_neg]
  have h0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => by linarith [hc i i k]
  have hspin : ∀ i, spinCoeff he i x = imQ (spinVector he i x) := fun i => rfl
  have hd : ∀ i, frameDeriv e i (fun y => imQ (direction he u y)) x * imQ (direction he u x) =
      imQ (spinVector he i x) := fun i => by
    rw [show frameDeriv e i (fun y => imQ (direction he u y)) x =
      imQ (frameDeriv e i (direction he u) x) from
        frameDeriv_clm_apply e i imQCLM h.mdifferentiableAt,
      h.frameDeriv_eq i, imQ_cross_mul_imQ h.dotProduct_self (h.dotProduct_spinVector i)]
  obtain ⟨⟨p, b, f⟩, dJ⟩ := J
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, parallelSymbol,
      covariantTriple, hspin, mul_assoc, hd]
    simp only [Pi.zero_apply, zero_div, zero_smul, sub_zero, smul_sub, add_sub_assoc]
  · simp only [linearizationSymbol, linearizationForm, parallelSymbol, covariantTriple, spinVector,
      frameLeviCivitaCoeff, Fin.sum_univ_three, Pi.add_apply, cross_apply]
    fin_cases k <;>
      simp [h0, hc 1 0, hc 2 0, hc 2 1] <;> ring
  · simp only [linearizationSymbol, linearizationFunction, parallelSymbol, covariantTriple,
      spinVector, frameLeviCivitaCoeff, frameDivergence, Fin.sum_univ_three, Pi.add_apply,
      cross_apply]
    simp [h0, hc 1 0, hc 2 0, hc 2 1]
    ring

/-- **The pointwise estimate** of flat space, for every unit direction. -/
theorem sq_mul_le_parallelSymbol {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (s : ℝ)
    (J : V₈ × (Fin 3 → V₈)) :
    s ^ 2 / 4 * tripleSq J.1 ≤ tripleSq (parallelSymbol n s J) +
      s * ∑ l, (parallelFlux n (J.2 l) J.1 l + parallelFlux n J.1 (J.2 l) l) := by
  have q₀ : ∀ v, (imQ v).re = 0 := fun _ => rfl
  have q₁ : ∀ v, (imQ v).imI = v 0 := fun _ => rfl
  have q₂ : ∀ v, (imQ v).imJ = v 1 := fun _ => rfl
  have q₃ : ∀ v, (imQ v).imK = v 2 := fun _ => rfl
  obtain ⟨⟨p, b, f⟩, dh⟩ := J
  simp only [parallelSymbol, parallelFlux, tripleSq, Fin.sum_univ_three]
  simp [clifford, quadraticPolar, quadratic, spinorInner, spinorSMul, q₀, q₁, q₂, q₃,
    Complex.mul_im, Complex.mul_re, cross_apply, dotProduct, Fin.sum_univ_three, vecHead, vecTail]
  simp only [dotProduct, Fin.sum_univ_three] at hn
  have hm : ∀ z : ℝ, (n 0 * n 0 + n 1 * n 1 + n 2 * n 2) * z = z := fun z => by rw [hn, one_mul]
  linarith only [hm (s ^ 2 * f ^ 2), hm (s ^ 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)),
    hm (s ^ 2 * (p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2)),
    sq_nonneg (-(dh 0).1.imI - (dh 1).1.imJ - (dh 2).1.imK),
    sq_nonneg ((dh 0).1.re + (dh 1).1.imK - (dh 2).1.imJ),
    sq_nonneg (-(dh 0).1.imK + (dh 1).1.re + (dh 2).1.imI),
    sq_nonneg ((dh 0).1.imJ - (dh 1).1.imI + (dh 2).1.re),
    sq_nonneg (2 * (dh 0).2.2 - ((dh 1).2.1 2 - (dh 2).2.1 1)),
    sq_nonneg (2 * (dh 1).2.2 - ((dh 2).2.1 0 - (dh 0).2.1 2)),
    sq_nonneg (2 * (dh 2).2.2 - ((dh 0).2.1 1 - (dh 1).2.1 0)),
    sq_nonneg (2 * ((dh 0).2.1 0 + (dh 1).2.1 1 + (dh 2).2.1 2) -
      3 / 4 * ((n 0 * p.imI + n 1 * p.imJ + n 2 * p.imK) * s)),
    sq_nonneg ((n 0 * p.imI + n 1 * p.imJ + n 2 * p.imK) * s), sq_nonneg (f * s)]

end SeibergWitten.Cylinder
