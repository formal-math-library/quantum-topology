/-
The signature operator of a three-manifold with a frame, on quaternion valued functions.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Quaternion
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# The signature operator of a frame

On a three-manifold with a frame a pair of a function `g` and a one-form with components `b` is
the quaternion valued function `q = g + b 0 i + b 1 j + b 2 k`.  The operator
`(g, b) ↦ (d* b, dg + ∗db)` is then the system of Dirac type `q ↦ ∑ i, u i * e i q + Z q`, with
`u i` the imaginary units and `Z` a smooth field of operators of order zero, and it is symmetric
for the volume of the frame.

## Main definitions

* `Manifold.FrameHodge.codifferential he b`: `d* b = -∑ i, (e i (b i) + (div e i) b i)`.
* `Manifold.FrameHodge.signature he q`: the operator on a function.
* `Manifold.FrameHodge.signatureAt he x J`: the same on a first-order jet.

## Main results

* `Manifold.FrameHodge.reCoord_signature`, `Manifold.FrameHodge.imCoord_signature`: its
  components are `d* b` and `dg + ∗db`.
* `Manifold.FrameHodge.integral_inner_signature`: it is symmetric on smooth functions.
-/

open Set MeasureTheory Quaternion
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold.FrameHodge

/-- The three imaginary units of the quaternions. -/
def unit (i : Fin 3) : ℍ[ℝ] := SeibergWitten.imQ (Pi.single i 1)

/-- The `i`-th imaginary coordinate of a quaternion, as a functional. -/
def imCoord (i : Fin 3) : ℍ[ℝ] →L[ℝ] ℝ := innerSL ℝ (unit i)

/-- The real coordinate of a quaternion, as a functional. -/
def reCoord : ℍ[ℝ] →L[ℝ] ℝ := innerSL ℝ (1 : ℍ[ℝ])

/-- Left multiplication by an imaginary unit. -/
def unitMul (i : Fin 3) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mul ℝ ℍ[ℝ] (unit i)

/-- The value of the `i`-th imaginary coordinate. -/
theorem imCoord_apply (q : ℍ[ℝ]) (i : Fin 3) : imCoord i q = ![q.imI, q.imJ, q.imK] i := by
  change ⟪unit i, q⟫ = _
  fin_cases i <;> simp [unit, SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK, Quaternion.inner_def]

/-- The value of the real coordinate. -/
theorem reCoord_apply (q : ℍ[ℝ]) : reCoord q = q.re := by
  change ⟪(1 : ℍ[ℝ]), q⟫ = _
  simp [Quaternion.inner_def]

/-- The quaternion with given coordinates. -/
def mk (g : ℝ) (b : Fin 3 → ℝ) : ℍ[ℝ] := (g : ℍ[ℝ]) + SeibergWitten.imQ b

/-- The real coordinate of a quaternion given by its coordinates. -/
@[simp] theorem reCoord_mk (g : ℝ) (b : Fin 3 → ℝ) : reCoord (mk g b) = g := by
  simp [reCoord_apply, mk, SeibergWitten.imQ_re]

/-- The imaginary coordinates of a quaternion given by its coordinates. -/
@[simp] theorem imCoord_mk (g : ℝ) (b : Fin 3 → ℝ) (i : Fin 3) : imCoord i (mk g b) = b i := by
  fin_cases i <;>
    simp [imCoord_apply, mk, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]

/-- A quaternion is given by its coordinates. -/
theorem mk_coord (q : ℍ[ℝ]) : mk (reCoord q) (fun i => imCoord i q) = q := by
  ext <;> simp [mk, reCoord_apply, imCoord_apply, SeibergWitten.imQ_re, SeibergWitten.imQ_imI,
    SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]

/-- The value of left multiplication by a unit. -/
theorem unitMul_apply (i : Fin 3) (p : ℍ[ℝ]) : unitMul i p = unit i * p := rfl

/-- Left multiplication by a unit is skew. -/
theorem inner_unitMul (i : Fin 3) (p q : ℍ[ℝ]) : ⟪unitMul i p, q⟫ = -⟪p, unitMul i q⟫ := by
  fin_cases i <;> simp [unitMul_apply, unit, SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK, Quaternion.inner_def] <;> ring

/-- The Clifford relations of the units. -/
theorem unitMul_comp (i j : Fin 3) (p : ℍ[ℝ]) :
    unitMul i (unitMul j p) + unitMul j (unitMul i p) =
      (if i = j then (-2 : ℝ) else 0) • p := by
  fin_cases i <;> fin_cases j <;> ext <;> simp [unitMul_apply, unit, SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK] <;> ring

/-- The real coordinate of a unit times a quaternion. -/
theorem reCoord_sum_unitMul (d : Fin 3 → ℍ[ℝ]) :
    reCoord (∑ i, unitMul i (d i)) = -∑ i, imCoord i (d i) := by
  simp [reCoord_apply, imCoord_apply, Fin.sum_univ_three, unitMul_apply, unit, SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
  ring

/-- The imaginary coordinates of a unit times a quaternion. -/
theorem imCoord_sum_unitMul (d : Fin 3 → ℍ[ℝ]) (k : Fin 3) :
    imCoord k (∑ i, unitMul i (d i)) = reCoord (d k) +
      (imCoord (k + 2) (d (k + 1)) - imCoord (k + 1) (d (k + 2))) := by
  fin_cases k <;>
    simp [reCoord_apply, imCoord_apply, Fin.sum_univ_three, unitMul_apply, unit, SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The formal adjoint of the derivative of functions, for the volume of the frame, on a one-form
given by its components: `-∑ i, (e i (b i) + (div e i) b i)`. -/
def codifferential (he : IsLocalFrameOn I E ∞ e univ) (b : Fin 3 → M → ℝ) (x : M) : ℝ :=
  -∑ i, (frameDeriv e i (b i) x + frameDivergence he i x * b i x)

/-- The part of order zero of the signature operator. -/
def zeroOrder (he : IsLocalFrameOn I E ∞ e univ) (x : M) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  -∑ i, frameDivergence he i x • (imCoord i).smulRight (1 : ℍ[ℝ])
    - ∑ k, ∑ m, structureFunction he (k + 1) (k + 2) m x • (imCoord m).smulRight (unit k)

/-- The transpose of the part of order zero. -/
def zeroOrderTranspose (he : IsLocalFrameOn I E ∞ e univ) (x : M) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  -∑ i, frameDivergence he i x • reCoord.smulRight (unit i)
    - ∑ k, ∑ m, structureFunction he (k + 1) (k + 2) m x • (imCoord k).smulRight (unit m)

/-- The transpose is the transpose. -/
theorem inner_zeroOrderTranspose (he : IsLocalFrameOn I E ∞ e univ) (x : M) (p q : ℍ[ℝ]) :
    ⟪zeroOrderTranspose he x p, q⟫ = ⟪p, zeroOrder he x q⟫ := by
  simp only [zeroOrderTranspose, zeroOrder, _root_.sub_apply, _root_.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, inner_sub_left,
    inner_sub_right, inner_neg_left, inner_neg_right, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, imCoord, reCoord, innerSL_apply_apply]
  congr 1
  · exact neg_inj.2 (Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm p (1 : ℍ[ℝ])]
      ring)
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by
      rw [real_inner_comm p (unit k)]
      ring

/-- The signature operator on a first-order jet `(q, dq)`. -/
def signatureAt (he : IsLocalFrameOn I E ∞ e univ) (x : M) :
    ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
  (∑ i, (unitMul i).comp (ContinuousLinearMap.proj i)).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ]))
    + (zeroOrder he x).comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ]))

/-- The value of the operator on a jet. -/
theorem signatureAt_apply (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (J : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    signatureAt he x J = ∑ i, unitMul i (J.2 i) + zeroOrder he x J.1 := by
  simp [signatureAt]

/-- The signature operator on a function. -/
def signature (he : IsLocalFrameOn I E ∞ e univ) (q : M → ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  signatureAt he x (q x, fun i => frameDeriv e i q x)

/-- The real coordinate of the operator is `d* b`, on jets. -/
theorem reCoord_signatureAt (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (J : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    reCoord (signatureAt he x J) =
      -∑ i, (imCoord i (J.2 i) + frameDivergence he i x * imCoord i J.1) := by
  have h1 : reCoord (1 : ℍ[ℝ]) = 1 := by simp [reCoord_apply]
  have h2 : ∀ k, reCoord (unit k) = 0 := fun k => by
    simp [reCoord_apply, unit, SeibergWitten.imQ_re]
  rw [signatureAt_apply, map_add, reCoord_sum_unitMul]
  simp only [zeroOrder, _root_.sub_apply,
    _root_.neg_apply, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_sub, map_neg, map_sum, map_smul, h1, h2,
    smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, sub_zero, Finset.sum_add_distrib]
  ring

/-- The imaginary coordinates of the operator are those of `dg + ∗db`, on jets. -/
theorem imCoord_signatureAt (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (J : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (k : Fin 3) :
    imCoord k (signatureAt he x J) = reCoord (J.2 k) +
      (imCoord (k + 2) (J.2 (k + 1)) - imCoord (k + 1) (J.2 (k + 2)) -
        ∑ m, structureFunction he (k + 1) (k + 2) m x * imCoord m J.1) := by
  have h1 : imCoord k (1 : ℍ[ℝ]) = 0 := by fin_cases k <;> simp [imCoord_apply]
  have h2 : ∀ l, imCoord k (unit l) = if l = k then 1 else 0 := fun l => by
    fin_cases k <;> fin_cases l <;> simp [imCoord_apply, unit, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
  rw [signatureAt_apply, map_add, imCoord_sum_unitMul]
  simp only [zeroOrder, _root_.sub_apply,
    _root_.neg_apply, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_sub, map_neg, map_sum, map_smul, h1, h2,
    smul_eq_mul, mul_zero, Finset.sum_const_zero, neg_zero, zero_sub]
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ k) h)]
  simp
  ring

/-- The real coordinate of the operator on a differentiable function is `d* b`. -/
theorem reCoord_signature (he : IsLocalFrameOn I E ∞ e univ) {q : M → ℍ[ℝ]} {x : M}
    (hq : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) q x) :
    reCoord (signature he q x) = codifferential he (fun i y => imCoord i (q y)) x := by
  rw [signature, reCoord_signatureAt, codifferential]
  simp only [frameDeriv_clm_apply e _ (imCoord _) hq]

/-- The imaginary coordinates of the operator on a differentiable function: `dg + ∗db`. -/
theorem imCoord_signature (he : IsLocalFrameOn I E ∞ e univ) {q : M → ℍ[ℝ]} {x : M}
    (hq : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) q x) (k : Fin 3) :
    imCoord k (signature he q x) = frameDeriv e k (fun y => reCoord (q y)) x +
      frameCurl he (fun i y => imCoord i (q y)) k x := by
  rw [signature, imCoord_signatureAt, frameCurl]
  simp only [frameDeriv_clm_apply e _ (imCoord _) hq, frameDeriv_clm_apply e _ reCoord hq]

/-- The scalar product of quaternions in coordinates. -/
theorem inner_eq_coord (p q : ℍ[ℝ]) :
    ⟪p, q⟫ = reCoord p * reCoord q + ∑ i, imCoord i p * imCoord i q := by
  simp [Quaternion.inner_def, reCoord_apply, imCoord_apply, Fin.sum_univ_three]
  ring

variable [FiniteDimensional ℝ E]

/-- The part of order zero is smooth. -/
theorem contMDiff_zeroOrder (he : IsLocalFrameOn I E ∞ e univ) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (zeroOrder he) ∧
      ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (zeroOrderTranspose he) := by
  have hc : ∀ i j k, ContMDiff I 𝓘(ℝ) ∞ (structureFunction he i j k) :=
    contMDiff_structureFunction he
  have hd : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (frameDivergence he i) := fun i =>
    ContMDiff.sum fun j _ => hc j i j
  have hs : ∀ (f : M → ℝ) (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]), ContMDiff I 𝓘(ℝ) ∞ f →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun x => f x • L := fun f L hf => by
    have h : ContDiff ℝ ∞ fun t : ℝ => t • L :=
      contDiff_clm_apply_iff.2 fun v => (contDiff_id (𝕜 := ℝ) (E := ℝ)).smul_const (L v)
    exact h.comp_contMDiff hf
  exact ⟨(ContMDiff.sum fun i _ => hs _ _ (hd i)).neg.sub
      (ContMDiff.sum fun k _ => ContMDiff.sum fun m _ => hs _ _ (hc (k + 1) (k + 2) m)),
    (ContMDiff.sum fun i _ => hs _ _ (hd i)).neg.sub
      (ContMDiff.sum fun k _ => ContMDiff.sum fun m _ => hs _ _ (hc (k + 1) (k + 2) m))⟩

/-- The jet form of the operator depends continuously on the point. -/
theorem continuous_signatureAt (he : IsLocalFrameOn I E ∞ e univ) :
    Continuous (signatureAt he) :=
  continuous_const.add ((contMDiff_zeroOrder he).1.continuous.clm_comp continuous_const)

/-- The signature operator of a smooth function is smooth. -/
theorem contMDiff_signature (he : IsLocalFrameOn I E ∞ e univ) {q : M → ℍ[ℝ]}
    (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (signature he q) := by
  have h1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x =>
      ∑ i, unitMul i (frameDeriv e i q x) + zeroOrder he x (q x) :=
    (ContMDiff.sum fun i _ => (unitMul i).contMDiff.comp (contMDiff_frameDeriv
      (contMDiffOn_univ.1 (he.contMDiffOn i)) hq)).add ((contMDiff_zeroOrder he).1.clm_apply hq)
  exact h1.congr fun x => signatureAt_apply he x _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **Symmetry.**  The signature operator is symmetric for the volume of the frame. -/
theorem integral_inner_signature (he : IsLocalFrameOn I E ∞ e univ) {p q : M → ℍ[ℝ]}
    (hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    ∫ x, ⟪p x, signature he q x⟫ ∂frameVolume e = ∫ x, ⟪signature he p x, q x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hint : ∀ {a b : M → ℍ[ℝ]}, Continuous a → Continuous b →
      Integrable (fun x => ⟪a x, b x⟫) (frameVolume e) := fun ha hb =>
    (ha.inner hb).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← sub_eq_zero, ← integral_sub (hint hp.continuous (contMDiff_signature he hq).continuous)
    (hint (contMDiff_signature he hp).continuous hq.continuous)]
  set g := fun y => reCoord (p y)
  set h := fun y => reCoord (q y)
  set a := fun i y => imCoord i (p y)
  set b := fun i y => imCoord i (q y)
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := reCoord.contMDiff.comp hp
  have hh : ContMDiff I 𝓘(ℝ) ∞ h := reCoord.contMDiff.comp hq
  have ha : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (a i) := fun i => (imCoord i).contMDiff.comp hp
  have hb : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (b i) := fun i => (imCoord i).contMDiff.comp hq
  have hW1 : ∀ i : Fin 3, ContMDiff I 𝓘(ℝ) 1 fun y => a i y * h y - g y * b i y := fun i =>
    (((ha i).mul hh).sub (hg.mul (hb i))).of_le (by simp)
  have hW2 : ∀ i : Fin 3, ContMDiff I 𝓘(ℝ) 1
      fun y => b (i + 1) y * a (i + 2) y - b (i + 2) y * a (i + 1) y := fun i =>
    (((hb _).mul (ha _)).sub ((hb _).mul (ha _))).of_le (by simp)
  have hpt : (fun x => ⟪p x, signature he q x⟫ - ⟪signature he p x, q x⟫) = fun x =>
      ∑ i : Fin 3, ((frameDeriv e i (fun y => a i y * h y - g y * b i y) x
          + frameDivergence he i x • (a i x * h x - g x * b i x)) +
        (frameDeriv e i (fun y => b (i + 1) y * a (i + 2) y - b (i + 2) y * a (i + 1) y) x
          + frameDivergence he i x •
            (b (i + 1) x * a (i + 2) x - b (i + 2) x * a (i + 1) x))) := by
    funext x
    have hm : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → MDifferentiableAt I 𝓘(ℝ) f x := fun hf =>
      (hf x).mdifferentiableAt (by simp)
    rw [Finset.sum_add_distrib]
    simp only [smul_eq_mul, frameDeriv_mul_sub_mul _ (hm (ha _)) (hm hh) (hm hg) (hm (hb _))]
    have hcurl := sum_mul_frameCurl_sub he (η := a) (μ := b) (x := x) (fun l => hm (ha l))
      (fun l => hm (hb l))
    rw [← hcurl, inner_eq_coord, inner_eq_coord,
      reCoord_signature he ((hq x).mdifferentiableAt (by simp)),
      reCoord_signature he ((hp x).mdifferentiableAt (by simp))]
    simp only [imCoord_signature he ((hq x).mdifferentiableAt (by simp)),
      imCoord_signature he ((hp x).mdifferentiableAt (by simp)), codifferential]
    simp only [Fin.sum_univ_three, g, h, a, b]
    ring
  have i1 : ∀ i : Fin 3, Integrable (fun x => frameDeriv e i
      (fun y => a i y * h y - g y * b i y) x +
      frameDivergence he i x • (a i x * h x - g x * b i x)) (frameVolume e) := fun i =>
    integrable_frameDeriv_add_frameDivergence_smul he i (hW1 i) (HasCompactSupport.of_compactSpace _)
  have i2 : ∀ i : Fin 3, Integrable (fun x => frameDeriv e i
      (fun y => b (i + 1) y * a (i + 2) y - b (i + 2) y * a (i + 1) y) x +
      frameDivergence he i x • (b (i + 1) x * a (i + 2) x - b (i + 2) x * a (i + 1) x))
      (frameVolume e) := fun i =>
    integrable_frameDeriv_add_frameDivergence_smul he i (hW2 i) (HasCompactSupport.of_compactSpace _)
  rw [hpt, integral_finsetSum _ fun i _ => (i1 i).fun_add (i2 i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_add (i1 i) (i2 i),
    integral_frameDeriv_add_frameDivergence_smul he i (hW1 i) (HasCompactSupport.of_compactSpace _),
    integral_frameDeriv_add_frameDivergence_smul he i (hW2 i) (HasCompactSupport.of_compactSpace _),
    add_zero]

end Manifold.FrameHodge

end
