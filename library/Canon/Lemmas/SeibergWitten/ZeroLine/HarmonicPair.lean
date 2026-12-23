/-
Harmonic spinors in flat coordinates on a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.HarmonicForm

/-!
# Harmonic spinors in flat coordinates

On a flat region of a three-manifold the Dirac operator has constant coefficients. In the frame of
the region a spinor is a pair `(α, β)` of complex functions. The connection for which the spinor is
harmonic has a formula in terms of the first derivatives of `α` and `β`.

## Main results

* `SeibergWitten.VortexSurface.IsFlatRegion.mdifferentiableAt`: functions that are differentiable in
  the coordinates.
* `SeibergWitten.VortexSurface.IsFlatRegion.pathDirac_eq`: the Dirac operator.
* `SeibergWitten.ZeroLine.harmonicForm_eq`: the connection of a harmonic spinor.
-/

open Complex Filter Manifold Topology
open SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

namespace SeibergWitten.VortexSurface.IsFlatRegion

variable {v m n : Fin 3 → ℝ} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {p : ℝ × ℂ}
  (hf : IsFlatRegion e v m D f) (hp : p ∈ D)
include hf hp

include he in
/-- A function is differentiable if it is differentiable in the coordinates. -/
theorem mdifferentiableAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : Y → W}
    (hg : DifferentiableAt ℝ (fun q => g (f q)) p) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) g (f p) := by
  have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f p :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hf.isOpen.mem_nhds hp) fun _ hq => hf.contMDiffAt hq)
      (hf.isInvertible_mfderiv (he := he) hp).bijective
  have h1 : hd.localInverse (f p) = p := hd.localInverse_left_inv hd.localInverse_mem_target
  have h2 := MDifferentiableAt.comp (g := fun q => g (f q)) (f p) (h1.symm ▸ hg.mdifferentiableAt)
    (hd.localInverse_contMDiffAt.mdifferentiableAt (by simp))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
  exact congrArg g hy.symm

/-- **The Dirac operator** in the coordinates. -/
theorem pathDirac_eq (hn : ∀ q ∈ D, direction he u (f q) = n) {ψ : ℝ → Y → ℍ[ℝ]} {t : ℝ}
    {L : ℝ × ℂ →L[ℝ] ℍ[ℝ]} (hψ : HasFDerivAt (fun q => ψ t (f q)) L p) :
    pathDirac he u 0 ψ t (f p) = deriv (fun s => ψ s (f p)) t -
      (imQ v * L (1, 0) + imQ m * (L (0, 1) - imQ v * L (0, I))) := by
  have h1 (k : Fin 3) : frameDeriv e k (ψ t) (f p) =
      v k • L (1, 0) + m k • L (0, 1) + (v ⨯₃ m) k • L (0, I) := by
    rw [hf.frameDeriv_apply hp (hf.mdifferentiableAt (he := he) hp hψ.differentiableAt), hψ.fderiv,
      ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    refine congrArg L (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp
  have h2 (k : Fin 3) : frameDeriv e k (fun y => imQ (direction he u y)) (f p) = 0 := by
    have h3 : (fun q => imQ (direction he u (f q))) =ᶠ[𝓝 p] fun _ => imQ n := by
      filter_upwards [hf.isOpen.mem_nhds hp] with q hq using congrArg imQ (hn q hq)
    rw [hf.frameDeriv_apply (g := fun y => imQ (direction he u y)) hp (hf.mdifferentiableAt
      (he := he) hp ((differentiableAt_const _).congr_of_eventuallyEq h3)), h3.fderiv_eq,
      fderiv_const_apply]
    rfl
  have h3 (k : Fin 3) : spinCoeff he k (f p) = 0 := by
    ext <;> simp [spinCoeff, frameLeviCivitaCoeff, hf.structureFunction_eq_zero hp]
  have h4 : dirac he u (f p) 0 (ψ t (f p)) (fun i => frameDeriv e i (ψ t) (f p)) =
      imQ v * L (1, 0) + imQ m * (L (0, 1) - imQ v * L (0, I)) := by
    have h5 : imQ m * imQ v = -imQ (v ⨯₃ m) := by
      have h6 : m ⨯₃ v = -(v ⨯₃ m) := (cross_anticomm v m).symm
      rw [imQ_mul_imQ_eq, dotProduct_comm, hf.dotProduct_eq_zero, h6]
      ext <;> simp [-cross_anticomm, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    have h6 (x : Fin 3 → ℝ) : imQ x = ∑ i, x i • imQ (Pi.single i 1) := by
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    simp only [dirac, SeibergWitten.spinorDeriv, h1, h2, h3, clifford]
    rw [mul_sub, ← mul_assoc, h5, neg_mul, sub_neg_eq_add, h6 v, h6 m, h6 (v ⨯₃ m)]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_add]
    abel
  rw [pathDirac, h4]
  simp

end SeibergWitten.VortexSurface.IsFlatRegion

namespace SeibergWitten.ZeroLine

/-- **The connection of a harmonic spinor** in flat coordinates. -/
theorem harmonicForm_eq {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}
    (hf : IsFlatRegion e v m D f) (hn : ∀ q ∈ D, direction he u (f q) = n)
    (hw : IsFlatFrame v n 1 (imQ m) w) {ψ : ℝ → Y → ℍ[ℝ]} {α β : ℝ × ℂ → ℂ} {p : ℝ × ℂ}
    (hp : p ∈ D) (hα : DifferentiableAt ℝ α p) (hβ : DifferentiableAt ℝ β p)
    (hψ : ∀ᶠ q in 𝓝 p, ∀ t, ψ t (f q) =
      w * lineValue n (α q) - imQ m * (w * lineValue n (β q))) {D₁ D₂ : ℂ}
    (hD₁ : D₁ = I * fderiv ℝ α p (1, 0) - (fderiv ℝ β p (0, 1) - I * fderiv ℝ β p (0, I)))
    (hD₂ : D₂ = -(I * fderiv ℝ β p (1, 0)) + (fderiv ℝ α p (0, 1) + I * fderiv ℝ α p (0, I)))
    (t : ℝ) : -(1 / 2 : ℝ) • star (harmonicForm he u ψ t (f p)) =
      lineValue v (I * (β p * conj D₂ - conj (α p) * D₁) / (‖α p‖ ^ 2 + ‖β p‖ ^ 2 : ℝ)) -
        imQ m * lineValue v (-(I * (conj (α p) * D₂ + β p * conj D₁)) /
          (‖α p‖ ^ 2 + ‖β p‖ ^ 2 : ℝ)) := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, -⟩ := hw.rules
  obtain ⟨h9, h10, -, h12, -⟩ := hw.rules'
  simp only [star_one, mul_one] at h1 h3 h4 h9
  have h0 := hψ.self_of_nhds
  have hsub (x : Fin 3 → ℝ) (a b : ℂ) : lineValue x (a - b) = lineValue x a - lineValue x b := by
    rw [sub_eq_add_neg, lineValue_add, lineValue_neg, sub_eq_add_neg]
  -- the spinors as a linear expression in both parts
  let T : ℂ × ℂ →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun q => w * lineValue n q.1 - imQ m * (w * lineValue n q.2)
      map_add' := fun q r => by
        simp only [Prod.fst_add, Prod.snd_add, lineValue_add, mul_add]
        abel
      map_smul' := fun c q => by
        simp only [Prod.smul_fst, Prod.smul_snd, lineValue_smul, mul_smul_comm, smul_sub,
          RingHom.id_apply] }
  have hT (a b : ℂ) : T (a, b) = w * lineValue n a - imQ m * (w * lineValue n b) := rfl
  have hL : HasFDerivAt (fun q => ψ t (f q))
      (T.toContinuousLinearMap ∘L (fderiv ℝ α p).prod (fderiv ℝ β p)) p :=
    (T.toContinuousLinearMap.hasFDerivAt.comp p
      (hα.hasFDerivAt.prodMk hβ.hasFDerivAt)).congr_of_eventuallyEq (hψ.mono fun q hq => hq t)
  have h14 : pathDirac he u 0 ψ t (f p) = T (D₁, D₂) := by
    have h15 : deriv (fun s => ψ s (f p)) t = 0 := by simp [h0]
    refine (hf.pathDirac_eq hp hn hL).trans ?_
    rw [h15]
    change 0 - (imQ v * T (fderiv ℝ α p (1, 0), fderiv ℝ β p (1, 0)) +
      imQ m * (T (fderiv ℝ α p (0, 1), fderiv ℝ β p (0, 1)) -
        imQ v * T (fderiv ℝ α p (0, I), fderiv ℝ β p (0, I)))) = _
    simp only [hT, hD₁, hD₂, mul_sub, h3, h4, h5, h7, lineValue_add, hsub, lineValue_neg, mul_add,
      mul_neg]
    abel
  have h15 (a : ℂ) : w * lineValue n a = lineValue v a * w := by simpa using (h10 a 1).symm
  have h16 : ‖ψ t (f p)‖ ^ 2 = ‖α p‖ ^ 2 + ‖β p‖ ^ 2 := by
    have h17 := hw.norm_lineValue_sub_sq (α p) (β p)
    rw [star_one, mul_one] at h17
    rw [h0, h15, h15, ← mul_assoc, ← sub_mul, norm_mul, hw.norm_spinor, mul_one, h17]
  have h17 : T (D₁, D₂) * imQ n * star (ψ t (f p)) =
      lineValue v (I * (β p * conj D₂ - conj (α p) * D₁)) -
        imQ m * lineValue v (-(I * (conj (α p) * D₂ + β p * conj D₁))) := by
    have h18 : w * star w = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hw.norm_spinor]
      simp
    have h19 (q : ℍ[ℝ]) : w * (imQ n * (star w * q)) = imQ v * q := by
      rw [← mul_assoc w, ← hw.imQ_mul, mul_assoc, ← mul_assoc w, h18, one_mul]
    have h20 (a : ℂ) : lineValue v a * imQ m = imQ m * lineValue v (conj a) := by
      simpa using h9 a 1
    have h21 : lineValue v (I * (β p * conj D₂ - conj (α p) * D₁)) =
        lineValue v (D₁ * -(I * conj (α p))) - lineValue v (conj D₂ * -(I * β p)) := by
      rw [← hsub]
      ring_nf
    have h22 : lineValue v (-(I * (conj (α p) * D₂ + β p * conj D₁))) =
        lineValue v (D₂ * -(I * conj (α p))) + lineValue v (conj D₁ * -(I * β p)) := by
      rw [← lineValue_add]
      ring_nf
    rw [h0, hT, h21, h22]
    simp only [h15, star_sub, star_mul, star_lineValue, h1, mul_neg, sub_mul, mul_sub, mul_assoc,
      h19, h20, conj_conj, h4, h6, h9, h12, h3, mul_add, neg_neg]
    abel
  have h18 : -(1 / 2) * -(2 * (‖α p‖ ^ 2 + ‖β p‖ ^ 2)⁻¹) = (‖α p‖ ^ 2 + ‖β p‖ ^ 2)⁻¹ := by ring
  rw [harmonicForm, h14, hn p hp, h16, h17, Quaternion.star_smul, star_star, smul_smul, h18]
  simp only [div_eq_inv_mul, ← ofReal_inv, ← real_smul, lineValue_smul, mul_smul_comm, smul_sub]

end SeibergWitten.ZeroLine
