/-
The Seiberg-Witten equations are invariant under gauge transformations.
-/
import Canon.Lemmas.SeibergWitten.Four.Gauge.Transform
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth

/-!
# Gauge invariance of the equations

A gauge transformation `u` moves the connection forms by a closed form, so it keeps the curvature,
and it conjugates the Dirac operator: `D' = conj u ∘ D ∘ u`.  The quadratic map does not see
phases.  So gauge equivalent configurations solve the equations together.

## Main results

* `Manifold.SpincStructureFour.mfderiv_eq_mul_angularForm`: `du = 2 π i u (angular form)`.
* `Manifold.SpincStructureFour.Configuration.GaugeEquivalent.curvature_eq`.
* `Manifold.SpincStructureFour.Configuration.GaugeEquivalent.isMonopole_iff`.
-/

open Bundle Matrix Module Set Filter Topology
open scoped Manifold ContDiff Matrix ComplexConjugate

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The derivative of a map to the circle is `2 π i` times the map times its angular form. -/
theorem mfderiv_eq_mul_angularForm {u : M → ℂ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u)
    (h1 : ∀ x, ‖u x‖ = 1) (x : M) (v : TangentSpace (𝓡 4) x) :
    (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v) =
      u x * ((2 * Real.pi * angularForm (𝓡 4) u x ![v] : ℝ) * Complex.I) := by
  obtain ⟨d, hd⟩ : ∃ d : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ,
      HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) u x d := ⟨_, (hu.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have hc : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => conj (u y)) x
      (Complex.conjCLE.toContinuousLinearMap.comp d) :=
    Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt.comp x hd
  have hone : (fun y => conj (u y) * u y) = fun _ => (1 : ℂ) := funext fun y => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp
  have h := (hc.mul hd).mfderiv
  rw [show ((fun y => conj (u y)) * u) = fun _ => (1 : ℂ) from hone, mfderiv_const] at h
  have hv : conj (u x) * d v + u x * conj (d v) = 0 :=
    (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ => L v) h).symm
  have hre : (conj (u x) * d v).re = 0 := by
    have h' := congrArg Complex.re hv
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.zero_re] at h' ⊢
    linarith
  have hux : u x * conj (u x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp
  rw [hd.mfderiv]
  show d v = u x *
    (((2 * Real.pi * ((2 * Real.pi)⁻¹ *
      (conj (u x) * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v)).im) : ℝ) : ℂ) * Complex.I)
  rw [hd.mfderiv]
  show d v =
    u x * (((2 * Real.pi * ((2 * Real.pi)⁻¹ * (conj (u x) * d v).im) : ℝ) : ℂ) * Complex.I)
  rw [mul_inv_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
    show (((conj (u x) * d v).im : ℂ) * Complex.I) = conj (u x) * d v from
      Complex.ext (by simp [hre]) (by simp), ← mul_assoc, hux, one_mul]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The derivative of the product of a complex function and a spinor valued function. -/
theorem mfderiv_smul_apply_complex {u : M → ℂ} {F : M → Fin 2 → ℂ} {x : M}
    (hu : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) u x)
    (hF : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) F x) (v : TangentSpace (𝓡 4) x) :
    (show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (fun y => u y • F y) x v) =
      u x • (show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) F x v) +
        (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v) • F x := by
  obtain ⟨d, hd⟩ : ∃ d : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ,
      HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) u x d := ⟨_, hu.hasMFDerivAt⟩
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin 2 → ℂ,
      HasMFDerivAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) F x e := ⟨_, hF.hasMFDerivAt⟩
  have hb : IsBoundedBilinearMap ℝ fun p : ℂ × (Fin 2 → ℂ) => p.1 • p.2 :=
    isBoundedBilinearMap_smul
  obtain ⟨K, hK⟩ : ∃ K : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × (Fin 2 → ℂ),
      HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) (fun y => (u y, F y)) x K :=
    ⟨_, (hu.prodMk_space hF).hasMFDerivAt⟩
  have hK1 : (ContinuousLinearMap.fst ℝ ℂ (Fin 2 → ℂ)).comp K = d :=
    hasMFDerivAt_unique
      ((ContinuousLinearMap.fst ℝ ℂ (Fin 2 → ℂ)).hasFDerivAt.hasMFDerivAt.comp x hK) hd
  have hK2 : (ContinuousLinearMap.snd ℝ ℂ (Fin 2 → ℂ)).comp K = e :=
    hasMFDerivAt_unique
      ((ContinuousLinearMap.snd ℝ ℂ (Fin 2 → ℂ)).hasFDerivAt.hasMFDerivAt.comp x hK) he
  have h : HasMFDerivAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (fun y => u y • F y) x
      ((hb.deriv (u x, F x)).comp K) :=
    (hb.hasFDerivAt (u x, F x)).hasMFDerivAt.comp x hK
  rw [h.mfderiv, hd.mfderiv, he.mfderiv, ← hK1, ← hK2]
  show hb.deriv (u x, F x) (K v) = u x • (K v).2 + (K v).1 • F x
  exact hb.deriv_apply (u x, F x) (K v)

/-- Multiplication of positive spinors by a smooth complex function. -/
def plusMul (f : M → ℂ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) :
    S.plusSections →ₗ[ℂ] S.plusSections where
  toFun ψ := ⟨fun x => f x • ψ.1 x, mem_plusSections_smul hf ψ⟩
  map_add' ψ φ := Subtype.ext (funext fun x => smul_add (f x) (ψ.1 x) (φ.1 x))
  map_smul' a ψ := Subtype.ext (funext fun x => smul_comm (f x) a (ψ.1 x))

/-- Multiplication of negative spinors by a smooth complex function. -/
def minusMul (f : M → ℂ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) :
    S.minusSections →ₗ[ℂ] S.minusSections where
  toFun ψ := ⟨fun x => f x • ψ.1 x, mem_minusSections_smul hf ψ⟩
  map_add' ψ φ := Subtype.ext (funext fun x => smul_add (f x) (ψ.1 x) (φ.1 x))
  map_smul' a ψ := Subtype.ext (funext fun x => smul_comm (f x) a (ψ.1 x))

/-- The quadratic map does not see phases. -/
theorem spinorQuadratic_smul {a : ℂ} (ha : ‖a‖ = 1) (φ : Fin 2 → ℂ) :
    spinorQuadratic (a • φ) = spinorQuadratic φ := by
  have h : a * conj a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    simp
  have h' : conj a * a = 1 := (mul_comm _ _).trans h
  unfold spinorQuadratic
  rw [star_smul, vecMulVec_smul, smul_vecMulVec, smul_dotProduct, dotProduct_smul, smul_smul,
    smul_smul, ← starRingEnd_apply, h', one_smul, one_smul]

namespace Configuration

variable {c c' : Configuration S} {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- Gauge equivalent configurations have the same curvature. -/
theorem GaugeEquivalent.curvature_eq (h : GaugeEquivalent c c') :
    c'.connection.curvature = c.connection.curvature := by
  obtain ⟨u, hu, h1, hs, hf⟩ := h.exists_gaugeTransform
  funext x
  have ha := (CircleLattice.smooth_closed_angularForm (I := 𝓡 4) hu h1)
  have hx : extChartAt (𝓡 4) x x ∈ (extChartAt (𝓡 4) x).target ∩
      (extChartAt (𝓡 4) x).symm ⁻¹' S.baseSet (S.indexAt x) :=
    ⟨mem_extChartAt_target x, by rw [mem_preimage, extChartAt_to_inv]; exact S.mem_baseSet_at x⟩
  have hA : DifferentiableWithinAt ℝ (formInChartB (𝓡 4) x (c.connection.form (S.indexAt x)))
      (range (𝓡 4)) (extChartAt (𝓡 4) x x) :=
    ((((c.connection.contDiffOn_form (S.indexAt x) x).differentiableOn (by simp)) _ hx
      ).differentiableAt (((continuousOn_extChartAt_symm x).isOpen_inter_preimage
        (isOpen_extChartAt_target x) (S.isOpen_baseSet _)).mem_nhds hx)).differentiableWithinAt
  have hsm : IsSmoothForm (𝓡 4) ((4 * Real.pi) • angularForm (𝓡 4) u) :=
    ha.1.const_smul (4 * Real.pi)
  show extDeriv (𝓡 4) (c'.connection.form (S.indexAt x)) x =
    extDeriv (𝓡 4) (c.connection.form (S.indexAt x)) x
  rw [← extDeriv_congr_of_eqOn (S.isOpen_baseSet (S.indexAt x))
    (η := (c.connection.form (S.indexAt x)) + (4 * Real.pi) • angularForm (𝓡 4) u)
    (fun y hy => hf _ y hy) (S.mem_baseSet_at x),
    extDeriv_add_apply hA ((hsm.contDiffWithinAt x).differentiableWithinAt (by simp)),
    extDeriv_smul, ha.2]
  simp

/-- Gauge equivalent configurations solve the equations together. -/
theorem GaugeEquivalent.isMonopole (h : GaugeEquivalent c c') (hc : c.IsMonopole η) :
    c'.IsMonopole η := by
  have hcurv := h.curvature_eq
  obtain ⟨u, hu, h1, hs, hf⟩ := h.exists_gaugeTransform
  obtain ⟨⟨D, hD, hD0⟩, heq⟩ := hc
  have hu' := contMDiff_conj_comp hu
  have hcu : ∀ x, conj (u x) * u x = 1 := fun x => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp
  refine ⟨⟨minusMul (fun x => conj (u x)) hu' ∘ₗ D ∘ₗ plusMul u hu, fun ψ i x hx ωp ωm hω b hb =>
    ?_, ?_⟩, fun x => ?_⟩
  · -- the spin connection of `A` differs by a scalar
    obtain ⟨α, hα⟩ : ∃ α : TangentSpace (𝓡 4) x →ₗ[ℝ] ℝ,
        ∀ v, α v = 2 * Real.pi * angularForm (𝓡 4) u x ![v] :=
      ⟨(2 * Real.pi) • ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 4) x) ℝ
        (0 : Fin 1)).symm (angularForm (𝓡 4) u x)).toLinearMap, fun v => by
          simp only [LinearMap.smul_apply, smul_eq_mul]
          congr 1⟩
    let σ : ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      LinearMap.toSpanSingleton ℝ _ (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    let L : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := σ ∘ₗ α
    have hL : ∀ v, L v = ((α v : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun v => by
      simp only [L, σ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
      rw [← Complex.coe_smul, smul_smul]
    have hA : c.connection.IsSpinConnectionAt i x (ωp - L) (ωm - L) := by
      refine ⟨fun v => ⟨?_, ?_, ?_⟩, fun Y hY v a a' => ?_⟩
      · rw [LinearMap.sub_apply, conjTranspose_sub, (hω.1 v).1, hL]
        simp only [conjTranspose_smul, conjTranspose_one, star_mul', RCLike.star_def,
          Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_smul]
        abel
      · rw [LinearMap.sub_apply, conjTranspose_sub, (hω.1 v).2.1, hL]
        simp only [conjTranspose_smul, conjTranspose_one, star_mul', RCLike.star_def,
          Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_smul]
        abel
      · rw [LinearMap.sub_apply, trace_sub, (hω.1 v).2.2, hL, trace_smul, trace_one, ← hf i x hx,
          gaugeTransform_form_apply, hα]
        simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, Fintype.card_fin]
        push_cast
        ring
      · rw [← hω.2 Y hY v a a', LinearMap.sub_apply, LinearMap.sub_apply, hL]
        have hcomm : ∀ (z : ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
            (ωm v - z • 1) * C - C * (ωp v - z • 1) = ωm v * C - C * ωp v := fun z C => by
          rw [sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
          abel
        rw [hcomm]
    have hψd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i ψ.1) x :=
      ((ψ.2 i).contMDiffAt ((S.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp)
    have hcoord : S.plusCoord i (plusMul u hu ψ).1 = fun y => u y • S.plusCoord i ψ.1 y :=
      funext fun y => by simp [plusCoord, plusMul, mulVec_smul]
    show S.minusCoord i (fun y => conj (u y) • (D (plusMul u hu ψ)).1 y) x = _
    rw [show S.minusCoord i (fun y => conj (u y) • (D (plusMul u hu ψ)).1 y) x =
      conj (u x) • S.minusCoord i (D (plusMul u hu ψ)).1 x by simp [minusCoord, mulVec_smul],
      hD (plusMul u hu ψ) i x hx _ _ hA b hb, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcoord, mfderiv_smul_apply_complex (hu.mdifferentiableAt (by simp)) hψd,
      mfderiv_eq_mul_angularForm hu h1, LinearMap.sub_apply, hL, hα, sub_mulVec, smul_mulVec,
      one_mulVec, mulVec_smul (ωp (b k)), ← mulVec_smul]
    congr 1
    have key : ∀ (a : ℂ) (w z φ : Fin 2 → ℂ), conj (u x) •
        (u x • w + (u x * a) • φ + (u x • z - a • u x • φ)) = w + z := fun a w z φ => by
      simp only [smul_add, smul_sub, smul_smul, ← mul_assoc, hcu, one_mul, one_smul]
      rw [show conj (u x) * a * u x = conj (u x) * u x * a by ring, hcu, one_mul]
      abel
    exact key _ _ _ _
  · have hψ : plusMul u hu c'.spinor = c.spinor := Subtype.ext (funext fun x => by
      show u x • c'.spinor.1 x = c.spinor.1 x
      rw [← hs, gaugeTransform_spinor_apply, smul_smul, mul_comm, hcu, one_smul])
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hψ, hD0, map_zero]
  · rw [hcurv, heq x, ← hs, gaugeTransform_spinor_apply, spinorQuadratic_smul (by simp [h1])]

/-- Gauge equivalent configurations solve the equations together. -/
theorem GaugeEquivalent.isMonopole_iff (h : GaugeEquivalent c c') :
    c.IsMonopole η ↔ c'.IsMonopole η :=
  ⟨h.isMonopole, h.symm.isMonopole⟩

end Configuration

end Manifold.SpincStructureFour
