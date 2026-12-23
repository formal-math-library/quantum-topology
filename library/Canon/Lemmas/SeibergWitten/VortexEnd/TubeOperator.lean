/-
The linearised Seiberg-Witten equations in the flat coordinates of a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Tube
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Canon.Lemmas.SeibergWitten.VortexLine.TubeGradient
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode

/-!
# The linearised equations in flat coordinates

In a linear tube that turns with a constant speed we have flat coordinates of the product with the
line. There the linearised Seiberg-Witten equations at the field of `P exp g` are the adjoint of the
linearised equation of `VortexEnd.Basic`.

## Main results

* `SeibergWitten.VortexEnd.pathHessian_pairValue`: the equations in a linear tube, for any field.
* `SeibergWitten.VortexEnd.pathHessian_tubeField`: the equations in flat coordinates.
-/

open Complex Filter Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The components of a spinor of the line bundle. -/
theorem orbitSpinor_components (z : ℂ) : (orbitSpinor z).re = 0 ∧ (orbitSpinor z).imI = 0 ∧
    (orbitSpinor z).imJ = z.re ∧ (orbitSpinor z).imK = -z.im :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Real multiples of a spinor of the line bundle. -/
theorem orbitSpinor_ofReal_mul (r : ℝ) (z : ℂ) : orbitSpinor (r * z) = r • orbitSpinor z := by
  ext <;> simp [orbitSpinor_components]

/-- The terms of the linearised equations that depend on the connection and the spinor, on pairs. -/
theorem fieldTerm_pairValue (a : ℍ[ℝ]) (β : ℂ) (x y : EuclideanSpace ℂ (Fin 2)) :
    fieldTerm (-1) ![-1, 0, 0] a (orbitSpinor β) (pairValue x y) =
      pairValue !₂[I * conj β * y 1, -(I * β * y 0) -
          I / 2 * ((a.re - a.imI * I) * x 1 + (a.imJ - a.imK * I) * y 1)]
        !₂[I * conj β * x 1, -(I * β * x 0) -
          I / 2 * ((a.re + a.imI * I) * y 1 - (a.imJ + a.imK * I) * x 1)] := by
  rw [fieldTerm, massTerm_apply]
  refine pair_ext ?_ ?_
  · ext <;> simp [pairValue_components, orbitSpinor_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    all_goals ring
  · ext <;> simp [pairValue_components, orbitSpinor_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    all_goals ring

section Flat

variable {ν ρ s : ℝ} {p : ℝ × ℂ}

/-- The derivative of a function of the flat coordinates. -/
theorem fderiv_comp_flatPoint {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : ℂ × ℂ → W}
    (hh : DifferentiableAt ℝ h (flatPoint ν ρ s p)) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => h (flatPoint ν ρ q.1 q.2)) (s, p) ∧
      ∀ d : ℝ × ℝ × ℂ, fderiv ℝ (fun q : ℝ × ℝ × ℂ => h (flatPoint ν ρ q.1 q.2)) (s, p) d =
        fderiv ℝ h (flatPoint ν ρ s p) (⟨d.1, d.2.1⟩,
          ρ * exp (-(ν * p.1 * I)) * (d.2.2 - ν * d.2.1 * I * p.2)) := by
  set A : ℝ × ℝ × ℂ →L[ℝ] ℂ := ofRealCLM ∘L ContinuousLinearMap.fst ℝ ℝ ℂ ∘L
    ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ) with hA
  set B : ℝ × ℝ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℝ ℂ ∘L
    ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ) with hB
  set C : ℝ × ℝ × ℂ →L[ℝ] ℂ := equivRealProdCLM.symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
      (ContinuousLinearMap.fst ℝ ℝ ℂ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)) with hC
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => (⟨q.1, q.2.1⟩ : ℂ)) C (s, p) := C.hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => (ρ * exp (-(ν * q.2.1 * I)) * q.2.2 : ℂ)) _ (s, p) :=
    ((((A.hasFDerivAt.const_mul (ν : ℂ)).mul_const I).fun_neg.cexp).const_mul (ρ : ℂ)).mul
      B.hasFDerivAt
  have h3 := hh.hasFDerivAt.comp (s, p) (h1.prodMk h2)
  refine ⟨h3.differentiableAt, fun d => ?_⟩
  refine (congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] W => L d) h3.fderiv).trans
    (congrArg (fderiv ℝ h (flatPoint ν ρ s p)) (Prod.ext rfl ?_))
  simp [hA, hB]
  ring

/-- The derivative of a function of the flat coordinates with a phase. -/
theorem fderiv_phase_mul (l : ℝ) {h : ℂ × ℂ → ℂ}
    (hh : DifferentiableAt ℝ h (flatPoint ν ρ s p)) :
    DifferentiableAt ℝ
        (fun q : ℝ × ℝ × ℂ => exp (l * q.2.1 * I) * h (flatPoint ν ρ q.1 q.2)) (s, p) ∧
      ∀ d : ℝ × ℝ × ℂ,
        fderiv ℝ (fun q : ℝ × ℝ × ℂ => exp (l * q.2.1 * I) * h (flatPoint ν ρ q.1 q.2)) (s, p) d =
          exp (l * p.1 * I) * (l * d.2.1 * I * h (flatPoint ν ρ s p) +
            fderiv ℝ h (flatPoint ν ρ s p) (⟨d.1, d.2.1⟩,
              ρ * exp (-(ν * p.1 * I)) * (d.2.2 - ν * d.2.1 * I * p.2))) := by
  set A : ℝ × ℝ × ℂ →L[ℝ] ℂ := ofRealCLM ∘L ContinuousLinearMap.fst ℝ ℝ ℂ ∘L
    ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ) with hA
  obtain ⟨h1, h2⟩ := fderiv_comp_flatPoint hh
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => exp (l * q.2.1 * I)) _ (s, p) :=
    ((A.hasFDerivAt.const_mul (l : ℂ)).mul_const I).cexp
  have h4 := h3.mul h1.hasFDerivAt
  refine ⟨h4.differentiableAt, fun d => ?_⟩
  refine (congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] ℂ => L d) h4.fderiv).trans ?_
  simp [hA, h2]
  ring

/-- The derivative of a function of two complex variables from its Wirtinger derivatives. -/
theorem fderiv_prod_apply {h : ℂ × ℂ → ℂ} {c : ℂ × ℂ} (hh : DifferentiableAt ℝ h c) (v w : ℂ) :
    fderiv ℝ h c (v, w) =
      wirtinger (fun b => h (b, c.2)) c.1 * v + wirtingerBar (fun b => h (b, c.2)) c.1 * conj v +
        (wirtinger (fun z => h (c.1, z)) c.2 * w +
          wirtingerBar (fun z => h (c.1, z)) c.2 * conj w) := by
  have h1 : HasFDerivAt (fun b => h (b, c.2)) _ c.1 := hh.hasFDerivAt.comp c.1
    (f := fun b => (b, c.2)) ((hasFDerivAt_id c.1).prodMk (hasFDerivAt_const c.2 c.1))
  have h2 : HasFDerivAt (fun z => h (c.1, z)) _ c.2 := hh.hasFDerivAt.comp c.2
    (f := fun z => (c.1, z)) ((hasFDerivAt_const c.1 c.2).prodMk (hasFDerivAt_id c.2))
  rw [← fderiv_apply_eq, ← fderiv_apply_eq, h1.fderiv, h2.fderiv]
  simp [← map_add]

end Flat

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {s : ℝ}
  {p : ℝ × ℂ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Derivatives in the time, in the coordinates of a tube. -/
theorem deriv_eq_fderiv (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => f q.1 (T q.2)) (s, p)) :
    deriv (fun s => f s (T p)) s =
      fderiv ℝ (fun q : ℝ × ℝ × ℂ => f q.1 (T q.2)) (s, p) (1, 0) :=
  (hf.hasFDerivAt.comp_hasDerivAt s (f := fun s => (s, p))
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))).deriv

/-- Derivatives along the frame, in the coordinates of a tube. -/
theorem frameDeriv_eq_fderiv (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hp : ‖p.2‖ < T.radius)
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => f q.1 (T q.2)) (s, p)) (k : Fin 3) :
    frameDeriv e k (f s) (T p) =
      fderiv ℝ (fun q : ℝ × ℝ × ℂ => f q.1 (T q.2)) (s, p) (0, T.field k p) := by
  have h1 : HasFDerivAt (fun p => f s (T p)) _ p := hf.hasFDerivAt.comp p (f := fun p => (s, p))
    ((hasFDerivAt_const s p).prodMk (hasFDerivAt_id p))
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) (f s) (T p) := by
    obtain ⟨Φ, h2, h3⟩ := LinearTube.isLocalDiffeomorphAt he hp
    have h4 : T p ∈ Φ.target := h3 h2 ▸ Φ.map_source h2
    have h5 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Φ.invFun (T p) :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h4)).mdifferentiableAt (by simp)
    have h6 : Φ.invFun (T p) = p := by
      rw [h3 h2]
      exact Φ.left_inv h2
    have h7 := h1.differentiableAt.mdifferentiableAt
    rw [← h6] at h7
    refine (h7.comp (T p) h5).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds h4] with y hy
    exact congrArg (f s) ((h3 (Φ.map_target hy)).trans (Φ.right_inv hy)).symm
  rw [LinearTube.frameDeriv_apply h2 hp, h1.fderiv]
  rfl

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
  {V : ℝ → Y → SpinorPair}

/-- The linearised equations in a tube in terms of pairs. -/
theorem pathHessian_pairValue (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hp : ‖p.2‖ < T.radius)
    (hV : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => V q.1 (T q.2)) (s, p)) {β : ℂ}
    (hφ : φ s (T p) = orbitSpinor β) {x y xs ys : EuclideanSpace ℂ (Fin 2)}
    {x' y' : Fin 3 → EuclideanSpace ℂ (Fin 2)} (h : V s (T p) = pairValue x y)
    (hs : fderiv ℝ (fun q : ℝ × ℝ × ℂ => V q.1 (T q.2)) (s, p) (1, 0) = pairValue xs ys)
    (h' : ∀ k, fderiv ℝ (fun q : ℝ × ℝ × ℂ => V q.1 (T q.2)) (s, p) (0, T.field k p) =
      pairValue (x' k) (y' k)) :
    pathHessian he u (-1) A φ V s (T p) =
      pairValue !₂[-xs 0 + (I * (x' 0 0 - I * T.rotation p.1 * x 0 + T.shear p.1 * conj (x 0)) -
            (y' 1 0 + I * y' 2 0)) + I * conj β * y 1,
          -xs 1 + (I * x' 0 1 - (y' 1 1 - I * y' 2 1) - T.rotation p.1 / 2 * x 1) +
            (-(I * β * y 0) - I / 2 * (((A s (T p)).re - (A s (T p)).imI * I) * x 1 +
              ((A s (T p)).imJ - (A s (T p)).imK * I) * y 1))]
        !₂[-ys 0 + (x' 1 0 - I * x' 2 0 - I * y' 0 0) + I * conj β * x 1,
          -ys 1 + (x' 1 1 + I * x' 2 1 - I * y' 0 1 - T.rotation p.1 / 2 * y 1) +
            (-(I * β * x 0) - I / 2 * (((A s (T p)).re + (A s (T p)).imI * I) * y 1 -
              ((A s (T p)).imJ + (A s (T p)).imK * I) * x 1))] := by
  have h1 := deriv_eq_fderiv hV
  have h2 := frameDeriv_eq_fderiv he hp hV
  have h3 (W : SpinorPair) : pathSymbol (-1) (unit 0) W = -W := by
    refine pair_ext ?_ ?_ <;> simp [pathSymbol, unit]
  have h4 (k : Fin 3) (W : SpinorPair) : pathSymbol (-1) (unit k.succ) W = sliceSymbol k W := by
    have h5 : unit k.succ = imQ (Pi.single k 1) := by
      fin_cases k <;> ext <;> simp [unit, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    have h6 : (imQ (Pi.single k 1)).im = imQ (Pi.single k 1) := by
      ext <;> simp [imQ_re]
    obtain ⟨a, b⟩ := W
    rw [sliceSymbol_apply, sliceClifford_apply, sliceClifford_apply, pathSymbol, h5, h6, imQ_re]
    simp
  have h5 : pathDeriv e V s (T p) (unit 0) = deriv (fun s => V s (T p)) s := by
    simp [pathDeriv, unit]
  have h6 (k : Fin 3) : pathDeriv e V s (T p) (unit k.succ) = frameDeriv e k (V s) (T p) := by
    fin_cases k <;> simp [pathDeriv, unit]
  have h7 : sliceTerm u 0 he (T p) (V s (T p)) =
      tripleValue (linearizationSymbol he u (T p) 0 0 (valueTriple (V s (T p)), 0)) := by
    have h8 : sliceTerm u 0 he (T p) (V s (T p)) = tripleValue (linearizationSymbol he u (T p)
      ((2 : ℝ) • (0 : ℍ[ℝ])) 0 (valueTriple (V s (T p)), 0)) := rfl
    rwa [smul_zero] at h8
  have h8 : ∑ k, sliceSymbol k (frameDeriv e k (V s) (T p)) + sliceTerm u 0 he (T p) (V s (T p)) =
      tripleValue (linearizationSymbol he u (T p) 0 0
        (valueTriple (pairValue x y), fun k => valueTriple (pairValue (x' k) (y' k)))) := by
    rw [h7, ← tripleValue_linearizationSymbol he u (T p) 0 0, ← map_add, ← linearizationSymbol_add]
    simp [h, h2, h']
  rw [pathHessian, Fin.sum_univ_succ, h3, h5]
  simp only [h4, h6]
  rw [add_assoc (-_), h8, hT.tripleValue_linearizationSymbol hn hp, h1, hs, hT.direction_eq p hp,
    hφ, h, fieldTerm_pairValue, ← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _),
    ← pairEquiv_apply (_, _), ← map_neg, ← map_add, ← map_add, Prod.neg_mk, Prod.mk_add_mk,
    Prod.mk_add_mk, pairEquiv_apply]
  congr 1 <;> ext i <;> fin_cases i <;> simp

variable {κ ν k ρ : ℝ} {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The derivatives of fields in the tube. -/
theorem fderiv_tubeField (hx : DifferentiableAt ℝ (fun c : ℂ × ℂ => x c.1 c.2) (flatPoint ν ρ s p))
    (hy : DifferentiableAt ℝ (fun c : ℂ × ℂ => y c.1 c.2) (flatPoint ν ρ s p)) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => tubeField ν k ρ x y q.1 q.2) (s, p) ∧
      ∀ d : ℝ × ℝ × ℂ,
        let c := flatPoint ν ρ s p
        let d' : ℂ × ℂ := (⟨d.1, d.2.1⟩, ρ * exp (-(ν * p.1 * I)) * (d.2.2 - ν * d.2.1 * I * p.2))
        fderiv ℝ (fun q : ℝ × ℝ × ℂ => tubeField ν k ρ x y q.1 q.2) (s, p) d = pairValue
          !₂[exp (ν * p.1 * I) * (ν * d.2.1 * I * x c.1 c.2 0 +
              fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 0) c d'),
            exp (k * p.1 * I) * (k * d.2.1 * I * x c.1 c.2 1 +
              fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 1) c d')]
          !₂[fderiv ℝ (fun c : ℂ × ℂ => y c.1 c.2 0) c d',
            exp ((k + ν) * p.1 * I) * ((k + ν) * d.2.1 * I * y c.1 c.2 1 +
              fderiv ℝ (fun c : ℂ × ℂ => y c.1 c.2 1) c d')] := by
  have h1 (i : Fin 2) : DifferentiableAt ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) (flatPoint ν ρ s p) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiableAt.comp _ hx
  have h2 (i : Fin 2) : DifferentiableAt ℝ (fun c : ℂ × ℂ => y c.1 c.2 i) (flatPoint ν ρ s p) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiableAt.comp _ hy
  have h3 := fderiv_phase_mul ν (h1 0)
  have h4 := fderiv_phase_mul k (h1 1)
  have h5 := fderiv_comp_flatPoint (h2 0)
  have h6 := fderiv_phase_mul (k + ν) (h2 1)
  rw [ofReal_add] at h6
  have h7 := fderiv_vec h3.1 h4.1
  have h8 := fderiv_vec h5.1 h6.1
  have h9 := pairEquiv.hasFDerivAt.comp (s, p) (h7.1.hasFDerivAt.prodMk h8.1.hasFDerivAt)
  refine ⟨h9.differentiableAt, fun d => ?_⟩
  refine (congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] SpinorPair => L d) h9.fderiv).trans ?_
  change pairValue (fderiv ℝ _ (s, p) d) (fderiv ℝ _ (s, p) d) = _
  rw [h7.2, h8.2, h3.2, h4.2, h5.2, h6.2]

/-- **The linearised equations in flat coordinates.** -/
theorem pathHessian_tubeField (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hν : ∀ t, T.rotation t = ν)
    (hμ : ∀ t, T.shear t = 0) (hp : ‖p.2‖ < T.radius)
    (hA : A s (T p) = tubeForm ν k ρ g s p) (hφ : φ s (T p) = tubeSpinor κ ν k ρ P g s p)
    (hV : ∀ᶠ q in 𝓝 (s, p), V q.1 (T q.2) = tubeField ν k ρ x y q.1 q.2)
    (hx : DifferentiableAt ℝ (fun c : ℂ × ℂ => x c.1 c.2) (flatPoint ν ρ s p))
    (hy : DifferentiableAt ℝ (fun c : ℂ × ℂ => y c.1 c.2) (flatPoint ν ρ s p)) :
    pathHessian he u (-1) A φ V s (T p) =
      tubeField ν k ρ (adjointFirst κ ρ P g x y) (adjointSecond κ ρ P g x y) s p := by
  obtain ⟨h1, h2⟩ := fderiv_tubeField (k := k) hx hy
  have hV' : (fun q : ℝ × ℝ × ℂ => V q.1 (T q.2)) =ᶠ[𝓝 (s, p)]
    fun q => tubeField ν k ρ x y q.1 q.2 := hV
  have h3 := hV'.fderiv_eq (𝕜 := ℝ)
  have hx' (i : Fin 2) : DifferentiableAt ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) (flatPoint ν ρ s p) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiableAt.comp _ hx
  have hy' (i : Fin 2) : DifferentiableAt ℝ (fun c : ℂ × ℂ => y c.1 c.2 i) (flatPoint ν ρ s p) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiableAt.comp _ hy
  have h4 : φ s (T p) = orbitSpinor ((ρ * √(2 * κ) : ℝ) * (exp (k * p.1 * I) *
      endSection P g (flatPoint ν ρ s p).1 (flatPoint ν ρ s p).2)) := by
    rw [hφ, tubeSpinor, orbitSpinor_ofReal_mul]
  rw [pathHessian_pairValue hT hn hp (h1.congr_of_eventuallyEq hV') h4 hV.self_of_nhds
    (by rw [h3, h2]) (fun k => by rw [h3, h2]), tubeField, hA, tubeForm, hν, hμ]
  simp only [fderiv_prod_apply (hx' _), fderiv_prod_apply (hy' _), LinearTube.field, hν, hμ, flow]
  generalize flatPoint ν ρ s p = c
  have e1 : exp (ν * p.1 * I) * exp (-(ν * p.1 * I)) = 1 := by rw [← exp_add]; simp
  have e2 : exp ((k + ν) * p.1 * I) = exp (k * p.1 * I) * exp (ν * p.1 * I) := by
    rw [← exp_add]
    ring_nf
  have e3 : conj (exp (k * p.1 * I)) * exp (k * p.1 * I) = 1 := by
    rw [← exp_conj, ← exp_add]
    simp
  have e4 : conj (exp (-(ν * p.1 * I))) = exp (ν * p.1 * I) := by
    rw [← exp_conj]
    simp
  have e5 : conj (exp (ν * p.1 * I)) = exp (-(ν * p.1 * I)) := by
    rw [← exp_conj]
    simp
  rw [e2]
  generalize exp (k * p.1 * I) = E at *
  generalize exp (ν * p.1 * I) = F at *
  generalize exp (-(ν * p.1 * I)) = G at *
  have f1 : (⟨1, 0⟩ : ℂ) = 1 := rfl
  have f2 : (⟨0, 1⟩ : ℂ) = I := rfl
  have f3 : (⟨0, 0⟩ : ℂ) = 0 := rfl
  simp only [adjointFirst, adjointSecond, adjointLinearised, linearised, baseDel, baseBar, del,
    dbar]
  generalize √(2 * κ) = r
  generalize endSection P g c.1 c.2 = α
  generalize realConnection (g c.1) c.2 = q
  generalize realConnection (fun b => g b c.2) c.1 = q'
  have e6 : conj (F * q) = G * conj q := by rw [map_mul, e5]
  generalize hQ : F * q = Q at *
  have g1 := re_add_im q'
  have g2 : (q'.re - q'.im * I : ℂ) = conj q' := by
    apply Complex.ext <;> simp
  have g3 := re_add_im Q
  have g4 : (Q.re - Q.im * I : ℂ) = G * conj q := by
    rw [← e6]
    apply Complex.ext <;> simp
  have e7 := I_mul_I
  clear h1 h2 h3 h4 hx' hy' hV' hV hx hy hφ hA hν hμ hT hn hp e2 e5 e6
  congr 1 <;> ext i <;> fin_cases i <;> simp [f1, f2, f3, e4] <;> grind

end SeibergWitten.VortexEnd
