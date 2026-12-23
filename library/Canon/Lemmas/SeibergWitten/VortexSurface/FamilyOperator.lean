/-
The linearised equation of a holomorphic curve, read off from a family of surfaces.
-/
import Canon.Lemmas.Manifold.ExistsMFDerivEq
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol

/-!
# The linearised equation of a curve in a family of surfaces

Let the zeros of a normal section `σ` be a holomorphic curve, and let `F s` be a family of surfaces
that begins with this curve. The values of `σ` along `F s` are of first order in `s`: they are given
by a section `η` of the line bundle. The linearised equation of the curve on `η` then says to first
order how far the planes tangent to `F s` are from being complex.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.hasDerivAt_pathDirac`: the Dirac operator of a normal
  section, to first order at the curve.
* `SeibergWitten.VortexSurface.inner_curveOperator_eq`: the linearised equation in a family.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The symbol of the Dirac operator in the directions `h` and `v h`, and across the line bundle. -/
private theorem inner_star_mul_eq {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {h w : ℍ[ℝ]} (hw : imQ v * w = w * imQ n) (a q : ℍ[ℝ]) : ⟪star q * a, star h * w⟫ =
      ⟪h, q⟫ * ⟪a, w⟫ + ⟪imQ v * h, q⟫ * ⟪a, imQ v * w⟫ +
        1 / 2 * ⟪(imQ v * a - a * imQ n) * imQ n, q * (star h * w)⟫ := by
  have h1 (a b c : ℍ[ℝ]) : ⟪star a * b, c⟫ = ⟪b, a * c⟫ := by
    simp only [Quaternion.inner_def, star_mul]
    simp
    ring
  have h2 (a b c : ℍ[ℝ]) : ⟪a * star b, c⟫ = ⟪c * b, a⟫ := by
    simp only [Quaternion.inner_def]
    simp
    ring
  have h3 (y : ℍ[ℝ]) : y - imQ v * y * imQ v =
      (2 : ℝ) • (⟪y, (1 : ℍ[ℝ])⟫ • (1 : ℍ[ℝ]) + ⟪y, imQ v⟫ • imQ v) := by
    have h4 : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
      rwa [dotProduct, Fin.sum_univ_three] at hv
    ext <;> simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · linear_combination y.re * h4
    · linear_combination -y.imI * h4
    · linear_combination -y.imJ * h4
    · linear_combination -y.imK * h4
  have h4 : q * (star h * w) - imQ v * (q * (star h * w)) * imQ n =
      (2 : ℝ) • (⟪h, q⟫ • w + ⟪imQ v * h, q⟫ • (imQ v * w)) := by
    have h5 : imQ v * (q * (star h * w)) * imQ n = imQ v * (q * star h) * imQ v * w := by
      rw [mul_assoc _ (imQ v) w, hw]
      simp only [mul_assoc]
    rw [h5, ← mul_assoc, ← sub_mul, h3, h2, h2, one_mul, smul_mul_assoc, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul]
  have h5 : ⟪(imQ v * a - a * imQ n) * imQ n, q * (star h * w)⟫ =
      ⟪a, q * (star h * w) + imQ v * (q * (star h * w)) * imQ n⟫ := by
    rw [inner_mul_imQ, inner_sub_left, inner_imQ_mul, inner_mul_imQ, mul_assoc _ (imQ n),
      imQ_mul_self_of_dotProduct_self hn, inner_add_right, mul_neg_one, inner_neg_right,
      ← mul_assoc]
    ring
  have h6 := congrArg (fun x => ⟪a, x⟫) h4
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right] at h6 h5
  rw [h1, h5]
  linarith

/-- The product rule at a zero, for functions on the line: the other factor need only be
continuous. -/
private theorem hasDerivAt_bilin {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : V →L[ℝ] W →L[ℝ] Z) {f : ℝ → V} {f' : V} {g : ℝ → W} {x : ℝ} (hf : HasDerivAt f f' x)
    (h0 : f x = 0) (hg : ContinuousAt g x) :
    HasDerivAt (fun s => B (f s) (g s)) (B f' (g x)) x := by
  have h := hasFDerivWithinAt_clm_apply_of_eq_zero (s := univ)
    (hasFDerivWithinAt_univ.2 hf.hasFDerivAt) h0 (L := fun s => B.flip (g s))
    (B.flip.continuous.continuousAt.comp hg).continuousWithinAt
  rw [hasFDerivWithinAt_univ] at h
  simpa using h.hasDerivAt

/-- The mixed derivatives of a function of a parameter and a complex variable. -/
private theorem hasDerivAt_fderiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : ℝ × ℂ → W} {g : ℂ → W} {z : ℂ} (hG : ContDiffAt ℝ ∞ G (0, z))
    (hg : ∀ᶠ x in 𝓝 z, fderiv ℝ G (0, x) (1, 0) = g x) (ζ : ℂ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ G (s, z) (0, ζ)) (fderiv ℝ g z ζ) 0 := by
  have h1 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (0, z)) (0, z) :=
    ((hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h2 := (ContinuousLinearMap.apply ℝ W ((1 : ℝ), (0 : ℂ))).hasFDerivAt.comp z
    (h1.comp z ((hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z)))
  have h3 := (h2.congr_of_eventuallyEq (hg.mono fun x hx => hx.symm)).fderiv
  have h4 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞)))
  have h5 := hG.isSymmSndFDerivAt (by simpa using h4) (1, 0) (0, ζ)
  have h6 := (ContinuousLinearMap.apply ℝ W ((0 : ℝ), ζ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h1.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)))
  rw [h3]
  exact h5 ▸ h6

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivative as a linear map. -/
private def derivMap (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (f : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y) :
    ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ∑ k, (innerSL ℝ (unit k)).smulRight (pathDeriv e f p.1 p.2 (unit k))

private theorem derivMap_apply (f : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y) (h : ℍ[ℝ]) :
    derivMap e f p h = pathDeriv e f p.1 p.2 h := by
  have h1 : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
  simp [derivMap, pathDeriv, Fin.sum_univ_four, h1, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {P B σ : ℝ → Y → ℍ[ℝ]}

/-- The Dirac operator in terms of the derivatives along the units and the value. -/
private theorem pathDirac_eq_sum (φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : pathDirac he u P φ t y =
    ∑ k, star (unit k) * pathDeriv e φ t y (unit k) +
      ∑ k, ⟪φ t y, unit k⟫ • pathDirac he u P (fun _ _ => unit k) t y := by
  have h1 (q : ℍ[ℝ]) : pathDirac he u P (fun _ _ => q) t y =
      -dirac he u y 0 q 0 - (1 / 2 : ℝ) • (star (P t y) * q * imQ (direction he u y)) := by
    have h3 : (fun i => frameDeriv e i (fun _ : Y => q) y) = 0 :=
      funext fun i => frameDeriv_fun_const e i q y
    simp [pathDirac, h3]
  have h2 (a b : ℍ[ℝ]) : dirac he u y 0 (a + b) 0 = dirac he u y 0 a 0 + dirac he u y 0 b 0 := by
    rw [← dirac_add, add_zero]
  have h3 (c : ℝ) (a : ℍ[ℝ]) : dirac he u y 0 (c • a) 0 = c • dirac he u y 0 a 0 := by
    rw [← dirac_smul, smul_zero]
  have h4 (q : ℍ[ℝ]) : pathDirac he u P (fun _ _ => q) t y =
      ∑ k, ⟪q, unit k⟫ • pathDirac he u P (fun _ _ => unit k) t y := by
    simp only [h1]
    nth_rw 1 2 [← sum_inner_smul_unit q]
    simp only [Fin.sum_univ_four, h2, h3, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  have h5 : dirac he u y 0 (φ t y) (fun i => frameDeriv e i (φ t) y) =
      dirac he u y 0 (φ t y) 0 + ∑ i, imQ (Pi.single i 1) * frameDeriv e i (φ t) y := by
    rw [← add_zero (φ t y), ← zero_add fun i => frameDeriv e i (φ t) y, dirac_add]
    simp [dirac, spinorDeriv, clifford]
  have h6 (k : Fin 3) : star (unit k.succ) = -imQ (Pi.single k 1) := by
    have h : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
    fin_cases k <;> ext <;> simp [h, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [← h4, h1, pathDirac, h5, Fin.sum_univ_succ (n := 3), pathDeriv_unit_zero]
  simp only [pathDeriv_unit_succ, h6, neg_mul, Finset.sum_neg_distrib]
  rw [show star (unit 0) = 1 from star_one _, one_mul]
  abel

section Curve

variable {p : ℝ → ℝ × Y} (hp : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ p 0)
  {f : ℝ → Y → ℍ[ℝ]}
  (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => f q.1 q.2)

include hp

include hf in
omit [IsManifold (𝓡 3) ∞ Y] in
/-- Smooth functions are differentiable along smooth curves. -/
private theorem differentiableAt_along : DifferentiableAt ℝ (fun s => f (p s).1 (p s).2) 0 :=
  (hf.contMDiffAt.comp (0 : ℝ) hp).contDiffAt.differentiableAt (by simp)

include he hf in
/-- The derivatives of smooth functions are differentiable along smooth curves. -/
private theorem differentiableAt_derivMap : DifferentiableAt ℝ (fun s => derivMap e f (p s)) 0 := by
  have h1 (k : Fin 4) : DifferentiableAt ℝ (fun s => (innerSL ℝ (unit k)).smulRight
      (pathDeriv e f (p s).1 (p s).2 (unit k))) 0 :=
    (ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] ℍ[ℝ] (innerSL ℝ (unit k))).differentiableAt.comp (0 : ℝ)
      (differentiableAt_along (f := fun t y => pathDeriv e f t y (unit k)) hp
        (contMDiff_pathDeriv he hf (unit k)))
  exact DifferentiableAt.fun_sum (𝕜 := ℝ) (E := ℝ) (F := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) fun k _ => h1 k

/-- **The Dirac operator of a normal section**, to first order at its zeros. -/
theorem IsNormalSection.hasDerivAt_pathDirac {Ω : Set (ℝ × Y)}
    (hσ : IsNormalSection he u v Ω σ P B) (hΩ : p 0 ∈ interior Ω)
    (h0 : σ (p 0).1 (p 0).2 = 0) {w : ℍ[ℝ]} (hw : HasDerivAt (fun s => σ (p s).1 (p s).2) w 0) :
    pathDirac he u P σ (p 0).1 (p 0).2 = 0 ∧
      HasDerivAt (fun s => pathDirac he u P σ (p s).1 (p s).2)
        (star (normalVector e σ (p 0).1 (p 0).2 w) * B (p 0).1 (p 0).2) 0 := by
  obtain ⟨C, hC⟩ := hσ.exists_pathDirac_le
  let q (s : ℝ) : ℍ[ℝ] := ∑ k, ⟪σ (p s).1 (p s).2, pathDeriv e σ (p s).1 (p s).2 (unit k)⟫ •
    (star (unit k) * B (p s).1 (p s).2)
  have h1 (s : ℝ) (hs : p s ∈ Ω) : ‖pathDirac he u P σ (p s).1 (p s).2 - q s‖ ≤
      C * ‖σ (p s).1 (p s).2‖ ^ 2 := by
    refine (congrArg norm (congrArg₂ _ rfl ?_)).trans_le (hC _ _ hs)
    have h2 (k : Fin 4) : pathDeriv e (fun s z => ‖σ s z‖ ^ 2) (p s).1 (p s).2 (unit k) =
        2 * ⟪σ (p s).1 (p s).2, pathDeriv e σ (p s).1 (p s).2 (unit k)⟫ := by
      rw [pathDeriv_comp (g := fun q : ℍ[ℝ] => ‖q‖ ^ 2)
        (hσ.contMDiff.mdifferentiableAt (x := p s) (by simp))
        (hasStrictFDerivAt_norm_sq _).hasFDerivAt.differentiableAt,
        (hasStrictFDerivAt_norm_sq _).hasFDerivAt.fderiv]
      simp
    rw [pathGradient, star_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h2, Quaternion.star_smul, smul_mul_assoc, smul_smul]
    congr 1
    ring
  have h2 : HasDerivAt q (star (normalVector e σ (p 0).1 (p 0).2 w) * B (p 0).1 (p 0).2) 0 := by
    refine (HasDerivAt.fun_sum fun k _ => hasDerivAt_bilin (.lsmul ℝ ℝ)
      (hasDerivAt_bilin (innerSL ℝ) hw h0
        (differentiableAt_along (f := fun t y => pathDeriv e σ t y (unit k)) hp
          (contMDiff_pathDeriv he hσ.contMDiff (unit k))).continuousAt) (by simp [h0])
      ((continuousAt_const (y := star (unit k))).mul
        (differentiableAt_along hp hσ.contMDiff_spinor).continuousAt)).congr_deriv ?_
    rw [normalVector, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Quaternion.star_smul, smul_mul_assoc, real_inner_comm]
    rfl
  have h3 : (fun s => pathDirac he u P σ (p s).1 (p s).2 - q s) =O[𝓝 0]
      fun s : ℝ => ‖s - 0‖ ^ 2 := by
    refine (Asymptotics.IsBigO.of_bound C ?_).trans (hw.isBigO_sub.norm_norm.pow 2)
    filter_upwards [hp.continuousAt.eventually (mem_interior_iff_mem_nhds.1 hΩ)] with s hs
    simpa [h0] using h1 s hs
  refine ⟨by simpa [q, h0] using h1 0 (interior_subset hΩ),
    (((h3.hasFDerivAt (𝕜 := ℝ) one_lt_two).hasDerivAt.add h2).congr_deriv
      (by simp)).congr_of_eventuallyEq (.of_forall fun s => by simp)⟩

end Curve

section Family

variable {F : ℝ → ℂ → ℝ × Y} {z ζ : ℂ}
  (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun x : ℝ × ℂ => F x.1 x.2) (0, z))
  {h : ℝ → ℍ[ℝ]} (hh : ∀ᶠ s in 𝓝 0, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F s) z ζ =
    tangentVector e (F s z) (h s))

include hF in
omit [IsManifold (𝓡 3) ∞ Y] in
/-- Smooth functions are smooth along the family. -/
private theorem contDiffAt_family {f : ℝ → Y → ℍ[ℝ]}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => f q.1 q.2) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => f (F x.1 x.2).1 (F x.1 x.2).2) (0, z) :=
  (hf.contMDiffAt.comp ((0 : ℝ), z) hF).contDiffAt

include hF hh

/-- The derivatives of a function along the surfaces. -/
private theorem eventually_fderiv_eq {f : ℝ → Y → ℍ[ℝ]}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => f q.1 q.2) :
    ∀ᶠ s in 𝓝 0, fderiv ℝ (fun x : ℝ × ℂ => f (F x.1 x.2).1 (F x.1 x.2).2) (s, z) (0, ζ) =
      pathDeriv e f (F s z).1 (F s z).2 (h s) := by
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun x : ℝ × ℂ => F x.1 x.2) (s, z) :=
    (Continuous.prodMk_left z).continuousAt.eventually
      (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hF.of_le (m := 1) (by simp))).mono
        fun x hx => hx.mdifferentiableAt (by simp))
  filter_upwards [h1, hh] with s hs hhs
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (fun x : ℂ => (s, x)) z
      ((0 : ℂ →L[ℝ] ℝ).prod (.id ℝ ℂ)) :=
    ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)).hasMFDerivAt
  have h3 := (hf.mdifferentiableAt (x := F s z) (by simp)).hasMFDerivAt
  have h4 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x : ℝ × ℂ => F x.1 x.2) (s, z) (0, ζ) =
      tangentVector e (F s z) (h s) := by
    rw [← hhs]
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L ζ)
      (hs.hasMFDerivAt.comp z h2).mfderiv).symm
  rw [pathDeriv_eq_mfderiv h3, ← h4, ← mfderiv_eq_fderiv]
  exact congrArg (fun L : ℝ × ℂ →L[ℝ] ℍ[ℝ] => L (0, ζ)) (h3.comp (s, z) hs.hasMFDerivAt).mfderiv

/-- The derivatives of `σ` and of `s η` along the surfaces agree to first order. -/
private theorem hasDerivAt_pathDeriv_sub {η : ℝ → Y → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => σ q.1 q.2)
    (h0 : ∀ᶠ x in 𝓝 z, σ (F 0 x).1 (F 0 x).2 = 0)
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => η q.1 q.2)
    (hηF : ∀ᶠ x in 𝓝 z, η (F 0 x).1 (F 0 x).2 = deriv (fun s => σ (F s x).1 (F s x).2) 0) :
    pathDeriv e σ (F 0 z).1 (F 0 z).2 (h 0) = 0 ∧
      HasDerivAt (fun s => pathDeriv e σ (F s z).1 (F s z).2 (h s) -
        s • pathDeriv e η (F s z).1 (F s z).2 (h s)) 0 0 := by
  have h1 {f : ℝ → Y → ℍ[ℝ]}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => f q.1 q.2) :
      pathDeriv e f (F 0 z).1 (F 0 z).2 (h 0) = fderiv ℝ (fun x => f (F 0 x).1 (F 0 x).2) z ζ := by
    have h2 := ((contDiffAt_family hF hf).differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z))
    exact (eventually_fderiv_eq hF hh hf).self_of_nhds.symm.trans
      (congrArg (fun L : ℂ →L[ℝ] ℍ[ℝ] => L ζ) h2.fderiv).symm
  have h2 : ∀ᶠ x in 𝓝 z, fderiv ℝ (fun x : ℝ × ℂ => σ (F x.1 x.2).1 (F x.1 x.2).2) (0, x) (1, 0) =
      η (F 0 x).1 (F 0 x).2 := by
    have h3 : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ
        (fun x : ℝ × ℂ => σ (F x.1 x.2).1 (F x.1 x.2).2) (0, x) :=
      (Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually
        ((((contDiffAt_family hF hσ).of_le (m := 1) (by simp)).eventually (by simp)).mono
          fun x hx => hx.differentiableAt (by simp))
    filter_upwards [h3, hηF] with x h4 h5
    refine Eq.trans ?_ h5.symm
    exact (h4.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk
      (hasDerivAt_const (0 : ℝ) x))).deriv.symm
  have h3 := eventually_fderiv_eq hF hh hσ
  have h4 := eventually_fderiv_eq hF hh hη
  refine ⟨by rw [h1 hσ, EventuallyEq.fderiv_eq (f := fun _ => 0) h0]; simp,
    (((hasDerivAt_fderiv (contDiffAt_family hF hσ) h2 ζ).sub ((hasDerivAt_id (0 : ℝ)).smul
      (hasDerivAt_fderiv (contDiffAt_family hF hη) (.of_forall fun _ => rfl) ζ))).congr_deriv
        ?_).congr_of_eventuallyEq ?_⟩
  · simp [h4.self_of_nhds, h1 hη]
  · filter_upwards [h3, h4] with s hs3 hs4
    simp [hs3, hs4]

variable [T2Space Y]

include he in
/-- The components of the tangent vectors of the surfaces are differentiable. -/
private theorem differentiableAt_components : DifferentiableAt ℝ h 0 := by
  -- a function whose derivative at the point is the identity
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ (F 0 z).2)
  let c (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap
  choose φ hφ using fun k : Fin 3 => exists_contMDiffMap_mfderiv_eq (F 0 z).2 (c k)
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => φ k y :=
    contMDiff_pi_space.2 fun k => (φ k).contMDiff
  let g (t : ℝ) (y : Y) : ℍ[ℝ] := t • (1 : ℍ[ℝ]) + imQ fun k => φ k y
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => g q.1 q.2 :=
    (contMDiff_fst.smul contMDiff_const).add (imQCLM.contMDiff.comp (h1.comp contMDiff_snd))
  have h2 (i : Fin 3) : frameDeriv e i (fun y k => φ k y) (F 0 z).2 = Pi.single i 1 := by
    funext k
    refine (frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
      (h1.mdifferentiableAt (by simp)) (x := (F 0 z).2)).symm.trans ?_
    change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (φ k) (F 0 z).2 (e i (F 0 z).2) = _
    rw [hφ]
    change b.coord k (e i (F 0 z).2) = _
    rw [← he.toBasisAt_coe (mem_univ (F 0 z).2) i, Pi.single_apply]
    exact (b.coord_apply k _).trans ((congrArg (fun f => f k) (b.repr_self i)).trans
      (by rw [Finsupp.single_apply]; simp [eq_comm]))
  have h3 (i : Fin 3) : frameDeriv e i (g (F 0 z).1) (F 0 z).2 = imQ (Pi.single i 1) := by
    have h4 := frameDeriv_clm_apply e i imQCLM (h1.mdifferentiableAt (by simp)) (x := (F 0 z).2)
    rw [h2] at h4
    refine (frameDeriv_fun_add e i mdifferentiableAt_const
      ((imQCLM.contMDiff.comp h1).mdifferentiableAt (by simp))).trans ?_
    rw [frameDeriv_fun_const, zero_add]
    exact h4
  have h4 : deriv (fun s => g s (F 0 z).2) (F 0 z).1 = 1 :=
    (((hasDerivAt_id (F 0 z).1).smul_const (1 : ℍ[ℝ])).add_const
      (imQ fun k => φ k (F 0 z).2)).deriv.trans (one_smul ℝ _)
  have hF0 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun s => F s z) 0 :=
    hF.comp (0 : ℝ) (contMDiffAt_id.prodMk_space contMDiffAt_const)
  let M (s : ℝ) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := derivMap e g (F s z)
  have hM0 : M 0 = 1 := ContinuousLinearMap.ext fun h => by
    refine (derivMap_apply _ _ _).trans ?_
    rw [pathDeriv, h3, h3, h3, h4]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have hMd : DifferentiableAt ℝ M 0 := differentiableAt_derivMap (he := he) hF0 hg
  have hM1 : IsUnit (M 0) := hM0 ▸ isUnit_one
  have hM2 : {L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] | IsUnit L} ∈ 𝓝 (M 0) :=
    (Units.isOpen (R := ℍ[ℝ] →L[ℝ] ℍ[ℝ])).mem_nhds hM1
  have hM3 : ∀ᶠ s in 𝓝 0, IsUnit (M s) := hMd.continuousAt hM2
  refine ((DifferentiableAt.comp (0 : ℝ) (differentiableAt_inverse hM1) hMd).clm_apply
    (hasDerivAt_fderiv (contDiffAt_family hF hg) (.of_forall fun _ => rfl)
      ζ).differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [eventually_fderiv_eq hF hh hg, hM3] with s hs hus
  rw [hs, ← derivMap_apply]
  exact (congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L (h s)) (Ring.inverse_mul_cancel _ hus)).symm

end Family

variable [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {Ω : Set (ℝ × Y)}
  (hσ : IsNormalSection he u v Ω σ P B)

include hu hu0 hv hv1 hσ

/-- **The linearised equation of a curve** on the section `η` that describes a family `F` of
surfaces to first order: it measures how the tangent planes of `F` turn away from complex planes. -/
theorem inner_curveOperator_eq {F : ℝ → ℂ → ℝ × Y} {z : ℂ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun x : ℝ × ℂ => F x.1 x.2) (0, z))
    (hΩ : F 0 z ∈ interior Ω) (h0 : ∀ᶠ x in 𝓝 z, σ (F 0 x).1 (F 0 x).2 = 0) {h h' : ℝ → ℍ[ℝ]}
    (hh : ∀ᶠ s in 𝓝 0, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F s) z (1 : ℂ) =
        tangentVector e (F s z) (h s) ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F s) z Complex.I = tangentVector e (F s z) (h' s))
    {a b : ℝ} (hJ : imQ (v (F 0 z).1 (F 0 z).2) * h 0 = a • h 0 + b • h' 0) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hη' : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y))
    (hηF : ∀ᶠ x in 𝓝 z, η (F 0 x).1 (F 0 x).2 = deriv (fun s => σ (F s x).1 (F s x).2) 0)
    {w : ℍ[ℝ]} (hw : imQ (v (F 0 z).1 (F 0 z).2) * w = w * imQ (direction he u (F 0 z).2)) :
    ⟪curveOperator he u P B σ η (F 0 z).1 (F 0 z).2, star (h 0) * w⟫ =
      ⟪imQ (v (F 0 z).1 (F 0 z).2) * pathDeriv e σ (F 0 z).1 (F 0 z).2
        (deriv (fun s => imQ (v (F s z).1 (F s z).2) * h s - a • h s - b • h' s) 0), w⟫ := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hp : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun s => F s z) 0 :=
    hF.comp (0 : ℝ) (contMDiffAt_id.prodMk_space contMDiffAt_const)
  have hd {f : ℝ → Y → ℍ[ℝ]}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => f q.1 q.2) :=
    differentiableAt_along hp hf
  have hvq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => imQ (v q.1 q.2) :=
    imQCLM.contMDiff.comp hv
  have hnq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun q : ℝ × Y => imQ (direction he u q.2) := imQCLM.contMDiff.comp (hn.comp contMDiff_snd)
  set V : ℝ → ℍ[ℝ] := fun s => imQ (v (F s z).1 (F s z).2) with hV
  set N : ℝ → ℍ[ℝ] := fun s => imQ (direction he u (F s z).2)
  have hVd : DifferentiableAt ℝ V 0 := hd (f := fun t y => imQ (v t y)) hvq
  have hNd : DifferentiableAt ℝ N 0 := hd (f := fun _ y => imQ (direction he u y)) hnq
  -- the difference of `σ` and `s η`, and its derivatives
  set τ : ℝ → ℍ[ℝ] := fun s => σ (F s z).1 (F s z).2 - s • η (F s z).1 (F s z).2 with hτ
  set l : ℝ → ℍ[ℝ] → ℍ[ℝ] := fun s q => pathDeriv e σ (F s z).1 (F s z).2 q -
    s • pathDeriv e η (F s z).1 (F s z).2 q with hl
  have h1 : HasDerivAt (fun s => σ (F s z).1 (F s z).2) (η (F 0 z).1 (F 0 z).2) 0 := by
    rw [hηF.self_of_nhds]
    exact (hd hσ.contMDiff).hasDerivAt
  have hτ0 : τ 0 = 0 := by simp [hτ, h0.self_of_nhds]
  have hτ1 : HasDerivAt τ 0 0 := by
    simpa using! h1.sub ((hasDerivAt_id (0 : ℝ)).smul (hd hη).hasDerivAt)
  have hl_lin (s c d : ℝ) (x y y' : ℍ[ℝ]) : l s (x + c • y + d • y') =
      l s x + c • l s y + d • l s y' := by
    simp only [hl, ← derivMap_apply, map_add, map_smul]
    module
  have hl_sum (s : ℝ) (q : ℍ[ℝ]) : l s q = ∑ k, ⟪q, unit k⟫ • l s (unit k) := by
    conv_lhs => rw [← sum_inner_smul_unit q]
    simp only [hl, ← derivMap_apply, map_sum, map_smul, smul_sub, Finset.smul_sum,
      Finset.sum_sub_distrib, smul_comm s]
  -- the Dirac operator of the difference
  obtain ⟨hD0, hD1⟩ := hσ.hasDerivAt_pathDirac hp hΩ h0.self_of_nhds h1
  have hT (s : ℝ) : ∑ k, star (unit k) * l s (unit k) = pathDirac he u P σ (F s z).1 (F s z).2 -
      s • pathDirac he u P η (F s z).1 (F s z).2 -
        ∑ k, ⟪τ s, unit k⟫ • pathDirac he u P (fun _ _ => unit k) (F s z).1 (F s z).2 := by
    rw [pathDirac_eq_sum σ, pathDirac_eq_sum η]
    simp only [hl, hτ, mul_sub, mul_smul_comm, inner_sub_left, real_inner_smul_left, sub_smul,
      mul_smul, Finset.sum_sub_distrib, smul_add, Finset.smul_sum]
    abel
  have hT0 : ∑ k, star (unit k) * l 0 (unit k) = 0 := by simp [hT, hD0, hτ0]
  have hT1 : HasDerivAt (fun s => ∑ k, star (unit k) * l s (unit k))
      (-curveOperator he u P B σ η (F 0 z).1 (F 0 z).2) 0 := by
    simp only [hT]
    refine ((hD1.sub ((hasDerivAt_id (0 : ℝ)).smul (hd (f := fun t y => pathDirac he u P η t y)
      (contMDiff_pathDirac hn hσ.contMDiff_form hη)).hasDerivAt)).sub
      (HasDerivAt.fun_sum fun k _ => hasDerivAt_bilin (.lsmul ℝ ℝ)
        (hasDerivAt_bilin (innerSL ℝ) hτ1 hτ0 (continuousAt_const (y := unit k))) (by simp [hτ0])
        (hd (f := fun t y => pathDirac he u P (fun _ _ => unit k) t y)
          (contMDiff_pathDirac hn hσ.contMDiff_form contMDiff_const)).continuousAt)).congr_deriv ?_
    simp [curveOperator]
  -- the derivatives along the surfaces
  obtain ⟨ha0, ha⟩ := hasDerivAt_pathDeriv_sub hF (hh.mono fun s hs => hs.1) hσ.contMDiff h0 hη hηF
  obtain ⟨hb0, hb⟩ := hasDerivAt_pathDeriv_sub hF (hh.mono fun s hs => hs.2) hσ.contMDiff h0 hη hηF
  have hh1 := differentiableAt_components (he := he) hF (hh.mono fun s hs => hs.1)
  have hh2 := differentiableAt_components (he := he) hF (hh.mono fun s hs => hs.2)
  have hc : HasDerivAt (fun s => l s (V s * h s)) (pathDeriv e σ (F 0 z).1 (F 0 z).2
      (deriv (fun s => V s * h s - a • h s - b • h' s) 0)) 0 := by
    have h3 : HasDerivAt (fun s => V s * h s - a • h s - b • h' s)
        (deriv (fun s => V s * h s - a • h s - b • h' s) 0) 0 :=
      (((hVd.mul hh1).sub (hh1.const_smul a)).sub (hh2.const_smul b)).hasDerivAt
    have h4 {f : ℝ → Y → ℍ[ℝ]}
        (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => f q.1 q.2) :=
      hasDerivAt_bilin (ContinuousLinearMap.apply ℝ ℍ[ℝ]) h3 (by simp [hV, hJ])
        (differentiableAt_derivMap (he := he) hp hf).continuousAt
    refine ((((h4 hσ.contMDiff).sub ((hasDerivAt_id (0 : ℝ)).smul (h4 hη))).add
      ((ha.const_smul a).add (hb.const_smul b))).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun s => ?_)
    · simp [hV, hJ, derivMap_apply]
    · have h5 := hl_lin s a b (V s * h s - a • h s - b • h' s) (h s) (h' s)
      rw [show V s * h s - a • h s - b • h' s + a • h s + b • h' s = V s * h s by abel] at h5
      change l s (V s * h s) = (derivMap e σ (F s z) (V s * h s - a • h s - b • h' s) -
        s • derivMap e η (F s z) (V s * h s - a • h s - b • h' s)) +
          (a • l s (h s) + b • l s (h' s))
      exact h5.trans (by simp only [hl, derivMap_apply, add_assoc])
  have hc0 : l 0 (V 0 * h 0) = 0 := by
    have h3 := hl_lin 0 a b 0 (h 0) (h' 0)
    rw [zero_add, ← hJ, hl_sum 0 0] at h3
    simpa [hl, ha0, hb0] using h3
  -- the part of the derivatives across the line bundle
  have hE (k : Fin 4) (s : ℝ) : V s * l s (unit k) - l s (unit k) * N s =
      τ s * pathDeriv e (fun _ y => imQ (direction he u y)) (F s z).1 (F s z).2 (unit k) -
        pathDeriv e (fun t y => imQ (v t y)) (F s z).1 (F s z).2 (unit k) * τ s := by
    have h3 {f : ℝ → Y → ℍ[ℝ]}
        (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => f q.1 q.2)
        (hf' : ∀ t y, imQ (v t y) * f t y = f t y * imQ (direction he u y)) :
        pathDeriv e (fun t y => imQ (v t y)) (F s z).1 (F s z).2 (unit k) * f (F s z).1 (F s z).2 +
            V s * pathDeriv e f (F s z).1 (F s z).2 (unit k) =
          pathDeriv e f (F s z).1 (F s z).2 (unit k) * N s + f (F s z).1 (F s z).2 *
            pathDeriv e (fun _ y => imQ (direction he u y)) (F s z).1 (F s z).2 (unit k) := by
      have h4 := pathDeriv_bilin (e := e) (.mul ℝ ℍ[ℝ]) (f := fun t y => imQ (v t y)) (g := f)
        (t := (F s z).1) (y := (F s z).2) (hvq.mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp)) (unit k)
      have h5 := pathDeriv_bilin (e := e) (.mul ℝ ℍ[ℝ]) (f := f)
        (g := fun _ y => imQ (direction he u y)) (t := (F s z).1) (y := (F s z).2)
        (hf.mdifferentiableAt (by simp)) (hnq.mdifferentiableAt (by simp)) (unit k)
      simp only [ContinuousLinearMap.mul_apply', hf'] at h4 h5
      exact h4.symm.trans h5
    simp only [hl, hτ, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    rw [eq_sub_of_add_eq' (h3 hσ.contMDiff hσ.imQ_mul), eq_sub_of_add_eq' (h3 hη hη')]
    module
  have hE0 (k : Fin 4) : V 0 * l 0 (unit k) - l 0 (unit k) * N 0 = 0 := by simp [hE, hτ0]
  have hE1 (k : Fin 4) : HasDerivAt (fun s => V s * l s (unit k) - l s (unit k) * N s) 0 0 := by
    simp only [hE]
    exact ((hasDerivAt_bilin (.mul ℝ ℍ[ℝ]) hτ1 hτ0
      (hd (f := fun t y => pathDeriv e (fun _ y => imQ (direction he u y)) t y (unit k))
        (contMDiff_pathDeriv he hnq _)).continuousAt).sub
      (hasDerivAt_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip hτ1 hτ0
        (hd (f := fun t y => pathDeriv e (fun t y => imQ (v t y)) t y (unit k))
          (contMDiff_pathDeriv he hvq _)).continuousAt)).congr_deriv (by simp)
  -- the symbol at each point of the curve, with the part of `w` in the line bundle
  set W : ℝ → ℍ[ℝ] := fun s =>
    alphaPart (v (F s z).1 (F s z).2) (direction he u (F s z).2) w with hW
  have hW0 : W 0 = w := by
    simp only [hW, alphaPart]
    rw [hw, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 _), mul_neg_one]
    module
  have hWc : ContinuousAt W 0 := ((continuousAt_const (y := w)).sub ((hVd.continuousAt.mul
    (continuousAt_const (y := w))).mul hNd.continuousAt)).const_smul (1 / 2 : ℝ)
  have hhW := hh1.continuousAt.star.mul hWc
  have h3 (s : ℝ) : ⟪∑ k, star (unit k) * l s (unit k), star (h s) * W s⟫ =
      ⟪l s (h s), W s⟫ + ⟪l s (V s * h s), V s * W s⟫ + (1 / 2 : ℝ) * ∑ k,
        ⟪(V s * l s (unit k) - l s (unit k) * N s) * N s, unit k * (star (h s) * W s)⟫ := by
    rw [sum_inner, hl_sum s (h s), hl_sum s (V s * h s), sum_inner, sum_inner, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]
    exact inner_star_mul_eq (hv1 _ _) (hn1 _) (imQ_mul_alphaPart (hv1 _ _) (hn1 _)) _ _
  have h4 : ⟪-curveOperator he u P B σ η (F 0 z).1 (F 0 z).2, star (h 0) * W 0⟫ =
      ⟪(0 : ℍ[ℝ]), W 0⟫ + ⟪pathDeriv e σ (F 0 z).1 (F 0 z).2
        (deriv (fun s => V s * h s - a • h s - b • h' s) 0), V 0 * W 0⟫ +
      (1 / 2 : ℝ) • ∑ k, ⟪(0 : ℍ[ℝ]) * N 0, unit k * (star (h 0) * W 0)⟫ :=
    (hasDerivAt_bilin (innerSL ℝ) hT1 hT0 hhW).unique
      ((((hasDerivAt_bilin (innerSL ℝ) ha (by simp [ha0]) hWc).add
        (hasDerivAt_bilin (innerSL ℝ) hc hc0 (hVd.continuousAt.mul hWc))).add
        ((HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hasDerivAt_bilin (innerSL ℝ)
          (hasDerivAt_bilin (.mul ℝ ℍ[ℝ]) (hE1 k) (hE0 k) hNd.continuousAt) (by simp [hE0])
          ((continuousAt_const (y := unit k)).mul hhW)).const_smul
            (1 / 2 : ℝ))).congr_of_eventuallyEq (.of_forall h3))
  rw [hW0, inner_neg_left] at h4
  simp only [inner_zero_left, zero_mul, Finset.sum_const_zero, smul_zero, zero_add, add_zero] at h4
  rw [← neg_neg ⟪curveOperator he u P B σ η _ _, _⟫, h4, inner_imQ_mul]

end SeibergWitten.VortexSurface
