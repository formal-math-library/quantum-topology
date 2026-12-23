/-
Motions of the zeros of a section that does not move.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ImmersedSection
import Canon.Lemmas.SeibergWitten.VortexSurface.LateMotions
import Canon.Lemmas.SeibergWitten.VortexSurface.SpreadPlaces
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticCurve

/-!
# Motions of static curves

The zeros of a section that does not move are lines in the slice. We show that the derivative of the
section is not zero in the directions that are transverse to the lines, also at their end points. So
functions on the strip of a static curve have fields that are not zero.

## Main results

* `SeibergWitten.VortexSurface.exists_fderiv_eq`: derivatives in coordinates of the slice.
* `SeibergWitten.VortexSurface.eq_zero_of_fderiv_eq_zero`: **transverse directions.**
* `SeibergWitten.VortexSurface.WideCurve.IsStatic.exists_kernel`: the kernel of the derivative at
  the zeros of a static curve.
* `SeibergWitten.VortexSurface.IsStripLift.eventually_ne_zero`: fields that are not zero.
-/

open Complex Manifold SeibergWitten.DiscSurface SeibergWitten.LargeField Set Topology
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- A vector `h` is parallel to the unit vector `v`, if both are orthogonal to the vector `n`, and
so is their product. -/
private theorem eq_smul_of_inner {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {h n : ℍ[ℝ]} (hn : n ≠ 0)
    (hre : h.re = 0) (h0 : ⟪n, 1⟫ = 0) (h1 : ⟪n, imQ v⟫ = 0) (h2 : ⟪n, h⟫ = 0)
    (h3 : ⟪n, imQ v * h⟫ = 0) : h = ⟪imQ v, h⟫ • imQ v := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.re_one,
    Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, hre] at h0 h1 h2 h3
  rw [dotProduct, Fin.sum_univ_three] at hv
  replace h0 : n.re = 0 := by linarith
  rw [h0, zero_mul] at h1 h2 h3
  have hn' : n.imI ^ 2 + n.imJ ^ 2 + n.imK ^ 2 ≠ 0 := fun h => hn (by
    ext
    · exact h0
    all_goals
      simp only [Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero]
      nlinarith [sq_nonneg n.imI, sq_nonneg n.imJ, sq_nonneg n.imK])
  have key {x : ℝ} (hx : x * (n.imI ^ 2 + n.imJ ^ 2 + n.imK ^ 2) = 0) : x = 0 :=
    (mul_eq_zero.1 hx).resolve_right hn'
  have k0 : v 1 * h.imK - v 2 * h.imJ = 0 := key (by
    linear_combination n.imI * h3 + (v 1 * n.imK - v 2 * n.imJ) * h2 -
      (h.imJ * n.imK - h.imK * n.imJ) * h1)
  have k1 : v 2 * h.imI - v 0 * h.imK = 0 := key (by
    linear_combination n.imJ * h3 + (v 2 * n.imI - v 0 * n.imK) * h2 -
      (h.imK * n.imI - h.imI * n.imK) * h1)
  have k2 : v 0 * h.imJ - v 1 * h.imI = 0 := key (by
    linear_combination n.imK * h3 + (v 0 * n.imJ - v 1 * n.imI) * h2 -
      (h.imI * n.imJ - h.imJ * n.imI) * h1)
  ext <;> simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_smul,
    Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK, smul_eq_mul, hre]
  · ring
  · linear_combination -h.imI * hv + v 2 * k1 - v 1 * k2
  · linear_combination -h.imJ * hv + v 0 * k2 - v 2 * k0
  · linear_combination -h.imK * hv + v 1 * k0 - v 0 * k1

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Derivatives of a section of the slice along a map to the slice. -/
private theorem fderiv_eq_pathDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Y} {x : E} (hf : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) f x) {s : Y → ℍ[ℝ]}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) {z : E} {h : ℍ[ℝ]}
    (hh : tangentVector e (0, f x) h = ((0, mfderiv 𝓘(ℝ, E) (𝓡 3) f x z) :
      ℝ × EuclideanSpace ℝ (Fin 3))) :
    fderiv ℝ (fun x => s (f x)) x z = pathDeriv e (fun _ => s) 0 (f x) h := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => s p.2) (0, f x) :=
    (hs.comp contMDiff_snd).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x => ((0 : ℝ), f x)) x
    ((0 : E →L[ℝ] ℝ).prod (mfderiv 𝓘(ℝ, E) (𝓡 3) f x)) :=
    (hasMFDerivAt_const _ _).prodMk hf.hasMFDerivAt
  rw [pathDeriv_eq_mfderiv_apply h1, hh, ← mfderiv_eq_fderiv]
  exact DFunLike.congr_fun (h1.hasMFDerivAt.comp x h2).mfderiv z

/-- Derivatives in coordinates of the slice are those along a vector that does not depend on the
section. -/
theorem exists_fderiv_eq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Y} {x : E}
    (hf : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) f x) (z : E) :
    ∃ h : ℍ[ℝ], ∀ {s : Y → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s →
      fderiv ℝ (fun x => s (f x)) x z = pathDeriv e (fun _ => s) 0 (f x) h := by
  obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := (0, f x))
    ((0, mfderiv 𝓘(ℝ, E) (𝓡 3) f x z) : ℝ × EuclideanSpace ℝ (Fin 3))
  exact ⟨h, fun hs => fderiv_eq_pathDeriv hf hs hh⟩

/-- **Directions that are transverse to a line of zeros** of `s`, in the coordinates `Φ` of the
slice: the derivative of `s` is not zero there. -/
theorem eq_zero_of_fderiv_eq_zero (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {Φ : ℂ × ℝ → Y} {p : ℂ × ℝ} (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ p)
    (hΦi : Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ p)) {s : Y → ℍ[ℝ]}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) {h₀ : ℍ[ℝ]} (h₀s : ∀ h : ℍ[ℝ], h.re = 0 →
      pathDeriv e (fun _ => s) 0 (Φ p) h = 0 → ∃ a : ℝ, h = a • h₀) {J : Set ℝ}
    (hJ : UniqueDiffWithinAt ℝ J p.2) (hpJ : p.2 ∈ J) {γ : ℝ → ℂ} {γ' : ℂ}
    (hγ : HasDerivWithinAt γ γ' J p.2) (hγp : γ p.2 = p.1) (h0 : ∀ t ∈ J, s (Φ (γ t, t)) = 0)
    {b : ℂ} (hb : fderiv ℝ (fun v => s (Φ (v, p.2))) p.1 b = 0) : b = 0 := by
  have h1 : HasFDerivAt (fun q => s (Φ q)) (fderiv ℝ (fun q => s (Φ q)) p) p :=
    (mdifferentiableAt_iff_differentiableAt.1
      ((hs.mdifferentiableAt (by simp)).comp p hΦ)).hasFDerivAt
  have h2 : fderiv ℝ (fun q => s (Φ q)) p (γ', 1) = 0 := by
    have h3 : HasFDerivAt (fun q => s (Φ q)) (fderiv ℝ (fun q => s (Φ q)) p) (γ p.2, p.2) := by
      rwa [hγp]
    exact hJ.eq_deriv _ (h3.comp_hasDerivWithinAt p.2 (f := fun t => (γ t, t))
      (hγ.prodMk (hasDerivWithinAt_id _ _))) ((hasDerivWithinAt_const p.2 J 0).congr h0 (h0 _ hpJ))
  have h3 : fderiv ℝ (fun q => s (Φ q)) p (b, 0) = 0 := by
    rw [← hb]
    exact (DFunLike.congr_fun (h1.comp p.1 (f := fun v => (v, p.2))
      (hasFDerivAt_prodMk_left p.1 p.2)).fderiv b).symm
  -- the kernel of the derivative is a line
  let D : ℂ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ p).toLinearMap
  have hD (z : ℂ × ℝ) (hz : D z = 0) : z = 0 := hΦi (hz.trans D.map_zero.symm)
  let X (h : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) := (tangentVector e (0, Φ p) h).2
  have hX (a : ℝ) : X (a • h₀) = a • X h₀ := by
    have h4 := tangentVector_smul_add_smul (e := e) (0, Φ p) a 0 h₀ 0
    rw [smul_zero, add_zero, zero_smul, add_zero] at h4
    exact congrArg Prod.snd h4
  have key (z : ℂ × ℝ) (hz : fderiv ℝ (fun q => s (Φ q)) p z = 0) : ∃ a : ℝ, D z = a • X h₀ := by
    obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := (0, Φ p))
      ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ p z) : ℝ × EuclideanSpace ℝ (Fin 3))
    obtain ⟨a, rfl⟩ := h₀s h (congrArg Prod.fst hh) ((fderiv_eq_pathDeriv hΦ hs hh).symm.trans hz)
    exact ⟨a, (congrArg Prod.snd hh).symm.trans (hX a)⟩
  obtain ⟨a₁, k1⟩ := key _ h2
  obtain ⟨a₂, k2⟩ := key _ h3
  have k3 := hD (a₂ • (γ', 1) - a₁ • (b, 0))
    (by rw [map_sub, map_smul, map_smul, k1, k2, smul_comm, sub_self])
  obtain rfl : a₂ = 0 := by simpa using congrArg Prod.snd k3
  exact congrArg Prod.fst (hD _ (k2.trans (zero_smul _ _)))

/-- The kernel of the derivative of a section that does not move at its zeros. -/
private theorem IsCurveSetting.exists_eq_smul {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {p : ℝ × Y} (hp : p ∈ Ω) (h0 : σ p.1 p.2 = 0)
    (h1 : pathDeriv e σ p.1 p.2 1 = 0) {h : ℍ[ℝ]} (hre : h.re = 0)
    (hh : pathDeriv e σ p.1 p.2 h = 0) : ∃ a : ℝ, h = a • imQ (v p.1 p.2) := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v p.1 p.2) (direction he u p.2)
  set a := alphaPart (v p.1 p.2) (direction he u p.2) q
  have h2 := (hS.apply_adjoint_derivMap hp h0).1 a
    (imQ_mul_alphaPart (hS.dotProduct_self _ _) (hn1 _))
  rw [← derivMap_apply] at h1 hh
  have h3 (x : ℍ[ℝ]) (hx : derivMap e σ p x = 0) : ⟪(derivMap e σ p).adjoint a, x⟫ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left, hx, inner_zero_right]
  have h4 (x : ℍ[ℝ]) (hx : derivMap e σ p x = 0) : derivMap e σ p (imQ (v p.1 p.2) * x) = 0 := by
    rw [hS.isNormalSection.derivMap_imQ_mul hn hn1 hS.contMDiff hS.dotProduct_self h0 hp, hx,
      mul_zero, neg_zero]
  refine ⟨_, eq_smul_of_inner (hS.dotProduct_self _ _) (n := (derivMap e σ p).adjoint a)
    (fun h => hq ?_) hre (h3 _ h1) (h3 _ (mul_one (imQ _) ▸ h4 _ h1)) (h3 _ hh) (h3 _ (h4 _ hh))⟩
  rw [← h2, h, map_zero]

variable {g : ℕ} {X : WideCurve Y g}

/-- **The kernel of the derivative** at the zeros of a static curve. -/
theorem WideCurve.IsStatic.exists_kernel {c : ℝ} (hs : X.IsStatic c)
    (hS : IsCurveSetting he u X.v X.Ω X.σ X.P X.B X.d X.foot X.R) {y : Y} (hy : (0, y) ∈ X.Ω)
    (h0 : X.σ 0 y = 0) : ∃ h₀ : ℍ[ℝ], ∀ h : ℍ[ℝ], h.re = 0 →
      pathDeriv e (fun _ => X.σ 0) 0 y h = 0 → ∃ a : ℝ, h = a • h₀ := by
  have h1 : X.σ = fun _ => X.σ 0 := funext hs.section_eq
  refine ⟨imQ (X.v 0 y), fun h hre hh => hS.exists_eq_smul hy h0 ?_ hre (by rwa [h1])⟩
  rw [h1]
  simp [pathDeriv]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Near a zero with a field that is not zero the other zeros have such fields, too. -/
theorem IsStripLift.eventually_ne_zero {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {K : ℝ} {W : Fin g → Set ℂ}
    {π : ℝ × Y → ℂ} {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C) {x : ℝ × Y} (h0 : σ x.1 x.2 = 0)
    {j : Fin g} (hj : W j ∈ 𝓝 (π x)) {b : ℂ} (hb : L x (EuclideanSpace.single j b) ≠ 0) :
    ∀ᶠ p in 𝓝 x, σ p.1 p.2 = 0 → L p ≠ 0 := by
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hj
  let f : ContDiffBump (π x) := ⟨ε / 2, ε, by positivity, by linarith⟩
  obtain ⟨η, w, hη, -, -, h2, -⟩ := h.exists_field _ (isPlaneTest_smul_single f.contDiff
    f.hasCompactSupport (f.tsupport_eq.trans_subset hεU) b)
  have h3 : η x.1 x.2 ≠ 0 := by
    rwa [(h2 x.1 x.2 h0).1, f.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)),
      one_smul]
  filter_upwards [(hη.1.continuous.tendsto x).eventually_ne h3] with q hq hq0 hL
  rw [(h2 q.1 q.2 hq0).1, Prod.mk.eta, hL] at hq
  exact hq rfl

end SeibergWitten.VortexSurface
