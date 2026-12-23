/-
Normal vectors of a holomorphic curve, turned by the complex structures.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartFactor
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeSheets

/-!
# Complex linear frames of normal planes

In coordinates of a holomorphic curve, the linearised equation determines the complex structure of
the normal planes. A normal section and the factor of the equation take multiplication with `I`
there to multiplication with the direction of the field on the right.

## Main results

* `SeibergWitten.VortexSurface.EdgeSheets.IsJoined.apply_smul_I`: the fields on a wide strip.
* `SeibergWitten.VortexSurface.IsSurfaceChart.derivMap_I_mul`: the derivatives of the section.
* `SeibergWitten.VortexSurface.IsSurfaceChart.apply_I_mul`: the factor of the equation.
-/

open Complex Manifold SeibergWitten.LargeField SeibergWitten.VortexPosition Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- If the fields over the pages and those of the sheets are complex linear, then so are the fields
of functions on the wide strip. -/
theorem EdgeSheets.IsJoined.apply_smul_I {Y : Type*} {g : ℕ} {r ℓ : ℝ} {q : Fin g → Bool → ℝ}
    {π₀ π : ℝ × Y → ℂ} {L₀ L₀' L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {X : EdgeSheets Y g} (h : X.IsJoined r ℓ q π₀ L₀ L₀' π L L') {n : ℝ × Y → ℍ[ℝ]}
    (h₀ : ∀ p b, L₀ p (I • b) = -(L₀ p b * n p) ∧ L₀' p (I • b) = -(L₀' p b * n p))
    (hX : ∀ i s, ∀ z ∈ sheetPart r ℓ q i s, z.re ∉ Ioo 0 1 → ∀ b,
      X.field i s z (I * b) = -(X.field i s z b * n (X.point i s z)) ∧
        X.value i s z (I * b) = -(X.value i s z b * n (X.point i s z)))
    (p : ℝ × Y) (b : EuclideanSpace ℂ (Fin g)) :
    L p (I • b) = -(L p b * n p) ∧ L' p (I • b) = -(L' p b * n p) := by
  obtain h1 | ⟨i, s, z, hz, hz', rfl⟩ | ⟨-, -, h1, h2⟩ := h.cases p
  · obtain ⟨-, h2, h3⟩ := h.page p h1
    rw [h2, h3]
    exact h₀ p b
  · have h1 := (h.sheet i s z hz).2
    rw [(h1 _).1, (h1 _).1, (h1 _).2, (h1 _).2]
    exact hX i s z hz hz' (b i)
  · simp [h1, h2]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}

/-- **Normal vectors of a holomorphic curve**: a normal section takes the complex structure of the
normal planes, in the coordinates of the linearised equation, to the direction of the field. -/
theorem IsSurfaceChart.derivMap_I_mul (hF : IsSurfaceChart he v K U F E A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) {z n n' : ℂ} (hz : z ∈ U)
    (hn : ‖n - 1‖ ≤ 1 / 8) (hA : ∀ b, A z b = n * (I * b)) (hA' : ∀ b, A' z b = -(n * (n' * b)))
    (b : ℂ) : derivMap e σ (F z) (E z (I * b)) =
      -(derivMap e σ (F z) (E z b) * imQ (direction he u (F z).2)) := by
  have hp := hF.isCurvePoint hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
    hS.isNormalSection h0 hz
  obtain ⟨hn1, -, hV⟩ := hF.imQ_mul_eq_add hS h0 hz hn hA hA' (hF.mfderiv_eq hz 1)
    (hF.mfderiv_eq hz I)
  obtain ⟨N, G, J, hG, hzN, hN⟩ := hF.exists_isComplexChart z hz
  obtain ⟨-, hGF, hE, hGA, -⟩ := hN z hzN
  have hGd := (hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hzN)).mdifferentiableAt (by simp)
  set M := surfaceMap he F E z with hM
  have hME (b : ℂ) : M (0, b) = E z b := by
    rw [hM, surfaceMap, ContinuousLinearMap.coprod_apply, map_zero, zero_add]
  -- the coordinates have the same tangent vectors
  have hMG (a : ℂ × ℂ) : boxQuaternion he G (z, 0) a = M a := by
    have h1 : F =ᶠ[𝓝 z] G ∘ fun x => (x, 0) := by
      have h1 : ContinuousAt (fun x : ℂ => (x, (0 : ℂ))) z := by fun_prop
      exact (h1.eventually (hG.isOpen.mem_nhds hzN)).mono fun x hx => (hN x hx).2.1.symm
    have h2 := hGd.hasMFDerivAt.comp z (f := fun x : ℂ => (x, (0 : ℂ)))
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℂ) z)).hasMFDerivAt
    have h3 : boxQuaternion he G (z, 0) (a.1, 0) = M (a.1, 0) := by
      refine injective_tangentVector he (p := G (z, 0)) ?_
      rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv hGd, hGF, ← hF.mfderiv_eq hz,
        (h2.congr_of_eventuallyEq h1).mfderiv]
      rfl
    have h4 : boxQuaternion he G (z, 0) (0, a.2) = M (0, a.2) := by
      refine injective_tangentVector he (p := G (z, 0)) ?_
      rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv hGd, hE, hGF, hME]
    have h5 : a = (a.1, 0) + (0, a.2) := by simp
    rw [h5, map_add, map_add, h3, h4]
  have hMJ (a : ℂ × ℂ) : M (J (z, 0) a) = imQ (v (F z).1 (F z).2) * M a := by
    rw [← hMG, ← hMG, hG.boxQuaternion_apply hzN, hGF]
  have hα : (J (z, 0) (1, 0)).1.re = n.im := by
    have h1 : M (J (z, 0) (1, 0) - (n.im • (1, 0) + (n * n').re • (I, 0))) = 0 := by
      rw [map_sub, map_add, map_smul, map_smul, hMJ, hV, sub_self]
    have h2 := (hp.norm_le (J (z, 0) (1, 0) - (n.im • (1, 0) + (n * n').re • (I, 0)))).1
    rw [h1, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h2
    simp [h2]
  have hJ : (J (z, 0) (0, b)).2 = I * b := by
    have h1 := hA b
    rw [hGA, curveLead] at h1
    simp [hα] at h1
    have h2 : n = 1 + n.im * I := Complex.ext (by simp [hn1]) (by simp)
    rw [eq_add_of_sub_eq h1]
    linear_combination I * b * h2 + n.im * b * I_sq
  rw [← hp.imQ_mul, ← hp.apply_imQ_mul, ← hME, ← hME b, ← hMJ, ← hJ, hp.apply_eq, hp.apply_eq]

/-- **The factor of the linearised equation** is complex linear, too. -/
theorem IsSurfaceChart.apply_I_mul (hF : IsSurfaceChart he v K U F E A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) {z n n' : ℂ} (hz : z ∈ U)
    (hn : ‖n - 1‖ ≤ 1 / 8) (hA : ∀ b, A z b = n * (I * b)) (hA' : ∀ b, A' z b = -(n * (n' * b)))
    {k : ℂ → ℍ[ℝ]} (hk : ∀ (b : ℂ) (h : ℍ[ℝ]),
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h →
        h * k b = -(imQ (v (F z).1 (F z).2) * derivMap e σ (F z) (E z (n * b)))) (b : ℂ) :
    k (I * b) = -(k b * imQ (direction he u (F z).2)) := by
  have hp := hF.isCurvePoint hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
    hS.isNormalSection h0 hz
  have h1 (b : ℂ) := hk b _ (hF.mfderiv_eq hz 1)
  refine mul_left_cancel₀ hp.apply_one_ne_zero ?_
  rw [h1, mul_left_comm, hF.derivMap_I_mul hS h0 hz hn hA hA', mul_neg, mul_neg, ← mul_assoc,
    ← mul_assoc, h1, neg_mul]

end SeibergWitten.VortexSurface
