/-
The derivatives of the slices of a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MovedSection
import Mathlib.Analysis.Calculus.Implicit

/-!
# Derivatives of slices

A surface in `ℝ × Y` that small motions take to one of its slices is nearly parallel to the time.
So at the zeros of a section with complex linear derivatives whose zeros are this surface, the
derivative of the slice of the section is nearly complex linear.

## Main result

* `SeibergWitten.VortexSurface.IsMovingSectionAt.exists_norm_defect_le`
-/

open Filter Manifold MonopoleFloer Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A function that does not change in the fibres of `g` has no derivative along them. -/
private theorem apply_eq_zero_of_forall_eq {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : E → F} {g : E → V} {L : E →L[ℝ] F}
    {M : E →L[ℝ] V} {a : E} (hf : HasFDerivAt f L a) (hg : HasStrictFDerivAt g M a)
    (hM : M.range = ⊤) (h : ∀ᶠ b in 𝓝 a, g b = g a → f b = f a) {w : E} (hw : M w = 0) :
    L w = 0 := by
  have h1 := hg.to_implicitFunction hM
  have h2 : HasFDerivAt (f ∘ hg.implicitFunction g M hM (g a)) (L ∘L M.ker.subtypeL) 0 :=
    HasFDerivAt.comp 0 (by rwa [hg.implicitFunction_apply_image hM]) h1.hasFDerivAt
  have h3 : f ∘ hg.implicitFunction g M hM (g a) =ᶠ[𝓝 0] fun _ => f a := by
    have h4 : Tendsto (hg.implicitFunction g M hM (g a)) (𝓝 0) (𝓝 a) :=
      hg.tendsto_implicitFunction hM tendsto_const_nhds tendsto_id
    filter_upwards [h4.eventually h, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (hg.map_implicitFunction_eq hM)] with k hk hk' using hk hk'
  have h4 := h2.unique ((hasFDerivAt_const (f a) 0).congr_of_eventuallyEq h3)
  exact DFunLike.congr_fun h4 ⟨w, hw⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The derivative of a function on `ℝ × Y` that does not change in the fibres of a map to `Y`. -/
private theorem mfderiv_eq_zero_of_forall_eq {f : ℝ × Y → ℍ[ℝ]} {g : ℝ × Y → Y} {p : ℝ × Y}
    {L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]}
    {M : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) f p L)
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ g p)
    (hM : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) g p M) (hM' : Function.Surjective M)
    (h : ∀ᶠ q in 𝓝 p, g q = g p → f q = f p) {X : ℝ × EuclideanSpace ℝ (Fin 3)} (hX : M X = 0) :
    L X = 0 := by
  have h0 : (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) p).symm
      (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) p p) = p := extChartAt_to_inv p
  have h1 : HasFDerivWithinAt (f ∘ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) p).symm) L
      (range (𝓘(ℝ, ℝ).prod (𝓡 3))) (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) p p) := hL.2
  have h2 : HasFDerivWithinAt
      (extChartAt (𝓡 3) (g p) ∘ g ∘ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) p).symm) M
      (range (𝓘(ℝ, ℝ).prod (𝓡 3))) (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) p p) := hM.2
  have h3 := (contMDiffAt_iff.1 hg).2
  rw [ModelWithCorners.range_eq_univ] at h1 h2 h3
  refine apply_eq_zero_of_forall_eq h1.hasFDerivAt_of_univ ((h3.contDiffAt
    univ_mem).hasStrictFDerivAt' h2.hasFDerivAt_of_univ (by simp))
    (LinearMap.range_eq_top.2 hM') ?_ hX
  have h4 := continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) p
  have h5 : ∀ᶠ q in 𝓝 p, g q ∈ (extChartAt (𝓡 3) (g p)).source :=
    hg.continuousAt.eventually_mem (extChartAt_source_mem_nhds (g p))
  filter_upwards [h4.eventually (h0.symm ▸ h), h4.eventually (h0.symm ▸ h5)] with b hb hb' hb1
  rw [h0] at hb hb'
  simp only [Function.comp_apply, h0] at hb1 ⊢
  exact hb ((extChartAt (𝓡 3) (g p)).injOn hb' (mem_extChartAt_source (g p)) hb1)

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- If a surface is nearly parallel to the time, then the derivative of the slice `x` of its section
is nearly complex linear. -/
private theorem exists_norm_defect_le_of_slice {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
    {x : Y → ℍ[ℝ]} {t : ℝ} {y : Y} (hv1 : v t y ⬝ᵥ v t y = 1) (hx : x =ᶠ[𝓝 y] σ t)
    (hd : ∀ a, defect e (v t) σ t y a = 0) (h0 : ∃ a, pathDeriv e σ t y a ≠ 0) {w : ℍ[ℝ]}
    (hw : w.re = 0) (hw1 : ‖w‖ ≤ 1 / 200) (hσ : pathDeriv e σ t y (1 + w) = 0) :
    (∃ h, pathDeriv e (fun _ => x) 0 y h ≠ 0) ∧ ∀ h, ∃ h', ‖h'‖ ≤ ‖h‖ ∧
      ‖defect e (v t) (fun _ => x) 0 y h‖ ≤ ‖pathDeriv e (fun _ => x) 0 y h'‖ / 100 := by
  obtain ⟨L, hL⟩ : ∃ L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ], ∀ a, pathDeriv e σ t y a = L a :=
    ⟨(isLinearMap_pathDeriv σ t y).mk' _, fun a => rfl⟩
  have hD (a : ℍ[ℝ]) : pathDeriv e (fun _ => x) 0 y a = L a - a.re • L 1 := by
    have h1 (k : Fin 3) : frameDeriv e k x y = frameDeriv e k (σ t) y := by
      rw [frameDeriv, frameDeriv, hx.mfderiv_eq]
      rfl
    rw [← hL, ← hL]
    simp [pathDeriv, h1]
    abel
  have hw0 : L 1 = -L w := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, ← hL, hσ]
  simp only [defect, hL] at hd h0 ⊢
  simp only [hD]
  refine ⟨?_, fun h => ⟨(200 * ‖h‖) • w, ?_, ?_⟩⟩
  · by_contra! h1
    obtain ⟨a, ha⟩ := h0
    have h2 := h1 w
    rw [hw, zero_smul, sub_zero] at h2
    have h3 := h1 a
    rw [hw0, h2, neg_zero, smul_zero, sub_zero] at h3
    exact ha h3
  · rw [norm_smul, norm_mul, norm_norm, Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_nonneg h]
  · have h1 : L (imQ (v t y) * h) - (imQ (v t y) * h).re • L 1 +
        imQ (v t y) * (L h - h.re • L 1) =
          -((imQ (v t y) * h).re • L 1 + h.re • (imQ (v t y) * L 1)) := by
      rw [mul_sub, mul_smul_comm, eq_neg_of_add_eq_zero_left (hd h)]
      abel
    have h2 (q : ℍ[ℝ]) : |q.re| ≤ ‖q‖ := by
      simpa [Quaternion.inner_def] using abs_real_inner_le_norm (1 : ℍ[ℝ]) q
    have h3 : ‖imQ (v t y)‖ = 1 := norm_imQ hv1
    have h4 := h2 h
    have h5 := h2 (imQ (v t y) * h)
    rw [norm_mul, h3, one_mul] at h5
    rw [h1, norm_neg, map_smul, Quaternion.re_smul, hw, smul_zero, zero_smul, sub_zero, norm_smul,
      norm_mul, norm_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 200), ← norm_neg (L w),
      ← hw0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul, h3, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [norm_nonneg (L 1)]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

include he in
/-- A function that does not change along the traces of a small motion has no derivative in a
direction near that of the time. -/
private theorem exists_pathDeriv_eq_zero {δ : ℝ} {φ : ℝ → Y → Y} (hφ : IsSmallMotion e δ φ)
    (hδ : δ ≤ 1 / 2) {σ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}
    (hσ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => σ q.1 q.2) p)
    (h : ∀ᶠ q : ℝ × Y in 𝓝 p, φ q.1 q.2 = φ p.1 p.2 → σ q.1 q.2 = σ p.1 p.2) :
    ∃ w : ℍ[ℝ], w.re = 0 ∧ ‖w‖ ≤ 2 * δ ∧ pathDeriv e σ p.1 p.2 (1 + w) = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun q : ℝ × Y => φ q.1 q.2) p M :=
    ⟨_, (hφ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ],
      HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => σ q.1 q.2) p L :=
    ⟨_, (hσ.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  -- the derivative of the motion
  set A : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod M
  have h1 (a : ℍ[ℝ]) : ∃ a' : ℍ[ℝ], ‖a' - a‖ ≤ δ * ‖a‖ ∧
      A (tangentVector e p a) = tangentVector e (p.1, φ p.1 p.2) a' := by
    obtain ⟨a', h1, h2⟩ := hφ.exists_mfderiv_apply p.1 p.2 a
    rw [((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) p).prodMk hM).mfderiv] at h2
    exact ⟨a', h1, h2⟩
  have h0 (q : ℝ × Y) : tangentVector e q 0 = 0 := by simp [tangentVector]; rfl
  have hA : Function.Surjective A := by
    refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero A.toLinearMap).2
      fun X hX => ?_)
    obtain ⟨a, rfl⟩ := surjective_tangentVector (he := he) (p := p) X
    obtain ⟨a', h2, h3⟩ := h1 a
    rw [injective_tangentVector he ((h3.symm.trans hX).trans (h0 _).symm), zero_sub, norm_neg] at h2
    have h5 : a = 0 := norm_le_zero_iff.1 (by nlinarith [norm_nonneg a])
    exact h5 ▸ h0 p
  obtain ⟨X, hX⟩ := hA (tangentVector e (p.1, φ p.1 p.2) 1)
  obtain ⟨a, rfl⟩ := surjective_tangentVector (he := he) (p := p) X
  obtain ⟨a', h2, h3⟩ := h1 a
  obtain rfl : a' = 1 := injective_tangentVector he (h3.symm.trans hX)
  have ha : a.re = 1 := congrArg Prod.fst hX
  refine ⟨a - 1, by simp [ha], ?_, ?_⟩
  · rw [norm_sub_rev] at h2
    have h4 : ‖a‖ ≤ 1 + ‖a - 1‖ := by simpa using norm_add_le (1 : ℍ[ℝ]) (a - 1)
    have h5 : 0 < ‖a‖ := norm_pos_iff.2 fun h => by simp [h] at ha
    have h6 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h2) h5
    nlinarith [norm_nonneg (a - 1)]
  · rw [add_sub_cancel]
    refine (pathDeriv_eq_mfderiv (e := e) hL a).trans ?_
    refine mfderiv_eq_zero_of_forall_eq hL hφ.contMDiff.contMDiffAt hM (fun w => ?_) h
      ((congrArg Prod.snd hX).trans (by simp [tangentVector]; rfl))
    obtain ⟨X, hX⟩ := hA (0, w)
    exact ⟨X, congrArg Prod.snd hX⟩

/-- **Slices of surfaces.** Small motions take a surface to one of its slices. Then the derivative
of a slice of its section is nearly complex linear at the zeros. -/
theorem IsMovingSectionAt.exists_norm_defect_le {u : (y : Y) → TangentSpace (𝓡 3) y}
    {v : ℝ → Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e} {k : ι → ℕ} {S : Set (ℝ × Y)}
    {σ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y} (hσ : IsMovingSectionAt he u T k S v σ (t, y))
    (hv1 : v t y ⬝ᵥ v t y = 1) (hy : (t, y) ∈ S) {φ : ℝ → Y → Y} (hφ : IsSmallMotion e (1 / 400) φ)
    (h : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), φ q.1 q.2 = φ t y → q ∈ S) {x : Y → ℍ[ℝ]}
    (hx : x =ᶠ[𝓝 y] σ t) :
    (∃ h, pathDeriv e (fun _ => x) 0 y h ≠ 0) ∧ ∀ h, ∃ h', ‖h'‖ ≤ ‖h‖ ∧
      ‖defect e (v t) (fun _ => x) 0 y h‖ ≤ ‖pathDeriv e (fun _ => x) 0 y h'‖ / 100 := by
  obtain ⟨w, hw, hw1, hw0⟩ := exists_pathDeriv_eq_zero (he := he) hφ (by norm_num)
    hσ.eventually_contMDiffAt.self_of_nhds (by
      filter_upwards [h, hσ.eventually_eq_zero_iff] with q hq hq' h1
      rw [hq'.2 (.inl (hq h1)), hσ.eventually_eq_zero_iff.self_of_nhds.2 (.inl hy)])
  exact exists_norm_defect_le_of_slice hv1 hx (hσ.eventually_defect.self_of_nhds hy)
    (hσ.exists_ne_zero hy) hw (by linarith) hw0

end SeibergWitten.VortexSurface
