/-
Flows along which given functions rise.
-/
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.FurtherTheorems.FibredClass.TangentFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flows along which given functions rise

Let finitely many smooth functions `f i` on a compact manifold with boundary be given and closed
sets `K i` of interior points. If at each point `x` some tangent vector has positive derivative of
all `f i` with `x ∈ K i`, then there is a smooth flow along whose orbits each `f i` increases, for
short times, from the points of `K i`.

## Main results

* `Manifold.exists_field_mfderiv_pos`: the vector field.
* `Manifold.exists_flow_strictMonoOn`: its flow.
* `Manifold.exists_rising_flow`: the flow for two functions that vanish on the given sets.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {ι : Type*} [Finite ι] {f : ι → M → ℝ} {K : ι → Set M}

/-- A smooth field, zero at the boundary, along which each function rises at the points of a
closed set. -/
theorem exists_field_mfderiv_pos (hf : ∀ i, ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ (f i))
    (hK : ∀ i, IsClosed (K i)) (hKi : ∀ i, ∀ x ∈ K i, (𝓡∂ n).IsInteriorPoint x)
    (h : ∀ x, ∃ v : TangentSpace (𝓡∂ n) x, ∀ i, x ∈ K i → (0 : ℝ) < mfderiv (𝓡∂ n) 𝓘(ℝ) (f i) x v) :
    ∃ V : ∀ x : M, TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ n) M)) ∧
      (∀ x, (𝓡∂ n).IsBoundaryPoint x → V x = 0) ∧
      ∀ i, ∀ x ∈ K i, (0 : ℝ) < mfderiv (𝓡∂ n) 𝓘(ℝ) (f i) x (V x) := by
  let t : ∀ x : M, Set (TangentSpace (𝓡∂ n) x) := fun x =>
    {v | ((𝓡∂ n).IsBoundaryPoint x → v = 0) ∧
      ∀ i, x ∈ K i → (0 : ℝ) < mfderiv (𝓡∂ n) 𝓘(ℝ) (f i) x v}
  have ht : ∀ x, Convex ℝ (t x) := fun x => by
    rintro v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ a b ha hb hab
    exact ⟨fun hx => by rw [hv hx, hw hx, smul_zero, smul_zero, add_zero], fun i hi =>
      (convex_Ioi (0 : ℝ)).linear_preimage
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ) (f i) x).toLinearMap
        (hv' i hi) (hw' i hi) ha hb hab⟩
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : ∀ x : M, TangentSpace (𝓡∂ n) x,
      ContMDiffOn (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle (𝓡∂ n) M)) U ∧
        ∀ y ∈ U, s y ∈ t y := fun x₀ => by
    by_cases hx : (𝓡∂ n).IsInteriorPoint x₀
    swap
    · refine ⟨(⋃ i, K i)ᶜ, (isClosed_iUnion_of_finite hK).isOpen_compl.mem_nhds fun h => ?_,
        fun _ => 0, (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ n) : M → Type _)).contMDiffOn,
        fun x hx => ⟨fun _ => rfl, fun i hi => absurd (mem_iUnion_of_mem i hi) hx⟩⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hx (hKi i x₀ hi)
    · obtain ⟨v, hv⟩ := h x₀
      obtain ⟨W, hW, hw⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡∂ n)
        (EuclideanSpace ℝ (Fin n)) v
      have hmem : ∀ᶠ y in 𝓝 x₀, FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v y ∈ t y := by
        refine (((𝓡∂ n).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).eventually_mem hx).and
          (eventually_all.2 fun i => ?_) |>.mono fun y hy => ⟨fun h => absurd hy.1
            (((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint y).not.2 (not_not.2 h)), hy.2⟩
        by_cases hi : x₀ ∈ K i
        · have hc := (contMDiffAt_mfderiv_apply (hf i x₀)
            (hw.contMDiffAt hW)).continuousAt
          refine (hc.eventually (lt_mem_nhds ?_)).mono fun y hy _ => hy
          show (0 : ℝ) < mfderiv (𝓡∂ n) 𝓘(ℝ) (f i) x₀ (FiberBundle.extend _ v x₀)
          rw [FiberBundle.extend_apply_self]
          exact hv i hi
        · exact ((hK i).isOpen_compl.eventually_mem hi).mono fun y hy h => absurd h hy
      exact ⟨_, inter_mem hmem hW, _, hw.mono inter_subset_right, fun y hy => hy.1⟩
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := 𝓡∂ n) (n := (⊤ : ℕ∞))
    (F_fiber := EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n) : M → Type _) t ht hloc
  exact ⟨V, V.contMDiff, fun x => (hV x).1, fun i x => (hV x).2 i⟩

/-- **A flow along which given functions rise**, for short times, from the points of given closed
sets of interior points. -/
theorem exists_flow_strictMonoOn (hf : ∀ i, ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ (f i))
    (hK : ∀ i, IsClosed (K i)) (hKi : ∀ i, ∀ x ∈ K i, (𝓡∂ n).IsInteriorPoint x)
    (h : ∀ x, ∃ v : TangentSpace (𝓡∂ n) x, ∀ i, x ∈ K i → (0 : ℝ) < mfderiv (𝓡∂ n) 𝓘(ℝ) (f i) x v) :
    ∃ φ : ℝ → M → M, ContMDiff (𝓘(ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun p : ℝ × M => φ p.1 p.2) ∧
      (∀ x, φ 0 x = x) ∧ (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
      ∃ ε > 0, ∀ i, ∀ x ∈ K i, StrictMonoOn (fun s => f i (φ s x)) (Icc (-ε) ε) ∧
        0 < deriv (fun s => f i (φ s x)) 0 := by
  obtain ⟨V, hV, hVb, hVp⟩ := exists_field_mfderiv_pos hf hK hKi h
  obtain ⟨φ, hφ, hφ0, hφV, hφadd⟩ :=
    FurtherTheorems.FibredClass.exists_contMDiff_flow_of_tangent hV fun x hx => by
      rw [hVb x hx]
      rfl
  let g : ι → M → ℝ := fun i x => mfderiv (𝓡∂ n) 𝓘(ℝ) (f i) x (V x)
  have hg : ∀ i, Continuous (g i) := fun i => continuous_iff_continuousAt.2 fun x =>
    (contMDiffAt_mfderiv_apply (hf i x) (hV x)).continuousAt
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, ∀ x ∈ K i, 0 < g i (φ s x) :=
    eventually_all.2 fun i => (hK i).isCompact.eventually_forall_of_forall_eventually fun x hx =>
      ((hg i).comp hφ.continuous).continuousAt.eventually (lt_mem_nhds (by
        simpa [hφ0] using hVp i x hx))
  obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨φ, hφ, hφ0, hφadd, ε / 2, half_pos hε, fun i x hx => ?_⟩
  have hd : ∀ s, HasDerivAt (fun s => f i (φ s x)) (g i (φ s x)) s := fun s => by
    let L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡∂ n) 𝓘(ℝ) (f i) (φ s x)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (φ s x)))
    have h1 : HasFDerivAt (fun s => f i (φ s x)) L s :=
      (((hf i (φ s x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s (hφV x s)).hasFDerivAt
    have h2 : L 1 = g i (φ s x) :=
      congrArg (mfderiv (𝓡∂ n) 𝓘(ℝ) (f i) (φ s x)) (one_smul ℝ (V (φ s x)))
    exact h2 ▸ h1.hasDerivAt
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_, ?_⟩ <;>
    rw [(hd _).deriv] <;> refine hev ?_ i x hx
  swap
  · simpa
  rw [interior_Icc] at hs
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- **A flow through two zero sets**: from given compact sets of interior points, where the
functions `f` and `τ` vanish, both become positive along the flow and negative against it. -/
theorem exists_rising_flow {f τ : M → ℝ} (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f)
    (hτ : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ τ) {K₁ K₂ : Set M} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hf0 : ∀ p ∈ K₁, f p = 0 ∧ (𝓡∂ n).IsInteriorPoint p)
    (hτ0 : ∀ p ∈ K₂, τ p = 0 ∧ (𝓡∂ n).IsInteriorPoint p)
    (h : ∀ p, ∃ v : TangentSpace (𝓡∂ n) p, (p ∈ K₁ → (0 : ℝ) < mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f p v) ∧
      (p ∈ K₂ → (0 : ℝ) < mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) τ p v)) :
    ∃ (φ : ℝ → M → M) (ε : ℝ), 0 < ε ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun q : ℝ × M => φ q.1 q.2) ∧
      (∀ p, φ 0 p = p) ∧ (∀ s t p, φ (s + t) p = φ s (φ t p)) ∧
      (∀ p ∈ K₁, ∀ s ∈ Ioo 0 ε, 0 < f (φ s p) ∧ f (φ (-s) p) < 0) ∧
      (∀ p ∈ K₂, ∀ s ∈ Ioo 0 ε, 0 < τ (φ s p) ∧ τ (φ (-s) p) < 0) ∧
      (∀ p ∈ K₁, 0 < deriv (fun s => f (φ s p)) 0) ∧
      ∀ p ∈ K₂, 0 < deriv (fun s => τ (φ s p)) 0 := by
  obtain ⟨φ, hφ, hφ0, hφadd, ε, hε, H⟩ := exists_flow_strictMonoOn
    (f := fun b : Bool => cond b f τ) (K := fun b : Bool => cond b K₁ K₂)
    (Bool.forall_bool.2 ⟨hτ, hf⟩) (Bool.forall_bool.2 ⟨h₂.isClosed, h₁.isClosed⟩)
    (Bool.forall_bool.2 ⟨fun x hx => (hτ0 x hx).2, fun x hx => (hf0 x hx).2⟩)
    fun x => (h x).imp fun v hv => Bool.forall_bool.2 ⟨hv.2, hv.1⟩
  have key : ∀ b : Bool, ∀ p ∈ cond b K₁ K₂, (cond b f τ) p = 0 → ∀ s ∈ Ioo 0 ε,
      0 < (cond b f τ) (φ s p) ∧ (cond b f τ) (φ (-s) p) < 0 := fun b p hp h0 s hs => by
    have m0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
    have h1 := (H b p hp).1 m0 ⟨by linarith [hs.1], hs.2.le⟩ hs.1
    have h2 := (H b p hp).1 ⟨by linarith [hs.2], by linarith [hs.1]⟩ m0 (neg_lt_zero.2 hs.1)
    simp only [hφ0, h0] at h1 h2
    exact ⟨h1, h2⟩
  exact ⟨φ, ε, hε, hφ, hφ0, hφadd, fun p hp => key true p hp (hf0 p hp).1,
    fun p hp => key false p hp (hτ0 p hp).1, fun p hp => (H true p hp).2,
    fun p hp => (H false p hp).2⟩

end Manifold
