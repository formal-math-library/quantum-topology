import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Fields given in tubes

Periodic families of vectors in the coordinates of disjoint tubes, without support outside a
smaller radius, give one field, which is continuous where they are.

## Main results

* `Canon.exists_tubeField`
* `Canon.continuous_tubeField`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {ι : Type*} {σ : ι → ℝ × ℂ → M} {v : ι → ℝ × ℂ → ℝ × ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A periodic map has periodic differentials. -/
theorem mfderiv_apply_add_intCast {f : ℝ × ℂ → M} (hf : ∀ t z, f (t + 1, z) = f (t, z))
    (hd : MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f) (y : ℝ × ℂ) (k : ℤ) (w : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (y.1 + k, y.2) w : (EuclideanSpace ℝ (Fin 3))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f y w := by
  have hshift : ∀ p : ℝ × ℂ, f (p + ((k : ℝ), 0)) = f p := fun p => by
    simpa [Prod.add_def] using
      ((show Periodic (fun t => f (t, p.2)) 1 from fun t => hf t p.2).int_mul k) p.1
  have h : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun p : ℝ × ℂ => p + ((k : ℝ), 0)) y
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) :=
    ((hasFDerivAt_id y).add_const _).hasMFDerivAt
  have hc := ((hd _).hasMFDerivAt.comp y h).mfderiv
  rw [show f ∘ (fun p : ℝ × ℂ => p + ((k : ℝ), 0)) = f from funext hshift] at hc
  rw [hc, show ((y.1 + k, y.2) : ℝ × ℂ) = y + ((k : ℝ), 0) by simp [Prod.add_def]]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- Periodic families of vectors in disjoint unit tubes give a field, zero off them. -/
theorem exists_tubeField (hσd : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) p)
    (hσp : ∀ i t z, σ i (t + 1, z) = σ i (t, z))
    (hσ : ∀ i j p q, ‖p.2‖ < 1 → ‖q.2‖ < 1 → σ i p = σ j q →
      i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hvp : ∀ i t z, v i (t + 1, z) = v i (t, z)) :
    ∃ X : ∀ q : M, TangentSpace (𝓡 3) q,
      (∀ i y, ‖y.2‖ < 1 → (X (σ i y) : (EuclideanSpace ℝ (Fin 3))) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
          (σ i) y (v i y)) ∧
      ∀ q, (∀ i y, ‖y.2‖ < 1 → σ i y ≠ q) → X q = 0 := by
  classical
  refine ⟨fun q => if h : ∃ p : ι × ℝ × ℂ, ‖p.2.2‖ < 1 ∧ σ p.1 p.2 = q then
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ h.choose.1) h.choose.2 (v h.choose.1 h.choose.2) :
        (EuclideanSpace ℝ (Fin 3)))
    else (0 : (EuclideanSpace ℝ (Fin 3))), fun i y hy => ?_, fun q hq => dif_neg ?_⟩
  · have h : ∃ p : ι × ℝ × ℂ, ‖p.2.2‖ < 1 ∧ σ p.1 p.2 = σ i y := ⟨(i, y), hy, rfl⟩
    refine (dif_pos h).trans ?_
    obtain ⟨hp, he⟩ := h.choose_spec
    set p := h.choose
    obtain ⟨hi, hz, k, hk⟩ := hσ _ _ _ _ hy hp he.symm
    rw [← hi, show p.2 = (y.1 + k, y.2) from Prod.ext hk hz]
    have hvk : v i (y.1 + k, y.2) = v i y := by
      simpa using ((show Periodic (fun t => v i (t, y.2)) 1 from
        fun t => hvp i t y.2).int_mul k) y.1
    rw [hvk]
    exact mfderiv_apply_add_intCast (hσp i)
      (fun p => (hσd i p).contMDiffAt.mdifferentiableAt (by simp)) y k _
  · rintro ⟨p, hp, e⟩
    exact hq _ _ hp e

/-- Such a field is continuous on a set where the vectors are, if they vanish from a radius
inside the unit tubes. -/
theorem continuous_tubeField [T2Space M] [Finite ι]
    (hσd : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) p)
    (hσp : ∀ i t z, σ i (t + 1, z) = σ i (t, z)) {X : ∀ q : M, TangentSpace (𝓡 3) q}
    (hX : ∀ i y, ‖y.2‖ < 1 → (X (σ i y) : (EuclideanSpace ℝ (Fin 3))) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
        (σ i) y (v i y))
    (hX0 : ∀ q, (∀ i y, ‖y.2‖ < 1 → σ i y ≠ q) → X q = 0) {r : ℝ} (hr : r < 1)
    (hv0 : ∀ i y, r < ‖y.2‖ → v i y = 0) {A : Set M}
    (hv : ∀ i y, ‖y.2‖ < 1 → σ i y ∈ A → ContinuousWithinAt (v i) (σ i ⁻¹' A) y) :
    Continuous fun q : A => (⟨q, X q⟩ : TangentBundle (𝓡 3) M) := by
  suffices h : ∀ q ∈ A,
      ContinuousWithinAt (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) M)) A q from
    continuousOn_iff_continuous_domRestrict.1 h
  intro q hq
  have hσc : ∀ i, Continuous (σ i) := fun i =>
    continuous_iff_continuousAt.2 fun p => (hσd i p).contMDiffAt.continuousAt
  by_cases hin : ∃ i y, ‖y.2‖ < 1 ∧ σ i y = q
  · obtain ⟨i, y, hy, rfl⟩ := hin
    obtain ⟨Φ, hy₀, hΦ⟩ := hσd i y
    have htgt : σ i y ∈ Φ.target := hΦ hy₀ ▸ Φ.map_source hy₀
    have hinv : ∀ x ∈ Φ.target, σ i (Φ.symm x) = x := fun x hx =>
      (hΦ (Φ.symm.map_source hx)).trans (Φ.right_inv hx)
    have hsymm : ContinuousAt Φ.symm (σ i y) :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds htgt)).continuousAt
    have hy' : Φ.symm (σ i y) = y := by rw [hΦ hy₀]; exact Φ.left_inv hy₀
    have hlim : Tendsto Φ.symm (𝓝[A] σ i y) (𝓝[σ i ⁻¹' A] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa only [hy'] using hsymm.tendsto.mono_left (nhdsWithin_le_nhds (s := A))
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Φ.open_target.mem_nhds htgt)] with x hx hxt
        rwa [mem_preimage, hinv x hxt]
    have hT : Continuous (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i)) :=
      (show ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) 1 (σ i) from
        fun p => (hσd i p).contMDiffAt.of_le (by simp)).continuous_tangentMap le_rfl
    have hvec : ContinuousWithinAt (fun x => (Φ.symm x, v i (Φ.symm x))) A (σ i y) := by
      refine (hsymm.continuousWithinAt).prodMk ?_
      show Tendsto (fun x => v i (Φ.symm x)) (𝓝[A] σ i y) (𝓝 (v i (Φ.symm (σ i y))))
      rw [hy']
      exact (hv i y hy hq).tendsto.comp hlim
    refine ((hT.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous
      ).continuousAt.comp_continuousWithinAt hvec).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Φ.open_target.mem_nhds htgt),
        nhdsWithin_le_nhds (hsymm.eventually ((isOpen_lt continuous_snd.norm continuous_const
          ).mem_nhds (show ‖(Φ.symm (σ i y)).2‖ < 1 by rwa [hy'])))] with x hx hx1
      refine Bundle.TotalSpace.ext (hinv x hx).symm (heq_of_eq ?_)
      show (X x : (EuclideanSpace ℝ (Fin 3))) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (Φ.symm x)
          (v i (Φ.symm x))
      have hcast : ∀ x', x' = x → (X x' : (EuclideanSpace ℝ (Fin 3))) =
          (X x : (EuclideanSpace ℝ (Fin 3))) := fun _ h => h ▸ rfl
      rw [← hX i _ hx1, hcast _ (hinv x hx)]
    · refine Bundle.TotalSpace.ext (congrArg (σ i) hy').symm (heq_of_eq ?_)
      show (X (σ i y) : (EuclideanSpace ℝ (Fin 3))) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i)
          (Φ.symm (σ i y))
        (v i (Φ.symm (σ i y)))
      rw [hy', hX i y hy]
  · push Not at hin
    have hK : IsClosed (⋃ i, σ i '' {y | ‖y.2‖ ≤ r}) := isClosed_iUnion_of_finite fun i => by
      refine IsCompact.isClosed ?_
      have : σ i '' {y | ‖y.2‖ ≤ r} = σ i '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) r) := by
        refine Subset.antisymm ?_ (image_mono fun y hy => by simpa using hy.2)
        rintro _ ⟨⟨t, z⟩, hz, rfl⟩
        refine ⟨(Int.fract t, z), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by simpa using hz⟩,
          ?_⟩
        have hper : Periodic (fun t => σ i (t, z)) 1 := fun t => hσp i t z
        simpa [Int.self_sub_floor] using hper.sub_int_mul_eq ⌊t⌋ (x := t)
      rw [this]
      exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image (hσc i)
    have hout : q ∉ ⋃ i, σ i '' {y | ‖y.2‖ ≤ r} := fun h => by
      obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 h
      exact hin i y (lt_of_le_of_lt hy hr) e
    have hzero : ∀ x ∉ ⋃ i, σ i '' {y | ‖y.2‖ ≤ r}, X x = 0 := fun x hx => by
      by_cases h : ∃ i y, ‖y.2‖ < 1 ∧ σ i y = x
      · obtain ⟨i, y, hy, rfl⟩ := h
        have h' := hX i y hy
        rw [hv0 i y (not_le.1 fun h => hx (mem_iUnion.2 ⟨i, y, h, rfl⟩))] at h'
        exact h'.trans (map_zero _)
      · push Not at h
        exact hX0 x h
    refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _) (IB := 𝓡 3) (n := 0)
      ).continuous.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hout)] with x hx
      simp [Bundle.zeroSection, hzero x hx]
    · simp [Bundle.zeroSection, hzero q hout]

end Canon

end
