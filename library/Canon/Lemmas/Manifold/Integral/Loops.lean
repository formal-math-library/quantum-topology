/-
Integrals over compact one-manifolds along loops.
-/
import Canon.Lemmas.Manifold.Integral.RealLine
import Canon.Lemmas.Manifold.Integral.SupportParametrization

/-!
# Integrals along loops

## Main result

* `Manifold.integral_eq_sum_loops`: the integral of a one-form over a compact one-manifold is the
  sum of the integrals along loops that run once over the manifold.
-/

open Function MeasureTheory Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]

/-- A curve with the coordinate of `ℝ¹` as its parameter. -/
theorem hasMFDerivAt_comp_coord {γ : ℝ → N} {z : EuclideanSpace ℝ (Fin 1)}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γ (z 0)) :
    HasMFDerivAt (𝓡 1) (𝓡 1) (fun y : EuclideanSpace ℝ (Fin 1) => γ (y 0)) z
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ (z 0)).comp
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) :=
  hγ.hasMFDerivAt.comp (f := fun y : EuclideanSpace ℝ (Fin 1) => y 0) z
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt

variable [IsManifold (𝓡 1) ∞ N] [T2Space N] [CompactSpace N]

/-- **The integral of a one-form** over a compact one-manifold is the sum of the integrals along
loops `γ` of the period `τ` that run once over the manifold.  The function `f k` is the value of the
form on the velocity of `γ k`, with a sign when the loop runs backwards. -/
theorem integral_eq_sum_loops (o : Orientation (𝓡 1) N)
    {α : (q : N) → TangentSpace (𝓡 1) q [⋀^Fin 1]→L[ℝ] ℝ} (hα : ContinuousInCharts (𝓡 1) α) {m : ℕ}
    {γ : Fin m → ℝ → N} {τ : ℝ} (hτ : 0 < τ) (hγ : ∀ k, MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) (γ k))
    (hper : ∀ k, Periodic (γ k) τ) (hrange : ∀ q, ∃ k t, γ k t = q)
    (hinj : ∀ k l t u, γ k t = γ l u → k = l ∧ ∃ n : ℤ, u = t + n * τ) {f : Fin m → ℝ → ℝ}
    (hf : ∀ k, Continuous (f k))
    (hfα : ∀ k t, frameSign (o.toFun (γ k t))
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (γ k) t (1 : ℝ)) *
        α (γ k t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (γ k) t (1 : ℝ)) = f k t) :
    integral (𝓡 1) o α = ∑ k, ∫ t in (0 : ℝ)..τ, f k t := by
  rcases isEmpty_or_nonempty N with hN | hN
  · have hm : IsEmpty (Fin m) := ⟨fun k => hN.false (γ k 0)⟩
    rw [integral, dif_pos finrank_euclideanSpace_fin.symm, finsum_of_isEmpty]
    simp
  -- all loops as one map, on intervals that follow each other
  let g₀ : ℝ → N := fun t => if h : ⌊t / τ⌋₊ < m then γ ⟨⌊t / τ⌋₊, h⟩ t else hN.some
  let g₁ : EuclideanSpace ℝ (Fin 1) → N := fun z => g₀ (z 0)
  let piece : Fin m → Set ℝ := fun k => Ioo (k * τ) ((k + 1 : ℕ) * τ)
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {z | z 0 ∈ ⋃ k, piece k}
  have hfloor (k : Fin m) (t) (ht : t ∈ piece k) : ⌊t / τ⌋₊ = k := by
    refine (Nat.floor_eq_iff (div_nonneg ((mul_nonneg (Nat.cast_nonneg _) hτ.le).trans ht.1.le)
      hτ.le)).2 ⟨(le_div_iff₀ hτ).2 ht.1.le, (div_lt_iff₀ hτ).2 ?_⟩
    exact_mod_cast ht.2
  have hg₀ (k : Fin m) (t) (ht : t ∈ piece k) : g₀ t = γ k t := by
    simp only [g₀, hfloor k t ht, dif_pos k.isLt]
  have hU : MeasurableSet U :=
    lineCoord.measurable (MeasurableSet.iUnion fun k => measurableSet_Ioo)
  have hev : ∀ z ∈ U, ∃ k : Fin m, z 0 ∈ piece k ∧ g₁ =ᶠ[𝓝 z] fun y => γ k (y 0) := by
    intro z hz
    obtain ⟨k, hk'⟩ := mem_iUnion.1 hz
    refine ⟨k, hk', Filter.eventually_of_mem ((isOpen_Ioo.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).mem_nhds hk') fun y hy => ?_⟩
    exact hg₀ k _ hy
  have hgd : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) g₁ z := fun z hz => by
    obtain ⟨k, -, he⟩ := hev z hz
    exact (hasMFDerivAt_comp_coord (hγ k _)).mdifferentiableAt.congr_of_eventuallyEq he
  have hinj : InjOn g₁ U := by
    intro z hz z' hz' e
    obtain ⟨k, hk', -⟩ := hev z hz
    obtain ⟨k', hk'', -⟩ := hev z' hz'
    simp only [g₁, hg₀ k _ hk', hg₀ k' _ hk''] at e
    obtain ⟨rfl, n, hn⟩ := hinj k k' _ _ e
    obtain rfl : n = 0 := by
      by_contra h0
      have h1 : τ ≤ |(n : ℝ) * τ| := by
        rw [abs_mul, abs_of_pos hτ]
        exact le_mul_of_one_le_left hτ.le (by exact_mod_cast Int.one_le_abs h0)
      have hb : |(n : ℝ) * τ| < τ := by
        rw [show (n : ℝ) * τ = z' 0 - z 0 by rw [hn]; ring, abs_lt]
        simp only [piece, mem_Ioo] at hk' hk''
        push_cast at hk' hk''
        constructor <;> linarith
      linarith
    ext i
    rw [Subsingleton.elim i 0]
    simpa using hn.symm
  rw [integral_eq_setIntegral_of_null (𝓡 1) o hα finrank_euclideanSpace_fin.symm lineBasis hU hgd
    hinj fun x => ?_]
  swap
  · refine measure_mono_null (t := extChartAt (𝓡 1) x '' range fun k => γ k 0) ?_
      ((finite_range _).image _ |>.measure_zero _)
    rintro y ⟨hy, -, hy'⟩
    refine ⟨_, ?_, (extChartAt (𝓡 1) x).right_inv hy⟩
    set p := (extChartAt (𝓡 1) x).symm y
    obtain ⟨k, t, ht⟩ := hrange p
    by_contra hne
    have hmod := toIcoMod_mem_Ico hτ ((k : ℝ) * τ) t
    set u := toIcoMod hτ ((k : ℝ) * τ) t
    have hu : γ k u = p := by
      rw [← ht]
      have e := toIcoMod_add_toIcoDiv_zsmul hτ ((k : ℝ) * τ) t
      conv_rhs => rw [← e]
      exact ((hper k).zsmul _ _).symm
    have hlt : (k : ℝ) * τ < u := by
      refine lt_of_le_of_ne hmod.1 fun h => hne ⟨k, ?_⟩
      show γ k 0 = p
      rw [← hu, ← h]
      exact (((hper k).nat_mul_eq k).trans (by simp)).symm
    refine hy' ⟨EuclideanSpace.single 0 u, ?_, ?_⟩
    · simp only [U, mem_ofPred_eq, PiLp.single_apply, if_pos]
      exact mem_iUnion.2 ⟨k, hlt, by push_cast; linarith [hmod.2]⟩
    · show g₀ ((EuclideanSpace.single (0 : Fin 1) u) 0) = p
      rw [PiLp.single_apply, if_pos rfl, hg₀ k u ⟨hlt, by push_cast; linarith [hmod.2]⟩]
      exact hu
  -- on each interval the integrand is that of the loop
  let Φ : ℝ → ℝ := fun t => if h : ⌊t / τ⌋₊ < m then f ⟨_, h⟩ t else 0
  refine (setIntegral_congr_fun hU fun z hz => ?_ :
    _ = ∫ z in U, Φ (z 0) ∂lineBasis.addHaar).trans ?_
  · obtain ⟨k, hk', he⟩ := hev z hz
    have hd (v : EuclideanSpace ℝ (Fin 1)) :
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) g₁ z v =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (γ k) (z 0) (v 0) := by
      rw [he.mfderiv_eq]
      exact congrArg (fun T => T v) (hasMFDerivAt_comp_coord (hγ k (z 0))).mfderiv
    simp only [hd, lineBasis_apply_zero, Φ, hfloor k _ hk', dif_pos k.isLt]
    rw [← hfα k (z 0), show g₁ z = γ k (z 0) from hg₀ k _ hk']
    rfl
  rw [setIntegral_line _ Φ]
  have hint (k : Fin m) : IntegrableOn Φ (piece k) := by
    refine (((hf k).integrableOn_Icc (μ := volume) (a := (k : ℝ) * τ)
      (b := ((k : ℕ) + 1 : ℕ) * τ)).mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp [Φ, hfloor k t ht]
  rw [integral_iUnion_fintype (fun k => measurableSet_Ioo) (fun k l hkl => ?_) hint]
  swap
  · rw [onFun, Set.disjoint_left]
    intro t h1 h2
    exact hkl (Fin.ext ((hfloor k t h1).symm.trans (hfloor l t h2)))
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by push_cast; linarith)]
  have hper' : Periodic (f k) τ := fun t => by
    have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (γ k) t (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (γ k) (t + τ) (1 : ℝ) := by
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + τ) t (ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id t).add_const τ).hasMFDerivAt
      have h3 := ((hγ k (t + τ)).hasMFDerivAt.comp t h2).mfderiv
      rw [show γ k ∘ (fun s => s + τ) = γ k from funext (hper k)] at h3
      exact congrArg (fun T => T (1 : ℝ)) h3
    let G (q : N) (v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
      frameSign (o.toFun q) (fun _ => (v : TangentSpace (𝓡 1) q)) * α q fun _ => v
    have h2 (t) : f k t = G (γ k t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (γ k) t (1 : ℝ)) := (hfα k t).symm
    rw [h2, h2, ← h1, hper]
  have := hper'.intervalIntegral_add_eq ((k : ℝ) * τ) 0
  rw [zero_add] at this
  rw [← this, show ((k : ℕ) + 1 : ℕ) * τ = (k : ℝ) * τ + τ by push_cast; ring]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ, t ≠ (k : ℝ) * τ + τ := by simp [ae_iff]
  filter_upwards [hne] with t ht hmem
  rw [uIoc_of_le (by linarith)] at hmem
  have hp : t ∈ piece k := ⟨hmem.1, by push_cast; linarith [lt_of_le_of_ne hmem.2 ht]⟩
  simp [Φ, hfloor k t hp]

end Manifold
