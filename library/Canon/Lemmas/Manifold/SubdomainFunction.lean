/-
A subdomain of a manifold is cut out by a function with a regular zero level.
-/
import Canon.Lemmas.Manifold.Subdomain
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Functions of subdomains

A closed subset of a manifold which charts flatten at its frontier is the set where some smooth
function is nonnegative, and the differential of the function is not zero where it vanishes.  The
function is a sum of first coordinates of the charts with a partition of unity.

## Main results

* `Manifold.exists_function_of_subdomainChart`: the function.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {K : Set M}

omit [IsManifold (𝓡 n) ∞ M] in
/-- In a flattening chart the first coordinate cuts out the subdomain, and it grows at unit speed
along some differentiable curve through each of its zeros. -/
theorem SubdomainChart.exists_curve (c : SubdomainChart n K) {y : M} (hy : y ∈ c.toFlat.source)
    (h0 : c.toFlat y 0 = 0) :
    ∃ γ : ℝ → M, γ 0 = y ∧ MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), c.toFlat (γ t) 0 = t := by
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun t => c.toFlat y + t • EuclideanSpace.single 0 1
  have hv : ContDiff ℝ ∞ v := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hv0 : v 0 = c.toFlat y := by simp [v]
  have hmem : c.toFlat.target ∈ 𝓝 (v 0) :=
    c.toFlat.open_target.mem_nhds (hv0 ▸ c.toFlat.map_source hy)
  refine ⟨fun t => c.toFlat.symm (v t), by simp only [hv0, c.toFlat.left_inv hy], ?_, ?_⟩
  · exact MDifferentiableAt.comp 0 ((c.contMDiffOn_symm.contMDiffAt hmem).mdifferentiableAt
      (by simp)) (hv.contMDiff.mdifferentiableAt (by simp))
  · filter_upwards [hv.continuous.continuousAt.eventually hmem] with t ht
    rw [c.toFlat.right_inv ht]
    simp [v, h0]

/-- **A subdomain is cut out by a function** of which zero is a regular value. -/
theorem exists_function_of_subdomainChart [T2Space M] [SigmaCompactSpace M] (hK : IsClosed K)
    (hc : ∀ x ∈ frontier K, ∃ c : SubdomainChart n K, x ∈ c.toFlat.source) :
    ∃ H : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ H ∧ (∀ x, x ∈ K ↔ 0 ≤ H x) ∧
      ∀ x, H x = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) H x ≠ 0 := by
  have hloc : ∀ x : M, ∃ (U : Set M) (f : M → ℝ), IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f y) ∧ (∀ y ∈ U, y ∈ K ↔ 0 ≤ f y) ∧
      ∀ y ∈ U, f y = 0 → ∃ γ : ℝ → M, γ 0 = y ∧ MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = t := by
    intro x
    by_cases hx : x ∈ frontier K
    · obtain ⟨c, hcx⟩ := hc x hx
      refine ⟨c.toFlat.source, fun y => c.toFlat y 0, c.toFlat.open_source, hcx, fun y hy => ?_,
        c.mem_iff, fun y hy h0 => c.exists_curve hy h0⟩
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff.contMDiff.contMDiffAt.comp y
        (c.contMDiffOn.contMDiffAt (c.toFlat.open_source.mem_nhds hy))
    · by_cases hxK : x ∈ K
      · refine ⟨interior K, fun _ => 1, isOpen_interior, ?_, fun _ _ => contMDiffAt_const,
          fun y hy => iff_of_true (interior_subset hy) zero_le_one, fun _ _ h => absurd h one_ne_zero⟩
        by_contra h
        exact hx (hK.frontier_eq ▸ ⟨hxK, h⟩)
      · exact ⟨Kᶜ, fun _ => -1, hK.isOpen_compl, hxK, fun _ _ => contMDiffAt_const,
          fun y hy => iff_of_false hy (by norm_num), fun _ _ h => absurd h (by norm_num)⟩
  choose U f hU hxU hfs hfK hfγ using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ U hU
    fun x _ => mem_iUnion_of_mem x (hxU x)
  have hρU : ∀ {i y}, ρ i y ≠ 0 → y ∈ U i := fun h => hρ _ (subset_tsupport _ h)
  let H : M → ℝ := fun x => ∑ᶠ i, ρ i x • f i x
  have hfin : ∀ x, (Function.support fun i => ρ i x • f i x).Finite := fun x =>
    (ρ.locallyFinite.point_finite x).subset fun i h => left_ne_zero_of_smul h
  have hpos : ∀ x ∈ K, ∀ i, 0 ≤ ρ i x • f i x := fun x hx i => by
    rcases eq_or_ne (ρ i x) 0 with h | h
    · simp [h]
    · exact mul_nonneg (ρ.nonneg i x) ((hfK i x (hρU h)).1 hx)
  have hle : ∀ x ∈ K, ∀ i, ρ i x • f i x ≤ H x := fun x hx i =>
    single_le_finsum i (hfin x) (hpos x hx)
  have hH : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ H :=
    ρ.contMDiff_finsum_smul fun i x hx => hfs i x (hρ i hx)
  have hHK : ∀ x, 0 ≤ H x → x ∈ K := fun x h => by
    by_contra hx
    exact not_lt_of_ge h (ρ.finsum_smul_mem_convex (t := Iio (0 : ℝ)) (mem_univ x)
      (fun i hi => lt_of_not_ge fun h' => hx ((hfK i x (hρU hi)).2 h')) (convex_Iio 0))
  refine ⟨H, hH, fun x => ⟨fun hx => finsum_nonneg (hpos x hx), hHK x⟩, fun x hx hd => ?_⟩
  have hxK := hHK x hx.ge
  obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
  have hfx : f i x = 0 := by
    have h := le_antisymm ((hle x hxK i).trans hx.le) (hpos x hxK i)
    exact (smul_eq_zero.1 h).resolve_left hi.ne'
  obtain ⟨γ, rfl, hγ, hγf⟩ := hfγ i x (hρU hi.ne') hfx
  have hder : HasDerivAt (fun t => H (γ t)) 0 0 := by
    have h := ((hH _).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hγ.hasMFDerivAt
    rw [hd, ContinuousLinearMap.zero_comp] at h
    have h' : HasFDerivAt (fun t => H (γ t)) (0 : ℝ →L[ℝ] ℝ) 0 := h.hasFDerivAt
    simpa using h'.hasDerivAt
  have h1 : Tendsto (fun t => t⁻¹ • (H (γ (0 + t)) - H (γ 0))) (𝓝[>] 0) (𝓝 0) :=
    (hasDerivAt_iff_tendsto_slope_zero.1 hder).mono_left (nhdsGT_le_nhdsNE 0)
  have h2 : Tendsto (fun t => ρ i (γ t)) (𝓝[>] 0) (𝓝 (ρ i (γ 0))) :=
    (((ρ i).contMDiff.continuous.continuousAt.comp hγ.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  refine not_lt_of_ge (le_of_tendsto_of_tendsto h2 h1 ?_) hi
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hγf, nhdsWithin_le_nhds
    (hγ.continuousAt.eventually ((hU i).mem_nhds (hρU hi.ne')))] with t ht htf htU
  have ht' : (0 : ℝ) < t := ht
  have h := hle (γ t) ((hfK i _ htU).2 (by rw [htf]; exact ht'.le)) i
  rw [htf, smul_eq_mul] at h
  rw [zero_add, hx, sub_zero, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht']
  exact h

end Manifold

end
