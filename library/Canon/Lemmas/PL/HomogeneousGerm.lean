/-
Piecewise-linear maps are homogeneous close to a point.
-/
import Canon.PL.Groupoid
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Piecewise-linear maps close to a point

Close to a point of its domain a piecewise-linear map is affine on every segment which begins at the
point: it is determined by its values on a small sphere.

## Main results

* `PL.IsAffineSelectionAt.exists_homogeneous`.
-/

open Set Filter Topology

namespace PL

/-- **Piecewise-linear maps are locally homogeneous.**  A continuous selection among finitely many
affine maps on a convex set is, close to a point, affine on the segments which begin there. -/
theorem IsAffineSelectionAt.exists_homogeneous {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {P : Set V}
    (hP : Convex ℝ P) {f : P → W} {p : P} (hf : ∀ᶠ q in 𝓝 p, ContinuousAt f q)
    (ha : IsAffineSelectionAt (Subtype.val : P → V) f p) :
    ∃ r > 0, ∀ q : P, dist q p < r → ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q' : P,
      (q' : V) = p + t • ((q : V) - p) → f q' = f p + t • (f q - f p) := by
  obtain ⟨u, hu, A, hA⟩ := ha
  have h1 : ∀ᶠ q : P in 𝓝 p, ∀ a ∈ A, a p ≠ f p → a q ≠ f q := by
    refine (eventually_all_finset A).2 fun a _ => ?_
    by_cases h : a p = f p
    · exact Eventually.of_forall fun q hq => absurd h hq
    · have h2 : ContinuousAt (fun q : P => a q - f q) p :=
        (a.continuous_of_finiteDimensional.comp continuous_subtype_val).continuousAt.sub
          hf.self_of_nhds
      exact (h2.eventually_ne (sub_ne_zero.2 h)).mono fun q hq _ => sub_ne_zero.1 hq
  have h3 : ∀ᶠ q : P in 𝓝 p, ContinuousAt f q ∧ ∃ a ∈ A, a p = f p ∧ f q = a q := by
    filter_upwards [hf, h1, hu] with q hq hq' hqu
    obtain ⟨a, haA, hqa⟩ := hA q hqu
    exact ⟨hq, a, haA, by_contra fun h => hq' a haA h hqa.symm, hqa⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨r, hr, fun q hq t ht q' hq' => ?_⟩
  -- the segment from `p` to `q`
  let c : Ioc (0 : ℝ) 1 → P := fun s => ⟨p + (s : ℝ) • ((q : V) - p),
    hP.add_smul_sub_mem p.2 q.2 ⟨s.2.1.le, s.2.2⟩⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hcr : ∀ s, dist (c s) p < r := fun s => by
    refine lt_of_le_of_lt ?_ hq
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg s.2.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) s.2.2
  let φ : Ioc (0 : ℝ) 1 → W := fun s => (s : ℝ)⁻¹ • (f (c s) - f p)
  have hφ : Continuous φ := by
    refine Continuous.smul (continuous_subtype_val.inv₀ fun s => s.2.1.ne') ?_
    refine Continuous.sub ?_ continuous_const
    exact continuous_iff_continuousAt.2 fun s => (hball (hcr s)).1.comp hc.continuousAt
  have hT : ((fun a : V →ᵃ[ℝ] W => a.linear ((q : V) - p)) '' A).Finite := A.finite_toSet.image _
  have hm : MapsTo φ univ ((fun a : V →ᵃ[ℝ] W => a.linear ((q : V) - p)) '' A) := fun s _ => by
    obtain ⟨-, a, haA, hap, has⟩ := hball (hcr s)
    refine ⟨a, haA, ?_⟩
    have h4 : a (c s) = a p + (s : ℝ) • a.linear ((q : V) - p) := by
      have h := a.map_vadd (p : V) ((s : ℝ) • ((q : V) - p))
      rw [vadd_eq_add, vadd_eq_add, map_smul] at h
      rw [add_comm, ← h, add_comm]
    show a.linear ((q : V) - p) = (s : ℝ)⁻¹ • (f (c s) - f p)
    rw [has, h4, hap, add_sub_cancel_left, inv_smul_smul₀ s.2.1.ne']
  have h1' : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioc
  have h5 := isPreconnected_univ.constant_of_mapsTo hT.isDiscrete hφ.continuousOn hm
    (mem_univ ⟨t, ht⟩) (mem_univ ⟨1, h1'⟩)
  have h6 : c ⟨t, ht⟩ = q' := Subtype.ext hq'.symm
  have h7 : c ⟨1, h1'⟩ = q := Subtype.ext (by simp [c])
  have h8 : t⁻¹ • (f q' - f p) = f q - f p := by
    have h9 : t⁻¹ • (f (c ⟨t, ht⟩) - f p) = (1 : ℝ)⁻¹ • (f (c ⟨1, h1'⟩) - f p) := h5
    rwa [h6, h7, inv_one, one_smul] at h9
  rw [← h8, smul_inv_smul₀ ht.1.ne', add_sub_cancel]

end PL
