/-
Framed functions on bordisms over the intervals at which the bordisms are cut.
-/
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Published5.FramedFunction
import Canon.Published5.BordFramedFunction
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Framed functions over the intervals

Over an interval of any direction a bordism is submersed onto the box coordinates from this
direction on, and so onto the last one, the height.  So a function that is the height there has no
critical points there.

## Main results

* `Published5.IsCut.eq_height`: over every interval a function that can be cut is the height.
* `Published5.isRegularPoint_of_eq_height`: a function that is the height over an interval has no
  critical points there.
* `Published5.BordFramedFunction.ofIsCut`: a framed function on the member that can be cut is a
  framed function on the bordism.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open HigherBord HigherTangle

variable {r m d l : ℕ} {k : Fin (d + 1) → ℕ}

/-- Over an interval of the direction `i` the member has a tangent vector with all box coordinates
from this direction on equal to one. -/
theorem exists_mem_verticalPlane (σ : PBordSimplex r m (d + 1) k l) (i : Fin (d + 1))
    (j : Fin (k i + 1)) {x : Total r (d + 1) l} (hx : x ∈ σ.M)
    (hi : x.2.1 i ∈ Icc ((σ.I i).a j x.2.2) ((σ.I i).b j x.2.2)) :
    ∃ w ∈ verticalPlane σ.M x, ∀ i' ≥ i, w (Sum.inr i') = 1 := by
  have hx' : x.toAmbient ∈ Total.toAmbient '' σ.M := ⟨x, hx, rfl⟩
  have h1 := ((isSubmersiveOnAt_iff_map_tangentSpace hx').1
    (σ.cut_submersive i j x hx hi.1 hi.2)).2
  have h2 : ((fun _ => 1, 0) : ({i' : Fin (d + 1) // i ≤ i'} → ℝ) × (Fin (l + 1) → ℝ)) ∈
      Submodule.prod ⊤ (simplexDirection l) := ⟨trivial, Submodule.zero_mem _⟩
  rw [← h1] at h2
  obtain ⟨u, hu, hu'⟩ := h2
  have hu0 : u.2.2 = 0 := congrArg Prod.snd hu'
  refine ⟨euclid r (d + 1) (u.1, u.2.1), ?_, fun i' hi' => ?_⟩
  · rw [mem_verticalPlane_iff, ContinuousLinearEquiv.symm_apply_apply]
    change (u.1, u.2.1, (0 : Fin (l + 1) → ℝ)) ∈ tangentSpace (Total.toAmbient '' σ.M) x.toAmbient
    rwa [← hu0]
  · exact congrFun (congrArg Prod.fst hu') ⟨i', hi'⟩

/-- The tangent vectors of a member at a point are the values of the differential of a local
parametrisation. -/
theorem exists_fderiv_eq_of_mem_verticalPlane (σ : PBordSimplex r m (d + 1) k l)
    {s : ExtSimplex l} {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))}
    (hφ : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))) ∞ φ)
    {x : EuclideanSpace ℝ (Fin m)} (h : ∀ᶠ u in 𝓝 (φ x), u ∈ fibre σ.M s ↔ u ∈ range φ)
    {w : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))}
    (hw : w ∈ verticalPlane σ.M
      (fun i => φ x (Sum.inl i), fun i => φ x (Sum.inr i), s)) :
    ∃ u, fderiv ℝ φ x u = w := by
  have hx : (fun i => φ x (Sum.inl i), fun i => φ x (Sum.inr i), s) ∈ σ.M :=
    h.self_of_nhds.2 (mem_range_self x)
  have hinj : Function.Injective (fderiv ℝ φ x) := by
    have h1 := hφ.isImmersion.injective_mfderiv (by simp) x
    rwa [mfderiv_eq_fderiv] at h1
  suffices h1 : LinearMap.range (fderiv ℝ φ x : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _) =
      verticalPlane σ.M (fun i => φ x (Sum.inl i), fun i => φ x (Sum.inr i), s) by
    rwa [← h1] at hw
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin,
      σ.finrank_verticalPlane hx])
  rintro _ ⟨u, rfl⟩
  have h2 : HasDerivAt (fun t : ℝ => φ (x + t • u)) (fderiv ℝ φ x u) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have h4 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]
      exact (hφ.contMDiff.contDiff.differentiable (by simp) x).hasFDerivAt
    exact h4.comp_hasDerivAt 0 h3
  rw [mem_verticalPlane_iff]
  have hd := (euclid r (d + 1)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h2
  refine mem_tangentSpace_of_hasDerivAt (hd.fst.prodMk (hd.snd.prodMk
    (hasDerivAt_const (0 : ℝ) s.1))) ?_ ?_
  · simp only [Function.comp_apply, zero_smul, add_zero]
    rfl
  · have h5 := h2.continuousAt.tendsto
    rw [zero_smul, add_zero] at h5
    filter_upwards [h5.eventually h] with t ht
    exact ⟨_, ht.2 (mem_range_self _), rfl⟩

variable {σ : PBordSimplex r m (d + 1) k l} {s : ExtSimplex l}

/-- Over the intervals of every direction a function that can be cut there is the height. -/
theorem IsCut.eq_height {f : fibre σ.M s → ℝ} (hf : IsCut σ s f) (i : Fin (d + 1))
    (j : Fin (k i + 1)) (b : fibre σ.M s)
    (hb : b.1 (Sum.inr i) ∈ Icc ((σ.I i).a j s) ((σ.I i).b j s)) : f b = height b.1 := by
  induction i using Fin.lastCases with
  | last =>
    have h := hf.1 b j _ hb
    exact le_antisymm (not_lt.1 fun h' => lt_irrefl _ (h.2.1 h'))
      (not_lt.1 fun h' => lt_irrefl _ (h.1.1 h'))
  | cast i => exact hf.2 b i j hb

/-- A function that is the height over an interval has no critical points there. -/
theorem isRegularPoint_of_eq_height {f : fibre σ.M s → ℝ} {i : Fin (d + 1)} {j : Fin (k i + 1)}
    (hf : ∀ b : fibre σ.M s, b.1 (Sum.inr i) ∈ Icc ((σ.I i).a j s) ((σ.I i).b j s) →
      f b = height b.1) {b : fibre σ.M s}
    (hb : b.1 (Sum.inr i) ∈ Icc ((σ.I i).a j s) ((σ.I i).b j s))
    {v : ℕ → EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))}
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))}
    {G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))}
    (h : IsFramedCoordinateSystem f b v φ G) : IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun 0 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  obtain ⟨b, hbS⟩ := b
  obtain rfl : φ 0 = b := h2
  obtain ⟨w, hw, hw1⟩ := exists_mem_verticalPlane σ i j (x := (_, _, s)) hbS hb
  obtain ⟨u, rfl⟩ := exists_fderiv_eq_of_mem_verticalPlane σ h1 h3 hw
  -- the function and the height along a curve in the direction of this tangent vector
  have hc : HasDerivAt (fun t : ℝ => φ (t • u)) (fderiv ℝ φ 0 u) 0 := by
    have h5 : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    have h6 : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • u) := by
      rw [zero_smul]
      exact (h1.contMDiff.contDiff.differentiable (by simp) 0).hasFDerivAt
    exact h6.comp_hasDerivAt 0 h5
  have hp : ∀ i' ≥ i, HasDerivAt (fun t : ℝ => φ (t • u) (Sum.inr i')) 1 0 := fun i' hi' =>
    hw1 i' hi' ▸ (EuclideanSpace.proj (𝕜 := ℝ)
      (Sum.inr i' : Fin r ⊕ Fin (d + 1))).hasFDerivAt.comp_hasDerivAt 0 hc
  -- on one side the curve stays over the interval
  obtain ⟨T, hT, hT'⟩ : ∃ T : Set ℝ, UniqueDiffWithinAt ℝ T 0 ∧ ∀ᶠ t in 𝓝[T] 0,
      φ (t • u) (Sum.inr i) ∈ Icc ((σ.I i).a j s) ((σ.I i).b j s) := by
    have h5 : ∀ᶠ t : ℝ in 𝓝 0,
        SignType.sign (φ (t • u) (Sum.inr i) - φ 0 (Sum.inr i)) = SignType.sign (t - 0) :=
      eventually_nhdsWithin_sign_eq_of_deriv_pos
        (((hp i le_rfl).sub_const _).deriv.symm ▸ one_pos) (by rw [zero_smul, sub_self])
    have h6 : Tendsto (fun t : ℝ => φ (t • u) (Sum.inr i)) (𝓝 0) (𝓝 (φ 0 (Sum.inr i))) := by
      have h7 := (hp i le_rfl).continuousAt.tendsto
      rwa [zero_smul] at h7
    rcases hb.2.lt_or_eq with h7 | h7
    · refine ⟨Ici 0, uniqueDiffWithinAt_Ici 0, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds h5,
        mem_nhdsWithin_of_mem_nhds (h6.eventually (gt_mem_nhds h7)), self_mem_nhdsWithin]
        with t ht ht' ht0
      rw [sub_zero] at ht
      refine ⟨hb.1.trans (sub_nonneg.1 ?_), ht'.le⟩
      rw [← sign_nonneg_iff, ht, sign_nonneg_iff]
      exact ht0
    · refine ⟨Iic 0, uniqueDiffWithinAt_Iic 0, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds h5, mem_nhdsWithin_of_mem_nhds
        (h6.eventually (lt_mem_nhds (((σ.I i).lt j s).trans_eq h7.symm))), self_mem_nhdsWithin]
        with t ht ht' ht0
      rw [sub_zero] at ht
      refine ⟨ht'.le, (sub_nonpos.1 ?_).trans h7.le⟩
      rw [← sign_nonpos_iff, ht, sign_nonpos_iff]
      exact ht0
  have hG := G.toFun.contMDiff.contDiff.differentiable (by simp) (0 : EuclideanSpace ℝ (Fin m))
  rw [isRegularPoint_iff_fderiv_ne_zero hG]
  intro h0
  have h5 : HasDerivAt (fun t : ℝ => G.toFun (t • u)) 0 0 := by
    have h6 : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    have h7 : HasFDerivAt G.toFun (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ((0 : ℝ) • u) := by
      rw [zero_smul, ← h0]
      exact hG.hasFDerivAt
    exact h7.comp_hasDerivAt 0 h6
  have h6 : ∀ᶠ t in 𝓝[T] (0 : ℝ), φ (t • u) (Sum.inr (Fin.last d)) = G.toFun (t • u) := by
    have h7 := hc.continuousAt.tendsto
    rw [zero_smul] at h7
    filter_upwards [hT', mem_nhdsWithin_of_mem_nhds (h7.eventually h3)] with t ht ht'
    have h8 := ht'.2 (mem_range_self _)
    exact (hf ⟨_, h8⟩ ht).symm.trans (h4 _ h8)
  have h7 := (h5.hasDerivWithinAt (s := T)).congr_of_eventuallyEq h6 (by
    rw [zero_smul]
    exact (hf ⟨_, hbS⟩ hb).symm.trans (h4 _ hbS))
  exact one_ne_zero (hT.eq_deriv _ (hp _ (Fin.le_last i)).hasDerivWithinAt h7)

/-- What lies beyond an end of a bordism lies over the interval there. -/
theorem exists_mem_interval_of_end {b : fibre σ.M s} {i : Fin (d + 1)}
    (hb : b.1 (Sum.inr i) ≤ lowerEnd σ s i ∨ upperEnd σ s i ≤ b.1 (Sum.inr i)) :
    ∃ j, b.1 (Sum.inr i) ∈ Icc ((σ.I i).a j s) ((σ.I i).b j s) := by
  have h := σ.subset_box _ b.2 i
  exact hb.elim (fun hb => ⟨0, h.1.le, hb⟩) fun hb => ⟨Fin.last _, hb, h.2.le⟩

/-- A framed function on the member that can be cut is a framed function on the bordism. -/
def BordFramedFunction.ofIsCut (F : FramedFunctionOn m (fibre σ.M s)) (hF : IsCut σ s F.toFun) :
    BordFramedFunction σ s where
  toFramedFunctionOn := F
  lt_iff_lt b t ht := by
    rcases ht with rfl | rfl
    · exact hF.1 b 0 _ ⟨((σ.I _).lt 0 s).le, le_rfl⟩
    · exact hF.1 b (Fin.last _) _ ⟨le_rfl, ((σ.I _).lt _ s).le⟩
  eq_height b i hb := by
    obtain ⟨j, hj⟩ := exists_mem_interval_of_end (hb.imp Eq.le Eq.ge)
    exact hF.2 b i j hj
  exists_isRegularPoint b i hb := by
    obtain ⟨φ, G, h⟩ := F.exists_framedFunction b
    obtain ⟨j, hj⟩ := exists_mem_interval_of_end hb
    exact ⟨φ, G, h, isRegularPoint_of_eq_height (hF.eq_height i j) hj h⟩

end Published5
