/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.ClosedPositivity.Corners.InwardCone
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Vectors that point out of a set

In coordinates a vector points out of a set near a point if all short steps in about this direction
that end in the set start in its interior.  Such vectors form an open convex cone, which does not
depend on the coordinates.  At a point of a union of convex sets with a common inner point the
direction from this inner point is an example.

## Main definitions

* `Manifold.PointsOut`: the vector points out of the set.
* `Manifold.Admits`: the coordinates admit small steps.

## Main results

* `Manifold.PointsOut.map`: the change of coordinates.
* `Manifold.PointsOut.add`: sums point out as well.
* `Manifold.pointsOut_of_convex`: unions of convex sets.
-/

open Set Filter Topology

namespace Manifold

variable {M : Type*} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {φ : M → E} {B : Set M} {p : M} {v w : E}

/-- In the coordinates `φ` the vector `v` **points out** of the set `B` near `p`: a short step in
about this direction that ends in `B` starts in the interior of `B`. -/
def PointsOut (φ : M → E) (B : Set M) (p : M) (v : E) : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (p, p), ∀ τ ∈ Ioo 0 ε,
    ‖φ q.2 - φ q.1 - τ • v‖ ≤ ε * τ → q.2 ∈ B → q.1 ∈ interior B

/-- Near `p` the coordinates `φ` **admit** small steps in the direction `v`. -/
def Admits (φ : M → E) (p : M) (v : E) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ ε > (0 : ℝ), ∀ᶠ q in 𝓝 p, ∀ τ ∈ Ioo 0 ε, ∃ m ∈ U, φ m = φ q + τ • v

/-- A vector that points out near a point does so near the points around it. -/
theorem PointsOut.eventually (h : PointsOut φ B p v) : ∀ᶠ q in 𝓝 p, PointsOut φ B q v := by
  obtain ⟨ε, hε, h⟩ := h
  have hd : Tendsto (fun q : M => (q, q)) (𝓝 p) (𝓝 (p, p)) :=
    (continuous_id.prodMk continuous_id).tendsto p
  exact (hd.eventually h.eventually_nhds).mono fun q hq => ⟨ε, hε, hq⟩

/-- Near a point off a closed set every vector points out. -/
theorem pointsOut_of_notMem (hB : IsClosed B) (hp : p ∉ B) (v : E) : PointsOut φ B p v :=
  ⟨1, one_pos, ((continuous_snd.tendsto (p, p)).eventually (hB.isOpen_compl.mem_nhds hp)).mono
    fun _ h _ _ _ h' => absurd h' h⟩

/-- Near an inner point every vector points out. -/
theorem pointsOut_of_mem_interior (hp : p ∈ interior B) (v : E) : PointsOut φ B p v :=
  ⟨1, one_pos, ((continuous_fst.tendsto (p, p)).eventually (isOpen_interior.mem_nhds hp)).mono
    fun _ h _ _ _ _ => h⟩

/-- Positive multiples of a vector that points out do so. -/
theorem PointsOut.smul (h : PointsOut φ B p v) {a : ℝ} (ha : 0 < a) : PointsOut φ B p (a • v) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨min (ε * a) (ε / a), lt_min (by positivity) (by positivity),
    h.mono fun q hq τ hτ hv => ?_⟩
  refine hq (τ * a) ⟨mul_pos hτ.1 ha, ?_⟩ ?_
  · exact (lt_div_iff₀ ha).1 (hτ.2.trans_le (min_le_right _ _))
  · rw [mul_smul]
    refine hv.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.1.le).trans_eq ?_)
    ring

/-- **Sums** of vectors that point out do so. -/
theorem PointsOut.add (hv : PointsOut φ B p v) (hw : PointsOut φ B p w) (h : Admits φ p v) :
    PointsOut φ B p (v + w) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hv
  obtain ⟨ε₂, hε₂, h₂⟩ := hw
  rw [nhds_prod_eq] at h₁ h₂
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := Filter.mem_prod_iff.1 (inter_mem h₁ h₂)
  obtain ⟨ε, hε, h⟩ := h (U₁ ∩ U₂) (inter_mem hU₁ hU₂)
  refine ⟨min ε (min ε₁ ε₂), lt_min hε (lt_min hε₁ hε₂), ?_⟩
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (inter_mem hU₁ h) hU₂] with q hq τ hτ hvw hqB
  obtain ⟨m, hm, hm'⟩ := hq.1.2 τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
  have hτ₁ : τ ∈ Ioo 0 ε₁ := ⟨hτ.1, hτ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hτ₂ : τ ∈ Ioo 0 ε₂ := ⟨hτ.1, hτ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hmB : m ∈ interior B := by
    refine (hU (mk_mem_prod hm.1 hq.2)).2 τ hτ₂ ?_ hqB
    have : φ q.2 - φ m - τ • w = φ q.2 - φ q.1 - τ • (v + w) := by
      rw [hm', smul_add]
      abel
    rw [this]
    exact hvw.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      hτ.1.le)
  refine (hU (mk_mem_prod hq.1.1 hm.2)).1 τ hτ₁ ?_ (interior_subset hmB)
  rw [hm', add_sub_cancel_left, sub_self, norm_zero]
  exact mul_nonneg hε₁.le hτ.1.le

/-- **Change of coordinates.**  A vector that points out does so in other coordinates, which are
smooth functions of the first ones with injective derivative. -/
theorem PointsOut.map [FiniteDimensional ℝ E] {φ' : M → E'} {F : E → E'} {s : Set E}
    (h : PointsOut φ B p v) {y : E} (hy : φ p = y) (hs : Convex ℝ s)
    (hu : UniqueDiffWithinAt ℝ s y) (hF : ContDiffWithinAt ℝ 1 F s y)
    (hi : Function.Injective (fderivWithin ℝ F s y)) (hφ : ContinuousAt φ p)
    (hφs : ∀ᶠ q in 𝓝 p, φ q ∈ s ∧ φ' q = F (φ q)) :
    PointsOut φ' B p (fderivWithin ℝ F s y v) := by
  subst hy
  obtain ⟨ε, hε, h⟩ := h
  set A := fderivWithin ℝ F s (φ p) with hA'
  obtain ⟨c, hc, hA⟩ : ∃ c > (0 : ℝ), ∀ u, c * ‖u‖ ≤ ‖A u‖ := by
    obtain ⟨C, hC, h⟩ := (A : E →ₗ[ℝ] E').injective_iff_antilipschitz.1 hi
    have hC' : (0 : ℝ) < C := hC
    refine ⟨(C : ℝ)⁻¹, inv_pos.2 hC', fun u => ?_⟩
    rw [inv_mul_le_iff₀ hC']
    simpa using h.le_mul_norm_sub (x := u) (y := 0)
  have hv : 0 < ‖v‖ + 1 := by positivity
  set η := min (c / 2) (ε * c / (4 * (‖v‖ + 1))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hest : ∀ᶠ q in 𝓝 (p, p), ‖φ' q.2 - φ' q.1 - A (φ q.2 - φ q.1)‖ ≤ η * ‖φ q.2 - φ q.1‖ := by
    obtain ⟨O, hO, hOA⟩ := FurtherProofs.ClosedPositivity.exists_approximatesLinearOn hs
      hφs.self_of_nhds.1 hF hA'.symm hu (ε := ⟨η, hη0.le⟩) hη0
    have hO' : ∀ᶠ q in 𝓝 p, φ q ∈ O ∧ φ' q = F (φ q) :=
      ((tendsto_nhdsWithin_iff.2 ⟨hφ, hφs.mono fun _ h => h.1⟩).eventually hO).and
        (hφs.mono fun _ h => h.2)
    rw [nhds_prod_eq]
    filter_upwards [hO'.prod_mk hO'] with q hq
    rw [hq.1.2, hq.2.2]
    exact hOA _ hq.2.1 _ hq.1.1
  refine ⟨min ε (ε * c / 4), lt_min hε (by positivity), ?_⟩
  filter_upwards [h, hest] with q h₁ h₂ τ hτ h₃
  refine h₁ τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩ ?_
  have hτ0 := hτ.1
  set u := φ q.2 - φ q.1
  have e₁ : ‖u‖ ≤ ‖u - τ • v‖ + τ * ‖v‖ := by
    have := norm_add_le (u - τ • v) (τ • v)
    rwa [sub_add_cancel, norm_smul, Real.norm_of_nonneg hτ0.le] at this
  have e₂ : ‖A (u - τ • v)‖ ≤ ‖φ' q.2 - φ' q.1 - τ • A v‖ + η * ‖u‖ := by
    have : A (u - τ • v) = (φ' q.2 - φ' q.1 - τ • A v) - (φ' q.2 - φ' q.1 - A u) := by
      rw [map_sub, map_smul]
      abel
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add_right h₂ _)
  have e₃ : ‖φ' q.2 - φ' q.1 - τ • A v‖ ≤ ε * c / 4 * τ :=
    h₃.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hτ0.le)
  have e₄ := hA (u - τ • v)
  have e₅ : η * ‖u - τ • v‖ ≤ c / 2 * ‖u - τ • v‖ :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
  have e₆ : η * (τ * ‖v‖) ≤ ε * c / 4 * τ := by
    have : η * (‖v‖ + 1) ≤ ε * c / 4 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (ε * c / (4 * (‖v‖ + 1)))) hv.le
      refine this.trans_eq ?_
      field_simp
    nlinarith [norm_nonneg v]
  have e₇ : η * ‖u‖ ≤ η * (‖u - τ • v‖ + τ * ‖v‖) := mul_le_mul_of_nonneg_left e₁ hη0.le
  have : c / 2 * ‖u - τ • v‖ ≤ c / 2 * (ε * τ) := by linarith
  exact le_of_mul_le_mul_left this (by positivity)

/-- **Unions of convex sets.**  In a chart with inverse `e` let a set be the union of finitely many
convex sets with the common inner point `c`.  Then the vectors from `c` point out of it. -/
theorem pointsOut_of_convex {K : Set E} {e : E → M} (hO : IsOpen (e '' K))
    (hφ : ContinuousOn φ (e '' K)) (hφe : ∀ y ∈ K, φ (e y) = y) {ι : Type*} [Finite ι]
    {P : ι → Set E} (hP : ∀ i, Convex ℝ (P i)) {c : E} (hc : ∀ i, c ∈ interior (P i))
    (hB : ∀ y ∈ K, e y ∈ B ↔ ∃ i, y ∈ P i) {y₀ : E} (hy₀ : y₀ ∈ K) :
    PointsOut φ B (e y₀) (y₀ - c) := by
  obtain ⟨ρ, hρ, hcρ⟩ : ∃ ρ > (0 : ℝ), ∀ i, Metric.ball c ρ ⊆ interior (P i) := by
    have : ⋂ i, interior (P i) ∈ 𝓝 c :=
      Filter.iInter_mem.2 fun i => isOpen_interior.mem_nhds (hc i)
    obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨ρ, hρ, fun i => h.trans (iInter_subset _ i)⟩
  have hmem : e y₀ ∈ e '' K := mem_image_of_mem e hy₀
  have hc' : ∀ᶠ q in 𝓝 (e y₀), q ∈ e '' K ∧ ‖φ q - y₀‖ < ρ / 4 := by
    refine (hO.eventually_mem hmem).and ?_
    have := (hφ.continuousAt (hO.mem_nhds hmem)).tendsto
    rw [hφe y₀ hy₀] at this
    simpa [dist_eq_norm] using this.eventually (Metric.ball_mem_nhds y₀ (by positivity : 0 < ρ / 4))
  refine ⟨min 1 (ρ / 4), lt_min one_pos (by positivity), ?_⟩
  rw [nhds_prod_eq]
  filter_upwards [hc'.prod_mk hc'] with q hq τ hτ h hqB
  obtain ⟨⟨⟨y₁, hy₁, h₁⟩, -⟩, ⟨y₂, hy₂, h₂⟩, hd⟩ := hq
  have hτ0 := hτ.1
  rw [← h₂, hφe y₂ hy₂] at h hd
  rw [← h₁, hφe y₁ hy₁] at h
  obtain ⟨i, hi⟩ := (hB y₂ hy₂).1 (h₂ ▸ hqB)
  have key : y₁ ∈ interior (P i) := by
    have hz : c + (y₂ - y₀ - τ⁻¹ • (y₂ - y₁ - τ • (y₀ - c))) ∈ interior (P i) := by
      refine hcρ i ?_
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      refine (norm_sub_le _ _).trans_lt ?_
      have : ‖τ⁻¹ • (y₂ - y₁ - τ • (y₀ - c))‖ ≤ ρ / 4 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ0.le, inv_mul_le_iff₀ hτ0, mul_comm]
        exact h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hτ0.le)
      linarith
    have := (hP i).combo_self_interior_mem_interior hi hz
      (sub_nonneg.2 (hτ.2.le.trans (min_le_left _ _))) hτ0 (sub_add_cancel 1 τ)
    convert this using 1
    rw [smul_add, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hτ0.ne', one_smul, sub_smul,
      one_smul, smul_sub]
    abel
  rw [← h₁, mem_interior_iff_mem_nhds]
  refine mem_of_superset ((hφ.isOpen_inter_preimage hO isOpen_interior).mem_nhds
    (⟨mem_image_of_mem e hy₁, by rwa [mem_preimage, hφe y₁ hy₁]⟩ :
      e y₁ ∈ e '' K ∩ φ ⁻¹' interior (P i))) ?_
  rintro _ ⟨⟨y, hy, rfl⟩, h⟩
  rw [mem_preimage, hφe y hy] at h
  exact (hB y hy).2 ⟨i, interior_subset h⟩

/-- **Crossing.**  If the velocity of a flow points out of a set near a point, then the orbits near
the point that are in the set were in its interior before. -/
theorem PointsOut.exists_crossing {w : M → E} (h : PointsOut φ B p (w p)) (hw : ContinuousAt w p)
    {θ : ℝ → M → M} (hθ : Continuous fun q : ℝ × M => θ q.1 q.2) (h0 : ∀ q, θ 0 q = q) {S : Set M}
    (hS : S ∈ 𝓝 p)
    (hd : ∀ q t, θ t q ∈ S → HasDerivAt (fun u => φ (θ u q)) (w (θ t q)) t) :
    ∃ U ∈ 𝓝 p, ∃ ε > (0 : ℝ), ∀ q ∈ U, ∀ s t, -ε < s → s < t → t < ε →
      θ t q ∈ B → θ s q ∈ interior B := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨O, hO, hOh⟩ : ∃ O ∈ 𝓝 p, ∀ y ∈ O, ∀ z ∈ O, ∀ τ ∈ Ioo 0 ε,
      ‖φ z - φ y - τ • w p‖ ≤ ε * τ → z ∈ B → y ∈ interior B := by
    rw [nhds_prod_eq] at h
    obtain ⟨O₁, hO₁, O₂, hO₂, h⟩ := Filter.mem_prod_iff.1 h
    exact ⟨O₁ ∩ O₂, inter_mem hO₁ hO₂, fun y hy z hz => h (mk_mem_prod hy.1 hz.2)⟩
  have hN : O ∩ S ∩ w ⁻¹' Metric.closedBall (w p) ε ∈ 𝓝 p :=
    inter_mem (inter_mem hO hS) (hw (Metric.closedBall_mem_nhds _ hε))
  have hθ' : Tendsto (fun q : ℝ × M => θ q.1 q.2) (𝓝 0 ×ˢ 𝓝 p) (𝓝 p) := by
    have := hθ.tendsto (0, p)
    rwa [h0, nhds_prod_eq] at this
  obtain ⟨J, hJ, U, hU, hJU⟩ := Filter.mem_prod_iff.1 (hθ' hN)
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.1 hJ
  refine ⟨U, hU, min δ (ε / 2), lt_min hδ (half_pos hε), fun q hq s t hs hst ht hB => ?_⟩
  have hmem : ∀ u ∈ Icc s t, θ u q ∈ O ∩ S ∩ w ⁻¹' Metric.closedBall (w p) ε := by
    intro u hu
    refine hJU (mk_mem_prod (hδJ ?_) hq)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hu.1, min_le_left δ (ε / 2)], by linarith [hu.2, min_le_left δ (ε / 2)]⟩
  refine hOh _ (hmem s ⟨le_rfl, hst.le⟩).1.1 _ (hmem t ⟨hst.le, le_rfl⟩).1.1 (t - s)
    ⟨sub_pos.2 hst, by linarith [min_le_right δ (ε / 2)]⟩ ?_ hB
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u => φ (θ u q) - u • w p)
    (f' := fun u => w (θ u q) - (1 : ℝ) • w p) (a := s) (b := t) (C := ε)
    (fun u hu => ((hd q u (hmem u hu).1.2).sub ((hasDerivAt_id u).smul_const _)).hasDerivWithinAt)
    (fun u hu => by simpa [dist_eq_norm] using (hmem u ⟨hu.1, hu.2.le⟩).2) t ⟨hst.le, le_rfl⟩
  refine Eq.trans_le ?_ this
  congr 1
  rw [sub_smul]
  abel

end Manifold
