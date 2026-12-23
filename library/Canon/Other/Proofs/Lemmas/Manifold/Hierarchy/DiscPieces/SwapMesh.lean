import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapChain
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelPlane
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Traces
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Mesh
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# A disc swap inside a tetrahedron

A disc swap whose slab misses all triangles of the mesh leaves the stages meshed and does not raise
the weight: on the triangles the new edge is a part of the old one, with the same sides near each
of its points.

## Main results

* `Canon.Chartwise.IsDiscSwap.eventually_pos_iff`
* `Canon.Chartwise.IsDiscSwap.isTransverseTo`
* `Canon.IsMesh.exists_mfderiv_eq`
* `Canon.Chartwise.IsDiscSwap.subset_interior_space`
* `Canon.Chartwise.IsMeshed.update_swap`
* `Canon.Chartwise.stageWeight_update_swap_le`
-/

noncomputable section

open Set Metric Function Topology Filter Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two functionals, the second one not zero, with the second non-negative where the first is
positive have the same kernel. -/
theorem apply_ne_zero_of_pos_imp_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A B : V →ₗ[ℝ] ℝ} (hB : B ≠ 0) (h : ∀ v, 0 < A v → 0 ≤ B v) {v : V} (hv : A v ≠ 0) :
    B v ≠ 0 := by
  wlog hp : 0 < A v generalizing v
  · intro h0
    refine this (v := -v) (by simpa using hv) ?_ (by simp [h0])
    rw [map_neg]
    exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hp) hv)
  intro h0
  obtain ⟨w, hw⟩ : ∃ w, B w ≠ 0 := by
    by_contra! hall
    exact hB (LinearMap.ext hall)
  set w' := (-(B w)⁻¹) • w
  have hw' : B w' = -1 := by simp [w', hw]
  set t := A v / (2 * (|A w'| + 1))
  have ht : 0 < t := by positivity
  have h1 : 0 < A (v + t • w') := by
    rw [map_add, map_smul, smul_eq_mul]
    have h2 : t * |A w'| ≤ A v / 2 := by
      rw [show t * |A w'| = A v / 2 * (|A w'| / (|A w'| + 1)) by simp only [t]; field_simp]
      exact mul_le_of_le_one_right (by linarith) ((div_le_one (by positivity)).2 (by linarith))
    nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (A w')) ht.le]
  have := h _ h1
  rw [map_add, map_smul, h0, hw', smul_eq_mul] at this
  linarith

/-- If near a common zero the second function is positive where the first is, and the second is
regular there, then along each direction in which the first changes the second does. -/
theorem fderiv_apply_ne_zero_of_eventually_pos {k₁ k₂ : E3 → ℝ} {x v : E3}
    (hd₁ : DifferentiableAt ℝ k₁ x) (hd₂ : DifferentiableAt ℝ k₂ x) (h₁ : k₁ x = 0) (h₂ : k₂ x = 0)
    (hne : fderiv ℝ k₂ x ≠ 0) (hev : ∀ᶠ y in 𝓝 x, 0 < k₁ y → 0 < k₂ y)
    (hv : fderiv ℝ k₁ x v ≠ 0) : fderiv ℝ k₂ x v ≠ 0 := by
  refine apply_ne_zero_of_pos_imp_nonneg (A := (fderiv ℝ k₁ x).toLinearMap)
    (B := (fderiv ℝ k₂ x).toLinearMap) (fun h0 => hne (ContinuousLinearMap.ext fun v =>
      LinearMap.congr_fun h0 v)) (fun w hw => ?_) hv
  by_contra hneg
  have hline : ∀ {k : E3 → ℝ}, DifferentiableAt ℝ k x →
      HasDerivAt (fun r : ℝ => k (x + r • w)) (fderiv ℝ k x w) 0 := fun hk =>
    hk.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add x) (by simp)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < k₁ (x + r • w) := by
    have hp := (hasDerivAt_iff_tendsto_slope_left_right.1 (hline hd₁)).2.eventually_const_lt
      (show 0 < fderiv ℝ k₁ x w from hw)
    filter_upwards [hp, self_mem_nhdsWithin] with r hr hr0
    rw [slope_def_field, zero_smul, add_zero, h₁, sub_zero, sub_zero] at hr
    exact (div_pos_iff.1 hr).elim And.left fun h => absurd h.2 (not_lt.2 (le_of_lt hr0))
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ), k₂ (x + r • w) < 0 := by
    have hp := (hasDerivAt_iff_tendsto_slope_left_right.1 (hline hd₂)).2.eventually_lt_const
      (not_le.1 hneg)
    filter_upwards [hp, self_mem_nhdsWithin] with r hr hr0
    rw [slope_def_field, zero_smul, add_zero, h₂, sub_zero, sub_zero] at hr
    exact (div_neg_iff.1 hr).elim (fun h => absurd h.2 (not_lt.2 (le_of_lt hr0))) And.left
  have hcont : Continuous fun r : ℝ => x + r • w :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htends : Tendsto (fun r : ℝ => x + r • w) (𝓝[>] 0) (𝓝 x) :=
    (by simpa using hcont.tendsto 0 : Tendsto (fun r : ℝ => x + r • w) (𝓝 0) (𝓝 x)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := ((hpos.and hle).and (htends.eventually hev)).exists
  exact hr2.not_gt (hr3 hr1)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]

/-- The same on a 3-manifold. -/
theorem mfderiv_apply_ne_zero_of_eventually_pos [IsManifold (𝓡 3) ∞ N] {k₁ k₂ : N → ℝ} {x : N}
    {v : E3}
    (hd₁ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k₁ x) (hd₂ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k₂ x)
    (h₁ : k₁ x = 0) (h₂ : k₂ x = 0) (hne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k₂ x ≠ 0)
    (hev : ∀ᶠ y in 𝓝 x, 0 < k₁ y → 0 < k₂ y) (hv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k₁ x v ≠ (0 : ℝ)) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k₂ x v ≠ (0 : ℝ) := by
  set c := chartAt E3 x
  have hcx : c.symm (c x) = x := c.left_inv (mem_chart_source E3 x)
  have hd : ∀ {k : N → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x →
      DifferentiableAt ℝ (k ∘ c.symm) (c x) := fun {k} hk => by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp _ ?_
      (mdifferentiableAt_atlas_symm (chart_mem_atlas E3 x) (mem_chart_target E3 x)))
    rwa [hcx]
  rw [mfderiv_eq_fderiv_chartAt hd₁] at hv
  rw [mfderiv_eq_fderiv_chartAt hd₂]
  refine fderiv_apply_ne_zero_of_eventually_pos (hd hd₁) (hd hd₂) (by simp [c, hcx, h₁])
    (by simp [c, hcx, h₂]) (fun h0 => hne (ContinuousLinearMap.ext fun w => ?_)) ?_ hv
  · exact (mfderiv_eq_fderiv_chartAt hd₂ w).trans (DFunLike.congr_fun h0 w)
  · exact (c.continuousAt_symm (mem_chart_target E3 x)).eventually (hcx.symm ▸ hev)

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Set N} {K : SimplicialComplex ℝ E} {φ : E → N} {h : ℕ → N → ℝ} {g : ℕ → N → Circle}
  {n j : ℕ} {σ τ s : ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {f f' : N → ℝ} {R : Set N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A new zero off the slab is an old one off the region, where the sides are kept nearby. -/
theorem IsDiscSwap.eventually_pos_iff (hS : IsDiscSwap O f e τ s f' R) (hτ : 0 < τ) {x : N}
    (hx : f' x = 0) (hxs : x ∉ e '' slab τ) :
    f x = 0 ∧ x ∉ R ∧ ∀ᶠ y in 𝓝 x, (0 < f' y ↔ 0 < f y) ∧ (f' y = 0 ↔ f y = 0) := by
  have hs : |-s| ≤ 1 := by rcases hS.side_eq with h | h <;> simp [h]
  have hxR : x ∉ R := fun h => by
    obtain ⟨w, hw, rfl⟩ := hS.cap_eq.subset ⟨h, hx⟩
    exact hxs (mem_image_of_mem e (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hs))
  refine ⟨(hS.eq_zero_iff x hxR).1 hx, hxR, ?_⟩
  filter_upwards [hS.isCompact.isClosed.isOpen_compl.mem_nhds hxR] with y hy
  exact ⟨hS.pos_iff y hy, hS.eq_zero_iff y hy⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Along each tetrahedron of a mesh the differential is onto. -/
theorem _root_.Canon.IsMesh.exists_mfderiv_eq (hm : IsMesh K φ) {t : Finset E}
    (ht : t ∈ K.faces) (h4 : t.card = 4) {x : E} (hx : x ∈ convexHull ℝ (t : Set E)) (u : E3) :
    ∃ v ∈ vectorSpan ℝ (t : Set E), mfderiv 𝓘(ℝ, E) (𝓡 3) φ x v = u := by
  have hV : Module.finrank ℝ (vectorSpan ℝ (t : Set E)) = 3 := by
    have := (K.indep ht).finrank_vectorSpan (n := 3) (by simpa using h4)
    have hr : range ((↑) : t → E) = (t : Set E) := by ext y; simp
    rwa [hr] at this
  have : FiniteDimensional ℝ (vectorSpan ℝ (t : Set E)) := Module.finite_of_finrank_eq_succ hV
  let L : vectorSpan ℝ (t : Set E) →ₗ[ℝ] E3 :=
    (mfderiv 𝓘(ℝ, E) (𝓡 3) φ x).toLinearMap.comp (Submodule.subtype _)
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun w hw =>
    Subtype.ext (hm.injective_mfderiv t ht x hx w w.2 hw)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hV.trans finrank_euclideanSpace_fin.symm)).1 hL u
  exact ⟨v, v.2, hv⟩

/-- The transversality is kept by a swap off the triangles. -/
theorem IsDiscSwap.isTransverseTo {g₀ : N → ℝ} (hS : IsDiscSwap O (fun x => σ * g₀ x) e τ s f' R)
    (hm : IsMesh K φ) (hd' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₀) (ht' : IsTransverseTo K (g₀ ∘ φ))
    (hσ : σ = 1 ∨ σ = -1) (hτ : 0 < τ)
    (hfaces : ∀ t ∈ K.faces, t.card ≤ 3 →
      Disjoint (φ '' convexHull ℝ (t : Set E)) (e '' slab τ)) :
    IsTransverseTo K ((fun x => σ * f' x) ∘ φ) := by
  intro t ht x hxt hx0
  obtain ⟨U, hU, hKU, hφ⟩ := hm.contMDiffOn
  have hφx : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) φ x :=
    (hφ.contMDiffAt (hU.mem_nhds (hKU (K.convexHull_subset_space ht hxt)))).mdifferentiableAt
      (by simp)
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f' (φ x) := hS.contMDiff.mdifferentiableAt (by simp)
  have hcomp : ∀ {k : N → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k (φ x) → ∀ v : E,
      fderiv ℝ (k ∘ φ) x v =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (φ x) (mfderiv 𝓘(ℝ, E) (𝓡 3) φ x v) := fun hk v => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp x hk hφx]
    rfl
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hdiff : ∀ {k : N → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k (φ x) →
      DifferentiableAt ℝ (k ∘ φ) x := fun hk =>
    mdifferentiableAt_iff_differentiableAt.1 (hk.comp x hφx)
  have hx' : f' (φ x) = 0 := (mul_eq_zero.1 hx0).resolve_left hσ0
  have hne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f' (φ x) ≠ 0 := hS.regular _ hx'
  suffices hv : ∃ v ∈ vectorSpan ℝ (t : Set E), fderiv ℝ (f' ∘ φ) x v ≠ 0 by
    obtain ⟨v, hv, hv'⟩ := hv
    refine ⟨v, hv, ?_⟩
    rw [show (fun y => σ * f' y) ∘ φ = fun y => σ * (f' ∘ φ) y from rfl,
      fderiv_const_mul (hdiff hd)]
    simp [hσ0, hv']
  by_cases hcard : t.card ≤ 3
  · obtain ⟨hf0, -, hev⟩ := hS.eventually_pos_iff hτ hx'
      (disjoint_left.1 (hfaces t ht hcard) (mem_image_of_mem φ hxt))
    obtain ⟨v, hv, hv'⟩ := ht' t ht x hxt ((mul_eq_zero.1 hf0).resolve_left hσ0)
    have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g₀ (φ x) := hd'.mdifferentiableAt (by simp)
    have hσg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => σ * g₀ y) (φ x) :=
      (contMDiff_const.mul hd').mdifferentiableAt (n := ∞) (by simp)
    refine ⟨v, hv, ?_⟩
    rw [hcomp hd]
    refine mfderiv_apply_ne_zero_of_eventually_pos hσg hd hf0 hx' hne
      (hev.mono fun y hy h => hy.1.2 h) ?_
    rw [← hcomp hσg, show (fun y => σ * g₀ y) ∘ φ = fun y => σ * (g₀ ∘ φ) y from rfl,
      fderiv_const_mul (hdiff hg)]
    exact mul_ne_zero hσ0 hv'
  · have h4 : t.card = 4 := le_antisymm (hm.isSmoothComplex.card_le_four ht) (not_le.1 hcard)
    by_contra! hall
    refine hne (ContinuousLinearMap.ext fun u => ?_)
    obtain ⟨v, hv, rfl⟩ := hm.exists_mfderiv_eq ht h4 hxt u
    exact (hcomp hd v).symm.trans (hall v hv)

omit [IsManifold (𝓡 3) ∞ N] in
/-- A region whose slab and old zeros are inside a mesh that holds the compact sets it bounds is
inside it. -/
theorem IsDiscSwap.subset_interior_space (hS : IsDiscSwap O f e τ s f' R) (hτ : 0 < τ)
    (hf : Continuous f)
    (hKB : ∀ B, IsCompact B → B ⊆ O → frontier B ⊆ φ '' K.space → B ⊆ φ '' K.space)
    (hzero : R ∩ {x | f x = 0} ⊆ interior (φ '' K.space))
    (hslab : e '' slab τ ⊆ interior (φ '' K.space)) :
    R ⊆ interior (φ '' K.space) := by
  have hs : |-s| ≤ 1 := by rcases hS.side_eq with h | h <;> simp [h]
  have hfr : frontier R ⊆ interior (φ '' K.space) := by
    intro x hx
    have hxR : x ∈ R := hS.isCompact.isClosed.frontier_subset hx
    rcases (hS.nonneg x hxR).lt_or_eq with hfx | hfx
    swap
    · exact hzero ⟨hxR, hfx.symm⟩
    rcases (hS.nonpos x hxR).lt_or_eq with hfx' | hfx'
    swap
    · obtain ⟨w, hw, rfl⟩ := hS.cap_eq.subset ⟨hxR, hfx'⟩
      exact hslab (mem_image_of_mem e (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hs))
    refine absurd (mem_interior_iff_mem_nhds.2 ?_) hx.2
    filter_upwards [hf.continuousAt.eventually_const_lt hfx,
      hS.contMDiff.continuous.continuousAt.eventually_lt_const hfx'] with y hy hy'
    by_contra hyR
    exact hy'.not_gt ((hS.pos_iff y hyR).2 hy)
  have hRK := hKB R hS.isCompact hS.subset (hfr.trans interior_subset)
  intro x hx
  by_cases h : x ∈ interior R
  · exact interior_mono hRK h
  · exact hfr ⟨subset_closure hx, h⟩

/-- A swap with slab inside the mesh and off its triangles keeps the stages meshed. -/
theorem IsMeshed.update_swap (hm : IsMeshed K φ h n) (hc : IsStageChain O h g n)
    (hj : j ≤ n) (hσ : σ = 1 ∨ σ = -1) (hτ : 0 < τ)
    (hS : IsDiscSwap O (fun x => σ * h j x) e τ s f' R)
    (hKB : ∀ B, IsCompact B → B ⊆ O → frontier B ⊆ φ '' K.space → B ⊆ φ '' K.space)
    (hslab : e '' slab τ ⊆ interior (φ '' K.space))
    (hfaces : ∀ t ∈ K.faces, t.card ≤ 3 →
      Disjoint (φ '' convexHull ℝ (t : Set E)) (e '' slab τ)) :
    IsMeshed K φ (update h j fun x => σ * f' x) n := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hd := (hc.isCompactSide j hj).contMDiff
  refine ⟨hm.isMesh, ?_, fun i hi => ?_⟩
  · rcases eq_or_ne 0 j with rfl | h0
    swap
    · rw [update_of_ne h0]
      exact hm.zero_subset
    rw [update_self]
    intro x hx
    by_cases hxR : x ∈ R
    · exact hS.subset_interior_space hτ (continuous_const.mul hd.continuous) hKB (fun y hy =>
        hm.zero_subset (show 0 ≤ h 0 y from Eq.ge ((mul_eq_zero.1 hy.2).resolve_left hσ0)))
        hslab hxR
    · refine hm.zero_subset (show 0 ≤ h 0 x from ?_)
      have h1 := hS.pos_iff x hxR
      have h2 := hS.eq_zero_iff x hxR
      have hx' : 0 ≤ σ * f' x := hx
      rcases hσ with rfl | rfl
      · simp only [one_mul] at h1 h2 hx'
        rcases hx'.lt_or_eq with h | h
        exacts [(h1.1 h).le, (h2.1 h.symm).ge]
      · simp only [neg_mul, one_mul, neg_eq_zero, Left.neg_pos_iff, Left.nonneg_neg_iff]
          at h1 h2 hx'
        exact not_lt.1 fun h => hx'.not_gt (h1.2 h)
  rcases eq_or_ne i j with rfl | hij
  · rw [update_self]
    exact hS.isTransverseTo hm.isMesh hd (hm.isTransverseTo i hi) hσ hτ hfaces
  · rw [update_of_ne hij]
    exact hm.isTransverseTo i hi

omit [IsManifold (𝓡 3) ∞ N] in
/-- The weight is not raised by a swap off the edges. -/
theorem stageWeight_update_swap_le (hm : IsMeshed K φ h n)
    (hc : IsStageChain O h g n) (hσ : σ = 1 ∨ σ = -1) (hτ : 0 < τ)
    (hS : IsDiscSwap O (fun x => σ * h j x) e τ s f' R)
    (hfaces : ∀ t ∈ K.faces, t.card = 2 →
      Disjoint (φ '' convexHull ℝ (t : Set E)) (e '' slab τ)) :
    stageWeight K (fun i => update h j (fun x => σ * f' x) i ∘ φ) n ≤
      stageWeight K (fun i => h i ∘ φ) n := by
  refine Finset.sum_le_sum fun i hi => ?_
  rcases eq_or_ne i j with rfl | hij
  swap
  · simp only [update_of_ne hij, le_refl]
  simp only [update_self]
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  refine ncard_le_ncard ?_ ?_
  · rintro x ⟨hx, t, ht, hcard, hxt⟩
    obtain ⟨hf0, -⟩ := hS.eventually_pos_iff hτ ((mul_eq_zero.1 hx).resolve_left hσ0)
      (disjoint_left.1 (hfaces t ht hcard) (mem_image_of_mem φ hxt))
    exact ⟨(mul_eq_zero.1 hf0).resolve_left hσ0, t, ht, hcard, hxt⟩
  · classical
    refine ((hm.finite.subset (sep_subset _ fun t => t.card = 2)).biUnion fun t ht =>
      (hm.isTransverseTo i hi).finite_edge
        (hm.isSmoothNear hc (Finset.mem_Icc.1 hi).2) ht.1 ht.2).subset ?_
    rintro x ⟨hx, t, ht, hcard, hxt⟩
    exact mem_biUnion (show t ∈ {t ∈ K.faces | t.card = 2} from ⟨ht, hcard⟩) ⟨hx, hxt⟩

end Canon.Chartwise
