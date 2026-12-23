/-
The gluing maps of a surgery along the parallels of solid tori, in normal form.
-/
import Canon.Clasper.YSurgery
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.OrientedSurgeryLink

/-!
# The gluing maps of a surgery along parallels

A surgery along a family of solid tori `κ c`, `c ∈ I`, framed by their parallels is described by
a map of the manifold into the new one, an embedding off the cores, and by the new solid tori,
glued so that the point `(θ, ρ e^{-it})` of an old solid torus goes to the point `(t, ρ e^{iθ})`
of the new one.  In particular the meridian discs of the new solid tori are bounded by the
parallels of the old ones.

## Main definitions and results

* `Manifold3.coresOn κ I`: the union of the cores.
* `Manifold3.ParallelGluing oM κ I oN`: the maps.
* `Manifold3.exists_parallelGluing`: every surgery has them.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ι : Type*}

/-- The union of the cores of the solid tori with index in `I`. -/
def coresOn (κ : ι → ℝ × ℂ → M) (I : Set ι) : Set M :=
  ⋃ c ∈ I, range fun t : ℝ => κ c (t, 0)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem mem_coresOn {κ : ι → ℝ × ℂ → M} {I : Set ι} {x : M} :
    x ∈ coresOn κ I ↔ ∃ c ∈ I, ∃ t : ℝ, κ c (t, 0) = x := by
  simp [coresOn]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem coresOn_mono {κ : ι → ℝ × ℂ → M} {I J : Set ι} (h : I ⊆ J) :
    coresOn κ I ⊆ coresOn κ J :=
  biUnion_subset_biUnion_left h

/-- The shear `(t, w) ↦ (t, e^{-ikt} w)` preserves the orientation of `ℝ × ℂ`. -/
theorem preserves_shear (k : ℤ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (SurgeryData.shear k) := by
  intro x
  set c : ℂ := Complex.exp (-(((k : ℝ) * x.1 : ℝ) : ℂ) * Complex.I) with hc
  have hf : HasFDerivAt (SurgeryData.shear k)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((c • ContinuousLinearMap.snd ℝ ℝ ℂ) +
          x.2 • c • Complex.I •
            -(k : ℝ) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ))) x := by
    refine hasFDerivAt_fst.prodMk ?_
    have h1 : HasFDerivAt (fun y : ℝ × ℂ => -(((k : ℝ) * y.1 : ℝ) : ℂ) * Complex.I)
        (Complex.I • (-(k : ℝ) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ))) x := by
      have h0 : HasFDerivAt (fun y : ℝ × ℂ => ((y.1 : ℝ) : ℂ))
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x hasFDerivAt_fst
      refine ((h0.const_smul (-(k : ℝ))).const_smul Complex.I).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun y => by simp [Complex.real_smul]; ring
    exact h1.cexp.mul hasFDerivAt_snd
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hf.fderiv, ContinuousLinearMap.det, det_eq_det_matrix, Matrix.det_fin_three]
  simp [realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two,
    realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two]
  have hn : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, Complex.norm_exp]
    simp
  nlinarith

variable [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- The maps of a surgery along the parallels of the solid tori `κ c`, `c ∈ I`: the manifold off
the cores and the new solid tori cover the new manifold, meeting by the gluing that carries
`(θ, ρ e^{-it})` to `(t, ρ e^{iθ})`. -/
structure ParallelGluing (oM : Manifold.Orientation (𝓡 3) M) (κ : ι → ℝ × ℂ → M) (I : Set ι)
    (oN : Manifold.Orientation (𝓡 3) N) where
  /-- The map off the cores. -/
  map : M → N
  /-- The new solid tori. -/
  tube : ι → ℝ × ℂ → N
  /-- The cores form a closed set. -/
  isClosed_cores : IsClosed (coresOn κ I)
  /-- The map is smooth off the cores. -/
  contMDiffOn_map : ContMDiffOn (𝓡 3) (𝓡 3) ∞ map (coresOn κ I)ᶜ
  /-- The map is injective off the cores. -/
  injOn_map : InjOn map (coresOn κ I)ᶜ
  /-- The map preserves orientation off the cores. -/
  preservesAt_map : ∀ x ∉ coresOn κ I, oM.PreservesAt oN map x
  /-- The old solid tori are smooth. -/
  contMDiff_old : ∀ c ∈ I, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (κ c)
  /-- The old solid tori avoid the cores off their own. -/
  old_notMem : ∀ c ∈ I, ∀ θ : ℝ, ∀ w : ℂ, w ≠ 0 → κ c (θ, w) ∉ coresOn κ I
  /-- The new solid tori are smooth. -/
  contMDiff_tube : ∀ c ∈ I, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (tube c)
  /-- The new solid tori preserve orientation. -/
  preserves_tube : ∀ c ∈ I,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oN (tube c)
  /-- The gluing. -/
  map_old : ∀ c ∈ I, ∀ t θ u : ℝ, map (κ c (θ, Complex.exp (u - t * Complex.I))) =
    tube c (t, Complex.exp (u + θ * Complex.I))
  /-- The new cores miss the image of the map. -/
  tube_notMem : ∀ c ∈ I, ∀ t : ℝ, tube c (t, 0) ∉ map '' (coresOn κ I)ᶜ
  /-- The new solid tori are periodic along the cores. -/
  tube_periodic : ∀ c ∈ I, ∀ (t : ℝ) (w : ℂ), tube c (t + 2 * Real.pi, w) = tube c (t, w)
  /-- The new solid tori are disjoint and embedded. -/
  tube_injective : ∀ c ∈ I, ∀ c' ∈ I, ∀ (t t' : ℝ) (w w' : ℂ), tube c (t, w) = tube c' (t', w') →
    c = c' ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi)
  /-- The image of the map and the new cores cover the new manifold. -/
  cover : ∀ y, y ∈ map '' (coresOn κ I)ᶜ ∨ ∃ c ∈ I, ∃ t : ℝ, tube c (t, 0) = y

open Classical in
/-- Every surgery along the parallels of a family of solid tori has gluing maps in normal form. -/
theorem exists_parallelGluing [T2Space M] [Nonempty N] {oM : Manifold.Orientation (𝓡 3) M}
    {oN : Manifold.Orientation (𝓡 3) N} {ι' : Type*} {κ : ι → ℝ × ℂ → M} (σ : ι' ↪ ι)
    (h : Clasper.IsTubeSurgery oM (fun p => κ (σ p)) oN) :
    Nonempty (ParallelGluing oM κ (range σ) oN) := by
  obtain ⟨n, eq, L, T, hT', hN2, hTo, e, tor, r, s, heo, hes, ⟨oU, hUY, hUN⟩, htor, htoro, hcov,
    hdet, hglue⟩ := h
  have hT : ∀ j, T j = κ (σ (eq j)) := hT'
  have hr : ∀ i, r i = -1 := fun i => by have := hdet i; linarith
  let idx : ι → Option (Fin n) := fun c =>
    if hc : c ∈ range σ then some (eq.symm hc.choose) else none
  have hidx : ∀ j, idx (σ (eq j)) = some j := fun j => by
    have hc : σ (eq j) ∈ range σ := mem_range_self _
    simp only [idx, dif_pos hc]
    rw [σ.injective hc.choose_spec, Equiv.symm_apply_apply]
  have hmem : ∀ c ∈ range σ, ∃ j, σ (eq j) = c := by
    rintro _ ⟨p, rfl⟩
    exact ⟨eq.symm p, by simp⟩
  have hcores : coresOn κ (range σ) = ((L.complement : Set M))ᶜ := by
    ext x
    rw [mem_compl_iff, SetLike.mem_coe, Knot.Link.mem_complement, mem_coresOn]
    simp only [not_forall, not_not]
    constructor
    · rintro ⟨c, hc, t, rfl⟩
      obtain ⟨j, rfl⟩ := hmem c hc
      exact ⟨j, t, by rw [← T.core, hT]⟩
    · rintro ⟨j, t, rfl⟩
      exact ⟨σ (eq j), mem_range_self _, t, by rw [← T.core, hT]⟩
  have hcl : IsClosed (coresOn κ (range σ)) := by
    rw [hcores, isClosed_compl_iff]; exact L.complement.isOpen
  have hU : ∀ x ∉ coresOn κ (range σ), x ∈ L.complement := fun x hx => by
    by_contra h; exact hx (hcores ▸ h)
  let f : M → N := fun x => if hx : x ∈ L.complement then e ⟨x, hx⟩ else Classical.arbitrary N
  have hf : ∀ y : L.complement, f y = e y := fun y => dif_pos y.2
  have himage : f '' (coresOn κ (range σ))ᶜ = range e := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hU x hx⟩, (hf ⟨x, hU x hx⟩).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, by rw [mem_compl_iff, hcores, mem_compl_iff, not_not]; exact y.2, hf y⟩
  have hes' : ∀ y : L.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y := fun y =>
    (contMDiffAt_subtype_iff (U := L.complement)).1 ((hes y).congr_of_eventuallyEq
      (Eventually.of_forall hf))
  let tube : ι → ℝ × ℂ → N := fun c x =>
    (idx c).elim (Classical.arbitrary N) fun j => tor j (SurgeryData.shear (s j) x)
  have htube : ∀ j, tube (σ (eq j)) = fun x => tor j (SurgeryData.shear (s j) x) := fun j => by
    simp only [tube, hidx j, Option.elim]
  have hbij : ∀ i x, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (tor i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (htoro i x)
  refine ⟨{
    map := f
    tube := tube
    isClosed_cores := hcl
    contMDiffOn_map := fun x hx => (hes' ⟨x, hU x hx⟩).contMDiffWithinAt
    injOn_map := fun x hx y hy hxy => ?_
    preservesAt_map := fun x hx => ?_
    contMDiff_old := fun c hc => ?_
    old_notMem := fun c hc θ w hw => ?_
    contMDiff_tube := fun c hc => ?_
    preserves_tube := fun c hc => ?_
    map_old := fun c hc t θ u => ?_
    tube_notMem := fun c hc t => ?_
    tube_periodic := fun c hc t w => ?_
    tube_injective := fun c hc c' hc' t t' w w' hx => ?_
    cover := fun y => ?_ }⟩
  · rw [hf ⟨x, hU x hx⟩, hf ⟨y, hU y hy⟩] at hxy
    exact congrArg Subtype.val (heo.injective hxy)
  · have hy : oU.PreservesAt oN (f ∘ Subtype.val) (⟨x, hU x hx⟩ : L.complement) := by
      rw [show f ∘ Subtype.val = e from funext hf]; exact hUN _
    exact (hUY ⟨x, hU x hx⟩).of_comp_right hy ((hes' ⟨x, hU x hx⟩).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  · obtain ⟨j, rfl⟩ := hmem c hc
    rw [show κ (σ (eq j)) = T j from (hT j).symm, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact T.contMDiff j
  · obtain ⟨j, rfl⟩ := hmem c hc
    rw [hcores, mem_compl_iff, not_not, SetLike.mem_coe, ← hT]
    exact T.mem_complement j θ hw
  · obtain ⟨j, rfl⟩ := hmem c hc
    rw [htube]
    exact (htor j).comp (SurgeryData.contDiff_shear _).contMDiff
  · obtain ⟨j, rfl⟩ := hmem c hc
    rw [htube]
    exact fun x => (htoro j _).comp (preserves_shear (s j) x)
      ((htor j).mdifferentiableAt (by simp))
      ((SurgeryData.contDiff_shear _).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  · obtain ⟨j, rfl⟩ := hmem c hc
    simp only [htube, SurgeryData.shear_exp]
    rw [← hT j]
    have hy : T j (θ, Complex.exp (u - t * Complex.I)) ∈ L.complement :=
      T.mem_complement j θ (Complex.exp_ne_zero _)
    rw [hf ⟨_, hy⟩]
    refine hglue j ⟨_, hy⟩ t u (θ - s j * t) ?_
    simp only [hr j]
    congr 2
    · push_cast; ring
    · congr 1; push_cast; ring
  · obtain ⟨j, rfl⟩ := hmem c hc
    rw [himage, htube]
    simpa [SurgeryData.shear] using
      SurgeryData.core_notMem_range heo.isInducing (fun i => (htor i).continuous) hglue j t
  · obtain ⟨j, rfl⟩ := hmem c hc
    have hsh : SurgeryData.shear (s j) (t + 2 * Real.pi, w) =
        (t + 2 * Real.pi, (SurgeryData.shear (s j) (t, w)).2) := by
      refine Prod.ext rfl ?_
      simp only [SurgeryData.shear]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-s j, by push_cast; ring⟩
    simp only [htube, hsh, SurgeryData.apply_add_two_pi (fun i => (htor i).continuous) hglue]
    rfl
  · obtain ⟨j, rfl⟩ := hmem c hc
    obtain ⟨j', rfl⟩ := hmem c' hc'
    simp only [htube] at hx
    obtain ⟨rfl, h2, k, hk⟩ :=
      SurgeryData.eq_of_apply_eq heo.isEmbedding htor hbij hdet hglue hx
    refine ⟨rfl, ?_, k, hk⟩
    have hexp : Complex.exp (-(((s j : ℝ) * t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(((s j : ℝ) * t' : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(s j * k), ?_⟩
      rw [show t = t' + k * (2 * Real.pi) by linarith]
      push_cast; ring
    simp only [hexp] at h2
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h2
  · rcases hcov.symm.subset (mem_univ y) with hy | hy
    · exact Or.inl (himage ▸ hy)
    · obtain ⟨j, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hy
      by_cases hw : w = 0
      · subst hw
        exact Or.inr ⟨σ (eq j), mem_range_self _, t, by simp [htube, SurgeryData.shear]⟩
      · exact Or.inl (himage ▸ SurgeryData.apply_mem_range hglue j t hw)

end Manifold3

end
