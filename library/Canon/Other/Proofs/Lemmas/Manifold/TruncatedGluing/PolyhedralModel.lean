import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Superlevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ParallelBoundary
import Canon.Other.Proofs.Lemmas.Topology.BandSlide

/-!
# A polyhedral model of a compact three-manifold with boundary

A compact smooth three-manifold pushed into its interior is the side of a regular level there.
The polyhedral side of that level differs from it by the part of a flow collar below a graph, so
sliding the collar gives a homeomorphism of the manifold onto the space of a finite complex which
is a piecewise-linear manifold.

## Main results

* `Canon.exists_isPLManifoldSet_homeomorph`
-/

noncomputable section

open Set Geometry Topology
open scoped Manifold ContDiff

namespace Canon

variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A compact smooth three-manifold with boundary is homeomorphic to the space of a finite
complex which is a piecewise-linear manifold. -/
theorem exists_isPLManifoldSet_homeomorph :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ)),
      K.faces.Finite ∧ IsPLManifoldSet 3 K.space ∧ Nonempty (K.space ≃ₜ M) := by
  classical
  obtain ⟨push, G, hpush, -, -, -, -, hint, -, hG, hGiff, -, hreg⟩ :=
    exists_push_level (M := M)
  obtain ⟨X, _, _, _, _, ι, hι, he, hr⟩ :=
    exists_interiorManifold (𝓡∂ 3) M
  have hint' : range push ⊆ range ι := by
    rw [hr, ← (𝓡∂ 3).compl_boundary, ← manifoldBoundary_eq_boundary]
    exact fun x hx h ↦ h (hint hx)
  -- the pushed manifold as a side of a level in the interior
  set H : X → ℝ := G ∘ ι with hHdef
  set C : Set X := ι ⁻¹' range push with hCdef
  have hC0 : ∀ x, x ∈ C ↔ 0 ≤ H x := fun x ↦ (hGiff (ι x)).symm
  have hCc : IsCompact C :=
    he.isEmbedding.isCompact_preimage' (isCompact_range push.continuous) hint'
  have : Nonempty X := (hint' (mem_range_self (Classical.arbitrary M))).nonempty
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := hG.comp hι.contMDiff
  have hreg' : ∀ x ∈ C ∩ H ⁻¹' {0}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0 := fun x hx h0 ↦ by
    obtain ⟨v, hv⟩ := hreg (ι x) hx.2
    refine hv ?_
    obtain ⟨w, rfl⟩ := (hι.mfderivToContinuousLinearEquiv (by simp) x).surjective v
    exact (hι.mfderiv_comp_eq (hG.mdifferentiableAt (by simp)) w).symm.trans
      (DFunLike.congr_fun h0 w)
  have hC₀ : IsCompact (C ∩ H ⁻¹' {0}) :=
    hCc.inter_right (isClosed_singleton.preimage hH.continuous)
  obtain ⟨Φ, Xf, δ, Ω, hc, hCΩ, hΩW, -⟩ :=
    exists_isFlowCollar isOpen_univ hH.contMDiffOn hC₀ (subset_univ _) hreg' fun x hx ↦ hx.2
  obtain ⟨m, K, h, P, c, δ', Ω', π, hS, -, -, hcov⟩ :=
    exists_isPolyhedralSide isOpen_univ hH.contMDiffOn hc hΩW hCc (subset_univ _)
      (fun x hx ↦ (hC0 x).1 hx) fun x hx h0 ↦ hCΩ ⟨hx, h0⟩
  refine ⟨m, K, hS.complex.finite, hS.isPLManifoldSet, ?_⟩
  have hco := hS.collar
  -- the level, the graph over it and a height above the graph
  let Z : Set X := C ∩ H ⁻¹' {0}
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hC₀
  have hKC : h '' K.space ⊆ C := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hC0 _).2 (hS.height_pos p hp).le
  have hZΩ : ∀ z ∈ Z, z ∈ Ω' := fun z hz ↦ (hcov hz.1).resolve_left fun hi ↦ by
    obtain ⟨p, hp, hpz⟩ := interior_subset hi
    exact ((hS.height_pos p hp).ne' (by rw [hpz]; exact hz.2))
  let g : Z → ℝ := fun z ↦ H (h (π z.1))
  have hgc : Continuous g := hH.continuous.comp (hS.complex.continuousOn.comp_continuous
    (hS.continuousOn_lift.comp_continuous continuous_subtype_val fun z ↦ hZΩ z z.2)
    fun z ↦ (hS.lift_mem z (hZΩ z z.2)).1)
  have hg0 : ∀ z, 0 < g z := fun z ↦ hS.height_pos _ (hS.lift_mem z (hZΩ z z.2)).1
  have hgδ : ∀ z, g z < δ' := fun z ↦
    (le_abs_self _).trans_lt (hco.abs_lt _ (hS.lift_mem z (hZΩ z z.2)).2.2)
  obtain ⟨L, hgL, hL0, hLδ⟩ : ∃ L, (∀ z, g z < L) ∧ 0 ≤ L ∧ (Z.Nonempty → L < δ') := by
    rcases isEmpty_or_nonempty Z with hZ | hZ
    · exact ⟨0, fun z ↦ isEmptyElim z, le_rfl, fun hZn ↦ isEmptyElim (⟨_, hZn.some_mem⟩ : Z)⟩
    obtain ⟨z₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hgc.continuousOn
    obtain ⟨L, h1, h2⟩ := exists_between (hgδ z₀)
    exact ⟨L, fun z ↦ (hmax (mem_univ z)).trans_lt h1, (hg0 z₀).le.trans h1.le, fun _ ↦ h2⟩
  -- the band over the level
  have hflow : ∀ (z : Z) (t : Icc (0 : ℝ) L),
      Φ t z ∈ Ω' ∧ H (Φ t z) = t ∧ collarProjection H Φ (Φ t z) = z := fun z t ↦
    hco.flow_mem (hZΩ z z.2) z.2.2 (by
      rw [abs_of_nonneg t.2.1]; exact t.2.2.trans_lt (hLδ ⟨_, z.2⟩))
  let e : Z × Icc (0 : ℝ) L → C := fun p ↦
    ⟨Φ p.2 p.1, (hC0 _).2 ((hflow p.1 p.2).2.1.symm ▸ p.2.2.1)⟩
  have hec : Continuous e := (hco.continuous_flow.comp (by fun_prop :
    Continuous fun p : Z × Icc (0 : ℝ) L ↦ ((p.2 : ℝ), (p.1 : X)))).subtype_mk _
  have hei : Function.Injective e := fun p q hpq ↦ by
    have hpq' : Φ p.2 p.1 = Φ q.2 q.1 := congrArg Subtype.val hpq
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [← (hflow p.1 p.2).2.2, hpq', (hflow q.1 q.2).2.2]
    · rw [← (hflow p.1 p.2).2.1, hpq', (hflow q.1 q.2).2.1]
  have hband : ∀ y : C, (y : X) ∈ Ω' → H y < L →
      ∃ p : Z × Icc (0 : ℝ) L, e p = y ∧ (p.2 : ℝ) = H y ∧
        (p.1 : X) = collarProjection H Φ y := fun y hy hyL ↦ by
    obtain ⟨hm, h0⟩ := hco.projection_mem hy
    exact ⟨(⟨_, (hC0 _).2 h0.ge, h0⟩, ⟨H y, (hC0 _).1 y.2, hyL.le⟩),
      Subtype.ext (hco.flow_projection y.1), rfl, rfl⟩
  have ho : IsOpen (e '' {p | (p.2 : ℝ) < L}) := by
    have : e '' {p | (p.2 : ℝ) < L} = {y : C | (y : X) ∈ Ω' ∧ H y < L} := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(hflow p.1 p.2).1, by show H (Φ p.2 p.1) < L; rwa [(hflow p.1 p.2).2.1]⟩
      · rintro ⟨hy, hyL⟩
        obtain ⟨p, hp, ht, -⟩ := hband y hy hyL
        exact ⟨p, show (p.2 : ℝ) < L by rwa [ht], hp⟩
    rw [this]
    exact (hco.isOpen.preimage continuous_subtype_val).inter
      (isOpen_lt (hH.continuous.comp continuous_subtype_val) continuous_const)
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  obtain ⟨F, -⟩ := exists_bandSlide hL0 hec hei ho hgc (fun z ↦ (hg0 z).le) hgL
  -- what is left above the graph is the polyhedral side
  have hlift : ∀ y ∈ Ω', ∀ z : Z, collarProjection H Φ y = z → H (h (π y)) = g z :=
    fun y hy z hz ↦ by
      show H (h (π y)) = H (h (π z.1))
      rw [← hS.lift_projection y hy, hz]
  have himg : Subtype.val '' (e '' {p | (p.2 : ℝ) < g p.1})ᶜ = h '' K.space := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      rcases hcov y.2 with hi | hyΩ
      · exact interior_subset hi
      refine (hS.mem_image_iff _ hyΩ).2 (le_of_not_gt fun hlt ↦ ?_)
      obtain ⟨hm, h0⟩ := hco.projection_mem hyΩ
      set z : Z := ⟨_, (hC0 _).2 h0.ge, h0⟩
      rw [hlift _ hyΩ z rfl] at hlt
      obtain ⟨p, hp, ht, hz⟩ := hband y hyΩ (hlt.trans (hgL z))
      exact hy ⟨p, show (p.2 : ℝ) < g p.1 by rwa [ht, show p.1 = z from Subtype.ext hz], hp⟩
    · intro x hx
      refine ⟨⟨x, hKC hx⟩, ?_, rfl⟩
      rintro ⟨p, hp, hpx⟩
      obtain ⟨hpΩ, hpH, hpr⟩ := hflow p.1 p.2
      have hpx' : Φ p.2 p.1 = x := congrArg Subtype.val hpx
      have := (hS.mem_image_iff _ hpΩ).1 (hpx' ▸ hx)
      rw [hlift _ hpΩ p.1 hpr, hpH] at this
      exact hp.not_ge this
  have hval : IsEmbedding (fun y : ↥(e '' {p | (p.2 : ℝ) < g p.1})ᶜ ↦ (y.1 : X)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hrange : range (fun y : ↥(e '' {p | (p.2 : ℝ) < g p.1})ᶜ ↦ (y.1 : X)) = h '' K.space := by
    rw [range_comp' Subtype.val, Subtype.range_coe, himg]
  have : CompactSpace K.space := isCompact_iff_compactSpace.1 hS.complex.isCompact_space
  let eK : K.space ≃ₜ ↥(h '' K.space) :=
    (hS.complex.continuousOn.domRestrict.subtype_mk fun p ↦ mem_image_of_mem h p.2)
      |>.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
        ⟨fun a b hab ↦ Subtype.ext (hS.complex.injOn a.2 b.2 (congrArg Subtype.val hab)),
          fun ⟨_, p, hp, e⟩ ↦ ⟨⟨p, hp⟩, Subtype.ext e⟩⟩)
  -- the pushed manifold
  let eC : C ≃ₜ ↥(range push) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun x : C ↦ (⟨ι x, x.2⟩ : range push))
      ⟨fun a b hab ↦ Subtype.ext (he.injective (congrArg Subtype.val hab)),
        fun y ↦ by
          obtain ⟨x, hx⟩ := hint' y.2
          exact ⟨⟨x, show ι x ∈ range push from hx ▸ y.2⟩, Subtype.ext hx⟩⟩)
      ((he.continuous.comp continuous_subtype_val).subtype_mk _)
  exact ⟨eK.trans ((Homeomorph.setCongr hrange.symm).trans (hval.toHomeomorph.symm.trans
    (F.symm.trans (eC.trans hpush.toHomeomorph.symm))))⟩

end Canon

end
