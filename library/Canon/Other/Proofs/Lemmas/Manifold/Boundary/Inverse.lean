import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Smooth inverses of smooth homeomorphisms of manifolds with boundary

A continuous solution of an equation with invertible derivative is smooth, so a smooth
homeomorphism with bijective differentials is a diffeomorphism, also at the boundary.
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [FiniteDimensional ℝ F] in
/-- A continuous solution `u` of `f (u t) = a t` is smooth where the derivative of the smooth map
`f` within its domain is invertible. -/
theorem contDiffOn_of_comp_eq_of_isInvertible {f : E → F} {a : G → F} {u : G → E} {J : Set G}
    {K : Set E} (hJ : UniqueDiffOn ℝ J) (hK : UniqueDiffOn ℝ K) (ha : ContDiffOn ℝ ∞ a J)
    (hf : ContDiffOn ℝ ∞ f K) (hu : ContinuousOn u J) (hm : MapsTo u J K)
    (he : ∀ t ∈ J, f (u t) = a t) (hne : ∀ w ∈ K, (fderivWithin ℝ f K w).IsInvertible) :
    ContDiffOn ℝ ∞ u J := by
  have hd : ∀ t ∈ J, HasFDerivWithinAt u
      ((fderivWithin ℝ f K (u t)).inverse.comp (fderivWithin ℝ a J t)) J t := by
    intro t ht
    exact ((hf.differentiableOn (by simp) (u t) (hm ht)).hasFDerivWithinAt).of_comp_of_leftInverse
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hu t ht)
        (eventually_nhdsWithin_of_forall fun s hs => hm hs))
      ((ha.differentiableOn (by simp) t ht).hasFDerivWithinAt)
      (eventually_nhdsWithin_of_forall he)
      (fun x => (hne _ (hm ht)).inverse_apply_self x) ht
  refine contDiffOn_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiffOn_zero.2 hu
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
      contDiffOn_succ_iff_fderivWithin hJ]
    refine ⟨fun t ht => (hd t ht).differentiableWithinAt, by simp, ?_⟩
    have hf' : ContDiffOn ℝ n (fderivWithin ℝ f K) K :=
      hf.fderivWithin hK (by exact_mod_cast le_top)
    have ha' : ContDiffOn ℝ n (fderivWithin ℝ a J) J :=
      ha.fderivWithin hJ (by exact_mod_cast le_top)
    refine ContDiffOn.congr (ContDiffOn.clm_comp (fun t ht => ?_) ha') fun t ht =>
      (hd t ht).fderivWithin (hJ t ht)
    exact ((hne _ (hm ht)).contDiffAt_map_inverse.comp_contDiffWithinAt t
      ((hf' _ (hm ht)).comp t (ih t ht) hm))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ F] in
/-- A smooth homeomorphism with bijective differentials has a smooth inverse, also at the
boundary. -/
theorem contMDiff_symm_of_bijective_mfderiv (φ : M ≃ₜ N) (hφ : ContMDiff I J ∞ φ)
    (hbij : ∀ x, Bijective (mfderiv I J φ x)) : ContMDiff J I ∞ φ.symm := by
  intro y
  obtain ⟨x, rfl⟩ := φ.surjective y
  set e := extChartAt I x
  set e' := extChartAt J (φ x)
  set K₀ := e.target ∩ e.symm ⁻¹' (φ ⁻¹' e'.source)
  set f := e' ∘ φ ∘ e.symm
  have hf : ContDiffOn ℝ ∞ f K₀ := (contMDiff_iff.1 hφ).2 x (φ x)
  have hK₀ : ∀ w ∈ K₀, K₀ ∈ 𝓝[e.target] w := fun w hw =>
    inter_mem self_mem_nhdsWithin (((continuousOn_extChartAt_symm x) w hw.1)
      ((φ.continuous.isOpen_preimage _ (isOpen_extChartAt_source (φ x))).mem_nhds hw.2))
  have hU : UniqueDiffOn ℝ K₀ := fun w hw =>
    (uniqueDiffOn_extChartAt_target x w hw.1).mono_nhds (nhdsWithin_le_iff.2 (hK₀ w hw))
  have hx : e x ∈ K₀ := ⟨mem_extChartAt_target x, by
    simp [e, e']⟩
  have hrange : K₀ ∈ 𝓝[range I] (e x) := by
    rw [← nhdsWithin_extChartAt_target_eq x]
    exact hK₀ _ hx
  have hd : fderivWithin ℝ f K₀ (e x) = mfderiv I J φ x := by
    rw [((hφ x).mdifferentiableAt (by simp)).mfderiv]
    exact (fderivWithin_of_mem_nhdsWithin hrange (I.uniqueDiffOn _ (mem_range_self _))
      (hf.differentiableOn (by simp) _ hx)).symm
  have hinv : (fderivWithin ℝ f K₀ (e x)).IsInvertible := by
    rw [hd]
    obtain ⟨L, hL, hLb⟩ : ∃ L : E →L[ℝ] F, mfderiv I J φ x = L ∧ Bijective L :=
      ⟨_, rfl, hbij x⟩
    rw [hL]
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap hLb).toContinuousLinearEquiv, by ext; rfl⟩
  have hc : ContinuousWithinAt (fderivWithin ℝ f K₀) K₀ (e x) :=
    (hf.continuousOn_fderivWithin hU (by simp)) _ hx
  have ho : IsOpen {L : E →L[ℝ] F | L.IsInvertible} :=
    ContinuousLinearEquiv.isOpen
  obtain ⟨V, hV, hxV, hVK⟩ := mem_nhdsWithin.1 (hc.preimage_mem_nhdsWithin (ho.mem_nhds hinv))
  set K := K₀ ∩ V
  have hK : UniqueDiffOn ℝ K := hU.inter hV
  have hne : ∀ w ∈ K, (fderivWithin ℝ f K w).IsInvertible := fun w hw => by
    rw [fderivWithin_inter (hV.mem_nhds hw.2)]
    exact hVK ⟨hw.2, hw.1⟩
  set u := e ∘ φ.symm ∘ e'.symm
  set W := φ.symm ⁻¹' (e.source ∩ e ⁻¹' V)
  have hW : IsOpen W := φ.symm.continuous.isOpen_preimage _
    ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) hV)
  set Jw := e'.target ∩ e'.symm ⁻¹' W
  have hJn : ∀ w ∈ Jw, Jw ∈ 𝓝[e'.target] w := fun w hw =>
    inter_mem self_mem_nhdsWithin
      (((continuousOn_extChartAt_symm (φ x)) w hw.1) (hW.mem_nhds hw.2))
  have hJU : UniqueDiffOn ℝ Jw := fun w hw =>
    (uniqueDiffOn_extChartAt_target (φ x) w hw.1).mono_nhds (nhdsWithin_le_iff.2 (hJn w hw))
  have hm : MapsTo u Jw K := fun w hw => by
    refine ⟨⟨e.map_source hw.2.1, ?_⟩, hw.2.2⟩
    show φ (e.symm (e _)) ∈ e'.source
    rw [Function.comp_apply, e.left_inv hw.2.1, φ.apply_symm_apply]
    exact e'.map_target hw.1
  have hu : ContDiffOn ℝ ∞ u Jw :=
    contDiffOn_of_comp_eq_of_isInvertible hJU hK contDiffOn_id (hf.mono inter_subset_left)
      ((continuousOn_extChartAt x).comp (φ.symm.continuous.comp_continuousOn
        ((continuousOn_extChartAt_symm (φ x)).mono inter_subset_left)) fun w hw => hw.2.1) hm
      (fun w hw => by
        show e' (φ (e.symm (e _))) = w
        rw [Function.comp_apply, e.left_inv hw.2.1, φ.apply_symm_apply, e'.right_inv hw.1]) hne
  have hxJ : e' (φ x) ∈ Jw := ⟨mem_extChartAt_target _, by
    show φ.symm (e'.symm (e' (φ x))) ∈ e.source ∩ e ⁻¹' V
    rw [e'.left_inv (mem_extChartAt_source _), φ.symm_apply_apply]
    exact ⟨mem_extChartAt_source x, hxV⟩⟩
  have hJr : Jw ∈ 𝓝[range J] (e' (φ x)) := by
    rw [← nhdsWithin_extChartAt_target_eq (φ x)]
    exact hJn _ hxJ
  refine contMDiffAt_iff.2 ⟨φ.symm.continuous.continuousAt, ?_⟩
  rw [show φ.symm (φ x) = x from φ.symm_apply_apply x]
  exact (hu _ hxJ).mono_of_mem_nhdsWithin hJr

/-- A continuous solution `g` of `f (g t) = a t` is smooth, for a smooth map `f` of manifolds with
boundary with bijective differentials on an open set. -/
theorem contMDiffOn_of_comp_eq_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [FiniteDimensional ℝ F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {D : Set G} (hD : UniqueDiffOn ℝ D) {Ω : Set M} (hΩ : IsOpen Ω) {f : M → N}
    (hf : ContMDiffOn I J ∞ f Ω) (hbij : ∀ x ∈ Ω, Bijective (mfderiv I J f x)) {a : G → N}
      (ha : ContMDiffOn 𝓘(ℝ, G) J ∞ a D)
    {g : G → M} (hg : ContinuousOn g D)
    (hgΩ : MapsTo g D Ω) (he : ∀ t ∈ D, f (g t) = a t) :
    ContMDiffOn 𝓘(ℝ, G) I ∞ g D := by
  intro t ht
  set x := g t with hx₀
  set e := extChartAt I x
  set e' := extChartAt J (f x)
  have hP : IsOpen (Ω ∩ f ⁻¹' e'.source) :=
    hf.continuousOn.isOpen_inter_preimage hΩ (isOpen_extChartAt_source (f x))
  set K₀ := e.target ∩ e.symm ⁻¹' (Ω ∩ f ⁻¹' e'.source)
  set φ := e' ∘ f ∘ e.symm
  have hφ : ContDiffOn ℝ ∞ φ K₀ := (contMDiffOn_iff.1 hf).2 x (f x)
  have hK₀ : ∀ w ∈ K₀, K₀ ∈ 𝓝[e.target] w := fun w hw =>
    inter_mem self_mem_nhdsWithin (((continuousOn_extChartAt_symm x) w hw.1)
      (hP.mem_nhds hw.2))
  have hU : UniqueDiffOn ℝ K₀ := fun w hw =>
    (uniqueDiffOn_extChartAt_target x w hw.1).mono_nhds (nhdsWithin_le_iff.2 (hK₀ w hw))
  have hx : e x ∈ K₀ := ⟨mem_extChartAt_target x, by simp [e, e', x, hgΩ ht]⟩
  have hrange : K₀ ∈ 𝓝[range I] (e x) := by
    rw [← nhdsWithin_extChartAt_target_eq x]
    exact hK₀ _ hx
  have hd : fderivWithin ℝ φ K₀ (e x) = mfderiv I J f x := by
    rw [((hf.contMDiffAt (hΩ.mem_nhds (hgΩ ht))).mdifferentiableAt (by simp)).mfderiv]
    exact (fderivWithin_of_mem_nhdsWithin hrange (I.uniqueDiffOn _ (mem_range_self _))
      (hφ.differentiableOn (by simp) _ hx)).symm
  have hinv : (fderivWithin ℝ φ K₀ (e x)).IsInvertible := by
    rw [hd]
    obtain ⟨L, hL, hLb⟩ : ∃ L : E →L[ℝ] F, mfderiv I J f x = L ∧ Bijective L :=
      ⟨_, rfl, hbij x (hgΩ ht)⟩
    rw [hL]
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap hLb).toContinuousLinearEquiv, by ext; rfl⟩
  obtain ⟨V, hV, hxV, hVK⟩ := mem_nhdsWithin.1
    (((hφ.continuousOn_fderivWithin hU (by simp)) _ hx).preimage_mem_nhdsWithin
      (ContinuousLinearEquiv.isOpen.mem_nhds (show fderivWithin ℝ φ K₀ (e x) ∈
        {L : E →L[ℝ] F | L.IsInvertible} from hinv)))
  set K := K₀ ∩ V
  have hne : ∀ w ∈ K, (fderivWithin ℝ φ K w).IsInvertible := fun w hw => by
    rw [fderivWithin_inter (hV.mem_nhds hw.2)]
    exact hVK ⟨hw.2, hw.1⟩
  set W := e.source ∩ e ⁻¹' V ∩ (Ω ∩ f ⁻¹' e'.source)
  have hW : IsOpen W :=
    ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) hV).inter
      hP
  obtain ⟨O, hO, hOW⟩ := (continuousOn_iff'.1 hg) W hW
  set D' := D ∩ O
  have hmem : ∀ s ∈ D', g s ∈ W := fun s hs => (hOW.ge ⟨hs.2, hs.1⟩).1
  have htO : t ∈ O :=
    (hOW.le ⟨⟨⟨mem_extChartAt_source x, hxV⟩, ⟨hgΩ ht, mem_extChartAt_source (f x)⟩⟩, ht⟩).1
  have hm : MapsTo (e ∘ g) D' K := fun s hs => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hmem s hs
    refine ⟨⟨e.map_source h1, ?_⟩, h2⟩
    show e.symm (e (g s)) ∈ Ω ∩ f ⁻¹' e'.source
    rw [e.left_inv h1]
    exact h3
  have ha' : ContDiffOn ℝ ∞ (e' ∘ a) D' := by
    refine ContMDiffOn.contDiffOn (contMDiffOn_extChartAt.comp (ha.mono inter_subset_left) ?_)
    intro s hs
    rw [mem_preimage, ← extChartAt_source J, ← he s hs.1]
    exact (hmem s hs).2.2
  have hu : ContDiffOn ℝ ∞ (e ∘ g) D' :=
    contDiffOn_of_comp_eq_of_isInvertible (hD.inter hO) (hU.inter hV) ha'
      (hφ.mono inter_subset_left)
      ((continuousOn_extChartAt x).comp (hg.mono inter_subset_left) fun s hs => (hmem s hs).1.1) hm
      (fun s hs => by
        show e' (f (e.symm (e (g s)))) = e' (a s)
        rw [e.left_inv (hmem s hs).1.1, he s hs.1]) hne
  refine contMDiffWithinAt_iff_target.2 ⟨hg t ht, ?_⟩
  exact (hu.contMDiffOn t ⟨ht, htO⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds htO)))

end Canon
