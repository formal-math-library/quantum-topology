import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Continuous inverses of smooth maps, with corners allowed

A continuous right inverse of a smooth map whose differential is invertible is smooth, also at
boundary points and corners, where the inverse function theorem is not at hand.
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- A continuous right inverse of a smooth map between sets with unique derivatives is smooth
where the derivative of the map is invertible. -/
theorem contDiffWithinAt_of_rightInvOn {f : E → F} {g : F → E} {S : Set E} {T : Set F} {a : F}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T) (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContinuousOn g T) (hgT : MapsTo g T S) (hfg : ∀ z ∈ T, f (g z) = z) (ha : a ∈ T)
    (hbij : Bijective (fderivWithin ℝ f S (g a))) :
    ContDiffWithinAt ℝ ∞ g T a := by
  set R : Set (E →L[ℝ] F) := range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) with hR
  obtain ⟨u, hu, huS⟩ := continuousOn_iff'.1 (hf.continuousOn_fderivWithin hS (by simp)) R
    ContinuousLinearEquiv.isOpen
  obtain ⟨v, hv, hvT⟩ := continuousOn_iff'.1 hg u hu
  have hau : g a ∈ u := (huS.le ⟨⟨(LinearEquiv.ofBijective (fderivWithin ℝ f S (g a)).toLinearMap
    hbij).toContinuousLinearEquiv, by ext; rfl⟩, hgT ha⟩).1
  have hav : a ∈ v := (hvT.le ⟨hau, ha⟩).1
  have hS' : UniqueDiffOn ℝ (S ∩ u) := hS.inter hu
  have hmaps : MapsTo g (T ∩ v) (S ∩ u) := fun z hz => ⟨hgT hz.1, (hvT.ge ⟨hz.2, hz.1⟩).1⟩
  have hf' : ContDiffOn ℝ ∞ f (S ∩ u) := hf.mono inter_subset_left
  have hinv : ∀ z ∈ S ∩ u, ∃ L : E ≃L[ℝ] F, (L : E →L[ℝ] F) = fderivWithin ℝ f (S ∩ u) z :=
    fun z hz => by
      rw [fderivWithin_inter (hu.mem_nhds hz.2)]
      exact (huS.ge ⟨hz.2, hz.1⟩).1
  have hder : ∀ z ∈ T ∩ v, HasFDerivWithinAt g
      (fderivWithin ℝ f (S ∩ u) (g z)).inverse (T ∩ v) z := fun z hz => by
    obtain ⟨L, hL⟩ := hinv _ (hmaps hz)
    rw [← hL, ContinuousLinearMap.inverse_equiv]
    refine HasFDerivWithinAt.of_local_left_inverse (f := f) (t := S ∩ u) ?_ ?_ hz ?_
    · exact ((hg z hz.1).mono inter_subset_left).tendsto_nhdsWithin hmaps
    · rw [hL]
      exact (hf'.differentiableOn (by simp) _ (hmaps hz)).hasFDerivWithinAt
    · exact eventually_nhdsWithin_of_forall fun w hw => hfg w hw.1
  have hT' : UniqueDiffOn ℝ (T ∩ v) := hT.inter hv
  have key : ∀ n : ℕ, ContDiffOn ℝ n g (T ∩ v) := by
    intro n
    induction n with
    | zero => exact contDiffOn_zero.2 (hg.mono inter_subset_left)
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 from rfl,
        contDiffOn_succ_iff_fderivWithin hT']
      refine ⟨fun z hz => (hder z hz).differentiableWithinAt, fun h => absurd h (by simp),
        ContDiffOn.congr ?_ fun z hz => (hder z hz).fderivWithin (hT' z hz)⟩
      intro z hz
      obtain ⟨L, hL⟩ := hinv _ (hmaps hz)
      refine ContDiffAt.comp_contDiffWithinAt z (g := ContinuousLinearMap.inverse)
        (f := fun w => fderivWithin ℝ f (S ∩ u) (g w)) ?_
        (((hf'.fderivWithin hS' (m := n) (mod_cast le_top)).comp ih hmaps) z hz)
      rw [← hL]
      exact contDiffAt_map_inverse L
  exact ((contDiffOn_infty.2 key) a ⟨ha, hav⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hav)))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- An open subset of a manifold, seen in an extended chart, has unique derivatives. -/
theorem uniqueDiffOn_extChartAt_inter_preimage (x : M) {W : Set M} (hW : IsOpen W) :
    UniqueDiffOn ℝ ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' W) := by
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) x) W hW
  rw [inter_comm, hu', inter_comm]
  exact (uniqueDiffOn_extChartAt_target x).inter hu

omit [FiniteDimensional ℝ F] in
/-- A continuous right inverse, defined on an open set, of a smooth map with bijective
differential is smooth. -/
theorem contMDiffOn_of_rightInvOn {f : M → N} {g : N → M} {s : Set M} {t : Set N}
    (hs : IsOpen s) (ht : IsOpen t) (hf : ContMDiffOn I J ∞ f s) (hg : ContinuousOn g t)
    (hgt : MapsTo g t s) (hfg : ∀ y ∈ t, f (g y) = y)
    (hbij : ∀ y ∈ t, Bijective (mfderiv I J f (g y))) :
    ContMDiffOn J I ∞ g t := by
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  set x := g y with hx
  have hfx : f x = y := hfg y hy
  have hxs : x ∈ s := hgt hy
  have hgy : ContinuousAt g y := hg.continuousAt (ht.mem_nhds hy)
  set e := extChartAt I x with he
  set e' := extChartAt J y with he'
  set W := s ∩ f ⁻¹' e'.source with hW
  set W' := t ∩ g ⁻¹' e.source with hW'
  have hWo : IsOpen W := hf.continuousOn.isOpen_inter_preimage hs (isOpen_extChartAt_source y)
  have hWo' : IsOpen W' := hg.isOpen_inter_preimage ht (isOpen_extChartAt_source x)
  set S := e.target ∩ e.symm ⁻¹' W with hS
  set T := e'.target ∩ e'.symm ⁻¹' W' with hT
  have hxW : x ∈ W := ⟨hxs, by rw [mem_preimage, hfx]; exact mem_extChartAt_source y⟩
  have hyW : y ∈ W' := ⟨hy, mem_extChartAt_source x⟩
  have hSn : S ∈ 𝓝[range I] e x := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
    exact mem_nhdsWithin_of_mem_nhds
      (((continuousAt_extChartAt_symm (I := I) x)).preimage_mem_nhds
        (hWo.mem_nhds (by rw [extChartAt_to_inv]; exact hxW)))
  have hTn : T ∈ 𝓝[range J] e' y := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin y) ?_
    exact mem_nhdsWithin_of_mem_nhds
      (((continuousAt_extChartAt_symm (I := J) y)).preimage_mem_nhds
        (hWo'.mem_nhds (by rw [extChartAt_to_inv]; exact hyW)))
  have hSmem : e x ∈ S := ⟨mem_extChartAt_target x, by
    rw [mem_preimage, he, extChartAt_to_inv]; exact hxW⟩
  have hTmem : e' y ∈ T := ⟨mem_extChartAt_target y, by
    rw [mem_preimage, he', extChartAt_to_inv]; exact hyW⟩
  have hf' : ContDiffOn ℝ ∞ (e' ∘ f ∘ e.symm) S := (contMDiffOn_iff.1 hf).2 x y
  have hg' : ContinuousOn (e ∘ g ∘ e'.symm) T :=
    (continuousOn_extChartAt x).comp
      (hg.comp ((continuousOn_extChartAt_symm y).mono inter_subset_left) fun z hz => hz.2.1)
      fun z hz => hz.2.2
  have hmaps : MapsTo (e ∘ g ∘ e'.symm) T S := fun z hz => by
    refine ⟨e.map_source hz.2.2, ?_⟩
    rw [mem_preimage, comp_apply, comp_apply, e.left_inv hz.2.2]
    refine ⟨hgt hz.2.1, ?_⟩
    rw [mem_preimage, hfg _ hz.2.1]
    exact e'.map_target hz.1
  have hfg' : ∀ z ∈ T, (e' ∘ f ∘ e.symm) ((e ∘ g ∘ e'.symm) z) = z := fun z hz => by
    simp only [comp_apply, e.left_inv hz.2.2, hfg _ hz.2.1, e'.right_inv hz.1]
  have hga : (e ∘ g ∘ e'.symm) (e' y) = e x := by
    simp only [comp_apply, he', extChartAt_to_inv, ← hx]
  have hd : fderivWithin ℝ (e' ∘ f ∘ e.symm) S (e x) = mfderiv I J f x := by
    have hdf : MDifferentiableAt I J f x :=
      (hf.contMDiffAt (hs.mem_nhds hxs)).mdifferentiableAt (by simp)
    rw [hdf.mfderiv, writtenInExtChartAt, hfx, ← he', ← he]
    exact fderivWithin_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin
      fun z hz => extChartAt_target_subset_range x hz.1)
      ((uniqueDiffOn_extChartAt_inter_preimage x hWo) _ hSmem)
      (((hf' _ hSmem).mono_of_mem_nhdsWithin hSn).differentiableWithinAt (by simp))
  have key := contDiffWithinAt_of_rightInvOn (uniqueDiffOn_extChartAt_inter_preimage x hWo)
    (uniqueDiffOn_extChartAt_inter_preimage y hWo') hf' hg' hmaps hfg' hTmem
    (by rw [hga, hd]; exact hbij y hy)
  exact contMDiffAt_iff.2 ⟨hgy, key.mono_of_mem_nhdsWithin hTn⟩

end Canon
