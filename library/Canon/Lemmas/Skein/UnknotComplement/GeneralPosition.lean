/-
General position by a family of diffeomorphisms: a chart onto an open set into which every
compact set can be moved induces a surjection of skein modules.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.GeneralPosition

/-!
# General position by a family of diffeomorphisms

Let `j : M → M'` be a smooth injective orientation-preserving map of 3-manifolds, `M` without
boundary.  If every compact subset of `M'` is carried into the range of `j` by the end of a smooth
one-parameter family of diffeomorphisms of `M'` starting at the identity, then every framed link
of `M'` is isotopic to the image under `j` of a framed link of `M`, and `j` induces a surjection
of Kauffman bracket skein modules.

## Main results

* `Skein.SkeinModule.surjective_map_of_forall_exists_family`: the surjection of skein modules.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']

/-- **Surjectivity from general position by a family of diffeomorphisms.**  Let `j : M → M'` be
a smooth injective orientation-preserving map, and suppose that for every compact subset `K` of
`M'` there is a smooth family `F u` of maps of `M'`, with smooth two-sided inverses `G u` for `u`
in `[0, 1]`, such that `F 0` is the identity and `F 1` carries `K` into the range of `j`.  Then
the map of skein modules induced by `j` is surjective. -/
theorem SkeinModule.surjective_map_of_forall_exists_family {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j)
    (hmove : ∀ K : Set M', IsCompact K → ∃ F G : ℝ → M' → M',
      ContMDiff (𝓘(ℝ, ℝ).prod I') I' ∞ (fun p : ℝ × M' => F p.1 p.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ContMDiff I' I' ∞ (G u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, G u (F u x) = x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y, F u (G u y) = y) ∧ (∀ x, F 0 x = x) ∧ F 1 '' K ⊆ range j)
    (R : Type*) [CommRing R] (A : Rˣ) : Surjective (SkeinModule.map o o' R A j) := by
  have hbij : ∀ x, Bijective (mfderiv I I' j x) := fun x =>
    ⟨injective_mfderiv_of_preservesAt (ho x), surjective_mfderiv_of_preservesAt (ho x)⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← SkeinModule.span_range_mk o' R A,
    Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL : (L : Set M') = bandSet b := hL
  obtain ⟨F, G, hF, hG, hGF, hFG, hF0, hFK⟩ := hmove _ L.isCompact_coe
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hF1 : ContMDiff I' I' ∞ (F 1) := hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hc : IsBandFamily I' fun i p => F 1 (b i p) :=
    hb.comp_of_injOn hF1 (LeftInverse.injective (hGF 1 h1)).injOn
      (fun x _ => injective_mfderiv_of_leftInverse (hF1.mdifferentiableAt (by simp))
        ((hG 1 h1).mdifferentiableAt (by simp)) (hGF 1 h1))
      fun x hx => by
        obtain ⟨i, s, t, ht, rfl⟩ := hx
        exact isInteriorPoint_of_rightInverse (hF1.mdifferentiable (by simp))
          ((hG 1 h1).mdifferentiable (by simp)) (hGF 1 h1) (hFG 1 h1) (hb.2.2.2.2 i s t ht)
  let L₁ : FramedLink I' M' := ⟨bandSet fun i p => F 1 (b i p), n, _, hc, rfl⟩
  have h01 : L.BandIsotopic L₁ := by
    refine FramedLink.bandIsotopic_of_inverse_families (L := L) F G hF hG hGF hFG ?_ ?_
    · rw [(funext hF0 : F 0 = id), image_id]
    · rw [hL]
      exact bandSet_comp (F 1) b
  haveI : T2Space M := T2Space.of_injective_continuous hinj hj.continuous
  obtain ⟨K, hK⟩ := hc.exists_framedLink_image_eq hj hinj hbij (by
    rw [bandSet_comp (F 1) b, ← hL]
    exact hFK)
  refine ⟨SkeinModule.mk o R A K, ?_⟩
  rw [SkeinModule.map_mk_of_coe_eq hj hinj ho (L' := L₁) hK.symm]
  exact (SkeinModule.mk_eq_of_isotopic o' R A h01.isotopic).symm

end Skein
