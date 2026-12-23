/-
The sizes of the images of the faces of a smooth complex in a chart.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement

/-!
# Images of faces in charts

A face on which linear forms of a chart vanish has at most one vertex more than the dimension of
their common kernel, and the images of faces with few vertices do not fill an open set of a
linear projection of a chart.

## Main results

* `NormalSurfaces.Haken.card_le_finrank_ker`, `NormalSurfaces.Haken.exists_notMem_faces`.
-/

open Set Function Geometry Module Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Haken

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K : SimplicialComplex ℝ E} {h : E → M} {φ : OpenPartialHomeomorph M F}

omit [FiniteDimensional ℝ E] in
/-- The vectors of a face span a space of dimension one less than the number of vertices. -/
theorem finrank_vectorSpan_face {s : Finset E} (hs : s ∈ K.faces) :
    finrank ℝ (vectorSpan ℝ (s : Set E)) = s.card - 1 := by
  have := Finset.card_pos.2 (K.nonempty_of_mem_faces hs)
  have h1 : Fintype.card (s : Set E) = s.card - 1 + 1 := by
    simp
    omega
  have h2 := (K.indep hs).finrank_vectorSpan h1
  rwa [show range ((↑) : s → E) = (s : Set E) from Subtype.range_coe] at h2

omit [FiniteDimensional ℝ E] in
/-- A face on which a linear map of a chart vanishes, at one point of which the chart is defined,
has at most one vertex more than the dimension of the kernel. -/
theorem card_le_finrank_ker (hh : IsSmoothComplexIn I K h)
    (hφ : ContMDiffOn I 𝓘(ℝ, F) ∞ φ φ.source) (hφ' : ContMDiffOn 𝓘(ℝ, F) I ∞ φ.symm φ.target)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (hxs : h x ∈ φ.source) (ℓ : F →L[ℝ] G)
    (hzero : ∀ z ∈ convexHull ℝ (s : Set E), h z ∈ φ.source → ℓ (φ (h z)) = 0) :
    s.card ≤ finrank ℝ ℓ.ker + 1 := by
  obtain ⟨g, O, hO, hsub, hg, heq, hinj⟩ := hh.exists_contDiffOn_chart hφ hφ' hs
  set D := fderiv ℝ g x
  have hgx : HasFDerivAt g D x :=
    ((hg.contDiffAt (hO.mem_nhds (hsub ⟨hx, hxs⟩))).differentiableAt (by simp)).hasFDerivAt
  have hline : ∀ y ∈ convexHull ℝ (s : Set E), ℓ (D (y - x)) = 0 := by
    intro y hy
    let L : ℝ → E := fun r => x + r • (y - x)
    have hLd : HasDerivAt L (y - x) 0 := by
      simpa [L] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hd : HasDerivAt (fun r => ℓ (g (L r))) (ℓ (D (y - x))) 0 := by
      have h0 : HasFDerivAt (ℓ ∘ g) (ℓ.comp D) (L 0) := by
        simpa [L] using ℓ.hasFDerivAt.comp x hgx
      exact h0.comp_hasDerivAt 0 hLd
    have hmem : ∀ r ∈ Icc (0 : ℝ) 1, L r ∈ convexHull ℝ (s : Set E) := fun r hr =>
      (convex_convexHull ℝ _).add_smul_sub_mem hx hy hr
    obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1
      (hh.continuousOn.mono (K.convexHull_subset_space hs)) φ.source φ.open_source
    have hev : ∀ᶠ r in 𝓝[Ici 0] (0 : ℝ), L r ∈ U ∧ r ∈ Icc (0 : ℝ) 1 := by
      refine Filter.Eventually.and ?_ (Icc_mem_nhdsGE zero_lt_one)
      refine (hLd.continuousAt.eventually (hU.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      simpa [L] using (hUeq.subset ⟨hxs, hx⟩).1
    have hzero' : (fun r => ℓ (g (L r))) =ᶠ[𝓝[Ici 0] (0 : ℝ)] fun _ => 0 := by
      filter_upwards [hev] with r ⟨hrU, hr⟩
      have hsrc := (hUeq.superset ⟨hrU, hmem r hr⟩).1
      rw [← heq (hmem r hr)]
      exact hzero _ (hmem r hr) hsrc
    have h1 : HasDerivWithinAt (fun r => ℓ (g (L r))) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const _ _ (0 : G)).congr_of_eventuallyEq hzero'
        (hzero'.eq_of_nhdsWithin (self_mem_Ici (a := (0 : ℝ))))
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt h1
  have hker : ∀ w ∈ vectorSpan ℝ (s : Set E), D w ∈ ℓ.ker := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hv
      show ℓ (D (a - b)) = 0
      rw [← sub_sub_sub_cancel_right a b x, map_sub, map_sub, hline a (subset_convexHull ℝ _ ha),
        hline b (subset_convexHull ℝ _ hb), sub_zero]
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul r v _ hv => rw [map_smul]; exact Submodule.smul_mem _ r hv
  let D' : vectorSpan ℝ (s : Set E) →ₗ[ℝ] ℓ.ker :=
    LinearMap.codRestrict ℓ.ker (D.toLinearMap.comp (vectorSpan ℝ (s : Set E)).subtype)
      fun w => hker w w.2
  have hD' : Injective D' := fun a b hab => by
    have h0 : D ((a : E) - b) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hab
    exact sub_eq_zero.1 (Subtype.ext (hinj x ⟨hx, hxs⟩ _ (a - b).2 h0))
  have := LinearMap.finrank_le_finrank_of_injective hD'
  rw [finrank_vectorSpan_face hs] at this
  omega

omit [FiniteDimensional ℝ F] in
/-- Faces with no more vertices than the dimension of a projection of a chart leave out a point of
each set whose projection has an inner point. -/
theorem exists_notMem_faces [FiniteDimensional ℝ G] (hh : IsSmoothComplexIn I K h)
    (hφ : ContMDiffOn I 𝓘(ℝ, F) ∞ φ φ.source) (hφ' : ContMDiffOn 𝓘(ℝ, F) I ∞ φ.symm φ.target)
    (π : F →L[ℝ] G) {A : Set M} (hA : A ⊆ φ.source)
    (hint : (interior ((π ∘ φ) '' A)).Nonempty) :
    ∃ y ∈ A, ∀ t ∈ K.faces, t.card ≤ finrank ℝ G → y ∉ h '' convexHull ℝ (t : Set E) := by
  classical
  by_contra! hno
  set T : Finset (Finset E) := hh.finite.toFinset.filter fun t => t.card ≤ finrank ℝ G
  rcases Nat.eq_zero_or_pos (finrank ℝ G) with hn | hn
  · obtain ⟨_, y, hy, rfl⟩ := hint.mono interior_subset
    obtain ⟨t, ht, hc, -⟩ := hno y hy
    have := Finset.card_pos.2 (K.nonempty_of_mem_faces ht)
    omega
  have hsmall : ∀ t ∈ T,
      dimH ((π ∘ φ) '' (h '' convexHull ℝ (t : Set E) ∩ φ.source)) ≤ (finrank ℝ G - 1 : ℕ) := by
    intro t ht
    simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset] at ht
    obtain ⟨g, O, hO, hsub, hg, heq, -⟩ := hh.exists_contDiffOn_chart hφ hφ' ht.1
    obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces ht.1
    let P : vectorSpan ℝ (t : Set E) → E := fun w => (w : E) + a
    have hP : ContDiff ℝ 1 P := (vectorSpan ℝ (t : Set E)).subtypeL.contDiff.add contDiff_const
    have himg : (π ∘ φ) '' (h '' convexHull ℝ (t : Set E) ∩ φ.source) ⊆
        ((π ∘ g) ∘ P) '' (P ⁻¹' O) := by
      rintro _ ⟨_, ⟨⟨z, hz, rfl⟩, hzs⟩, rfl⟩
      refine ⟨⟨z - a, sub_mem_vectorSpan_of_mem_convexHull hz (subset_convexHull ℝ _ ha)⟩, ?_, ?_⟩
      · simpa [P] using hsub ⟨hz, hzs⟩
      · simp only [Function.comp_apply, P, sub_add_cancel]
        exact congrArg π (heq hz).symm
    refine (dimH_mono himg).trans ((dimH_image_le_of_contDiffAt fun w hw => ?_).trans ?_)
    · exact ((π.contDiff.contDiffAt).comp _
        ((hg.contDiffAt (hO.mem_nhds hw)).of_le (by simp))).comp w hP.contDiffAt
    · rw [finrank_vectorSpan_face ht.1]
      exact_mod_cast Nat.sub_le_sub_right ht.2 1
  have hbound : dimH ((π ∘ φ) '' A) ≤ (finrank ℝ G - 1 : ℕ) := by
    have hcover : (π ∘ φ) '' A ⊆
        ⋃ t ∈ (T : Set (Finset E)), (π ∘ φ) '' (h '' convexHull ℝ (t : Set E) ∩ φ.source) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨t, ht, hc, hyt⟩ := hno y hy
      exact mem_biUnion (show t ∈ T by simp [T, ht, hc]) (mem_image_of_mem _ ⟨hyt, hA hy⟩)
    refine (dimH_mono hcover).trans ?_
    rw [dimH_bUnion T.finite_toSet.countable]
    exact iSup₂_le hsmall
  rw [Real.dimH_of_nonempty_interior hint] at hbound
  have : finrank ℝ G ≤ finrank ℝ G - 1 := by exact_mod_cast hbound
  omega

end NormalSurfaces.Haken
