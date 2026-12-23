import Canon.Other.Proofs.Lemmas.Analysis.SimplexDirection
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Smooth complexes in a manifold

A finite complex mapped into a manifold injectively, smoothly on each face and there with
injective differential. In a smooth chart the map is bi-Lipschitz near each point of a face, and
a map which is continuously differentiable and bi-Lipschitz on a face has injective differential
along it.
-/

open Set Filter Geometry
open scoped Manifold ContDiff Topology

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : SimplicialComplex ℝ E} {h : E → M}

/-- A convex hull has the vector span of the set. -/
theorem vectorSpan_convexHull (s : Set E) : vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
  rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]

/-- A finite complex mapped injectively into a manifold, on each face as the restriction of a
smooth map whose differential is injective along the face. -/
structure IsSmoothComplex (K : SimplicialComplex ℝ E) (h : E → M) : Prop where
  /-- The complex is finite. -/
  finite : K.faces.Finite
  /-- The map is injective on the space. -/
  injOn : InjOn h K.space
  /-- On each face the map extends to a smooth map with injective differential along the face. -/
  smooth : ∀ s ∈ K.faces, ∃ (g : E → M) (O : Set E), IsOpen O ∧ convexHull ℝ (s : Set E) ⊆ O ∧
    ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ g O ∧ EqOn h g (convexHull ℝ (s : Set E)) ∧
    ∀ x ∈ convexHull ℝ (s : Set E), ∀ w ∈ vectorSpan ℝ (s : Set E),
      mfderiv 𝓘(ℝ, E) (𝓡 3) g x w = 0 → w = 0

namespace IsSmoothComplex

/-- The map is continuous on the space. -/
theorem continuousOn (hh : IsSmoothComplex K h) : ContinuousOn h K.space := by
  have := hh.finite.to_subtype
  have hlf : LocallyFinite fun t : K.faces ↦ convexHull ℝ ((t : Finset E) : Set E) :=
    locallyFinite_of_finite _
  refine (hlf.continuousOn_iUnion (fun t ↦ t.1.finite_toSet.isClosed_convexHull ℝ) fun t ↦ ?_).mono
    fun x hx ↦ ?_
  · obtain ⟨g, O, -, hsub, hg, heq, -⟩ := hh.smooth t t.2
    exact (hg.continuousOn.mono hsub).congr heq
  · obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt⟩

/-- The space of a smooth complex is compact. -/
theorem isCompact_space (hh : IsSmoothComplex K h) : IsCompact K.space := by
  rw [SimplicialComplex.space]
  exact hh.finite.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- The image of a smooth complex is compact. -/
theorem isCompact_image (hh : IsSmoothComplex K h) : IsCompact (h '' K.space) :=
  hh.isCompact_space.image_of_continuousOn hh.continuousOn

/-- On a part of a face the map extends to a smooth map with injective differential along it. -/
theorem exists_smooth_of_subset (hh : IsSmoothComplex K h) {s t : Finset E} (ht : t ∈ K.faces)
    (hst : (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    ∃ (g : E → M) (O : Set E), IsOpen O ∧ convexHull ℝ (s : Set E) ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ g O ∧ EqOn h g (convexHull ℝ (s : Set E)) ∧
      ∀ x ∈ convexHull ℝ (s : Set E), ∀ w ∈ vectorSpan ℝ (s : Set E),
        mfderiv 𝓘(ℝ, E) (𝓡 3) g x w = 0 → w = 0 := by
  obtain ⟨g, O, hO, htO, hg, heq, hinj⟩ := hh.smooth t ht
  have hst' : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
    convexHull_min hst (convex_convexHull ℝ _)
  refine ⟨g, O, hO, hst'.trans htO, hg, heq.mono hst', fun x hx w hw ↦ hinj x (hst' hx) w ?_⟩
  exact vectorSpan_convexHull (t : Set E) ▸ vectorSpan_mono ℝ hst hw

/-- A finite complex each face of which lies in a face of a smooth complex is one. -/
theorem of_exists_face {K' : SimplicialComplex ℝ E} (hh : IsSmoothComplex K h)
    (hfin : K'.faces.Finite)
    (hface : ∀ s ∈ K'.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    IsSmoothComplex K' h := by
  refine ⟨hfin, hh.injOn.mono fun x hx ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht, hst⟩ := hface s hs
    exact K.convexHull_subset_space ht (convexHull_min hst (convex_convexHull ℝ _) hxs)
  · obtain ⟨t, ht, hst⟩ := hface s hs
    exact hh.exists_smooth_of_subset ht hst

/-- A finite subdivision of a smooth complex is one. -/
theorem of_isSubdivision {K' : SimplicialComplex ℝ E} (hh : IsSmoothComplex K h)
    (hfin : K'.faces.Finite) (hsub : IsSubdivision K' K) : IsSmoothComplex K' h :=
  hh.of_exists_face hfin hsub.exists_face

/-- On the part of a face which lies in the domain of a smooth chart the map reads in the chart
as a smooth map on an open set, with injective differential along the face. -/
theorem exists_contDiffOn_chart (hh : IsSmoothComplex K h) {φ : OpenPartialHomeomorph M F}
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, F) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, F) (𝓡 3) ∞ φ.symm φ.target)
    {s : Finset E} (hs : s ∈ K.faces) :
    ∃ (G : E → F) (O : Set E), IsOpen O ∧ convexHull ℝ (s : Set E) ∩ h ⁻¹' φ.source ⊆ O ∧
      ContDiffOn ℝ ∞ G O ∧ EqOn (φ ∘ h) G (convexHull ℝ (s : Set E)) ∧
      ∀ x ∈ convexHull ℝ (s : Set E) ∩ h ⁻¹' φ.source, ∀ w ∈ vectorSpan ℝ (s : Set E),
        fderiv ℝ G x w = 0 → w = 0 := by
  obtain ⟨g, O, hO, hsub, hg, heq, hinj⟩ := hh.smooth s hs
  have hO' : IsOpen (O ∩ g ⁻¹' φ.source) := hg.continuousOn.isOpen_inter_preimage hO φ.open_source
  refine ⟨φ ∘ g, _, hO', fun x hx ↦ ⟨hsub hx.1, ?_⟩,
    contMDiffOn_iff_contDiffOn.1 (hφ.comp (hg.mono inter_subset_left) fun x hx ↦ hx.2),
    fun x hx ↦ congrArg φ (heq hx), fun x ⟨hx, hxs⟩ w hw h0 ↦ hinj x hx w hw ?_⟩
  · simpa [mem_preimage, ← heq hx.1] using hx.2
  have hxs' : g x ∈ φ.source := heq hx ▸ hxs
  have hφd : φ.MDifferentiable (𝓡 3) 𝓘(ℝ, F) :=
    ⟨hφ.mdifferentiableOn (by simp), hφ'.mdifferentiableOn (by simp)⟩
  have hgd : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) g x :=
    (hg.contMDiffAt (hO.mem_nhds (hsub hx))).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, mfderiv_comp x (hφd.mdifferentiableAt hxs') hgd] at h0
  exact hφd.mfderiv_injective hxs' (h0.trans (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, F) φ (g x))).symm)

/-- In a smooth chart the map is bi-Lipschitz near each point of a face. -/
theorem exists_antilipschitz_chart [FiniteDimensional ℝ E] (hh : IsSmoothComplex K h)
    {φ : OpenPartialHomeomorph M F}
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, F) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, F) (𝓡 3) ∞ φ.symm φ.target)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (hxs : h x ∈ φ.source) :
    ∃ c > 0, ∃ r > 0, ∀ a ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x r,
      ∀ b ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x r,
        c * ‖a - b‖ ≤ ‖φ (h a) - φ (h b)‖ := by
  obtain ⟨G, O, hO, hsub, hG, heq, hinj⟩ := hh.exists_contDiffOn_chart hφ hφ' hs
  have hstrict : HasStrictFDerivAt G (fderiv ℝ G x) x :=
    (hG.contDiffAt (hO.mem_nhds (hsub ⟨hx, hxs⟩))).hasStrictFDerivAt (by simp)
  set A := fderiv ℝ G x
  have hker : ((A : E →ₗ[ℝ] F).comp (vectorSpan ℝ (s : Set E)).subtype).ker = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun w hw ↦ Subtype.ext (hinj x ⟨hx, hxs⟩ w w.2 hw)
  obtain ⟨C, hC, hCA⟩ := LinearMap.exists_antilipschitzWith _ hker
  obtain ⟨U, hU, hUA⟩ := hstrict.approximates_deriv_on_nhds (c := (2 * C)⁻¹)
    (Or.inr (by positivity))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨(2 * C : ℝ)⁻¹, by positivity, r, hr, fun a ha b hb ↦ ?_⟩
  have hab : a - b ∈ vectorSpan ℝ (s : Set E) := sub_mem_vectorSpan_of_mem_convexHull ha.1 hb.1
  have h₁ : ‖a - b‖ ≤ C * ‖A (a - b)‖ := by
    simpa [dist_eq_norm] using hCA.le_mul_dist ⟨a - b, hab⟩ 0
  have h₂ : ‖G a - G b - A (a - b)‖ ≤ (2 * C : ℝ)⁻¹ * ‖a - b‖ := by
    simpa using hUA a (hball ha.2) b (hball hb.2)
  have h₃ : (C : ℝ)⁻¹ * ‖a - b‖ ≤ ‖A (a - b)‖ := by
    rwa [inv_mul_le_iff₀ (by exact_mod_cast hC)]
  have h₄ : ‖A (a - b)‖ ≤ ‖G a - G b‖ + ‖G a - G b - A (a - b)‖ := norm_le_norm_add_norm_sub _ _
  rw [show φ (h a) = G a from heq ha.1, show φ (h b) = G b from heq hb.1]
  have h₅ : (C : ℝ)⁻¹ = (2 * C : ℝ)⁻¹ + (2 * C : ℝ)⁻¹ := by field_simp; ring
  rw [h₅, add_mul] at h₃
  linarith

end IsSmoothComplex

/-- A map which is differentiable strictly at a point of a simplex and bi-Lipschitz on the simplex
nearby has injective differential along the simplex. -/
theorem eq_zero_of_antilipschitz {s : Finset E} {G : E → F} {A : E →L[ℝ] F} {x : E}
    (hG : HasStrictFDerivAt G A x) (hx : x ∈ convexHull ℝ (s : Set E)) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ p in 𝓝 (x, x), p.1 ∈ convexHull ℝ (s : Set E) → p.2 ∈ convexHull ℝ (s : Set E) →
      c * ‖p.1 - p.2‖ ≤ ‖G p.1 - G p.2‖) {w : E} (hw : w ∈ vectorSpan ℝ (s : Set E))
    (h0 : A w = 0) : w = 0 := by
  by_contra hne'
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hne'
  obtain ⟨U, hU, hUA⟩ := hG.approximates_deriv_on_nhds (c := ⟨c / 2, by positivity⟩)
    (Or.inr (show (0 : ℝ) < c / 2 by positivity))
  obtain ⟨W, hW, W', hW', hWA⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨a, ⟨ha, ⟨⟨haU, -⟩, haW'⟩⟩, t, ht, hat, ⟨hatU, hatW⟩, -⟩ :=
    exists_step_mem_convexHull hx hw (inter_mem (inter_mem hU hW) hW')
  have h₂ := hUA (a + t • w) hatU a haU
  have h₃ : c * ‖a + t • w - a‖ ≤ ‖G (a + t • w) - G a‖ :=
    hWA (mk_mem_prod hatW haW') hat ha
  rw [add_sub_cancel_left] at h₂ h₃
  rw [map_smul, h0, smul_zero, sub_zero] at h₂
  have hpos : 0 < ‖t • w‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_pos ht hwn
  have h₄ : ‖G (a + t • w) - G a‖ ≤ c / 2 * ‖t • w‖ := h₂
  nlinarith

end Canon
