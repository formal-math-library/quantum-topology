import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Rising
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Setting

/-!
# Rising extension of a simplexwise affine function

On a polyhedral side a function affine on the faces extends below the graph along the flow lines.
Where it vanishes, and is not zero at vertices, the extension rises along some vector, which can be
taken tangent to level zero on that level.

## Main results

* `IsPolyhedralSide.exists_rising_extension`: the extension and the vectors along which it rises.
-/

open Set Geometry Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Maps which agree on a simplex and are strictly differentiable at one of its points have
differentials there which agree on the directions of the simplex. -/
theorem apply_eq_of_eqOn_convexHull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Finset E} {f g : E → F} {A B : E →L[ℝ] F} {x : E} (hf : HasStrictFDerivAt f A x)
    (hg : HasStrictFDerivAt g B x) (hx : x ∈ convexHull ℝ (s : Set E))
    (h : EqOn f g (convexHull ℝ (s : Set E))) {v : E} (hv : v ∈ vectorSpan ℝ (s : Set E)) :
    A v = B v := by
  by_contra hne
  have hC : 0 < ‖A v - B v‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.1 <| (hf.sub hg).isLittleO.def
    (show 0 < ‖A v - B v‖ / (2 * (‖v‖ + 1)) by positivity)
  obtain ⟨a, ⟨ha, -, ha₂⟩, t, ht, hat, hat₁, -⟩ :=
    exists_step_mem_convexHull hx hv (inter_mem hU₁ hU₂)
  have := hU (mk_mem_prod hat₁ ha₂)
  simp only [mem_ofPred_eq, h ha, h hat, Pi.sub_apply, sub_self, add_sub_cancel_left, map_smul,
    zero_sub, norm_neg, sub_apply,
    norm_smul, Real.norm_of_nonneg ht.le] at this
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at this
  nlinarith [mul_pos ht hC, norm_nonneg v]

variable [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {K : SimplicialComplex ℝ E} {h : E → M} {P : E → ℝ} {c : ℝ} {H : M → ℝ} {Φ : ℝ → M → M}
  {X : M → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} {Ω : Set M} {π : M → E}

namespace IsPolyhedralSide

omit [FiniteDimensional ℝ E] in
/-- A face with the least possible values at its vertices lies in the level. -/
theorem vertexMap_eq_of_forall {t : Finset E} (ht : t ∈ K.faces) (hP : ∀ v ∈ t, P v = c) {q : E}
    (hq : q ∈ convexHull ℝ (t : Set E)) : vertexMap K P q = c := by
  rw [vertexMap_eq_affine ht hq (g := ContinuousAffineMap.const ℝ E c)]
  · rfl
  · exact fun v hv ↦ (hP v hv).symm

omit [FiniteDimensional ℝ E] in
/-- The values at the vertices of the face of a point of the level are the least possible. -/
theorem eq_of_mem_openFace (hS : IsPolyhedralSide K h P c H Φ X δ Ω π) {t : Finset E}
    (ht : t ∈ K.faces) {q : E} (hq : q ∈ openFace t) (hqc : vertexMap K P q = c) :
    ∀ v ∈ t, P v = c := by
  obtain ⟨w, hw, hw₁, rfl⟩ := hq
  rw [vertexMap_eq_sum ht (openFace_subset_convexHull t ⟨w, hw, hw₁, rfl⟩),
    Finset.sum_congr rfl fun v hv ↦ by rw [bary_eq ht (fun y hy ↦ (hw y hy).le) hw₁, if_pos hv]]
    at hqc
  have hle : ∀ v ∈ t, c ≤ P v := fun v hv ↦ by
    have := hS.le_level v (K.convexHull_subset_space ht (subset_convexHull ℝ _ hv))
    rwa [vertexMap_vertex ht hv] at this
  have hzero : ∑ v ∈ t, w v * (P v - c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, sub_eq_zero]
    exact hqc
  intro v hv
  have := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
    mul_nonneg (hw u hu).le (sub_nonneg.2 (hle u hu))).1 hzero v hv
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (hw v hv).ne')

/-- On a face in the level the smooth extension of `h` followed by the projection has injective
differential. -/
theorem eq_zero_of_mfderiv_projection (hS : IsPolyhedralSide K h P c H Φ X δ Ω π) {t : Finset E}
    (ht : t ∈ K.faces) (hP : ∀ v ∈ t, P v = c) {p : E} (hp : p ∈ convexHull ℝ (t : Set E))
    (hpΩ : h p ∈ Ω) {g : E → M} {O : Set E} (hO : IsOpen O)
    (htO : convexHull ℝ (t : Set E) ⊆ O) (hg : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ g O)
    (he : EqOn h g (convexHull ℝ (t : Set E))) {z : E} (hz : z ∈ vectorSpan ℝ (t : Set E))
    (h0 : mfderiv 𝓘(ℝ, E) (𝓡 3) (collarProjection H Φ ∘ g) p z = 0) : z = 0 := by
  set r := collarProjection H Φ
  set φ := extChartAt (𝓡 3) (h p)
  set ψ := extChartAt (𝓡 3) (r (h p))
  have hpK := K.convexHull_subset_space ht hp
  have hrg : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ (r ∘ g) p :=
    (hS.collar.contMDiffOn_projection.contMDiffAt
      (hS.collar.isOpen.mem_nhds (he hp ▸ hpΩ))).comp p (hg.contMDiffAt (hO.mem_nhds (htO hp)))
  have hQ := hasStrictFDerivAt_extChartAt hrg
  simp only [Function.comp_apply, ← he hp, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id_eq] at hQ
  obtain ⟨c₁, hc₁, ρ, hρ, hanti⟩ := hS.complex.exists_antilipschitz_chart
    (φ := chartAt (EuclideanSpace ℝ (Fin 3)) (h p)) contMDiffOn_chart contMDiffOn_chart_symm ht hp
    (mem_chart_source _ _)
  obtain ⟨c₀, hc₀, hst⟩ := hS.steep p hpK (vertexMap_eq_of_forall ht hP hp) hpΩ
  refine eq_zero_of_antilipschitz hQ hp (mul_pos hc₀ hc₁) ?_ hz h0
  filter_upwards [hst, prod_mem_nhds (Metric.ball_mem_nhds p hρ) (Metric.ball_mem_nhds p hρ)] with
    q hq hqρ h1 h2
  have h3 := hq (K.convexHull_subset_space ht h1) (K.convexHull_subset_space ht h2)
    (vertexMap_eq_of_forall ht hP h1) (vertexMap_eq_of_forall ht hP h2)
  have h4 := hanti q.1 ⟨h1, hqρ.1⟩ q.2 ⟨h2, hqρ.2⟩
  calc c₀ * c₁ * ‖q.1 - q.2‖ ≤ c₀ * ‖φ (h q.1) - φ (h q.2)‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 hc₀.le
    _ ≤ _ := by rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
          Function.comp_apply, ← he h1, ← he h2]; exact h3

/-- A function affine on the faces without zero at a vertex extends over the collar below the
graph; on its zero set at non-negative height the extension rises along a vector, tangent to
level zero on that level. -/
theorem exists_rising_extension [T2Space M] (hS : IsPolyhedralSide K h P c H Φ X δ Ω π) {G : E → ℝ}
    (hG : ∀ v, G v ≠ 0) {U : Set E} (hU : IsOpen U)
    (hZ : ∀ p ∈ K.space, p ∈ U → vertexMap K G p = 0 → c < vertexMap K P p ∨ h p ∈ Ω) :
    ∃ (O : Set M) (g : M → ℝ), IsOpen O ∧ O ⊆ Ω ∪ interior (h '' K.space) ∧ ContinuousOn g O ∧
      (∀ y, (y ∈ O ∧ g y = 0 ∧ 0 ≤ H y) ↔
        y ∈ h '' {p | p ∈ K.space ∧ p ∈ U ∧ vertexMap K G p = 0} ∨
          (y ∈ Ω ∧ y ∉ h '' K.space ∧ 0 ≤ H y ∧ π y ∈ U ∧ vertexMap K G (π y) = 0)) ∧
      ∀ y ∈ O, g y = 0 → 0 ≤ H y → ∃ v : EuclideanSpace ℝ (Fin 3), RisesAlong g y v ∧
        (H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v = (0 : ℝ)) := by
  classical
  set I := interior (h '' K.space)
  set O := (I ∪ Ω) ∩ sideLift K h π ⁻¹' U
  set g := fun y ↦ vertexMap K G (sideLift K h π y)
  have hfin := hS.complex.finite
  have hO : IsOpen O :=
    hS.continuousOn_sideLift.isOpen_inter_preimage (isOpen_interior.union hS.collar.isOpen) hU
  have hinv : ContinuousOn (Function.invFunOn h K.space) (h '' K.space) :=
    continuousOn_invFunOn hS.complex.isCompact_space hS.complex.continuousOn hS.complex.injOn
  have hinvh : ∀ {p}, p ∈ K.space → Function.invFunOn h K.space (h p) = p :=
    fun hp ↦ hS.complex.injOn.leftInvOn_invFunOn hp
  have hmaps : MapsTo (sideLift K h π) (I ∪ Ω) K.space := fun y hy ↦ by
    by_cases hi : y ∈ h '' K.space
    · rw [sideLift_of_mem hi]; exact Function.invFunOn_mem hi
    · rw [sideLift_of_notMem hi]
      exact (hS.lift_mem y (hy.resolve_left fun hy ↦ hi (interior_subset hy))).1
  have hgO : ContinuousOn g O :=
    ((isPiecewiseAffineOn_vertexMap hfin G).1.comp hS.continuousOn_sideLift hmaps).mono
      inter_subset_left
  refine ⟨O, g, hO, inter_subset_left.trans (union_comm I Ω).le, hgO, fun y ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨hy, hyU⟩, hy0, hH0⟩
    by_cases hi : y ∈ h '' K.space
    · obtain ⟨p, hp, rfl⟩ := hi
      simp only [g, mem_preimage, sideLift_of_mem (mem_image_of_mem h hp), hinvh hp] at hy0 hyU
      exact Or.inl ⟨p, ⟨hp, hyU, hy0⟩, rfl⟩
    · simp only [g, mem_preimage, sideLift_of_notMem hi] at hy0 hyU
      exact Or.inr ⟨hy.resolve_left fun hy ↦ hi (interior_subset hy), hi, hH0, hyU, hy0⟩
  · rintro (⟨p, ⟨hp, hpU, hp0⟩, rfl⟩ | ⟨hy, hi, hH0, hyU, hy0⟩)
    · have hlift : sideLift K h π (h p) = p := by
        rw [sideLift_of_mem (mem_image_of_mem h hp), hinvh hp]
      refine ⟨⟨?_, by rwa [mem_preimage, hlift]⟩, by simp only [g, hlift, hp0],
        (hS.height_pos p hp).le⟩
      exact (hZ p hp hpU hp0).imp (hS.mem_interior p hp) id
    · exact ⟨⟨Or.inr hy, by rwa [mem_preimage, sideLift_of_notMem hi]⟩,
        by simp only [g, sideLift_of_notMem hi, hy0], hH0⟩
  intro y hyO hy0 hH0
  -- the face of the lift and a direction which increases the function
  obtain ⟨p, hpy⟩ : ∃ p, p = sideLift K h π y := ⟨_, rfl⟩
  have hpK : p ∈ K.space := hpy ▸ hmaps hyO.1
  have hp0 : vertexMap K G p = 0 := hpy ▸ hy0
  obtain ⟨s, hs, hps⟩ := exists_face_mem_openFace K hpK
  have hps' : p ∈ convexHull ℝ (s : Set E) := openFace_subset_convexHull s hps
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ s, ∃ b ∈ s, G b < G a := by
    by_contra! hconst
    obtain ⟨w, hw, hw₁, hwp⟩ := hps
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    refine hG v ?_
    rw [vertexMap_eq_affine hs hps' (g := ContinuousAffineMap.const ℝ E (G v))
      fun u hu ↦ le_antisymm (hconst v hv u hu) (hconst u hu v hv)] at hp0
    exact hp0
  set d := a - b
  have hd : ∀ {t : Finset E}, s ⊆ t → d ∈ vectorSpan ℝ (t : Set E) := fun hst ↦
    vsub_mem_vectorSpan ℝ (hst ha) (hst hb)
  obtain ⟨gs, Os, hOs, hsOs, hgs, hes, -⟩ := hS.complex.smooth s hs
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : EuclideanSpace ℝ (Fin 3), w₀ = mfderiv 𝓘(ℝ, E) (𝓡 3) gs p d :=
    ⟨_, rfl⟩
  have hface : ∀ {t : Finset E}, t ∈ K.faces → p ∈ convexHull ℝ (t : Set E) →
      ∀ {gt : E → M} {Ot : Set E}, IsOpen Ot → convexHull ℝ (t : Set E) ⊆ Ot →
      ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ gt Ot → EqOn h gt (convexHull ℝ (t : Set E)) →
      (mfderiv 𝓘(ℝ, E) (𝓡 3) gt p d : EuclideanSpace ℝ (Fin 3)) = w₀ := by
    intro t ht hpt gt Ot hOt htOt hgt het
    have hst := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 (face_subset_of_mem hs ht hps hpt))
    have h1 := hasStrictFDerivAt_extChartAt (hgt.contMDiffAt (hOt.mem_nhds (htOt hpt)))
    have h2 := hasStrictFDerivAt_extChartAt (hgs.contMDiffAt (hOs.mem_nhds (hsOs hps')))
    simp only [← het hpt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id_eq] at h1
    simp only [← hes hps', extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id_eq] at h2
    rw [hw₀]
    exact apply_eq_of_eqOn_convexHull h1 h2 hps'
      (fun z hz ↦ by simp only [Function.comp_apply, ← het (hst hz), ← hes hz]) (hd subset_rfl)
  have haff : ∀ {t : Finset E}, t ∈ K.faces → p ∈ convexHull ℝ (t : Set E) →
      d ∈ vectorSpan ℝ (t : Set E) ∧ ∃ ℓ : E →L[ℝ] ℝ, 0 < ℓ d ∧
        ∀ q ∈ convexHull ℝ (t : Set E), ∀ q' ∈ convexHull ℝ (t : Set E),
          vertexMap K G q - vertexMap K G q' = ℓ (q - q') := by
    intro t ht hpt
    obtain ⟨f, hf⟩ := exists_affine_interpolation (K.indep ht) G
    have hst := face_subset_of_mem hs ht hps hpt
    have hsub : ∀ q q', f q - f q' = f.contLinear (q - q') := fun q q' ↦ by
      simpa [vsub_eq_sub] using (f.contLinear_map_vsub q q').symm
    refine ⟨hd hst, f.contLinear, ?_, fun q hq q' hq' ↦ ?_⟩
    · rw [← hsub, hf a (hst ha), hf b (hst hb)]; exact sub_pos.2 hab
    · rw [vertexMap_eq_affine ht hq hf, vertexMap_eq_affine ht hq' hf, hsub]
  -- pieces in the image
  have := hfin.to_subtype
  set φ := extChartAt (𝓡 3) y
  let A : K.faces → Set M := fun t ↦ h '' convexHull ℝ ((t : Finset E) : Set E)
  have hAcl : ∀ t, IsClosed (A t) := fun t ↦
    ((t.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (hS.complex.continuousOn.mono (K.convexHull_subset_space t.2))).isClosed
  have hA : ∀ t, y ∈ A t → RisesWithinAt (g ∘ φ.symm) w₀ (φ.target ∩ φ.symm ⁻¹' A t) (φ y) := by
    rintro ⟨t, ht⟩ ⟨q, hq, hqy⟩
    have hqK := K.convexHull_subset_space ht hq
    have hyK : y ∈ h '' K.space := ⟨q, hqK, hqy⟩
    obtain rfl : q = p := by rw [hpy, sideLift_of_mem hyK, ← hqy, hinvh hqK]
    obtain ⟨hdt, ℓ, hℓ, hGt⟩ := haff ht hq
    obtain ⟨gt, Ot, hOt, htOt, hgt, het, hinjt⟩ := hS.complex.smooth t ht
    refine (risesWithinAt_lift_face hOt htOt hgt hq isOpen_univ (contMDiffOn_id (M := M))
      (mem_univ y) (mem_univ _) (by simp [← het hq, hqy]) (B := A ⟨t, ht⟩)
      (Λ := Function.invFunOn h K.space) (fun z hz ↦ ?_) (fun z hz ↦ ?_) ?_ (hinjt q hq) hGt hdt
      hℓ (w := w₀) ?_).congr (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    · obtain ⟨q', hq', rfl⟩ := hz
      rwa [hinvh (K.convexHull_subset_space ht hq')]
    · obtain ⟨q', hq', rfl⟩ := hz
      rw [hinvh (K.convexHull_subset_space ht hq'), id, id, het hq']
    · have : ContinuousWithinAt (Function.invFunOn h K.space) (A ⟨t, ht⟩) y :=
        (hinv y hyK).mono (image_mono (K.convexHull_subset_space ht))
      rwa [ContinuousWithinAt, ← hqy, hinvh hqK, hqy] at this
    · rw [mfderiv_id]
      exact hface ht hq hOt htOt hgt het
    · simp only [g, Function.comp_apply]
      rw [sideLift_of_mem (image_mono (K.convexHull_subset_space ht) hz.2)]
  by_cases hyI : y ∈ I
  · refine ⟨w₀, RisesAlong.of_closed_cover ((isOpen_interior.inter hO).mem_nhds ⟨hyI, hyO⟩)
      (hgO.mono inter_subset_right) hAcl (fun z hz ↦ ?_) hA, fun h0 ↦ ?_⟩
    · obtain ⟨q, hq, rfl⟩ := interior_subset hz.1
      obtain ⟨t, ht, hqt⟩ := SimplicialComplex.mem_space_iff.1 hq
      exact mem_iUnion.2 ⟨⟨t, ht⟩, q, hqt, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := interior_subset hyI
      exact absurd h0 (hS.height_pos q hq).ne'
  -- at and below the graph
  have hyΩ : y ∈ Ω := hyO.1.resolve_left hyI
  have hπy : π y = p := by
    by_cases hi : y ∈ h '' K.space
    swap
    · rw [hpy, sideLift_of_notMem hi]
    obtain ⟨q, hq, rfl⟩ := hi
    rw [hpy, sideLift_of_mem (mem_image_of_mem h hq), hinvh hq]
    exact hS.lift_level q hq
      (((hS.le_level q hq).eq_or_lt).resolve_right fun hlt ↦ hyI (hS.mem_interior q hq hlt)).symm
      hyΩ
  obtain ⟨-, hpc, hpΩ⟩ := hπy ▸ hS.lift_mem y hyΩ
  set r := collarProjection H Φ
  have hrp : r (h p) = r y := hπy ▸ hS.projection_lift y hyΩ
  obtain ⟨w, hwr, hwH, hwA⟩ : ∃ w : EuclideanSpace ℝ (Fin 3),
      (mfderiv (𝓡 3) (𝓡 3) r y w : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) r (h p) w₀ ∧
      (H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y w = (0 : ℝ)) ∧ (y ∈ h '' K.space → w = w₀) := by
    by_cases hi : y ∈ h '' K.space
    · obtain ⟨q, hq, rfl⟩ := hi
      obtain rfl : q = p := by rw [hpy, sideLift_of_mem (mem_image_of_mem h hq), hinvh hq]
      exact ⟨w₀, rfl, fun h0 ↦ absurd h0 (hS.height_pos q hq).ne', fun _ ↦ rfl⟩
    · obtain ⟨w, h1, h2⟩ := hS.collar.exists_level_lift hpΩ hyΩ hrp w₀
      exact ⟨w, h1, fun _ ↦ h2, fun h ↦ absurd h hi⟩
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨C, hC, hCsub, hCc⟩ :=
    local_compact_nhds ((hO.inter hS.collar.isOpen).mem_nhds ⟨hyO, hyΩ⟩)
  have hCΩ : C ⊆ Ω := hCsub.trans inter_subset_right
  let L := {t : K.faces // ∀ v ∈ (t : Finset E), P v = c}
  let B : L → Set M := fun t ↦
    {z ∈ C | H z ≤ H (h (π z))} ∩ π ⁻¹' convexHull ℝ ((t.1 : Finset E) : Set E)
  have hBcl : ∀ t, IsClosed (B t) := fun t ↦ by
    have h1 : ContinuousOn (fun z ↦ H (h (π z))) C :=
      hS.collar.smooth.continuousOn.comp
        (hS.complex.continuousOn.comp (hS.continuousOn_lift.mono hCΩ)
          fun z hz ↦ (hS.lift_mem z (hCΩ hz)).1) fun z hz ↦ (hS.lift_mem z (hCΩ hz)).2.2
    exact ((hS.continuousOn_lift.mono hCΩ).mono fun z hz ↦ hz.1).preimage_isClosed_of_isClosed
      (hCc.isClosed.isClosed_le (hS.collar.smooth.continuousOn.mono hCΩ) h1)
      ((t.1.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed)
  refine ⟨w, RisesAlong.of_closed_cover (ι := K.faces ⊕ L) (A := Sum.elim A B)
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hC)) (hgO.mono fun z hz ↦
      (hCsub (interior_subset hz)).1) (Sum.forall.2 ⟨hAcl, hBcl⟩) (fun z hz ↦ ?_)
    (Sum.forall.2 ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩), hwH⟩
  · by_cases hi : z ∈ h '' K.space
    · obtain ⟨q, hq, rfl⟩ := hi
      obtain ⟨t, ht, hqt⟩ := SimplicialComplex.mem_space_iff.1 hq
      exact mem_iUnion.2 ⟨Sum.inl ⟨t, ht⟩, q, hqt, rfl⟩
    · have hzC := interior_subset hz
      obtain ⟨h1, h2, -⟩ := hS.lift_mem z (hCΩ hzC)
      obtain ⟨t, ht, hqt⟩ := exists_face_mem_openFace K h1
      refine mem_iUnion.2 ⟨Sum.inr ⟨⟨t, ht⟩, hS.eq_of_mem_openFace ht hqt h2⟩,
        ⟨hzC, le_of_lt (lt_of_not_ge fun hle ↦ hi ((hS.mem_image_iff z (hCΩ hzC)).2 hle))⟩,
        openFace_subset_convexHull t hqt⟩
  · rw [hwA (image_mono (K.convexHull_subset_space t.2) ht)]
    exact hA t ht
  obtain ⟨⟨t, htK⟩, htP⟩ := t
  obtain ⟨⟨hyC, -⟩, hpt⟩ := ht
  rw [mem_preimage, hπy] at hpt
  obtain ⟨hdt, ℓ, hℓ, hGt⟩ := haff htK hpt
  obtain ⟨gt, Ot, hOt, htOt, hgt, het, -⟩ := hS.complex.smooth t htK
  refine (risesWithinAt_lift_face hOt htOt hgt hpt hS.collar.isOpen
    hS.collar.contMDiffOn_projection hyΩ (het hpt ▸ hpΩ) (by rw [← het hpt]; exact hrp)
    (B := B ⟨⟨t, htK⟩, htP⟩) (Λ := π) (fun z hz ↦ hz.2) (fun z hz ↦ ?_) ?_
    (fun z hz h0 ↦ hS.eq_zero_of_mfderiv_projection htK htP hpt hpΩ hOt htOt hgt het hz h0)
    hGt hdt hℓ (w := w) ?_).congr (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
  · rw [← het hz.2]; exact hS.projection_lift z (hCΩ hz.1.1)
  · have : ContinuousWithinAt π Ω y := hS.continuousOn_lift y hyΩ
    rw [ContinuousWithinAt, hπy] at this
    exact this.mono_left (nhdsWithin_mono y fun z hz ↦ hCΩ hz.1.1)
  · have hgtd : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) gt p :=
      (hgt.contMDiffAt (hOt.mem_nhds (htOt hpt))).mdifferentiableAt (by simp)
    have hrd : MDifferentiableAt (𝓡 3) (𝓡 3) r (gt p) :=
      (hS.collar.contMDiffOn_projection.contMDiffAt
        (hS.collar.isOpen.mem_nhds (het hpt ▸ hpΩ))).mdifferentiableAt (by simp)
    refine (mfderiv_comp_apply p hrd hgtd d).trans (Eq.trans ?_ hwr.symm)
    rw [hface htK hpt hOt htOt hgt het]
    exact congrArg (fun q ↦ (mfderiv (𝓡 3) (𝓡 3) r q w₀ : EuclideanSpace ℝ (Fin 3))) (het hpt).symm
  · simp only [g, Function.comp_apply]
    rw [hS.sideLift_eq_lift (hCΩ hz.2.1.1) hz.2.1.2]

end IsPolyhedralSide

end Canon

end
