/-
Triangulations of the round sphere by simplicial fans.
-/
import Canon.DefectTQFT.RTDefect.SimplexSign
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SphereTriangulationClass
import Canon.Lemmas.Triangulation.SpherePositiveOrdering

/-!
# Fans and triangulations of the sphere

Finitely many simplicial cones that fill `ℝⁿ⁺¹` and meet in faces cut the unit sphere into
simplices.  This is a triangulation of class `C¹`, and an ordering of a simplex of the top dimension
is positive exactly when the vectors of its vertices have positive determinant.

## Main results

* `Supplements.exists_radialHomeomorph`: the triangulation.
* `Supplements.isOfClass_radial`: it is of class `C¹`.
* `Supplements.hasSimplexSign_radial`: the orientations of its simplices.
-/

open scoped Manifold ContDiff
open Set Metric Module AbstractSimplicialComplex Manifold

noncomputable section

namespace Supplements

variable {n N : ℕ} {K : AbstractSimplicialComplex (Fin N)}
  {a : Fin N → EuclideanSpace ℝ (Fin (n + 1))}

/-- The vectors of a complete fan give a homeomorphism of its complex with the sphere. -/
theorem exists_radialHomeomorph {S : Finset (Finset (Fin N))}
    (hS : ∀ s ∈ K.faces, ∃ t ∈ S, s ⊆ t) (hS' : ∀ t ∈ S, t ∈ K.faces)
    (h : InjOn (fun z : Fin N → ℝ => ∑ i, z i • a i)
      {z | (∀ i, 0 ≤ z i) ∧ ∃ σ ∈ S, ∀ i ∉ σ, z i = 0})
    (h' : SurjOn (fun z : Fin N → ℝ => ∑ i, z i • a i)
      {z | (∀ i, 0 ≤ z i) ∧ ∃ σ ∈ S, ∀ i ∉ σ, z i = 0} univ) :
    ∃ e : K.stdRealization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ z, (e z : EuclideanSpace ℝ (Fin (n + 1))) =
        ‖∑ i, z.1 i • a i‖⁻¹ • ∑ i, z.1 i • a i := by
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hK (z : K.stdRealization) : ∃ σ ∈ S, ∀ i ∉ σ, z.1 i = 0 := by
    obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 z.2
    obtain ⟨t, ht, hst⟩ := hS s hs
    exact ⟨t, ht, fun i hi => hz.2 i fun hi' => hi (hst hi')⟩
  have hz (z : K.stdRealization) : z.1 ∈ stdSimplex ℝ (Fin N) :=
    realization_subset_stdSimplex K z.2
  have hc (z : K.stdRealization) (c : ℝ) (hc : 0 ≤ c) :
      c • z.1 ∈ {z : Fin N → ℝ | (∀ i, 0 ≤ z i) ∧ ∃ σ ∈ S, ∀ i ∉ σ, z i = 0} := by
    obtain ⟨σ, hσ, h⟩ := hK z
    exact ⟨fun i => mul_nonneg hc ((hz z).1 i), σ, hσ, fun i hi => by simp [h i hi]⟩
  have hsm (c : ℝ) (z : Fin N → ℝ) : ∑ i, (c • z) i • a i = c • ∑ i, z i • a i := by
    simp [Finset.smul_sum, mul_smul]
  have h0 (z : K.stdRealization) : ∑ i, z.1 i • a i ≠ 0 := fun h1 => by
    have h2 := h (hc z 1 zero_le_one) (hc z 0 le_rfl) (by
      simp only [hsm, h1, smul_zero])
    have h3 := (hz z).2
    rw [one_smul, zero_smul] at h2
    simp [h2] at h3
  let f (z : K.stdRealization) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    SphereCone.radial x₀ (∑ i, z.1 i • a i)
  have hf (z : K.stdRealization) : (f z : EuclideanSpace ℝ (Fin (n + 1))) =
      ‖∑ i, z.1 i • a i‖⁻¹ • ∑ i, z.1 i • a i := SphereCone.coe_radial _ (h0 z)
  have hcont : Continuous f := (SphereCone.continuousOn_radial x₀).comp_continuous
    (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) h0
  have hbij : Function.Bijective f := by
    constructor
    · intro y z hyz
      have h1 := congrArg (Subtype.val : _ → EuclideanSpace ℝ (Fin (n + 1))) hyz
      rw [hf, hf, ← hsm, ← hsm] at h1
      have h2 := h (hc y _ (by positivity)) (hc z _ (by positivity)) h1
      have h3 := congrArg (fun w : Fin N → ℝ => ∑ i, w i) h2
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (hz y).2, (hz z).2, mul_one] at h3
      rw [h3] at h2
      exact Subtype.ext (smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 (h0 z))) h2)
    · intro x
      obtain ⟨z, ⟨hz0, σ, hσ, hzσ⟩, hzx⟩ := h' (mem_univ (x : EuclideanSpace ℝ (Fin (n + 1))))
      have hpos : 0 < ∑ i, z i := by
        refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hz0 i) fun h1 => ?_
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hz0 i).1 h1.symm
        refine ne_zero_of_mem_unit_sphere x (hzx.symm.trans ?_)
        exact Finset.sum_eq_zero fun i hi => by rw [h2 i hi, zero_smul]
      have hmem : (∑ i, z i)⁻¹ • z ∈ K.stdRealization := by
        refine closedFace_subset_realization K (hS' σ hσ) ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
        · exact mul_nonneg (inv_nonneg.2 hpos.le) (hz0 i)
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          exact inv_mul_cancel₀ hpos.ne'
        · simp [hzσ i hi]
      refine ⟨⟨_, hmem⟩, ?_⟩
      show SphereCone.radial x₀ (∑ i, ((∑ i, z i)⁻¹ • z) i • a i) = x
      rw [hsm, show ∑ i, z i • a i = x from hzx]
      exact SphereCone.radial_smul x₀ (inv_pos.2 hpos) x
  have : CompactSpace K.stdRealization := isCompact_iff_compactSpace.1 (isCompact_realization K)
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), hf⟩

variable {e : K.stdRealization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
  (he : ∀ z, (e z : EuclideanSpace ℝ (Fin (n + 1))) = ‖∑ i, z.1 i • a i‖⁻¹ • ∑ i, z.1 i • a i)

include he

/-- The point of a point of the complex is not the origin. -/
theorem sum_smul_ne_zero (z : K.stdRealization) : ∑ i, z.1 i • a i ≠ 0 := fun h =>
  ne_zero_of_mem_unit_sphere (e z) (by rw [he, h, smul_zero])

/-- The triangulation of the sphere by a fan is of class `C¹`. -/
theorem isOfClass_radial
    (ha : ∀ s ∈ K.faces, ∀ z : Fin N → ℝ, (∀ i ∉ s, z i = 0) → ∑ i, z i • a i = 0 → z = 0) :
    TriangulationB.IsOfClass (𝓡 n) 1 (.ofHomeomorph K e) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let A : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (Fintype.linearCombination ℝ a).toContinuousLinearMap
  have hA (z : Fin N → ℝ) : A z = ∑ i, z i • a i := Fintype.linearCombination_apply ℝ a z
  have h0 (z : K.stdRealization) : A z.1 ≠ 0 := hA z.1 ▸ sum_smul_ne_zero he z
  refine ⟨le_rfl, fun s hs => ⟨fun z => SphereCone.radial x₀ (A z), fun z _ => Subtype.ext ?_,
    ?_, fun y hy L hL v hv hv0 hLv => ?_⟩⟩
  · rw [SphereCone.coe_radial x₀ (h0 z), hA]
    exact (he z).symm
  · exact ((SphereCone.contMDiffOn_radial (n := n) x₀).comp A.contMDiff.contMDiffOn
      fun y hy => h0 ⟨y, closedFace_subset_realization K hs hy⟩).of_le (mod_cast le_top)
  · have hy0 : A y ≠ 0 := h0 ⟨y, closedFace_subset_realization K hs hy⟩
    have hd := (differentiableAt_norm_inv_smul A hy0).hasFDerivAt
    have h1 := mvfderiv_coe_sphere_apply_of_sum_eq_zero (n := n) hL
      (fun w hw => SphereCone.coe_radial x₀ (h0 ⟨w, closedFace_subset_realization K hs hw⟩))
      hd.hasFDerivWithinAt hy hv hv0
    obtain ⟨ν, hν⟩ := exists_eq_smul_add_of_hasFDerivAt_norm_inv_smul A hy0 hd v
    rw [← h1, hLv, map_zero, smul_zero, add_zero, ← map_smul, ← sub_eq_zero, ← map_sub, hA] at hν
    have h2 := ha s hs (v - ν • y) (fun i hi => by simp [hv i hi, hy.2 i hi]) hν
    have h3 : ∑ i, (v - ν • y) i = -ν := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hv0, hy.1.2]
    obtain rfl : ν = 0 := by
      rw [h2] at h3
      simpa using h3
    simpa using h2

omit he

/-- A map of `ℝⁿ` into the sphere reverses the orientation at a point if the position vector
followed by the partial derivatives has negative determinant. -/
theorem preservesAt_neg_sphereOrientation
    {f : EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {x : EuclideanSpace ℝ (Fin n)} (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f x)
    (h : (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
      (Fin.cons (f x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
        fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin (n + 1)))) x
          (EuclideanSpace.single j (1 : ℝ))) < 0) :
    (Orientation.euclidean n).PreservesAt (-sphereOrientation n) f x := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := ℝ ∙ EuclideanSpace.single 0 1
  let A := Wᗮ.reflection
  have hA : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) = -1 := by
    refine Wᗮ.det_reflection.trans ?_
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one]
  have hd (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      MDifferentiableAt (𝓡 n) (𝓡 n) (sphereEquiv A) y :=
    (contMDiff_sphereEquiv (n := n) A y).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡 n) (𝓡 n) (sphereEquiv A ∘ f) x := (hd _).comp x hf
  have h1 : (Orientation.euclidean n).PreservesAt (sphereOrientation n) (sphereEquiv A ∘ f) x := by
    rw [preservesAt_euclidean_sphereOrientation_iff n hg]
    rw [show (fun y => ((sphereEquiv A ∘ f) y : EuclideanSpace ℝ (Fin (n + 1)))) =
      A ∘ fun y => (f y : EuclideanSpace ℝ (Fin (n + 1))) from rfl, A.comp_fderiv]
    have h2 := Basis.det_comp (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
      (A.toLinearEquiv : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (Fin.cons (f x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
        fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin (n + 1)))) x
          (EuclideanSpace.single j (1 : ℝ)))
    rw [hA, neg_one_mul, Fin.comp_cons] at h2
    exact (neg_pos.2 h).trans_eq h2.symm
  have h2 := Orientation.PreservesAt.comp
    ((reverses_sphereEquiv_iff n A).2 (by rw [hA]; norm_num) _) h1 (hd _) hg
  rwa [show sphereEquiv A ∘ sphereEquiv A ∘ f = f from funext fun y => Subtype.ext
    (Wᗮ.reflection_reflection _)] at h2

open TriangulationB

/-- The radial projection of a simplex extends, and the determinant of the position vector and of
the partial derivatives has the sign of that of the vertices. -/
theorem exists_det_eq {q : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    {F : openSimplex n → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hF : ∀ t, (F t : EuclideanSpace ℝ (Fin (n + 1))) =
      ‖∑ i, barycentric t i • q i‖⁻¹ • ∑ i, barycentric t i • q i) (t : openSimplex n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      f ∘ Subtype.val = F ∧ MDifferentiableAt (𝓡 n) (𝓡 n) f t.1 ∧ ∃ r : ℝ, 0 < r ∧
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
          (Fin.cons (f t.1 : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
            fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin (n + 1)))) t.1
              (EuclideanSpace.single j (1 : ℝ))) =
          r * (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det q := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let B (j : Fin n) : EuclideanSpace ℝ (Fin (n + 1)) := q j.succ - q 0
  let L (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) := q 0 + ∑ i, y i • B i
  have hL (t : openSimplex n) : ∑ i, barycentric t i • q i = L t.1 := by
    rw [Fin.sum_univ_succ]
    show (1 - ∑ i, t.1 i) • q 0 + ∑ i, t.1 i • q i.succ = _
    simp only [L, B, smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, ← Finset.sum_smul]
    abel
  have h0 (t : openSimplex n) : L t.1 ≠ 0 := fun h =>
    ne_zero_of_mem_unit_sphere (F t) (by rw [hF, hL, h, smul_zero])
  have hf (t : openSimplex n) : (SphereCone.radial x₀ (L t.1) : EuclideanSpace ℝ (Fin (n + 1))) =
      ‖L t.1‖⁻¹ • L t.1 := SphereCone.coe_radial x₀ (h0 t)
  have hLd : HasFDerivAt L (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (B i)) t.1 :=
    (HasFDerivAt.fun_sum fun i _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := t.1)).smul_const (B i)).const_add _
  set c : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ‖L y‖⁻¹
  have hc : 0 < c t.1 := inv_pos.2 (norm_pos_iff.2 (h0 t))
  have hcd : DifferentiableAt ℝ c t.1 :=
    (hLd.differentiableAt.norm ℝ (h0 t)).inv (norm_ne_zero_iff.2 (h0 t))
  refine ⟨fun y => SphereCone.radial x₀ (L y),
    funext fun t => Subtype.ext ((hf t).trans (by rw [hF, hL])),
    (((SphereCone.contMDiffOn_radial (n := n) x₀).contMDiffAt
      (isOpen_ne.mem_nhds (h0 t))).mdifferentiableAt (by simp)).comp t.1
        hLd.differentiableAt.mdifferentiableAt,
    ∏ _i : Fin (n + 1), c t.1, Finset.prod_pos fun _ _ => hc, ?_⟩
  have hev : (fun y => (SphereCone.radial x₀ (L y) : EuclideanSpace ℝ (Fin (n + 1)))) =ᶠ[nhds t.1]
      fun y => c y • L y :=
    Filter.eventually_of_mem ((openSimplex n).2.mem_nhds t.2) fun y hy => hf ⟨y, hy⟩
  have hcol : (fun j : Fin n => fderiv ℝ
      (fun y => (SphereCone.radial x₀ (L y) : EuclideanSpace ℝ (Fin (n + 1)))) t.1
      (EuclideanSpace.single j (1 : ℝ))) = fun j => c t.1 • B j +
        ((fderiv ℝ c t.1 (EuclideanSpace.single j (1 : ℝ))) / c t.1) • (c t.1 • L t.1) := by
    funext j
    rw [hev.fderiv_eq, (hcd.hasFDerivAt.fun_smul hLd).fderiv]
    simp [smul_smul, hc.ne', Finset.sum_ite_eq', ite_smul]
  have h1 : (Fin.cons (c t.1 • L t.1) fun j => c t.1 • B j) =
      fun i => c t.1 • (Fin.cons (L t.1) B : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) i :=
    funext fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> simp
  rw [hcol, hf, det_cons_add_smul_const, h1, AlternatingMap.map_smul_univ, smul_eq_mul,
    ← Fin.update_cons_zero (x := q 0), AlternatingMap.map_update_add,
    AlternatingMap.map_update_sum]
  simp only [AlternatingMap.map_update_smul]
  rw [Finset.sum_eq_zero fun i _ => ?_, add_zero, Fin.update_cons_zero]
  · have hB : B = fun j => q j.succ + (-1 : ℝ) • q 0 :=
      funext fun j => by simp only [B, neg_smul, one_smul, sub_eq_add_neg]
    rw [hB, det_cons_add_smul_const]
    congr 2
    exact Fin.cons_self_tail q
  · rw [AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := i.succ) ?_
      (Fin.succ_ne_zero i).symm, smul_zero]
    simp

/-- A combination of vectors with the coordinates of a point of a simplex in the complex. -/
theorem sum_map_smul {m : ℕ} (s : Fin m → Fin N) (b : stdSimplex ℝ (Fin m)) :
    ∑ i, stdSimplex.map s b i • a i = ∑ j, b j • a (s j) := by
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_).trans
    (Finset.sum_fiberwise Finset.univ s fun j => b j • a (s j))
  rw [(Finset.mem_filter.1 hj).2]

include he in
/-- The sign of a simplex of the top dimension is that of the determinant of its vertices. -/
theorem hasSimplexSign_radial {s : Fin (n + 1) → Fin N} (hs : Finset.univ.image s ∈ K.faces)
    {ε : ℤˣ} (h : 0 < (ε : ℤ) * (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (a ∘ s)) :
    DefectTQFT.RTDefect.HasSimplexSign (.ofHomeomorph K e) (sphereOrientation n) s ε := by
  let F (t : openSimplex n) := e ⟨stdSimplex.map s (barycentric t), K.map_mem_realization s hs
    (fun j => Finset.mem_image_of_mem s (Finset.mem_univ j)) _⟩
  refine ⟨fun i j hij => by_contra fun hne => h.ne' ?_, hs, F, fun _ => rfl, fun t => ?_⟩
  · rw [AlternatingMap.map_eq_zero_of_eq _ (a ∘ s) (congrArg a hij) hne, mul_zero]
  · obtain ⟨f, hf, hfd, r, hr, hdet⟩ := exists_det_eq (q := a ∘ s) (F := F)
      (fun t => (he _).trans (by rw [sum_map_smul]; rfl)) t
    rw [← hf]
    refine Orientation.PreservesAt.comp ?_ (Orientation.restrictOpens_preserves _ _ t) hfd
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [if_pos rfl, preservesAt_euclidean_sphereOrientation_iff n hfd, hdet]
      exact mul_pos hr (by simpa using h)
    · rw [if_neg (by decide)]
      refine preservesAt_neg_sphereOrientation hfd ?_
      rw [hdet]
      exact mul_neg_of_pos_of_neg hr (by simpa using h)

end Supplements
