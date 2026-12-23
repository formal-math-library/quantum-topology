import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Field
import Mathlib.Data.Sign.Basic

/-!
# The index of a field with invertible derivative at a zero

Fields joined by a straight homotopy without zeros next to a point have the same index there, and
the negative of a field has the opposite index. A field that vanishes at a point to first order
like an invertible linear map has the sign of its determinant as index.

## Main results

* `Canon.FieldDegree.fieldIndex_eq_of_eventually_ne_zero`
* `Canon.FieldDegree.fieldIndex_neg`
* `Canon.FieldDegree.fieldIndex_eq_sign_det`
-/

noncomputable section

open Set Metric Topology Filter Asymptotics

namespace Canon.FieldDegree

variable {g g' : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
    {p : (EuclideanSpace ℝ (Fin 3))}

/-- A field continuous next to a point and without other zeros there has its index as degree on
a small tetrahedron, whose boundary lies in the punctured ball. -/
theorem exists_fieldDegree_eq_fieldIndex (hg : ∀ᶠ y in 𝓝 p, ContinuousAt g y)
    (hne : ∀ᶠ y in 𝓝[≠] p, g y ≠ 0) :
    ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ →
      fieldDegree g (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p (R / 6))) =
          fieldIndex g p := by
  rw [eventually_nhdsWithin_iff] at hne
  obtain ⟨R₀, hR₀, h⟩ := nhds_basis_closedBall.mem_iff.1 (hg.and hne)
  refine ⟨R₀, hR₀, fun R hR hRle => fieldIndex_eq (R := R) ?_ ?_ (by positivity) ?_⟩
  · exact fun y hy => (h (closedBall_subset_closedBall hRle hy)).1.continuousWithinAt
  · exact fun y hy => (h (closedBall_subset_closedBall hRle hy)).2
  · exact (mul_div_cancel₀ R (by norm_num)).le

/-- The boundary of a small tetrahedron lies in the punctured ball. -/
theorem boundary_tetrahedronAt_mem {R : ℝ} (hR : 0 < R) :
    singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p (R / 6)) ∈ chainsWithin
        (closedBall p R ∩ {p}ᶜ) 2 := by
  refine mem_chainsWithin_inter (singularBoundary_mem_chainsWithin ?_)
    (isCycleAway_succ.1 (isCycleAway_tetrahedronAt p (by positivity)))
  have := tetrahedronAt_mem p (r := R / 6) (by positivity)
  rwa [mul_div_cancel₀ R (by norm_num)] at this

/-- A continuous map pushes chains as a field. -/
theorem fieldPush_continuousMap (T : C((EuclideanSpace ℝ (Fin 3)), (EuclideanSpace ℝ (Fin 3))))
    {n : ℕ} (z : singularChains (EuclideanSpace ℝ (Fin 3)) n) :
    fieldPush T n z = pushChain T n z := by
  refine DFunLike.congr_fun (singularChains_addHom_ext (f := fieldPush T n) fun σ => ?_) z
  rw [pushChain_toChain, fieldPush, evalChain_toChain, dif_pos (T.continuous.comp σ.continuous)]
  rfl

/-- Fields joined by a straight homotopy without zeros next to a point have the same index
there. -/
theorem fieldIndex_eq_of_eventually_ne_zero (hg : ∀ᶠ y in 𝓝 p, ContinuousAt g y)
    (hg' : ∀ᶠ y in 𝓝 p, ContinuousAt g' y)
    (hne : ∀ᶠ y in 𝓝[≠] p, ∀ a ∈ Icc (0 : ℝ) 1, (1 - a) • g y + a • g' y ≠ 0) :
    fieldIndex g p = fieldIndex g' p := by
  obtain ⟨R₁, hR₁, h₁⟩ := exists_fieldDegree_eq_fieldIndex hg
    (hne.mono fun y hy => by simpa using hy 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨R₂, hR₂, h₂⟩ := exists_fieldDegree_eq_fieldIndex hg'
    (hne.mono fun y hy => by simpa using hy 1 (right_mem_Icc.2 zero_le_one))
  rw [eventually_nhdsWithin_iff] at hne
  obtain ⟨R₃, hR₃, h₃⟩ := nhds_basis_closedBall.mem_iff.1 ((hg.and hg').and hne)
  set R := min R₁ (min R₂ R₃)
  have hR : 0 < R := lt_min hR₁ (lt_min hR₂ hR₃)
  rw [← h₁ R hR (min_le_left _ _), ← h₂ R hR ((min_le_right _ _).trans (min_le_left _ _))]
  have hmem : ∀ y ∈ closedBall p R ∩ {p}ᶜ, y ∈ closedBall p R₃ := fun y hy =>
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)) hy.1
  have h := fieldDegree_eq_of_homotopy (boundary_tetrahedronAt_mem hR)
    (singularBoundary_boundary _) (fun a y => (1 - a) • g y + a • g' y) (fun q hq => ?_)
    fun a ha y hy => (h₃ (hmem y hy)).2 hy.2 a ha
  · simpa using h
  · obtain ⟨⟨hc, hc'⟩, -⟩ := h₃ (hmem _ hq.2)
    exact (((continuousAt_const.sub continuousAt_fst).smul (hc.comp continuousAt_snd)).add
      (continuousAt_fst.smul (hc'.comp continuousAt_snd))).continuousWithinAt

/-- The negative of a field has the opposite index. -/
theorem fieldIndex_neg (hg : ∀ᶠ y in 𝓝 p, ContinuousAt g y) (hne : ∀ᶠ y in 𝓝[≠] p, g y ≠ 0) :
    fieldIndex (-g) p = -fieldIndex g p := by
  obtain ⟨R₁, hR₁, h₁⟩ := exists_fieldDegree_eq_fieldIndex hg hne
  obtain ⟨R₂, hR₂, h₂⟩ := exists_fieldDegree_eq_fieldIndex (g := -g) (hg.mono fun y hy => hy.neg)
    (hne.mono fun y hy => neg_ne_zero.2 hy)
  rw [eventually_nhdsWithin_iff] at hne
  obtain ⟨R₃, hR₃, h₃⟩ := nhds_basis_closedBall.mem_iff.1 (hg.and hne)
  set R := min R₁ (min R₂ R₃)
  have hR : 0 < R := lt_min hR₁ (lt_min hR₂ hR₃)
  rw [← h₁ R hR (min_le_left _ _), ← h₂ R hR ((min_le_right _ _).trans (min_le_left _ _))]
  set E := closedBall p R ∩ {p}ᶜ
  have hE : ∀ y ∈ E, y ∈ closedBall p R₃ := fun y hy =>
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)) hy.1
  have hc : ContinuousOn g E := fun y hy => (h₃ (hE y hy)).1.continuousWithinAt
  have hz := boundary_tetrahedronAt_mem (p := p) hR
  obtain ⟨z, hz'⟩ := exists_pushChain_eq hz
  have hneg : fieldPush (-g) 2 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2
      (tetrahedronAt p (R / 6))) =
      pushChain antipode 2 (fieldPush g 2 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2
          (tetrahedronAt p (R / 6)))) := by
    rw [← hz', fieldPush_eq_pushChain hc, fieldPush_eq_pushChain hc.neg, ← pushChain_comp]
    rfl
  rw [fieldDegree, fieldDegree, hneg, sphereDegree_antipode
    (fieldPush_mem hc (fun y hy => (h₃ (hE y hy)).2 hy.2) hz)]
  rw [← hz', fieldPush_eq_pushChain hc, ← pushChain_singularBoundary,
    (pushChain_subtypeInclusion_injective E (by
      rw [pushChain_singularBoundary, hz', map_zero, singularBoundary_boundary]) :
        singularBoundary E 1 z = 0), map_zero]

/-- An invertible linear map carries the tetrahedron to degree the sign of its determinant. -/
theorem chainDegree_pushChain_linear {L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    (EuclideanSpace ℝ (Fin 3))} (hL : L.det ≠ 0) :
    chainDegree 0 (pushChain ⟨L, L.continuous⟩ 3 tetrahedron) = (SignType.sign L.det : ℤ) := by
  have hinj : ∀ {A : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3))}, A.det ≠ 0 →
      Function.Injective A := fun {A} hA =>
    (A.toContinuousLinearEquivOfDetNeZero hA).injective
  have pos : ∀ A : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)), 0 < A.det →
      chainDegree 0 (pushChain ⟨A, A.continuous⟩ 3 tetrahedron) = 1 := fun A hA => by
    have hor : IsOrientationPreservingAt A (0 : (EuclideanSpace ℝ (Fin 3))) :=
      (isOrientationPreservingAt_iff_det_pos
        (L := A.toContinuousLinearEquivOfDetNeZero hA.ne')
        (A.hasFDerivAt.congr_fderiv (by ext x; simp))
        (Eventually.of_forall fun v => A.continuous.continuousAt)).2 (by
          convert hA using 2
          ext x; simp)
    obtain ⟨z, hz⟩ := exists_pushChain_eq
      (show tetrahedron ∈ chainsWithin (univ : Set (EuclideanSpace ℝ (Fin 3))) 3 by simp [chainsWithin_univ])
    have hzc : IsCycleAway (Subtype.val ⁻¹' {(0 : (EuclideanSpace ℝ (Fin 3)))} : Set
        (univ : Set (EuclideanSpace ℝ (Fin 3)))) z := by
      have h := isCycleAway_succ.1 isCycleAway_tetrahedron
      rw [← hz, ← pushChain_singularBoundary] at h
      have := chainRestriction_mem_preimage (U := (univ : Set (EuclideanSpace ℝ (Fin 3)))) h
      rw [chainRestriction_pushChain, preimage_compl] at this
      exact isCycleAway_succ.2 this
    have h := degreeAt_map_eq (f := A) isOpen_univ (mem_univ (0 : (EuclideanSpace ℝ (Fin 3))))
      ⟨fun x : (univ : Set (EuclideanSpace ℝ (Fin 3))) => A x, A.continuous.comp
          continuous_subtype_val⟩
      (fun x y h => Subtype.ext (hinj hA.ne' h)) (fun x => rfl) hor hzc
    rw [map_zero, hz] at h
    rw [chainDegree, ← hz, ← pushChain_comp]
    exact (congrArg (orientationUnit * ·) h).trans orientationUnit_mul_self
  rcases hL.lt_or_gt with hneg | hpos
  · have hmaps : MapsTo L ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) {0}ᶜ := fun x hx h =>
      hx (hinj hL (h.trans (map_zero L).symm))
    have h := pos (-L) (by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_neg,
        ← neg_one_smul ℝ (L : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))),
            LinearMap.det_smul, finrank_euclideanSpace_fin]
      norm_num
      exact hneg)
    rw [show (⟨⇑(-L), (-L).continuous⟩ : C((EuclideanSpace ℝ (Fin 3)), (EuclideanSpace ℝ (Fin 3))))
        = antipode.comp ⟨L, L.continuous⟩ from
      ContinuousMap.ext fun x => by simp [antipode], pushChain_comp,
      chainDegree_pushChain mapsTo_antipode (isCycleAway_tetrahedron.pushChain _ hmaps),
      chainDegree_antipode_tetrahedron] at h
    rw [sign_neg hneg, SignType.coe_neg_one]
    linarith
  · rw [pos L hpos, sign_pos hpos, SignType.coe_one]

/-- A field that agrees to first order at a point with an invertible linear map has there the sign
of its determinant as index. -/
theorem fieldIndex_eq_sign_det {L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3))}
    (hL : L.det ≠ 0)
    (hg : ∀ᶠ y in 𝓝 p, ContinuousAt g y)
    (h : (fun y => g y - L (y - p)) =o[𝓝 p] fun y => y - p) :
    fieldIndex g p = (SignType.sign L.det : ℤ) := by
  obtain ⟨e, he⟩ : ∃ e : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)),
      (e : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3))) = L :=
    ⟨L.toContinuousLinearEquivOfDetNeZero hL, by ext x; simp⟩
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖L v‖ := by
    obtain ⟨K, hK, hKb⟩ := (L : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 3))).exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 fun a b hab => e.injective (by
        rw [← he] at hab
        exact hab))
    refine ⟨(K : ℝ)⁻¹, inv_pos.2 (NNReal.coe_pos.2 hK), fun v => ?_⟩
    rw [inv_mul_le_iff₀ (NNReal.coe_pos.2 hK)]
    simpa using hKb.le_mul_dist v 0
  have hlin : ∀ᶠ y in 𝓝 p, ContinuousAt (fun y => L (y - p)) y :=
    .of_forall fun y => (L.continuous.comp (continuous_id.sub continuous_const)).continuousAt
  rw [fieldIndex_eq_of_eventually_ne_zero hg hlin ?_]
  · obtain ⟨R₀, hR₀, hd⟩ := exists_fieldDegree_eq_fieldIndex hlin (by
      filter_upwards [self_mem_nhdsWithin] with y hy h0
      have := hc (y - p)
      rw [h0, norm_zero] at this
      exact hy (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith) (norm_nonneg _)))))
    rw [← hd R₀ hR₀ le_rfl, fieldDegree]
    let T : C((EuclideanSpace ℝ (Fin 3)), (EuclideanSpace ℝ (Fin 3))) := ⟨fun y => L (y - p), by fun_prop⟩
    have hT : MapsTo T ({p}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) {0}ᶜ := fun y hy h0 =>
      hy (sub_eq_zero.1 (e.injective (by rw [map_zero, ← h0]; simp [T, ← he])))
    rw [show (fun y => L (y - p)) = T from rfl, fieldPush_continuousMap,
      pushChain_singularBoundary T,
      sphereDegree_eq (by
        rw [← pushChain_singularBoundary]
        exact pushChain_mem_chainsWithin T hT
          (chainsWithin_mono (fun y hy => hy.2) (boundary_tetrahedronAt_mem hR₀))) rfl,
      tetrahedronAt, ← pushChain_comp]
    have hcomp : T.comp ⟨fun x => p + (R₀ / 6) • x,
        continuous_const.add (continuous_id.const_smul (R₀ / 6))⟩ =
        (⟨⇑((R₀ / 6) • L), ((R₀ / 6) • L).continuous⟩ :
            C((EuclideanSpace ℝ (Fin 3)), (EuclideanSpace ℝ (Fin 3)))) :=
      ContinuousMap.ext fun x => by simp [T]
    have hdet : ((R₀ / 6) • L).det = (R₀ / 6) ^ 3 * L.det := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
        finrank_euclideanSpace_fin]
    have hr : 0 < (R₀ / 6) ^ 3 := by positivity
    rw [hcomp, chainDegree_pushChain_linear (by rw [hdet]; exact mul_ne_zero hr.ne' hL), hdet,
      sign_mul, sign_pos hr, one_mul]
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [h.def (half_pos hc0)] with y hy hyp a ha h0
    have hpos : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hyp)
    have e0 : L (y - p) = -((1 - a) • (g y - L (y - p))) := by
      rw [eq_neg_iff_add_eq_zero, ← h0]
      module
    have := hc (y - p)
    rw [e0, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ha.2)] at this
    nlinarith [ha.1, ha.2, norm_nonneg (g y - L (y - p))]

end Canon.FieldDegree

end
