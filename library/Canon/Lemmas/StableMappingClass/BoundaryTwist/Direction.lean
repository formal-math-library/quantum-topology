/-
Orientation-preserving collars of one boundary circle run round it in one direction.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Action
import Canon.Lemmas.StableMappingClass.BoundaryTwist.RightTwist
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Topology.CircleDegree

/-!
# The direction of the bottom of a collar

In a chart at a boundary point the first coordinate is least there, so the differential of a
collar sends the direction of the circle to the second axis and the inward one to the inside.
For two collars preserving orientation the speeds along the second axis then have one sign, and
two bottom circles through the point are joined by an increasing lift.  So their loops have one
class.

## Main results

* `StableMappingClass.bottomClass_eq`: the loops of two collars of a circle agree.
* `StableMappingClass.exists_collar_at`: a collar may be turned to start at any point of its circle.
* `StableMappingClass.boundaryAction_leftTwist_eq`: on a connected boundary all left boundary
  twists act alike.
-/

open Set Filter Function Topology Manifold Surface Surface.AnnulusTwist Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {a a' : Circle × Icc (0 : ℝ) 1 → S}

/-- The differential of a collar at a bottom point, in the chart of its image: the circle goes
along the second axis, the height to the inside, and the speed of the bottom is the second
coordinate. -/
theorem exists_bottom_coordinates (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a) {x : S}
    (hx : a (1, ⊥) = x) (hxb : x ∈ (𝓡∂ 2).boundary S) :
    ∃ A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr A.finrank_eq)
        (_root_.Orientation.map
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
          A ((circleOrientation.prod (Manifold.Orientation.icc 0 1)).toFun (1, ⊥))) = o.toFun x ∧
      A ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 1 : EuclideanSpace ℝ (Fin 1)), 0) 0 = 0 ∧
      0 ≤ A (0, EuclideanSpace.single 0 1) 0 ∧
      HasDerivAt (fun y => extChartAt (𝓡∂ 2) x (a (Circle.exp y, ⊥)) 1)
        (A ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 1 : EuclideanSpace ℝ (Fin 1)), 0) 1) 0 := by
  subst hx
  obtain ⟨A₀, hA, hAo⟩ := hor (1, ⊥)
  let A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A₀
  refine ⟨A, hAo, ?_⟩
  let x := a ((1 : Circle), (⊥ : Icc (0 : ℝ) 1))
  let I₁ := (𝓡 1).prod (𝓡∂ 1)
  set q₀ := extChartAt I₁ ((1 : Circle), (⊥ : Icc (0 : ℝ) 1)) (1, ⊥)
  set W := writtenInExtChartAt I₁ (𝓡∂ 2) ((1 : Circle), (⊥ : Icc (0 : ℝ) 1)) a
  have hd : HasFDerivWithinAt W (mfderiv I₁ (𝓡∂ 2) a (1, ⊥)) (range I₁) q₀ :=
    ((has.mdifferentiableAt (by simp)).hasMFDerivAt (x := ((1 : Circle), (⊥ : Icc (0 : ℝ) 1)))).2
  have hW0 : W q₀ 0 = 0 := by
    have hq : W q₀ = extChartAt (𝓡∂ 2) x x := by
      simp only [W, q₀, writtenInExtChartAt, comp_apply, extChartAt_to_inv]
      rfl
    rw [hq]
    have h := (𝓡∂ 2).isBoundaryPoint_iff.1 hxb
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  have hnn : ∀ q, 0 ≤ W q 0 := fun q => by
    have h : W q ∈ range (𝓡∂ 2) := ⟨_, rfl⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  have hproj := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt q₀ hd
  have hmin : IsLocalMinOn (fun q => EuclideanSpace.proj (0 : Fin 2) (W q)) (range I₁) q₀ :=
    Eventually.of_forall fun q => hW0.le.trans (hnn q)
  have hcone : ∀ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), 0 ≤ v.2 0 →
      0 ≤ A v 0 := by
    intro v hv
    have hq : q₀ + v ∈ range I₁ := by
      have hq0 : q₀ ∈ range I₁ := ⟨_, rfl⟩
      rw [ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ,
        range_modelWithCornersEuclideanHalfSpace] at hq0 ⊢
      exact ⟨mem_univ _, add_nonneg hq0.2 hv⟩
    have hmem := sub_mem_posTangentConeAt_of_segment_subset
      (I₁.convex_range.segment_subset (⟨_, rfl⟩ : q₀ ∈ range I₁) hq)
    rw [add_sub_cancel_left] at hmem
    have h := hmin.hasFDerivWithinAt_nonneg hproj hmem
    exact h.trans_eq (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) (hA v)).symm
  refine ⟨?_, hcone _ (by simp), ?_⟩
  · set w : EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 1
    have h₁ := hcone (w, 0) le_rfl
    have h₂ : 0 ≤ A (-(w, 0)) 0 := hcone _ (by simp)
    rw [map_neg] at h₂
    exact le_antisymm (neg_nonneg.1 h₂) h₁
  · have hj : HasMFDerivAt 𝓘(ℝ, ℝ) I₁ (fun y => (Circle.exp y, (⊥ : Icc (0 : ℝ) 1))) 0
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0).prod 0) :=
      (((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt).prodMk
        (hasMFDerivAt_const ⊥ (0 : ℝ))
    have h0 : (Circle.exp 0, (⊥ : Icc (0 : ℝ) 1)) = (1, ⊥) := by rw [Circle.exp_zero]
    have hc := ((has.mdifferentiableAt (by simp)).hasMFDerivAt).comp 0 hj
    have hc₂ : HasFDerivWithinAt (fun y : ℝ => extChartAt (𝓡∂ 2) x (a (Circle.exp y, ⊥)))
        (((mfderiv I₁ (𝓡∂ 2) a (1, ⊥)).comp
          ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0).prod 0)) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
        univ 0 := by
      have h := hc.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        PartialEquiv.refl_symm, comp_apply, comp_def, id, modelWithCornersSelf_coe, range_id] at h
      rw [h0] at h
      exact h
    have hc₃ := ((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp _
      (hasFDerivWithinAt_univ.1 hc₂)).hasDerivAt
    refine hc₃.congr_deriv ?_
    exact (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) (hA _)).symm

/-- The speeds of the bottoms of two collars through one point have one sign. -/
theorem exists_bottom_speeds (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a)
    (has' : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a')
    (hor' : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a') {x : S}
    (hx : a (1, ⊥) = x) (hx' : a' (1, ⊥) = x) (hxb : x ∈ (𝓡∂ 2).boundary S) :
    ∃ c c' : ℝ, 0 < c * c' ∧
      HasDerivAt (fun y => extChartAt (𝓡∂ 2) x (a (Circle.exp y, ⊥)) 1) c 0 ∧
      HasDerivAt (fun y => extChartAt (𝓡∂ 2) x (a' (Circle.exp y, ⊥)) 1) c' 0 := by
  obtain ⟨A, hAo, ht, hs, hd⟩ := exists_bottom_coordinates has hor hx hxb
  obtain ⟨A', hAo', ht', hs', hd'⟩ := exists_bottom_coordinates has' hor' hx' hxb
  refine ⟨_, _, ?_, hd, hd'⟩
  set u : EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 1
  have hu : u ≠ 0 := fun h => by
    have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) 1 Circle.exp 0 :=
      Manifold.isLocalDiffeomorph_circleExp (n := 1) 0
    have hi := (hl.mfderivToContinuousLinearEquiv one_ne_zero).injective
      (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) ?_
    · exact (one_ne_zero : (1 : ℝ) ≠ 0) hi
    · rw [← ContinuousLinearEquiv.coe_coe, hl.mfderivToContinuousLinearEquiv_coe]
      exact h.trans (map_zero _).symm
  set c := A (u, 0) 1
  set c' := A' (u, 0) 1
  have hsplit : ∀ {v : EuclideanSpace ℝ (Fin 2)}, v 0 = 0 →
      v = v 1 • EuclideanSpace.single 1 (1 : ℝ) := fun {v} hv => by
    ext i
    fin_cases i <;> simp [hv]
  have hc : c ≠ 0 := fun h => hu (congrArg Prod.fst (A.map_eq_zero_iff.1
    ((hsplit ht).trans (by rw [show A (u, 0) 1 = 0 from h, zero_smul]))))
  let M : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A.symm.trans A'
  have hM : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) M (o.toFun x) =
      o.toFun x := by
    have h := Manifold.Orientation.PreservesAt.reindex_map_trans A M A.finrank_eq M.finrank_eq
      A'.finrank_eq ((circleOrientation.prod (Manifold.Orientation.icc 0 1)).toFun (1, ⊥))
    rw [show A.trans M = A' from LinearEquiv.ext fun v => congrArg A' (A.symm_apply_apply v)] at h
    simp only [finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply] at h
    exact ((hAo'.symm.trans h).trans
      (congrArg (_root_.Orientation.map _ M) hAo)).symm
  have hdet : 0 < LinearMap.det (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (_root_.Orientation.map_eq_iff_det_pos _ M (by simp)).1 hM
  have hM1 : M (EuclideanSpace.single 1 1) = c⁻¹ • A' (u, 0) := by
    have h : A (c⁻¹ • (u, 0)) = EuclideanSpace.single 1 1 := by
      rw [map_smul, hsplit ht, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [← h]
    exact (congrArg A' (A.symm_apply_apply _)).trans (map_smul A' _ _)
  have hM10 : M (EuclideanSpace.single 1 1) 0 = 0 := by rw [hM1]; simp [ht']
  have key := det_plane_eq_mul_of_apply_single_one_zero
    (LinearMap.toContinuousLinearMap (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    hM10
  change LinearMap.det (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
    M (EuclideanSpace.single 0 1) 0 * M (EuclideanSpace.single 1 1) 1 at key
  rw [key, hM1] at hdet
  have hh : A' (0, EuclideanSpace.single 0 1) 0 =
      A (0, EuclideanSpace.single 0 1) 0 * M (EuclideanSpace.single 0 1) 0 := by
    have h : A (0, EuclideanSpace.single 0 1) = A (0, EuclideanSpace.single 0 1) 0 •
        EuclideanSpace.single 0 1 +
          A (0, EuclideanSpace.single 0 1) 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    have h2 := congrArg (fun v => M v 0) h
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, hM10, smul_eq_mul, mul_zero,
      add_zero] at h2
    rw [show M (A (0, EuclideanSpace.single 0 1)) = A' (0, EuclideanSpace.single 0 1) from
      congrArg A' (A.symm_apply_apply _)] at h2
    exact h2
  simp only [PiLp.smul_apply, smul_eq_mul] at hdet
  have hpos : 0 < M (EuclideanSpace.single 0 1) 0 := by
    refine lt_of_le_of_ne (le_of_not_gt fun hneg => ?_) fun h => by simp [← h] at hdet
    have h0 : A (0, EuclideanSpace.single 0 1) 0 = 0 := by nlinarith
    have h2 : A (c⁻¹ • A (0, EuclideanSpace.single 0 1) 1 • (u, 0)) =
        A (0, EuclideanSpace.single 0 1) := by
      rw [map_smul, map_smul, hsplit ht, hsplit h0, smul_smul, smul_smul]
      congr 1
      field_simp
      simp
      ring
    have := congrArg (fun v => v.2 0) (A.injective h2)
    simp at this
  have h2 : 0 < c⁻¹ * c' := (mul_pos_iff_of_pos_left hpos).1 hdet
  calc 0 < c⁻¹ * c' * (c * c) := mul_pos h2 (mul_self_pos.2 hc)
    _ = c * c' := by field_simp

/-- Two collars whose bottoms are one circle have one loop. -/
theorem bottomClass_eq (ha : IsEmbedding a) (ha' : IsEmbedding a')
    (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a)
    (has' : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a')
    (hor' : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a') {x : S}
    (hx : a (1, ⊥) = x) (hx' : a' (1, ⊥) = x) (hxb : x ∈ (𝓡∂ 2).boundary S)
    (hr : range (bottomCircle ha.continuous) = range (bottomCircle ha'.continuous)) :
    bottomClass ha.continuous hx = bottomClass ha'.continuous hx' := by
  have hb : IsEmbedding (bottomCircle ha.continuous) := ha.comp (isEmbedding_prodMkLeft ⊥)
  have hb' : IsEmbedding (bottomCircle ha'.continuous) := ha'.comp (isEmbedding_prodMkLeft ⊥)
  let β : Circle ≃ₜ Circle :=
    (hb.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hb'.toHomeomorph.symm
  have hβ : ∀ z, a' (β z, ⊥) = a (z, ⊥) := fun z =>
    congrArg Subtype.val (hb'.toHomeomorph.apply_symm_apply _)
  have hβ1 : β 1 = 1 := congrArg Prod.fst (ha'.injective ((hβ 1).trans (hx.trans hx'.symm)))
  obtain ⟨L₀, hL₀⟩ := Circle.exists_lift (β : C(Circle, Circle))
  let L : ℝ → ℝ := fun y => L₀ y - L₀ 0
  have hLc : Continuous L := by fun_prop
  have hL : ∀ y, Circle.exp (L y) = β (Circle.exp y) := fun y => by
    rw [Circle.exp_sub, hL₀, hL₀, Circle.exp_zero]
    simp [hβ1]
  have hLz : L 0 = 0 := sub_self _
  set d := Circle.degree (β : C(Circle, Circle))
  have hd : d = 1 ∨ d = -1 := Circle.degree_homeomorph β
  have hinj : Injective L := fun y y' h => by
    have he : Circle.exp y = Circle.exp y' := β.injective (by rw [← hL, ← hL, h])
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
    have h2 := Circle.lift_add_int_mul (f := (β : C(Circle, Circle))) hLc hL y' k
    rw [← hk, h] at h2
    have h3 : (k : ℝ) * d * (2 * Real.pi) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rcases hd with hd | hd <;> simp [hd] at h4 <;> simp [hk, h4]
    · exact absurd h4 (by positivity)
  have hend := Circle.lift_add_int_mul (f := (β : C(Circle, Circle))) hLc hL 0 1
  simp only [Int.cast_one, one_mul, zero_add, hLz] at hend
  obtain ⟨c, c', hcc, hG, hG'⟩ := exists_bottom_speeds has hor has' hor' hx hx' hxb
  set G := fun y => extChartAt (𝓡∂ 2) x (a (Circle.exp y, ⊥)) 1
  set G' := fun y => extChartAt (𝓡∂ 2) x (a' (Circle.exp y, ⊥)) 1
  have hd1 : d = 1 := by
    refine hd.resolve_right fun hneg => ?_
    have hanti : StrictAnti L := (hLc.strictMono_of_inj hinj).resolve_left fun hm => by
      have h := hm (show (0 : ℝ) < 2 * Real.pi by positivity)
      rw [hLz, hend, show Circle.degree (β : C(Circle, Circle)) = -1 from hneg] at h
      push_cast at h
      nlinarith [Real.pi_pos]
    have hGL : ∀ y, G' (L y) = G y := fun y => by simp only [G, G', hL, hβ]
    have e : ∀ᶠ y in 𝓝[≠] (0 : ℝ), 0 < slope G 0 y * c := by
      refine (hG.tendsto_slope.mul_const c).eventually (lt_mem_nhds ?_)
      exact mul_self_pos.2 (left_ne_zero_of_mul hcc.ne')
    have e' : ∀ᶠ y in 𝓝[≠] (0 : ℝ), 0 < slope G' 0 y * c' := by
      refine (hG'.tendsto_slope.mul_const c').eventually (lt_mem_nhds ?_)
      exact mul_self_pos.2 (right_ne_zero_of_mul hcc.ne')
    have hne : ∀ᶠ y in 𝓝[≠] (0 : ℝ), L y ∈ ({0}ᶜ : Set ℝ) :=
      eventually_nhdsWithin_of_forall fun y hy h => hy (hinj (h.trans hLz.symm))
    have e'' : ∀ᶠ y in 𝓝[≠] (0 : ℝ), 0 < slope G' 0 (L y) * c' :=
      (tendsto_nhdsWithin_iff.2
        ⟨(hLz ▸ hLc.tendsto 0).mono_left nhdsWithin_le_nhds, hne⟩).eventually
        e'
    obtain ⟨y, ⟨h1, h2⟩, hy⟩ := (((e.and e'').filter_mono
      (nhdsWithin_mono 0 (fun y (hy : y ∈ Ioi 0) => hy.ne' : Ioi (0 : ℝ) ⊆ {0}ᶜ))).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    have hLy : L y < 0 := hLz ▸ hanti hy
    rw [slope_def_field, ← hGL y, ← hGL 0, hLz] at h1
    rw [slope_def_field] at h2
    simp only [sub_zero] at h1 h2
    have h3 := mul_pos h1 h2
    rw [show (G' (L y) - G' 0) / y * c * ((G' (L y) - G' 0) / L y * c') =
      ((G' (L y) - G' 0) ^ 2 * (c * c')) / (y * L y) by field_simp] at h3
    exact absurd h3 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos hy.le hLy.le)))
  -- the linear homotopy of the lift to the identity
  have hL2 : L (2 * Real.pi) = 2 * Real.pi := by
    rw [hend, show Circle.degree (β : C(Circle, Circle)) = 1 from hd1]; simp
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun q => a' (Circle.exp ((1 - (q.1 : ℝ)) * L (2 * Real.pi * q.2) +
      (q.1 : ℝ) * (2 * Real.pi * q.2)), ⊥)
    continuous_toFun := by
      have := ha'.continuous
      fun_prop
    map_zero_left := fun t => by
      simp [FundamentalGroup.circleLoop, bottomCircle, hL, hβ]
    map_one_left := fun t => by
      simp [FundamentalGroup.circleLoop, bottomCircle]
    prop' := ?_ }⟩)
  rintro s t (rfl | rfl)
  · simp [hLz, hx', FundamentalGroup.circleLoop, bottomCircle]
  · simp [hL2, hx', FundamentalGroup.circleLoop, bottomCircle, Circle.exp_two_pi, sub_mul]

/-- A collar turned round to start at another point of its bottom has the same twist. -/
theorem exists_collar_at (ha : IsEmbedding a)
    (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a)
    {f : S → S} (hfa : ∀ p, f (a p) = a (twist 1 p)) (w : Circle) :
    ∃ b : Circle × Icc (0 : ℝ) 1 → S, IsEmbedding b ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
      range b = range a ∧ b '' {p | (p.2 : ℝ) = 0} = a '' {p | (p.2 : ℝ) = 0} ∧
      (∀ p, f (b p) = b (twist 1 p)) ∧ b (1, ⊥) = a (w, ⊥) := by
  let R : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := Prod.map (w * ·) id
  have hRs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ R :=
    (contMDiff_mul_left (I := 𝓡 1)).prodMap contMDiff_id
  have hRe : IsEmbedding R := (Homeomorph.mulLeft w).isEmbedding.prodMap .id
  have hRsurj : Surjective R := (Group.mulLeft_bijective w).2.prodMap surjective_id
  have hRp : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)) R :=
    Manifold.Orientation.Preserves.prodMap (preserves_circleOrientation_mul_left w)
      (Manifold.Orientation.Preserves.id _)
      ((contMDiff_mul_left (I := 𝓡 1) (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  refine ⟨a ∘ R, ha.comp hRe, has.comp hRs,
    fun p =>
      (hor _).comp (hRp p) (has.mdifferentiableAt (by simp)) (hRs.mdifferentiableAt (by simp)),
    hRsurj.range_comp a, ?_, fun p => ?_, by simp [R]⟩
  · rw [image_comp]
    refine congrArg (a '' ·) (Subset.antisymm ?_ ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact hp
    · intro p hp
      exact ⟨(w⁻¹ * p.1, p.2), hp, by simp [R]⟩
  · simp [R, hfa, twist_apply, mul_assoc]

variable [T2Space S]

/-- On a connected boundary the bottom of a collar is the whole boundary. -/
theorem range_bottomCircle_eq_boundary (hc : IsPreconnected ((𝓡∂ 2).boundary S))
    (ha : IsEmbedding a) (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a)
    (hbd : a '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S) :
    range (bottomCircle ha.continuous) = (𝓡∂ 2).boundary S := by
  have hsub : range (bottomCircle ha.continuous) ⊆ (𝓡∂ 2).boundary S :=
    range_subset_iff.2 fun z => hbd ⟨(z, ⊥), Icc.coe_bot (0 : ℝ) 1, rfl⟩
  refine hsub.antisymm fun y hy => by_contra fun hyr => ?_
  set W : Set S := a '' {q | (q.2 : ℝ) < 1}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun y ⟨q, hq, hqy⟩ => hqy ▸
    image_collar_mem_nhds has hor hbd hq
      ((isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).mem_nhds hq)
  have hWb : ∀ z ∈ W, z ∈ (𝓡∂ 2).boundary S → z ∈ range (bottomCircle ha.continuous) := by
    rintro _ ⟨⟨z, s⟩, hs, rfl⟩ hz
    rcases s.2.1.lt_or_eq with h | h
    · have hl := AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint has
        (AnnulusExtension.isInteriorPoint_annulus (p := (z, s)) h hs)
        (AnnulusExtension.bijective_mfderiv_of_preserves hor _)
      exact absurd ((hl.isInteriorPoint_iff (by simp)).1
        (AnnulusExtension.isInteriorPoint_annulus (p := (z, s)) h hs))
        (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hz)
    · obtain rfl : s = ⊥ := Subtype.ext (h.symm.trans (Icc.coe_bot (0 : ℝ) 1).symm)
      exact ⟨z, rfl⟩
  have h01 : ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 := (Icc.coe_bot (0 : ℝ) 1).trans_lt one_pos
  obtain ⟨z, hz, hzW, hzr⟩ := hc W (range (bottomCircle ha.continuous))ᶜ hW
    (isCompact_range (bottomCircle ha.continuous).continuous).isClosed.isOpen_compl
    (fun z _ => (em (z ∈ range (bottomCircle ha.continuous))).imp
      (fun ⟨w, hw⟩ => ⟨(w, ⊥), h01, hw⟩) id)
    ⟨a (1, ⊥), hsub ⟨1, rfl⟩, ⟨(1, ⊥), h01, rfl⟩⟩ ⟨y, hy, hyr⟩
  exact hzr (hWb z hzW hz)

/-- Every left boundary twist acts at any point of a connected boundary by conjugation by the
loop of a collar starting there. -/
theorem exists_boundaryAction_eq_conj (hc : IsPreconnected ((𝓡∂ 2).boundary S))
    {t : Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) {x : S}
    (hxb : x ∈ (𝓡∂ 2).boundary S) :
    ∃ (b : Circle × Icc (0 : ℝ) 1 → S) (hb : IsEmbedding b) (hx : b (1, ⊥) = x),
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
      range (bottomCircle hb.continuous) = (𝓡∂ 2).boundary S ∧
      boundaryAction hxb t = MulAut.conj (bottomClass hb.continuous hx) := by
  obtain ⟨a, f, ha, has, hor, hbd, hfa, hfo, hf⟩ := isLeftBoundaryTwist_iff_right.1 ht
  obtain ⟨w, hw⟩ : x ∈ range (bottomCircle ha.continuous) := by
    rwa [range_bottomCircle_eq_boundary hc ha has hor hbd]
  obtain ⟨b, hb, hbs, hbo, hbr, hbb, hfb, hbx⟩ := exists_collar_at ha has hor hfa w
  have hx : b (1, ⊥) = x := hbx.trans hw
  exact ⟨b, hb, hx, hbs, hbo, range_bottomCircle_eq_boundary hc hb hbs hbo (hbb ▸ hbd),
    boundaryAction_eq_conj hb hbs hbo (hbb ▸ hbd) f hfb
      (fun y hy => hfo y (hbr ▸ hy)) hf hx hxb⟩

/-- **All left boundary twists act alike on a connected boundary.** -/
theorem boundaryAction_leftTwist_eq (hc : IsPreconnected ((𝓡∂ 2).boundary S))
    {t t' : Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) (ht' : IsLeftBoundaryTwist o t')
    {x : S} (hxb : x ∈ (𝓡∂ 2).boundary S) :
    boundaryAction hxb t = boundaryAction hxb t' := by
  obtain ⟨b, hb, hx, hbs, hbo, hbr, h⟩ := exists_boundaryAction_eq_conj hc ht hxb
  obtain ⟨b', hb', hx', hbs', hbo', hbr', h'⟩ := exists_boundaryAction_eq_conj hc ht' hxb
  rw [h, h', bottomClass_eq hb hb' hbs hbo hbs' hbo' hx hx' hxb (hbr.trans hbr'.symm)]

end StableMappingClass
