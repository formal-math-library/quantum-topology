/-
A connected boundary has an orientation-preserving collar, so a left boundary twist.
-/
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Direction

/-!
# Left boundary twists exist

The boundary of a compact oriented surface, if connected and not empty, is a circle with a collar
`[0, ∞) × ∂S → S`.  Its part below height one, parametrised by the annulus and mirrored if needed,
preserves orientation, and the inverse of its twist is a left boundary twist.  The loop of the
bottom of any such collar is that of any injective parametrisation of the boundary or its
inverse.

## Main results

* `StableMappingClass.exists_isLeftBoundaryTwist`: the twist exists.
* `StableMappingClass.bottomClass_eq_circleClass_zpow`: the loop, in terms of a parametrisation.
-/

open Set Function Topology Manifold Surface Surface.AnnulusTwist Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A connected boundary circle has an orientation-preserving collar. -/
theorem exists_collar [CompactSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hc : IsConnected ((𝓡∂ 2).boundary S)) :
    ∃ a : Circle × Icc (0 : ℝ) 1 → S, IsEmbedding a ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a ∧
      a '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := Manifold.BoundaryChart.isManifold_boundary 2 S
  have : CompactSpace ((𝓡∂ 2).boundary S) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)).isCompact
  have : ConnectedSpace ((𝓡∂ 2).boundary S) := isConnected_iff_connectedSpace.1 hc
  obtain ⟨oM, -⟩ := Manifold.exists_orientation_boundary_reverses o
  obtain ⟨φ, -⟩ := Manifold.exists_diffeomorph_circle_preserves finrank_euclideanSpace_fin oM
  obtain ⟨c, hcl, hci, hc0, -, -⟩ := Manifold.exists_collar_boundary (F := S)
  let j : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1 := fun s => halfLineMk s
  have hjs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ j :=
    contMDiff_halfLineMk_comp contMDiff_subtypeVal_Icc fun s => s.2.1
  have hjd : ∀ s, Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) j s) := fun s => by
    have hv : halfLineCoord ∘ j = (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
      funext fun s => halfLineCoord_mk_of_nonneg s.2.1
    have hcs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ halfLineCoord :=
      (EuclideanSpace.proj (0 : Fin 1)).contMDiff.comp (𝓡∂ 1).contMDiff
    have h := injective_mfderiv_subtypeVal_Icc (a := (0 : ℝ)) (b := 1) s
    rw [← hv, mfderiv_comp s (hcs.mdifferentiableAt (by simp)) (hjs.mdifferentiableAt (by simp))]
      at h
    have hi : Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) j s) := Injective.of_comp h
    let f : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) j s).toLinearMap
    exact ⟨hi, LinearMap.surjective_of_injective (f := f) hi⟩
  let a : Circle × Icc (0 : ℝ) 1 → S := fun p => c (j p.2, φ p.1)
  have hκ : ∀ p, HasMFDerivAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡 1))
      (fun q : Circle × Icc (0 : ℝ) 1 => (j q.2, φ q.1)) p
      (((mfderiv (𝓡∂ 1) (𝓡∂ 1) j p.2).comp (ContinuousLinearMap.snd ℝ
          (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))).prod
        ((mfderiv (𝓡 1) (𝓡 1) φ p.1).comp (ContinuousLinearMap.fst ℝ
          (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))) := fun p =>
    ((hjs.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓡∂ 1) p)).prodMk
      ((φ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        (hasMFDerivAt_fst (I := 𝓡 1) (I' := 𝓡∂ 1) p))
  have has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a :=
    hcl.contMDiff.comp ((hjs.comp contMDiff_snd).prodMk (φ.contMDiff.comp contMDiff_fst))
  have had : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) a p) := fun p => by
    have hd := (((hcl.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).comp p (hκ p)).mfderiv
    rw [show mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) a p = _ from hd]
    exact (((hcl (j p.2, φ p.1)).mfderivToContinuousLinearEquiv (by simp)).bijective).comp
      ((((hjd p.2).prodMap ((φ.mfderivToContinuousLinearEquiv (by simp) p.1).bijective)).comp
        (Equiv.prodComm _ _).bijective))
  have hae : IsEmbedding a := (has.continuous.isClosedEmbedding fun p q h => by
    have h' := Prod.ext_iff.1 (hci h)
    refine Prod.ext (φ.injective h'.2) (Subtype.ext ?_)
    have h2 := congrArg halfLineCoord h'.1
    simp only [j, halfLineCoord_mk_of_nonneg p.2.2.1, halfLineCoord_mk_of_nonneg q.2.2.1] at h2
    exact h2).isEmbedding
  have hab : a '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S := by
    rintro _ ⟨p, hp, rfl⟩
    show c (halfLineMk (p.2 : ℝ), φ p.1) ∈ _
    rw [show (p.2 : ℝ) = 0 from hp, hc0]
    exact (φ p.1).2
  -- one of the two mirror images preserves orientation
  set oA := circleOrientation.prod (Manifold.Orientation.icc 0 1)
  rcases oA.preservesAt_or_neg o (had (1, ⊥)) with h | h
  · exact ⟨a, hae, has, fun p => h.of_isPreconnected (U := univ) isPreconnected_univ
      (fun y _ => (has y).of_le (by simp)) (fun y _ => had y) (mem_univ _) (mem_univ p), hab⟩
  · have hn : oA.Preserves (-o) a := fun p => h.of_isPreconnected (U := univ) isPreconnected_univ
      (fun y _ => (has y).of_le (by simp)) (fun y _ => had y) (mem_univ _) (mem_univ p)
    let R : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := Prod.map (·⁻¹) id
    have hRs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ R :=
      (contMDiff_inv (𝓡 1) ∞).prodMap contMDiff_id
    have hR : oA.Preserves (-oA) R := by
      rw [← Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
        (Manifold.Orientation.Preserves.id _)
        ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero) mdifferentiable_id
    refine ⟨a ∘ R, hae.comp ((Homeomorph.inv Circle).isEmbedding.prodMap .id), has.comp hRs,
      fun p => ?_, ?_⟩
    · exact (Manifold.Orientation.preservesAt_neg_left_iff.2 (hn (R p))).comp (hR p)
        (has.mdifferentiableAt (by simp)) (hRs.mdifferentiableAt (by simp))
    · rintro _ ⟨p, hp, rfl⟩
      exact hab ⟨R p, hp, rfl⟩

/-- **A left boundary twist exists** when the boundary is connected and not empty. -/
theorem exists_isLeftBoundaryTwist [CompactSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hc : IsConnected ((𝓡∂ 2).boundary S)) :
    ∃ t : Mod o (∅ : Set S), IsLeftBoundaryTwist o t := by
  obtain ⟨a, ha, has, hor, hbd⟩ := exists_collar o hc
  obtain ⟨f, hfa, hfo⟩ := AnnulusExtension.exists_twist o ha.injective has
    (AnnulusExtension.bijective_mfderiv_of_preserves hor) (disjoint_empty (range a))
  exact ⟨(QuotientGroup.mk f)⁻¹,
    isLeftBoundaryTwist_iff_right.2 ⟨a, f, ha, has, hor, hbd, hfa, hfo, (inv_inv _).symm⟩⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Two injective parametrisations of one circle have the same loop up to a sign. -/
theorem bottomClass_eq_circleClass_zpow {a : Circle × Icc (0 : ℝ) 1 → S} (ha : IsEmbedding a)
    {c : C(Circle, S)} (hci : Injective c) (hx : a (1, ⊥) = c 1)
    (hr : range (bottomCircle ha.continuous) = range c) :
    ∃ ε : ℤˣ, bottomClass ha.continuous hx = FundamentalGroup.circleClass c ^ (ε : ℤ) := by
  have hb : IsEmbedding (bottomCircle ha.continuous) := ha.comp (isEmbedding_prodMkLeft ⊥)
  have hce : IsEmbedding c := (c.continuous.isClosedEmbedding hci).isEmbedding
  let β : Circle ≃ₜ Circle :=
    (hb.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hce.toHomeomorph.symm
  have hβ : ∀ z, c (β z) = a (z, ⊥) := fun z =>
    congrArg Subtype.val (hce.toHomeomorph.apply_symm_apply _)
  have hβ1 : β 1 = 1 := hci ((hβ 1).trans hx)
  obtain ⟨L₀, hL₀⟩ := Circle.exists_lift (β : C(Circle, Circle))
  let L : ℝ → ℝ := fun y => L₀ y - L₀ 0
  have hLc : Continuous L := by fun_prop
  have hL : ∀ y, Circle.exp (L y) = β (Circle.exp y) := fun y => by
    rw [Circle.exp_sub, hL₀, hL₀, Circle.exp_zero]
    simp [hβ1]
  have hLz : L 0 = 0 := sub_self _
  have hend := Circle.lift_add_int_mul (f := (β : C(Circle, Circle))) hLc hL 0 1
  simp only [Int.cast_one, one_mul, zero_add, hLz] at hend
  -- the loop is homotopic to the one of the linear lift
  obtain ⟨d, hd, hd'⟩ : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ L (2 * Real.pi) = d * (2 * Real.pi) :=
    ⟨_, Circle.degree_homeomorph β, hend⟩
  let P : Path (c 1) (c 1) :=
    { toFun := fun t => c (Circle.exp ((d : ℝ) * (2 * Real.pi * t)))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by rcases hd with rfl | rfl <;> simp }
  have hP : bottomClass ha.continuous hx =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P) := by
    refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun q => c (Circle.exp ((1 - (q.1 : ℝ)) * L (2 * Real.pi * q.2) +
        (q.1 : ℝ) * ((d : ℝ) * (2 * Real.pi * q.2))))
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by
        simp [FundamentalGroup.circleLoop, bottomCircle, hL, hβ]
      map_one_left := fun t => by simp [P]
      prop' := ?_ }⟩)
    rintro s t (rfl | rfl)
    · simp [hLz, FundamentalGroup.circleLoop, bottomCircle]
    · have e : (1 - (s : ℝ)) * L (2 * Real.pi) + s * ((d : ℝ) * (2 * Real.pi)) =
          (d : ℝ) * (2 * Real.pi) := by rw [hd']; ring
      simp only [ContinuousMap.coe_mk, Icc.coe_one, mul_one, e]
      rcases hd with rfl | rfl <;>
        simp [FundamentalGroup.circleLoop, bottomCircle]
  rcases hd with rfl | rfl
  · refine ⟨1, hP.trans ?_⟩
    rw [Units.val_one, zpow_one]
    exact congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => by simp [P, FundamentalGroup.circleLoop])))
  · refine ⟨-1, hP.trans ?_⟩
    rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    exact congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk
      ((Path.ext (funext fun t => by
        simp [P, FundamentalGroup.circleLoop, mul_sub, Circle.exp_sub, Circle.exp_neg]) :
        P = (FundamentalGroup.circleLoop c).symm)))

end StableMappingClass
