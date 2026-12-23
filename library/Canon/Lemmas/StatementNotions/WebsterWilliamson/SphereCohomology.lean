import Canon.Lemmas.StatementNotions.WebsterWilliamson.FibreCone
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HomotopyInvariance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The cohomology of spheres

The unit sphere of a real inner product space of dimension `n` has the reduced cohomology of a
point, shifted by `1 - n`: the closed ball of dimension `n` maps onto the sphere of dimension `n`
and only collapses its boundary.

## Main results

* `isUnitCone_sphere`.
-/

universe w

open CategoryTheory Limits TopologicalSpace Topology Pretriangulated TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Hemisphere

open Metric

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [InnerProductSpace ℝ W] in
theorem mem_sphere_prod_iff (v : W) (t : ℝ) :
    WithLp.toLp 2 (v, t) ∈ sphere (0 : WithLp 2 (W × ℝ)) 1 ↔ ‖v‖ ^ 2 + t ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    WithLp.prod_norm_sq_eq_of_L2, one_pow, Real.norm_eq_abs, sq_abs]
  rfl

/-- The map of the closed ball onto the sphere that collapses the boundary to a pole. -/
def ballToSphere (z : closedBall (0 : W) 1) : sphere (0 : WithLp 2 (W × ℝ)) 1 :=
  ⟨WithLp.toLp 2 ((2 * √(1 - ‖(z : W)‖ ^ 2)) • (z : W), 2 * ‖(z : W)‖ ^ 2 - 1), by
    have hz : ‖(z : W)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - ‖(z : W)‖ ^ 2 by nlinarith [norm_nonneg (z : W)])
    rw [mem_sphere_prod_iff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, h]
    ring⟩

theorem continuous_ballToSphere : Continuous (ballToSphere (W := W)) := by
  unfold ballToSphere
  fun_prop

/-- The pole of the sphere. -/
def pole : sphere (0 : WithLp 2 (W × ℝ)) 1 :=
  ⟨WithLp.toLp 2 (0, 1), (mem_sphere_prod_iff _ _).2 (by simp)⟩

theorem ballToSphere_eq_pole_iff (z : closedBall (0 : W) 1) :
    ballToSphere z = pole ↔ ‖(z : W)‖ = 1 := by
  constructor
  · intro h
    have h' : 2 * ‖(z : W)‖ ^ 2 - 1 = 1 :=
      congrArg (fun p : sphere (0 : WithLp 2 (W × ℝ)) 1 ↦ (p : WithLp 2 (W × ℝ)).snd) h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)
  · intro h
    refine Subtype.ext (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_))
    · simp [h]
    · norm_num [h]

theorem existsUnique_ballToSphere {p : sphere (0 : WithLp 2 (W × ℝ)) 1} (hp : p ≠ pole) :
    ∃! z, ballToSphere z = p := by
  obtain ⟨⟨v, t⟩, hvt⟩ := p
  have h := (mem_sphere_prod_iff v t).1 hvt
  have ht : t < 1 := by
    refine lt_of_le_of_ne (by nlinarith [norm_nonneg v]) fun h1 ↦ hp ?_
    refine Subtype.ext (congrArg (WithLp.toLp 2) (Prod.ext ?_ h1))
    subst h1
    simpa using h
  set c := 2 * √((1 - t) / 2) with hc
  have hc2 : c ^ 2 = 2 * (1 - t) := by
    rw [hc, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hc0 : 0 < c := by positivity
  have hr : ‖c⁻¹ • v‖ ^ 2 = (1 + t) / 2 := by
    rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, hc2,
      show ‖v‖ ^ 2 = (1 - t) * (1 + t) by linarith]
    field_simp [(sub_pos.2 ht).ne']
  refine ⟨⟨c⁻¹ • v, ?_⟩, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, hr]
    linarith
  · refine Subtype.ext (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_))
    · change (2 * √(1 - ‖c⁻¹ • v‖ ^ 2)) • c⁻¹ • v = v
      rw [hr, show 1 - (1 + t) / 2 = (1 - t) / 2 by ring, ← hc, smul_inv_smul₀ hc0.ne']
    · change 2 * ‖c⁻¹ • v‖ ^ 2 - 1 = t
      rw [hr]
      ring
  · intro z hz
    have h1 : (2 * √(1 - ‖(z : W)‖ ^ 2)) • (z : W) = v :=
      congrArg (fun p : sphere (0 : WithLp 2 (W × ℝ)) 1 ↦ (p : WithLp 2 (W × ℝ)).fst) hz
    have h2 : 2 * ‖(z : W)‖ ^ 2 - 1 = t :=
      congrArg (fun p : sphere (0 : WithLp 2 (W × ℝ)) 1 ↦ (p : WithLp 2 (W × ℝ)).snd) hz
    rw [show 1 - ‖(z : W)‖ ^ 2 = (1 - t) / 2 by linarith, ← hc] at h1
    exact Subtype.ext (((inv_smul_smul₀ hc0.ne' _).symm).trans (congrArg (c⁻¹ • ·) h1))

end Hemisphere

open Metric Module

variable {R : Type} [Ring R]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} R) X)]

/-- Homeomorphic compact spaces have the same reduced cohomology. -/
theorem IsUnitCone.of_homeomorph {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [CompactSpace X] [T2Space X] (e : X ≃ₜ X') {E C : DPlus R (TopCat.of PUnit.{1})}
    (h : IsUnitCone (toPoint (TopCat.of X')) E C) : IsUnitCone (toPoint (TopCat.of X)) E C := by
  have : T2Space X' := e.symm.isEmbedding.t2Space
  let g' : TopCat.of X ⟶ TopCat.of X' := TopCat.ofHom ⟨e, e.continuous⟩
  have w : toPoint (TopCat.of X) ≫ 𝟙 _ = g' ≫ toPoint (TopCat.of X') := rfl
  refine (h.baseChange w (isIso_baseChange_app_of_isClosedMap w ?_ ?_ ?_ ?_ ?_ _)).of_iso
    ((inverseImagePlusIdIso R _).app E) ((inverseImagePlusIdIso R _).app C)
  · exact fun s _ ↦ isClosed_discrete _
  · exact fun s _ ↦ isClosed_discrete _
  · exact fun y ↦ ((isClosed_discrete {y}).preimage (toPoint _).hom.continuous).isCompact
  · exact fun _ ↦ e.injective.injOn
  · exact fun _ z _ ↦ ⟨e.symm z, rfl, e.apply_symm_apply z⟩

/-- The empty space has the reduced cohomology of the point, shifted. -/
theorem isUnitCone_toPoint_of_isEmpty (X : TopCat.{0}) [IsEmpty X]
    (E : DPlus R (TopCat.of PUnit.{1})) : IsUnitCone (toPoint X) E (E⟦(1 : ℤ)⟧) := by
  have h : IsZero ((inverseImagePlus R (toPoint X)).obj E) :=
    (isZero_iff_pointMap _).2 fun x ↦ isEmptyElim x
  have h' := Functor.map_isZero (directImagePlus R (toPoint X)) h
  exact IsConeOf.of_iso ⟨_, _, contractible_distinguished₂ E⟩ (Iso.refl _)
    (h'.isoZero).symm (h'.eq_of_tgt _ _) (Iso.refl _)

/-- A closed ball has no reduced cohomology. -/
theorem isIso_unit_closedBall (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    IsIso (directImageAdjunction R (toPoint (TopCat.of (closedBall (0 : W) 1)))).unit := by
  have hmem (z : closedBall (0 : W) 1) (t : unitInterval) :
      (1 - (t : ℝ)) • (z : W) ∈ closedBall (0 : W) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (unitInterval.one_minus_nonneg t)]
    exact mul_le_one₀ (unitInterval.one_minus_le_one t) (norm_nonneg _)
      (mem_closedBall_zero_iff.1 z.2)
  refine isIso_unit_of_fibreHomotopy (s := pointMap (⟨0, by simp⟩ : closedBall (0 : W) 1)) rfl
    (TopCat.ofHom ⟨fun p ↦ ⟨(1 - (p.2 : ℝ)) • (p.1 : W), hmem p.1 p.2⟩, by fun_prop⟩) ?_ ?_ rfl
  · ext z
    simp
  · ext z
    simp [pointMap]

/-- **The reduced cohomology of a sphere.** -/
theorem isUnitCone_sphere (n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = n) (E : DPlus R (TopCat.of PUnit.{1})) :
    IsUnitCone (toPoint (TopCat.of (sphere (0 : V) 1))) E (E⟦(1 - n : ℤ)⟧) := by
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := finrank_zero_iff.1 hV
    have : IsEmpty (sphere (0 : V) 1) := ⟨fun z ↦ by
      have := mem_sphere_zero_iff_norm.1 z.2
      simp [Subsingleton.elim (z : V) 0] at this⟩
    exact isUnitCone_toPoint_of_isEmpty (TopCat.of (sphere (0 : V) 1)) E
  | succ n ih =>
    let W := EuclideanSpace ℝ (Fin n)
    have hW : finrank ℝ (WithLp 2 (W × ℝ)) = n + 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (W × ℝ)).finrank_eq, finrank_prod, finrank_self,
        finrank_euclideanSpace_fin]
    let e : V ≃ₗᵢ[ℝ] WithLp 2 (W × ℝ) := (stdOrthonormalBasis ℝ V).equiv
      (stdOrthonormalBasis ℝ (WithLp 2 (W × ℝ))) (finCongr (hV.trans hW.symm))
    let e' : sphere (0 : V) 1 ≃ₜ sphere (0 : WithLp 2 (W × ℝ)) 1 :=
      e.toHomeomorph.subtype fun v ↦ by
        rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
        exact iff_of_eq (congrArg (· = 1) (e.norm_map v).symm)
    let b : TopCat.of (closedBall (0 : W) 1) ⟶ TopCat.of (sphere (0 : WithLp 2 (W × ℝ)) 1) :=
      TopCat.ofHom ⟨ballToSphere, continuous_ballToSphere⟩
    let hK : b ⁻¹' {pole} ≃ₜ sphere (0 : W) 1 :=
      { toFun := fun z ↦ ⟨z.1.1,
          mem_sphere_zero_iff_norm.2 ((ballToSphere_eq_pole_iff z.1).1 z.2)⟩
        invFun := fun z ↦ ⟨⟨z.1, sphere_subset_closedBall z.2⟩,
          (ballToSphere_eq_pole_iff _).2 (mem_sphere_zero_iff_norm.1 z.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine IsUnitCone.of_homeomorph e' ?_
    have : CompactSpace (b ⁻¹' {pole}) := hK.symm.compactSpace
    have := isIso_unit_closedBall (R := R) W
    have h := isUnitCone_toPoint_of_collapse (e := b) continuous_ballToSphere.isClosedMap
      (E := E) inferInstance pole (isCompact_iff_compactSpace.2 ‹_›)
      (fun y hy ↦ existsUnique_ballToSphere hy) (IsUnitCone.of_homeomorph hK (ih W (by simp [W])))
    exact IsUnitCone.of_iso h (Iso.refl _)
      ((shiftFunctorAdd' _ _ _ _ (by push_cast; ring)).symm.app E)

end StatementNotions.WebsterWilliamson
