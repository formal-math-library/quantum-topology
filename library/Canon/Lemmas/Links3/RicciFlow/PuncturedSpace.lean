/-
The round cylinder as a Riemannian manifold, and its quotient by the antipodal involution.
-/
import Canon.Lemmas.Links3.RicciFlow.Neck
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Cylinder
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.LocalModels
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The punctured space as a round cylinder

* `Published3.RicciFlow.opensMetric`: a metric in coordinates on an open set, as a smooth metric of
  this set.
* `Published3.RicciFlow.puncturedMetric`: the metric of the round cylinder on `ℝ³` without the
  origin.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set

set_option maxSynthPendingDepth 3

namespace Published3.RicciFlow

section Opens

variable {n : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {m : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}

set_option backward.isDefEq.respectTransparency false in
/-- A metric in coordinates on an open subset of `ℝⁿ`, as a smooth Riemannian metric of it. -/
noncomputable def opensMetric (h : _root_.Riemannian.IsMetricOn m U) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : U => TangentSpace (𝓡 n) x) where
  inner x := m x.1
  symm x v w := h.symm x.1 v w
  pos x v hv := h.pos x.1 x.2 v hv
  isVonNBounded x := _root_.Riemannian.LocalModels.isVonNBounded_setOf_lt_one
    (E := EuclideanSpace ℝ (Fin n)) (m x.1) (h.pos x.1 x.2)
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds x.2)).contMDiffAt.comp x
      (contMDiff_subtype_val (U := U) (I := 𝓡 n) x)
    ext v w
    rename_i y
    have hy : achart (EuclideanSpace ℝ (Fin n)) x = achart (EuclideanSpace ℝ (Fin n)) y :=
      Subtype.ext rfl
    have hs : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := by
      rw [show chartAt (EuclideanSpace ℝ (Fin n)) x = chartAt (EuclideanSpace ℝ (Fin n)) y from
        congrArg Subtype.val hy]
      exact mem_chart_source (EuclideanSpace ℝ (Fin n)) y
    have h1 : (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : U → Type _) x).symmL ℝ y =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [TangentBundle.symmL_trivializationAt_eq_core hs]
      rw [hy]
      exact ContinuousLinearMap.ext fun u => (tangentBundleCore (𝓡 n) U).coordChange_self
        _ _ (mem_chart_source (EuclideanSpace ℝ (Fin n)) y) u
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, h1,
      Bundle.Trivialization.linearMapAt_apply]
    rw [if_pos ⟨hs, mem_univ _⟩]
    rfl

/-- The derivative of the inclusion of an open subset of `ℝⁿ` is the identity. -/
theorem hasMFDerivAt_subtype_val (x : U) :
    HasMFDerivAt (𝓡 n) (𝓡 n) (Subtype.val : U → EuclideanSpace ℝ (Fin n)) x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq U (x := x)
    (H := EuclideanSpace ℝ (Fin n))
  simp only [mfld_simps, chartAt_self_eq] at h ⊢
  exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
    (h.symm.filter_mono nhdsWithin_le_nhds) (h.self_of_nhds.symm)

end Opens

/-- The space `ℝ³` without the origin. -/
abbrev puncturedSpace : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The metric of the round cylinder on the punctured space. -/
noncomputable def puncturedMetric :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : puncturedSpace => TangentSpace (𝓡 3) x) :=
  opensMetric (U := puncturedSpace) _root_.Riemannian.Neck.isMetricOn_cylinder

/-- The identity map of the punctured space, on all of `ℝ³`. -/
noncomputable def toPunctured (y : EuclideanSpace ℝ (Fin 3)) : puncturedSpace :=
  open Classical in if h : y ≠ 0 then ⟨y, h⟩ else ⟨EuclideanSpace.single 0 1, by simp⟩

variable {y : EuclideanSpace ℝ (Fin 3)}

theorem toPunctured_of_ne (hy : y ≠ 0) : toPunctured y = ⟨y, hy⟩ := dif_pos hy

theorem contMDiffAt_toPunctured (hy : y ≠ 0) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ toPunctured y := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
  rw [Function.comp_apply, toPunctured_of_ne hz]
  rfl

theorem mfderiv_toPunctured (hy : y ≠ 0) :
    (mfderiv (𝓡 3) (𝓡 3) toPunctured y :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = ContinuousLinearMap.id ℝ _ := by
  have h1 := (hasMFDerivAt_subtype_val (toPunctured y)).comp y
    ((contMDiffAt_toPunctured hy).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) (𝓡 3) (Subtype.val ∘ toPunctured) y
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := by
    refine (hasMFDerivAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    rw [Function.comp_apply, toPunctured_of_ne hz]
    rfl
  have h3 := hasMFDerivAt_unique h1 h2
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun h3 v

/-- The round cylinder is the metric of the punctured space in coordinates. -/
theorem pullbackMetric_toPunctured (hy : y ≠ 0) :
    Riemannian.pullbackMetric puncturedMetric toPunctured y = roundCylinder y := by
  have h1 : Riemannian.pullbackMetric (F := EuclideanSpace ℝ (Fin 3)) puncturedMetric toPunctured y =
      ContinuousLinearMap.bilinearComp (roundCylinder (toPunctured y : EuclideanSpace ℝ (Fin 3)))
        (mfderiv (𝓡 3) (𝓡 3) toPunctured y :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (mfderiv (𝓡 3) (𝓡 3) toPunctured y :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := rfl
  rw [h1, mfderiv_toPunctured hy, toPunctured_of_ne hy]
  rfl

/-- The map `y ↦ -|y|⁻² y` of the punctured space. -/
noncomputable def antipode (a : puncturedSpace) : puncturedSpace :=
  ⟨-((‖(a : EuclideanSpace ℝ (Fin 3))‖ ^ 2)⁻¹ • (a : EuclideanSpace ℝ (Fin 3))),
    neg_ne_zero.2 (smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 a.2))) a.2)⟩

theorem antipode_antipode (a : puncturedSpace) : antipode (antipode a) = a := by
  have h : ‖(a : EuclideanSpace ℝ (Fin 3))‖ ≠ 0 := norm_ne_zero_iff.2 a.2
  refine Subtype.ext ?_
  simp only [antipode, norm_neg, norm_smul, norm_inv, norm_pow, norm_norm, smul_neg, neg_neg,
    smul_smul]
  convert one_smul ℝ _
  field_simp

theorem antipode_ne (a : puncturedSpace) : antipode a ≠ a := fun h => by
  have h0 : 0 < ‖(a : EuclideanSpace ℝ (Fin 3))‖ := norm_pos_iff.2 a.2
  have h1 := congrArg (fun b : puncturedSpace => ⟪(b : EuclideanSpace ℝ (Fin 3)),
    (a : EuclideanSpace ℝ (Fin 3))⟫) h
  simp only [antipode, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
  rw [inv_mul_cancel₀ (by positivity)] at h1
  nlinarith

theorem contMDiff_antipode : ContMDiff (𝓡 3) (𝓡 3) ∞ antipode := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  have h : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => -((‖y‖ ^ 2)⁻¹ • y)) {0}ᶜ :=
    (((contDiff_norm_sq ℝ).contDiffOn.inv fun y hy => pow_ne_zero 2
      (norm_ne_zero_iff.2 hy)).smul contDiffOn_id).neg
  intro a
  exact (h.contDiffAt (isOpen_compl_singleton.mem_nhds a.2)).contMDiffAt.comp a
    (contMDiff_subtype_val (U := puncturedSpace) (I := 𝓡 3) a)

/-- The map `y ↦ -|y|⁻² y` is an isometry of the round cylinder. -/
theorem puncturedMetric_inner_antipode (a : puncturedSpace) (v w : TangentSpace (𝓡 3) a) :
    puncturedMetric.inner (antipode a) (mfderiv (𝓡 3) (𝓡 3) antipode a v)
      (mfderiv (𝓡 3) (𝓡 3) antipode a w) = puncturedMetric.inner a v w := by
  have h0 : 0 < ‖(a : EuclideanSpace ℝ (Fin 3))‖ := norm_pos_iff.2 a.2
  let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ℝ ∙ ((a : EuclideanSpace ℝ (Fin 3)) - 0))ᗮ.reflection
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) antipode a
  have hA : ∀ u, A u = -((1 / dist (a : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 • R u) := fun u => by
    have h1 := (hasMFDerivAt_subtype_val (antipode a)).comp a
      ((contMDiff_antipode a).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((EuclideanGeometry.hasFDerivAt_inversion (R := 1)
      (show (a : EuclideanSpace ℝ (Fin 3)) ≠ 0 from a.2)).neg.hasMFDerivAt.comp a
        (hasMFDerivAt_subtype_val a))
    have h3 : Subtype.val ∘ antipode = (-EuclideanGeometry.inversion 0 1) ∘ Subtype.val :=
      funext fun b => by
        simp [antipode, EuclideanGeometry.inversion]
    rw [h3] at h1
    exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) u
  have hn : ‖(antipode a : EuclideanSpace ℝ (Fin 3))‖ = ‖(a : EuclideanSpace ℝ (Fin 3))‖⁻¹ := by
    simp only [antipode, norm_neg, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp
  have key : ∀ v w : EuclideanSpace ℝ (Fin 3),
      roundCylinder (antipode a : EuclideanSpace ℝ (Fin 3)) (A v) (A w) =
        roundCylinder (a : EuclideanSpace ℝ (Fin 3)) v w := fun v w => by
    rw [roundCylinder_eq_cylinder, _root_.Riemannian.Surgery.cylinder_apply,
      _root_.Riemannian.Surgery.cylinder_apply, hA, hA, inner_neg_neg, real_inner_smul_left,
      real_inner_smul_right, R.inner_map_map, hn, dist_zero_right]
    field_simp
  exact key v w

/-- The two-element group acts on the punctured space by the map `y ↦ -|y|⁻² y`. -/
@[reducible] noncomputable def antipodeAction : MulAction ℤˣ puncturedSpace where
  smul u a := if u = 1 then a else antipode a
  one_smul a := if_pos rfl
  mul_smul u v a := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact (antipode_antipode a).symm

/-- The quotient of the round cylinder by the map `y ↦ -|y|⁻² y`, as a Riemannian manifold. -/
theorem exists_antipodal_quotient : ∃ (M : Type) (_ : TopologicalSpace M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (q : puncturedSpace → M),
    T2Space M ∧ Function.Surjective q ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ q ∧
    (∀ a v w, g.inner (q a) (mfderiv (𝓡 3) (𝓡 3) q a v) (mfderiv (𝓡 3) (𝓡 3) q a w) =
      puncturedMetric.inner a v w) ∧ ∀ a b, q a = q b ↔ b = a ∨ b = antipode a := by
  let _ := antipodeAction
  have : ContinuousConstSMul ℤˣ puncturedSpace := ⟨fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact continuous_id
    · exact contMDiff_antipode.continuous⟩
  have : IsCancelSMul ℤˣ puncturedSpace := isCancelSMul_iff_eq_one_of_smul_eq.2 fun u a h => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rfl
    · exact absurd h (antipode_ne a)
  have hsmul : ∀ u : ℤˣ, ContMDiff (𝓡 3) (𝓡 3) ∞ (fun a : puncturedSpace => u • a) := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact contMDiff_id
    · exact contMDiff_antipode
  have : LocallyCompactSpace puncturedSpace := puncturedSpace.isOpen.locallyCompactSpace
  have hneg : ∀ a : puncturedSpace, (-1 : ℤˣ) • a = antipode a := fun _ => rfl
  let q : puncturedSpace → MulAction.orbitRel.Quotient ℤˣ puncturedSpace := Quotient.mk _
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q := MulAction.isLocalDiffeomorph_quotientMk hsmul
  have _ := MulAction.isManifold_orbitRelQuotient hsmul
  have hfib : ∀ a b, q a = q b ↔ b = a ∨ b = antipode a := fun a b => by
    refine Quotient.eq''.trans ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact Or.inl (one_smul ℤˣ b).symm
      · exact Or.inr ((congrArg antipode (hneg b)).trans (antipode_antipode b)).symm
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul ℤˣ b⟩
      · exact ⟨-1, (hneg _).trans (antipode_antipode a)⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨g, hg⟩ := _root_.Riemannian.exists_metric_of_surjective puncturedMetric hd
    Quotient.mk_surjective fun a b hab v w v' w' hv hw => by
      have hinj : ∀ c, Function.Injective (mfderiv (𝓡 3) (𝓡 3) q c :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := fun c =>
        (hd.mfderivToContinuousLinearEquiv hn c).injective
      rcases (hfib a b).1 hab with rfl | rfl
      · obtain rfl : v = v' := hinj _ hv
        obtain rfl : w = w' := hinj _ hw
        rfl
      · have hqf : q ∘ antipode = q := funext fun c => ((hfib c (antipode c)).2 (Or.inr rfl)).symm
        let Db : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          mfderiv (𝓡 3) (𝓡 3) q (antipode a)
        let df : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          mfderiv (𝓡 3) (𝓡 3) antipode a
        have hcomp : mfderiv (𝓡 3) (𝓡 3) q a = Db.comp df := by
          conv_lhs => rw [← hqf]
          exact mfderiv_comp a ((hd _).mdifferentiableAt hn)
            ((contMDiff_antipode a).mdifferentiableAt hn)
        obtain rfl : df v = v' := hinj _ ((DFunLike.congr_fun hcomp v).symm.trans hv)
        obtain rfl : df w = w' := hinj _ ((DFunLike.congr_fun hcomp w).symm.trans hw)
        exact (puncturedMetric_inner_antipode a v w).symm
  exact ⟨_, inferInstance, inferInstance, inferInstance, g, q, inferInstance,
    Quotient.mk_surjective, hd.contMDiff, hg, hfib⟩

end Published3.RicciFlow
