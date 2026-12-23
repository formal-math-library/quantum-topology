/-
The punctured plane, its flat frames turned by the spin group, and the loop of rotations that
does not lift to the spin group.
-/
import Canon.Manifold.Models.FlatSpinFrame
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.ModelSpace
import Mathlib.Analysis.Complex.Isometry

/-!
# Two families of frames on the punctured plane

An open subset `U` of a real inner product space `F` of finite dimension is a manifold with the
flat metric: the inner product of `F` on every tangent space.  An orthonormal basis `b` of `F`,
turned by an element `h` of the spin group and then moved by a linear isometry `R x` of positive
determinant, is a positively oriented orthonormal frame of `U` at `x`.

On the punctured plane `ℂ ∖ {0}` this gives two families of frames: the flat one, with `R x` the
identity, and the twisted one, with `R x` the multiplication by `x / ‖x‖`.  No continuous
function `f` from the punctured plane to the spin group turns the twisted frames into the flat
ones: along the unit circle the rotation of `f x` would be the multiplication by the inverse of
`x`, and this loop of rotations, which turns the plane once, has no closed lift to the spin
group.  This is what separates the two spin structures of the punctured plane.

## Main definitions

* `InnerProductSpace.circleSpin θ`: the element `cos θ + sin θ e₁e₂` of the spin group of `ℂ`.
* `Manifold.opensRiemannianBundle U`: the flat metric of an open subset of `F`.
* `Manifold.opensSpinFrame U b hb R hR p`: the frame at `p.1` formed by `b` turned by `p.2` and
  moved by `R p.1`.
* `Manifold.puncturedPlane`, `Manifold.puncturedFlatFrame`, `Manifold.puncturedTwistedFrame`.

## Main results

* `InnerProductSpace.not_exists_continuous_loop`: the loop of rotations that turns the plane
  once has no closed lift to the spin group.
* `Manifold.not_exists_continuous_puncturedTwistedFrame_eq`: no continuous function to the spin
  group turns the twisted frames into the flat ones.
-/

open scoped Manifold ContDiff Topology
open Module MulOpposite Bundle CliffordAlgebra

noncomputable section

namespace InnerProductSpace

section SpinMap

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The map of spin groups induced by a linear isometric embedding `φ` carries the rotation of
`x` to the rotation of its image: `ρ (Spin(φ) x) (φ v) = φ (ρ x v)`. -/
theorem spinAd_spinMap (φ : V →ₗᵢ[ℝ] W) (x : spin V) (v : V) :
    spinAd (spinMap φ x) (φ v) = φ (spinAd x v) := by
  obtain ⟨F, hF, hx⟩ := exists_algHom_spinMap φ
  refine ι_negNormSq_injective ?_
  have hinv : (((spinMap φ x : (CliffordAlgebra (negNormSq W))ˣ)⁻¹ :
      (CliffordAlgebra (negNormSq W))ˣ) : CliffordAlgebra (negNormSq W)) =
      F (((x : (CliffordAlgebra (negNormSq V))ˣ)⁻¹ : (CliffordAlgebra (negNormSq V))ˣ)) := by
    have h1 := hx x⁻¹
    rw [map_inv] at h1
    exact h1
  rw [ι_spinAd, hx, hinv, ← hF, ← map_mul, ← map_mul, ← ι_spinAd, hF]

/-- The map of spin groups induced by a linear isometric embedding of finite-dimensional spaces
is continuous. -/
theorem continuous_spinMap [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (φ : V →ₗᵢ[ℝ] W) :
    Continuous (spinMap φ) := by
  obtain ⟨F, -, hx⟩ := exists_algHom_spinMap φ
  have hF : Continuous F := IsModuleTopology.continuous_of_linearMap F.toLinearMap
  have key : Continuous fun x : spin V => (spinMap φ x : (CliffordAlgebra (negNormSq W))ˣ) := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · have h1 : (Units.val ∘ fun x : spin V =>
          (spinMap φ x : (CliffordAlgebra (negNormSq W))ˣ)) =
          fun x : spin V => F (x : (CliffordAlgebra (negNormSq V))ˣ) := funext hx
      rw [h1]
      exact hF.comp (Units.continuous_val.comp continuous_subtype_val)
    · have h1 : (fun x : spin V => (((spinMap φ x : (CliffordAlgebra (negNormSq W))ˣ)⁻¹ :
          (CliffordAlgebra (negNormSq W))ˣ) : CliffordAlgebra (negNormSq W))) =
          fun x : spin V => F (((x : (CliffordAlgebra (negNormSq V))ˣ)⁻¹ :
            (CliffordAlgebra (negNormSq V))ˣ)) := by
        funext x
        have h2 := hx x⁻¹
        rw [map_inv] at h2
        exact h2
      rw [h1]
      exact hF.comp (Units.continuous_coe_inv.comp continuous_subtype_val)
  exact continuous_induced_rng.2 key

end SpinMap

section CircleSpin

/-- The element `cos θ + sin θ e₁e₂` of the spin group of the plane `ℂ`, where `e₁e₂ = 1 · i`. -/
def circleSpin (θ : ℝ) : spin ℂ :=
  ⟨⟨algebraMap ℝ _ (Real.cos θ) + Real.sin θ • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I),
    algebraMap ℝ _ (Real.cos θ) + -Real.sin θ • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I),
    by
      have hJ := ι_one_mul_ι_I_mul_self
      have key : (algebraMap ℝ (CliffordAlgebra (negNormSq ℂ)) (Real.cos θ) +
          Real.sin θ • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)) *
          (algebraMap ℝ (CliffordAlgebra (negNormSq ℂ)) (Real.cos θ) +
          -Real.sin θ • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)) =
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) • (1 : CliffordAlgebra (negNormSq ℂ)) := by
        simp only [add_mul, mul_add, hJ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
        module
      rw [key, Real.cos_sq_add_sin_sq, one_smul],
    by
      have hJ := ι_one_mul_ι_I_mul_self
      have key : (algebraMap ℝ (CliffordAlgebra (negNormSq ℂ)) (Real.cos θ) +
          -Real.sin θ • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)) *
          (algebraMap ℝ (CliffordAlgebra (negNormSq ℂ)) (Real.cos θ) +
          Real.sin θ • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)) =
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) • (1 : CliffordAlgebra (negNormSq ℂ)) := by
        simp only [add_mul, mul_add, hJ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
        module
      rw [key, Real.cos_sq_add_sin_sq, one_smul]⟩,
    (mem_spin_complex_iff _).2 ⟨Real.cos θ, Real.sin θ, Real.cos_sq_add_sin_sq θ, rfl⟩⟩

/-- The rotation of `cos θ + sin θ e₁e₂` is the multiplication by `e^{2 i θ}` on the plane. -/
theorem spinAd_circleSpin (θ : ℝ) (z : ℂ) :
    spinAd (circleSpin θ) z = Complex.exp (2 * θ * Complex.I) * z := by
  rw [spinAd_complex (circleSpin θ) (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ) rfl z]
  congr 1
  rw [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [show (2 : ℂ) * θ * Complex.I = (θ * Complex.I) + (θ * Complex.I) by ring, Complex.exp_add,
    Complex.exp_mul_I, sq]

/-- At `θ = 0` the element `cos θ + sin θ e₁e₂` is the identity. -/
theorem circleSpin_zero : circleSpin 0 = 1 := by
  refine Subtype.ext (Units.ext ?_)
  change algebraMap ℝ _ (Real.cos 0) + Real.sin 0 • _ = (1 : CliffordAlgebra (negNormSq ℂ))
  rw [Real.cos_zero, Real.sin_zero, zero_smul, add_zero, map_one]

/-- At `θ = π` the element `cos θ + sin θ e₁e₂` is `-1`. -/
theorem circleSpin_pi : circleSpin Real.pi = spinNegOne ℂ := by
  refine Subtype.ext (Units.ext ?_)
  change algebraMap ℝ _ (Real.cos Real.pi) + Real.sin Real.pi • _ =
    ((-1 : (CliffordAlgebra (negNormSq ℂ))ˣ) : CliffordAlgebra (negNormSq ℂ))
  rw [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, map_neg, map_one, Units.val_neg,
    Units.val_one]

/-- The element `cos θ + sin θ e₁e₂` of the spin group depends continuously on `θ`. -/
theorem continuous_circleSpin : Continuous circleSpin := by
  have key : Continuous fun θ : ℝ => (circleSpin θ : (CliffordAlgebra (negNormSq ℂ))ˣ) := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · change Continuous fun θ : ℝ => algebraMap ℝ (CliffordAlgebra (negNormSq ℂ)) (Real.cos θ) +
        Real.sin θ • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)
      simp only [Algebra.algebraMap_eq_smul_one]
      exact (Continuous.smul (g := fun _ : ℝ => (1 : CliffordAlgebra (negNormSq ℂ)))
        Real.continuous_cos continuous_const).add
        (Continuous.smul (g := fun _ : ℝ => ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)
          Real.continuous_sin continuous_const)
    · change Continuous fun θ : ℝ => algebraMap ℝ (CliffordAlgebra (negNormSq ℂ)) (Real.cos θ) +
        -Real.sin θ • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)
      simp only [Algebra.algebraMap_eq_smul_one]
      exact (Continuous.smul (g := fun _ : ℝ => (1 : CliffordAlgebra (negNormSq ℂ)))
        Real.continuous_cos continuous_const).add
        (Continuous.smul (g := fun _ : ℝ => ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)
          Real.continuous_sin.neg continuous_const)
  exact continuous_induced_rng.2 key

/-- No closed loop of the spin group of the plane lies over the loop of rotations that turns
the plane once: the double covering of the rotation group by the spin group is not trivial. -/
theorem not_exists_continuous_loop :
    ¬ ∃ c : ℝ → spin ℂ, Continuous c ∧ c 1 = c 0 ∧
      ∀ t z, spinAd (c t) z = Complex.exp (-(2 * (Real.pi * t : ℝ) * Complex.I)) * z := by
  rintro ⟨c, hc, h01, hcz⟩
  let d : ℝ → spin ℂ := fun t => c t * circleSpin (Real.pi * t)
  have hd : Continuous d :=
    hc.mul (continuous_circleSpin.comp (continuous_const.mul continuous_id))
  have hid : ∀ t, spinAd (d t) = LinearMap.id := by
    intro t
    refine LinearMap.ext fun z => ?_
    change spinAd (c t * circleSpin (Real.pi * t)) z = z
    rw [spinAd_mul, LinearMap.comp_apply, hcz, spinAd_circleSpin, ← mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_mul]
  have hval : ∀ t, scalarPart ℂ ((d t : (CliffordAlgebra (negNormSq ℂ))ˣ) :
      CliffordAlgebra (negNormSq ℂ)) = 1 ∨
      scalarPart ℂ ((d t : (CliffordAlgebra (negNormSq ℂ))ˣ) :
        CliffordAlgebra (negNormSq ℂ)) = -1 := by
    intro t
    rcases (spinAd_complex_eq_id_iff (d t)).1 (hid t) with h | h
    · left
      rw [h, Units.val_one, ← map_one (algebraMap ℝ (CliffordAlgebra (negNormSq ℂ))),
        scalarPart_algebraMap]
    · right
      rw [h, Units.val_neg, Units.val_one,
        ← map_one (algebraMap ℝ (CliffordAlgebra (negNormSq ℂ))), ← map_neg,
        scalarPart_algebraMap]
  let s : ℝ → ℝ := fun t => scalarPart ℂ ((d t : (CliffordAlgebra (negNormSq ℂ))ˣ) :
    CliffordAlgebra (negNormSq ℂ))
  have hs : Continuous s :=
    (IsModuleTopology.continuous_of_linearMap (scalarPart ℂ)).comp
      (Units.continuous_val.comp (continuous_subtype_val.comp hd))
  have h1 : s 1 = -s 0 := by
    change scalarPart ℂ ((c 1 * circleSpin (Real.pi * 1) : spin ℂ) :
        (CliffordAlgebra (negNormSq ℂ))ˣ) =
      -scalarPart ℂ ((c 0 * circleSpin (Real.pi * 0) : spin ℂ) :
        (CliffordAlgebra (negNormSq ℂ))ˣ)
    rw [mul_one, mul_zero, circleSpin_pi, circleSpin_zero, mul_one, h01, Subgroup.coe_mul,
      Units.val_mul, ← map_neg]
    congr 1
    change ((c 0 : (CliffordAlgebra (negNormSq ℂ))ˣ) : CliffordAlgebra (negNormSq ℂ)) *
      ((-1 : (CliffordAlgebra (negNormSq ℂ))ˣ) : CliffordAlgebra (negNormSq ℂ)) = _
    rw [Units.val_neg, Units.val_one, mul_neg, mul_one]
  obtain ⟨t, -, ht⟩ : ∃ t ∈ Set.uIcc (0 : ℝ) 1, s t = 0 := by
    refine intermediate_value_uIcc hs.continuousOn ?_
    rw [h1]
    rcases hval 0 with h | h
    · change s 0 = 1 at h
      rw [h, Set.mem_uIcc]
      right
      constructor <;> norm_num
    · change s 0 = -1 at h
      rw [h, Set.mem_uIcc]
      left
      constructor <;> norm_num
  rcases hval t with h | h
  · change s t = 1 at h
    rw [ht] at h
    norm_num at h
  · change s t = -1 at h
    rw [ht] at h
    norm_num at h

end CircleSpin

end InnerProductSpace

namespace Manifold

open InnerProductSpace

section Opens

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (U : TopologicalSpace.Opens F)

/-- On an open subset of an inner product space, the inner product of the space is a metric in
the coordinates of every chart: all the charts are the inclusion. -/
theorem isLocalMetric_opens :
    Riemannian.LocalModels.IsLocalMetric (X := U) fun _ _ => (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) where
  contDiffOn _ _ := contDiffOn_const
  symm _ _ _ _ u v := real_inner_comm _ _
  pos _ _ _ _ u hu := real_inner_self_pos.2 hu
  compat e he e' he' x hx hx' u v := by
    have hU : Nonempty U := ⟨x⟩
    obtain ⟨y, rfl⟩ := TopologicalSpace.Opens.chart_eq hU he
    obtain ⟨y', rfl⟩ := TopologicalSpace.Opens.chart_eq hU he'
    rw [chartAt_self_eq, chartAt_self_eq]
    have h1 : ((OpenPartialHomeomorph.refl F).subtypeRestr hU ∘
        ((OpenPartialHomeomorph.refl F).subtypeRestr hU).symm) =ᶠ[𝓝
          ((OpenPartialHomeomorph.refl F).subtypeRestr hU x)] id := by
      have hx1 : x ∈ ((OpenPartialHomeomorph.refl F).subtypeRestr hU).source := by
        rw [chartAt_self_eq] at hx
        exact hx
      filter_upwards [((OpenPartialHomeomorph.refl F).subtypeRestr hU).open_target.mem_nhds
        (((OpenPartialHomeomorph.refl F).subtypeRestr hU).map_source hx1)] with z hz
      exact ((OpenPartialHomeomorph.refl F).subtypeRestr hU).right_inv hz
    rw [h1.fderiv_eq, fderiv_id]
    rfl

/-- A map to the tangent bundle of an open subset of `F` is continuous when its base point and
its vector, read in `F`, are continuous. -/
theorem continuous_tangentBundle_opens {Y : Type*} [TopologicalSpace Y] (f : Y → U) (v : Y → F)
    (hf : Continuous f) (hv : Continuous v) :
    Continuous fun y => (⟨f y, v y⟩ : TangentBundle 𝓘(ℝ, F) U) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  let e := trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) (f y)
  have hsrc : e.source = Set.univ := by
    rw [e.source_eq]
    have hb : e.baseSet = Set.univ := by
      change (chartAt F (f y)).source = Set.univ
      rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source,
        chartAt_self_eq]
      rfl
    rw [hb, Set.preimage_univ]
  have hcomp : (e ∘ fun y' => (⟨f y', v y'⟩ : TangentBundle 𝓘(ℝ, F) U)) =
      fun y' => (f y', v y') := by
    funext y'
    change trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) (f y) ⟨f y', v y'⟩ = _
    rw [TangentBundle.trivializationAt_apply]
    refine Prod.ext rfl ?_
    change tangentCoordChange 𝓘(ℝ, F) (f y') (f y) (f y') (v y') = v y'
    rw [tangentCoordChange_opens]
    exact tangentCoordChange_modelSpace 𝓘(ℝ, F) _ _ _
  refine (e.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ?_).2 ?_
  · change (fun y' => (⟨f y', v y'⟩ : TangentBundle 𝓘(ℝ, F) U)) ⁻¹' e.source ∈ 𝓝 y
    rw [hsrc, Set.preimage_univ]
    exact Filter.univ_mem
  · change ContinuousAt (e ∘ fun y' => (⟨f y', v y'⟩ : TangentBundle 𝓘(ℝ, F) U)) y
    rw [hcomp]
    exact (hf.prodMk hv).continuousAt

variable (b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F)
  {s : _root_.Orientation ℝ F (Fin (finrank ℝ F))} (hb : b.toBasis.orientation = s)
  (R : U → F ≃ₗᵢ[ℝ] F) (hR : ∀ x, 0 < LinearMap.det ((R x).toLinearEquiv : F →ₗ[ℝ] F))

/-- The frame of the open subset `U` of `F` at the point `p.1` formed by the orthonormal basis
`b` turned by the element `p.2` of the spin group and then moved by the linear isometry `R p.1`,
of positive determinant; it is positively oriented for the constant orientation `s` of `F`, the
orientation of `b`, restricted to `U`. -/
def opensSpinFrame (p : U × spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) :
    OrientedFrameBundle ((Orientation.ofModel 𝓘(ℝ, F) s).restrictOpens U) :=
  ⟨(p.1, fun j => ⟨p.1, (R p.1 (spinVec b p.2 j) : F)⟩), by
    obtain ⟨c, hc, hcv⟩ := exists_basis_spinVec b p.2
    refine ⟨c.map (R p.1).toLinearEquiv, ?_, fun j => ?_⟩
    · exact ((Basis.orientation_comp_linearEquiv_eq_iff_det_pos c _).2 (hR p.1)).trans
        (hc.trans hb)
    · exact congrArg (TotalSpace.mk p.1)
        ((Basis.map_apply c _ j).trans (congrArg (R p.1) (hcv j))).symm⟩

/-- The frame at `p.1` lies over `p.1`. -/
theorem proj_opensSpinFrame (p : U × spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) :
    (opensSpinFrame U b hb R hR p).1.1 = p.1 :=
  rfl

/-- The vectors of the frame are the turned vectors of the basis, moved by the isometry. -/
theorem vec_opensSpinFrame (p : U × spin (EuclideanSpace ℝ (Fin (finrank ℝ F))))
    (j : Fin (finrank ℝ F)) :
    (opensSpinFrame U b hb R hR p).vec j = R p.1 (spinVec b p.2 j) :=
  rfl

/-- The frame depends continuously on the point and on the element of the spin group, when the
isometry depends continuously on the point. -/
theorem continuous_opensSpinFrame (hRc : Continuous fun q : U × F => R q.1 q.2) :
    Continuous (opensSpinFrame U b hb R hR) := by
  refine Continuous.subtype_mk (continuous_fst.prodMk (continuous_pi fun j => ?_)) _
  exact continuous_tangentBundle_opens U _ _ continuous_fst
    (hRc.comp (continuous_fst.prodMk ((continuous_spinVec b j).comp continuous_snd)))

/-- The frame turned by `h * g` is the frame turned by `h`, turned by the rotation of `g`. -/
theorem opensSpinFrame_mul (x : U) (h g : spin (EuclideanSpace ℝ (Fin (finrank ℝ F))))
    (j : Fin (finrank ℝ F)) :
    (opensSpinFrame U b hb R hR (x, h * g)).1.2 j =
      ⟨x, ∑ i, spinAd g (EuclideanSpace.single j 1) i •
        (opensSpinFrame U b hb R hR (x, h)).vec i⟩ := by
  refine congrArg (TotalSpace.mk x) ?_
  change R x (spinVec b (h * g) j) =
    ∑ i, spinAd g (EuclideanSpace.single j 1) i • R x (spinVec b h i)
  rw [spinVec_mul, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

variable [FiniteDimensional ℝ F]

/-- The flat Riemannian metric of an open subset of an inner product space of finite dimension:
on each tangent space, the inner product of the space. -/
@[instance_reducible]
def opensRiemannianBundle : RiemannianBundle (fun x : U => TangentSpace 𝓘(ℝ, F) x) :=
  ⟨(Riemannian.LocalModels.metric (isLocalMetric_opens U)).toRiemannianMetric⟩

attribute [local instance] opensRiemannianBundle

/-- The flat metric of an open subset of an inner product space is smooth. -/
theorem isContMDiffRiemannianBundle_opens :
    IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : U => TangentSpace 𝓘(ℝ, F) x) :=
  ⟨_, (Riemannian.LocalModels.metric (isLocalMetric_opens U)).contMDiff, fun _ _ _ => rfl⟩

/-- A family of tangent vectors of an open subset of `F` at a point is orthonormal for the flat
metric when it is orthonormal in `F`. -/
theorem orthonormal_tangentSpace_opens {ι : Type*} (x : U) (v : ι → TangentSpace 𝓘(ℝ, F) x)
    (w : ι → F) (hw : Orthonormal ℝ w) (hv : ∀ i, v i = w i) : Orthonormal ℝ v := by
  classical
  rw [orthonormal_iff_ite] at hw ⊢
  intro i j
  rw [hv i, hv j]
  exact hw i j

/-- The frame is orthonormal for the flat metric of the open subset. -/
theorem orthonormal_vec_opensSpinFrame (p : U × spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) :
    Orthonormal ℝ (opensSpinFrame U b hb R hR p).vec :=
  orthonormal_tangentSpace_opens U p.1 _ (fun j => R p.1 (spinVec b p.2 j))
    (Orthonormal.comp_linearIsometryEquiv (orthonormal_spinVec b p.2) (R p.1)) fun _ => rfl

end Opens

section PuncturedPlane

/-- The punctured plane `ℂ ∖ {0}`, an open subset of the plane. -/
def puncturedPlane : TopologicalSpace.Opens ℂ :=
  ⟨{z | z ≠ 0}, isOpen_ne⟩

/-- The orthonormal basis `(1, i)` of the plane, indexed by `Fin (finrank ℝ ℂ)`. -/
def complexBasis : OrthonormalBasis (Fin (finrank ℝ ℂ)) ℝ ℂ :=
  Complex.orthonormalBasisOneI.reindex (finCongr Complex.finrank_real_complex.symm)

/-- The orientation of the punctured plane for which the basis `(1, i)` is positively oriented
at every point. -/
def puncturedOrientation : Orientation 𝓘(ℝ, ℂ) puncturedPlane :=
  (Orientation.ofModel 𝓘(ℝ, ℂ) complexBasis.toBasis.orientation).restrictOpens puncturedPlane

/-- The direction `x / ‖x‖` of a point `x` of the punctured plane, on the unit circle. -/
def puncturedDirection (x : puncturedPlane) : Circle :=
  ⟨(x : ℂ) / ‖(x : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 x.2)])⟩

/-- The direction of a point is continuous in the point. -/
theorem continuous_puncturedDirection : Continuous puncturedDirection := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)

/-- The identity of the plane has positive determinant. -/
theorem det_refl_complex_pos :
    0 < LinearMap.det ((LinearIsometryEquiv.refl ℝ ℂ).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
  change 0 < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
  rw [LinearMap.det_id]
  exact one_pos

/-- The multiplication by a point of the unit circle has positive determinant. -/
theorem det_rotation_pos (a : Circle) :
    0 < LinearMap.det ((rotation a).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
  rw [det_rotation]
  exact one_pos

/-- The flat frame of the punctured plane at the point `p.1`: the basis `(1, i)` turned by the
element `p.2` of the spin group. -/
def puncturedFlatFrame (p : puncturedPlane × spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ)))) :
    OrientedFrameBundle puncturedOrientation :=
  opensSpinFrame puncturedPlane complexBasis rfl (fun _ => LinearIsometryEquiv.refl ℝ ℂ)
    (fun _ => det_refl_complex_pos) p

/-- The twisted frame of the punctured plane at the point `x = p.1`: the basis `(1, i)` turned
by the element `p.2` of the spin group and then multiplied by `x / ‖x‖`. -/
def puncturedTwistedFrame (p : puncturedPlane × spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ)))) :
    OrientedFrameBundle puncturedOrientation :=
  opensSpinFrame puncturedPlane complexBasis rfl (fun x => rotation (puncturedDirection x))
    (fun _ => det_rotation_pos _) p

/-- The flat frame at `p.1` lies over `p.1`. -/
theorem proj_puncturedFlatFrame
    (p : puncturedPlane × spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ)))) :
    (puncturedFlatFrame p).1.1 = p.1 :=
  rfl

/-- The twisted frame at `p.1` lies over `p.1`. -/
theorem proj_puncturedTwistedFrame
    (p : puncturedPlane × spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ)))) :
    (puncturedTwistedFrame p).1.1 = p.1 :=
  rfl

/-- The flat frames depend continuously on the point and on the element of the spin group. -/
theorem continuous_puncturedFlatFrame : Continuous puncturedFlatFrame :=
  continuous_opensSpinFrame puncturedPlane complexBasis rfl
    (fun _ => LinearIsometryEquiv.refl ℝ ℂ) (fun _ => det_refl_complex_pos) continuous_snd

/-- The twisted frames depend continuously on the point and on the element of the spin
group. -/
theorem continuous_puncturedTwistedFrame : Continuous puncturedTwistedFrame := by
  refine continuous_opensSpinFrame puncturedPlane complexBasis rfl
    (fun x => rotation (puncturedDirection x)) (fun _ => det_rotation_pos _) ?_
  have h : (fun q : puncturedPlane × ℂ => rotation (puncturedDirection q.1) q.2) =
      fun q => (puncturedDirection q.1 : ℂ) * q.2 := funext fun q => rotation_apply _ _
  rw [h]
  exact (continuous_subtype_val.comp (continuous_puncturedDirection.comp continuous_fst)).mul
    continuous_snd

/-- The flat frame turned by `h * g` is the flat frame turned by `h`, turned by the rotation of
`g`. -/
theorem puncturedFlatFrame_mul (x : puncturedPlane)
    (h g : spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ)))) (j : Fin (finrank ℝ ℂ)) :
    (puncturedFlatFrame (x, h * g)).1.2 j =
      ⟨x, ∑ i, spinAd g (EuclideanSpace.single j 1) i • (puncturedFlatFrame (x, h)).vec i⟩ :=
  opensSpinFrame_mul puncturedPlane complexBasis rfl (fun _ => LinearIsometryEquiv.refl ℝ ℂ)
    (fun _ => det_refl_complex_pos) x h g j

/-- The twisted frame turned by `h * g` is the twisted frame turned by `h`, turned by the
rotation of `g`. -/
theorem puncturedTwistedFrame_mul (x : puncturedPlane)
    (h g : spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ)))) (j : Fin (finrank ℝ ℂ)) :
    (puncturedTwistedFrame (x, h * g)).1.2 j =
      ⟨x, ∑ i, spinAd g (EuclideanSpace.single j 1) i • (puncturedTwistedFrame (x, h)).vec i⟩ :=
  opensSpinFrame_mul puncturedPlane complexBasis rfl (fun x => rotation (puncturedDirection x))
    (fun _ => det_rotation_pos _) x h g j

attribute [local instance] opensRiemannianBundle

/-- The flat frames are orthonormal for the flat metric of the punctured plane. -/
theorem orthonormal_vec_puncturedFlatFrame
    (p : puncturedPlane × spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ)))) :
    Orthonormal ℝ (puncturedFlatFrame p).vec :=
  orthonormal_vec_opensSpinFrame puncturedPlane complexBasis rfl
    (fun _ => LinearIsometryEquiv.refl ℝ ℂ) (fun _ => det_refl_complex_pos) p

/-- The twisted frames are orthonormal for the flat metric of the punctured plane. -/
theorem orthonormal_vec_puncturedTwistedFrame
    (p : puncturedPlane × spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ)))) :
    Orthonormal ℝ (puncturedTwistedFrame p).vec :=
  orthonormal_vec_opensSpinFrame puncturedPlane complexBasis rfl
    (fun x => rotation (puncturedDirection x)) (fun _ => det_rotation_pos _) p

/-- No continuous function from the punctured plane to the spin group turns the twisted frames
into the flat ones: along the unit circle its rotations would be the loop that turns the plane
once backwards, which has no closed lift to the spin group. -/
theorem not_exists_continuous_puncturedTwistedFrame_eq :
    ¬ ∃ f : puncturedPlane → spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ))), Continuous f ∧
      ∀ x, puncturedTwistedFrame (x, f x) = puncturedFlatFrame (x, 1) := by
  rintro ⟨f, hf, hfx⟩
  let τ : spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ))) →* spin ℂ :=
    spinMap complexBasis.repr.symm.toLinearIsometry
  have hτ : ∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ ℂ)))) (j : Fin (finrank ℝ ℂ)),
      spinAd (τ g) (complexBasis j) = spinVec complexBasis g j := by
    intro g j
    rw [spinVec_eq, ← complexBasis.repr_symm_single j]
    exact spinAd_spinMap complexBasis.repr.symm.toLinearIsometry g _
  have key : ∀ (x : puncturedPlane) (z : ℂ),
      spinAd (τ (f x)) z = ((puncturedDirection x : ℂ))⁻¹ * z := by
    intro x z
    have h1 : ∀ j, (puncturedDirection x : ℂ) * spinVec complexBasis (f x) j =
        complexBasis j := by
      intro j
      have h2 := congrArg (fun q : OrientedFrameBundle puncturedOrientation =>
        ((q.1.2 j).2 : ℂ)) (hfx x)
      change rotation (puncturedDirection x) (spinVec complexBasis (f x) j) =
        spinVec complexBasis 1 j at h2
      rw [rotation_apply, spinVec_one] at h2
      exact h2
    have h3 : spinAd (τ (f x)) =
        (LinearMap.mulLeft ℝ ((puncturedDirection x : ℂ))⁻¹ : ℂ →ₗ[ℝ] ℂ) := by
      refine complexBasis.toBasis.ext fun j => ?_
      rw [OrthonormalBasis.coe_toBasis, hτ, LinearMap.mulLeft_apply, ← h1 j, ← mul_assoc,
        inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
    rw [h3, LinearMap.mulLeft_apply]
  let x : ℝ → puncturedPlane := fun t =>
    ⟨Complex.exp ((2 * (Real.pi * t) : ℝ) * Complex.I), Complex.exp_ne_zero _⟩
  have hx : Continuous x := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const)
  have hdir : ∀ t, (puncturedDirection (x t) : ℂ) =
      Complex.exp ((2 * (Real.pi * t) : ℝ) * Complex.I) := by
    intro t
    change Complex.exp ((2 * (Real.pi * t) : ℝ) * Complex.I) /
      ‖Complex.exp ((2 * (Real.pi * t) : ℝ) * Complex.I)‖ = _
    rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]
  refine not_exists_continuous_loop ⟨fun t => τ (f (x t)),
    (continuous_spinMap _).comp (hf.comp hx), ?_, fun t z => ?_⟩
  · have h01 : x 1 = x 0 := by
      refine Subtype.ext ?_
      change Complex.exp ((2 * (Real.pi * 1) : ℝ) * Complex.I) =
        Complex.exp ((2 * (Real.pi * 0) : ℝ) * Complex.I)
      rw [mul_one, mul_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
    change τ (f (x 1)) = τ (f (x 0))
    rw [h01]
  · change spinAd (τ (f (x t))) z = _
    rw [key, hdir, ← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]

end PuncturedPlane

end Manifold
