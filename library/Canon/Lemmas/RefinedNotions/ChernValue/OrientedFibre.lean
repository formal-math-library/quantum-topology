/-
Regular fibres of a map to the circle as oriented surfaces, and their collars.
-/
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.Manifold.Integral.CylinderStokes
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.Manifold.Orientation.SphereFrame.Basic
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.RefinedNotions.ChernValue.ArcForm
import Canon.Lemmas.RefinedNotions.ChernValue.FibreTube

/-!
# Oriented regular fibres

A regular fibre of a map of an oriented three-manifold to the circle is an oriented surface: the
direction in which the map turns anticlockwise comes first.  A collar of the fibre is the image of
an open part of the product of the circle with the surface, by a map which preserves orientation.

## Main definitions and results

* `RefinedNotions.IsOrientedFibre`
* `RefinedNotions.collarMap`: the map of the product of the circle and the surface to the collar.
* `RefinedNotions.toCircle`: a map to the unit circle, as a map to Mathlib's `Circle`.
* `RefinedNotions.preservesAt_collarMap`
-/

noncomputable section

open Set Filter Function Topology Manifold Module FurtherProofs.PropertyP
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace RefinedNotions

section Arc

variable {S : Type} {ρ : ℝ} {p : Circle × S}

/-- The part of the product of the circle and a surface that is mapped to a collar. -/
def arcSet (S : Type) (ρ : ℝ) : Set (Circle × S) := {p | Real.cos ρ < (p.1 : ℂ).re}

/-- The argument of a point of the circle is small when its real part is large. -/
theorem abs_arg_lt_iff (z : Circle) (h0 : 0 ≤ ρ) (hρ : ρ ≤ Real.pi) :
    |Complex.arg z| < ρ ↔ Real.cos ρ < (z : ℂ).re := by
  have h : Real.cos |Complex.arg z| = (z : ℂ).re := by
    rw [Real.cos_abs, Complex.cos_arg (Circle.coe_ne_zero z), Circle.norm_coe, div_one]
  rw [← h, Real.strictAntiOn_cos.lt_iff_gt ⟨h0, hρ⟩ ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩]

theorem mem_arcSet_iff (h0 : 0 ≤ ρ) (hρ : ρ ≤ Real.pi) :
    p ∈ arcSet S ρ ↔ Complex.arg p.1 ∈ Ioo (-ρ) ρ :=
  (abs_arg_lt_iff p.1 h0 hρ).symm.trans abs_lt

theorem isOpen_arcSet [TopologicalSpace S] : IsOpen (arcSet S ρ) :=
  isOpen_lt continuous_const (by fun_prop)

end Arc

variable {Y S : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The oriented surface `S` is, by the map `j`, the fibre of the map `θ` to the circle over the
regular value `ζ`, oriented so that the direction in which `θ` turns anticlockwise comes first. -/
structure IsOrientedFibre (o : Manifold.Orientation (𝓡 3) Y) (oS : Manifold.Orientation (𝓡 2) S)
    (θ : Y → ℂ) (ζ : ℂ) (j : S → Y) : Prop where
  norm_eq_one : ‖ζ‖ = 1
  contMDiff : ContMDiff (𝓡 2) (𝓡 3) ∞ j
  injective : Function.Injective j
  injective_mfderiv : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) j x)
  range_eq : range j = θ ⁻¹' {ζ}
  angularForm_ne_zero : ∀ x, angularForm (𝓡 3) θ (j x) ≠ 0
  orientation_iff : ∀ (x : S) (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡 2) x)) (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) (j x)))
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 3))),
    0 < angularForm (𝓡 3) θ (j x) (fun _ => b' (Fin.cast h 0)) →
    (∀ i, b' (Fin.cast h i.succ) = mfderiv (𝓡 2) (𝓡 3) j x (b i)) →
    (b.orientation = oS.toFun x ↔ b'.orientation = o.toFun (j x))

/-- The integrals of a closed form over the slices of a cylinder are equal. -/
theorem integral_slice_eq [T2Space S] [CompactSpace S] (oS : Manifold.Orientation (𝓡 2) S)
    {J : S × ℝ → Y} (hJ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J)
    {β : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 3) β)
    (hd : Manifold.extDeriv (𝓡 3) β = 0) (t : ℝ) :
    Manifold.integral (𝓡 2) oS (pullback (𝓡 2) (𝓡 3) (fun s => J (s, t)) β) =
      Manifold.integral (𝓡 2) oS (pullback (𝓡 2) (𝓡 3) (fun s => J (s, 0)) β) := by
  have h := intervalIntegral_integral_extDeriv_cylinder oS (q := 1) finrank_euclideanSpace_fin.symm
    (hβ.pullback hJ) 0 t
  have h0 : ∀ t, cylinderInsertion (Manifold.extDeriv ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (pullback ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J β)) t = 0 := fun t => by
    rw [extDeriv_pullback hβ hJ, hd]
    rfl
  have hs : ∀ t : ℝ, pullback (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun y : S => (y, t))
      (pullback ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J β) = pullback (𝓡 2) (𝓡 3) (fun s => J (s, t)) β :=
    fun t => funext fun x => pullback_pullback_apply
      ((contMDiff_slice t).mdifferentiable (by simp) x) (hJ.mdifferentiable (by simp) _) β
  have h1 : Manifold.integral (𝓡 2) oS
      (0 : (x : S) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ) = 0 := by
    rw [← zero_smul ℝ (0 : (x : S) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ),
      LocalCohomology.integral_smul_form oS 0 _ finrank_euclideanSpace_fin.symm, zero_mul]
  simp only [h0, h1, hs, intervalIntegral.integral_zero] at h
  linarith

/-- The map of the product of the circle and a surface to a collar. -/
def collarMap (J : S × ℝ → Y) (p : Circle × S) : Y := J (p.2, Complex.arg p.1)

variable {θ : Y → ℂ} {J : S × ℝ → Y} {ρ : ℝ} {p : Circle × S}

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 2) ∞ S] in
/-- On the collar the first coordinate is the map to the circle. -/
theorem apply_collarMap (hJ : IsCollar θ J ρ) (hρ : ρ ≤ Real.pi) (hp : p ∈ arcSet S ρ) :
    θ (collarMap J p) = p.1 := by
  rw [collarMap, hJ.apply_eq _ _ ((mem_arcSet_iff hJ.pos.le hρ).1 hp), ← Circle.coe_exp,
    Circle.exp_arg]

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 2) ∞ S] in
/-- The map to the collar is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_collarMap (hJ : IsCollar θ J ρ) (hρ : ρ ≤ Real.pi)
    (hp : p ∈ arcSet S ρ) :
    IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ (collarMap J) p := by
  have ht := (mem_arcSet_iff hJ.pos.le hρ).1 hp
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2)) ∞
      (Prod.map Circle.exp (id : S → S)) (Complex.arg p.1, p.2) :=
    (isLocalDiffeomorph_circleExp _).prodMap ((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph _)
  have h2 := h1.of_comp_right (g := collarMap J) (J := 𝓡 3)
    ((((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ S ∞).isLocalDiffeomorph (Complex.arg p.1, p.2)).comp
      _ _ (hJ.isLocalDiffeomorphAt p.2 _ ht)).congr_of_eventuallyEq ?_)
  · rwa [Prod.map_apply, Circle.exp_arg, id] at h2
  · filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds ht] with q hq
    show J (q.2, Complex.arg (Circle.exp q.1)) = J (q.2, q.1)
    rw [Circle.arg_exp (by linarith [hq.1]) (by linarith [hq.2])]

/-- A map `θ` to the unit circle, as a map to Mathlib's `Circle`. -/
def toCircle (θ : Y → ℂ) (h1 : ∀ y, ‖θ y‖ = 1) (y : Y) : Circle :=
  ⟨θ y, mem_sphere_zero_iff_norm.2 (h1 y)⟩

variable {h1 : ∀ y, ‖θ y‖ = 1}

/-- The map to Mathlib's `Circle` is smooth. -/
theorem contMDiff_toCircle (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) :
    ContMDiff (𝓡 3) (𝓡 1) ∞ (toCircle θ h1) :=
  have := finrank_real_complex_fact'
  ContMDiff.codRestrict_sphere hθ _

/-- The angular form of a map to the circle is the pull-back of that of the circle. -/
theorem pullback_toCircle (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) :
    pullback (𝓡 3) (𝓡 1) (toCircle θ h1) circleForm = angularForm (𝓡 3) θ := by
  funext y
  ext v
  have h := mfderiv_comp y ((contMDiff_circle_coe (n := ∞)).mdifferentiable (by simp)
    (toCircle θ h1 y)) ((contMDiff_toCircle (h1 := h1) hθ).mdifferentiable (by simp) y)
  exact congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ =>
    (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ y) * D (v 0)).im) h.symm

omit [IsManifold (𝓡 2) ∞ S] in
/-- Forms pulled back from the circle are, on the collar, pulled back by the first projection. -/
theorem pullback_collarMap (hJ : IsCollar θ J ρ) (hρ : ρ ≤ Real.pi) (hp : p ∈ arcSet S ρ)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) {k : ℕ}
    (α : (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin k]→L[ℝ] ℝ) :
    pullback ((𝓡 1).prod (𝓡 2)) (𝓡 3) (collarMap J) (pullback (𝓡 3) (𝓡 1) (toCircle θ h1) α) p =
      pullback ((𝓡 1).prod (𝓡 2)) (𝓡 1) Prod.fst α p := by
  rw [pullback_pullback_apply ((isLocalDiffeomorphAt_collarMap hJ hρ hp).mdifferentiableAt
    (by simp)) ((contMDiff_toCircle hθ).mdifferentiable (by simp) _)]
  refine pullback_congr ?_ α
  filter_upwards [isOpen_arcSet.mem_nhds hp] with q hq
  exact Circle.ext (apply_collarMap hJ hρ hq)

/-- The image of a basis of a product, the first factor of which is a line. -/
theorem exists_basis_of_prod {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [FiniteDimensional ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
    [AddCommGroup V₃] [Module ℝ V₃] (A : (V₁ × V₂) ≃ₗ[ℝ] V₃)
    (b₁ : Basis (Fin (finrank ℝ V₁)) ℝ V₁) (b₂ : Basis (Fin (finrank ℝ V₂)) ℝ V₂)
    (h₁ : 1 = finrank ℝ V₁) (h : finrank ℝ V₂ + 1 = finrank ℝ V₃) :
    ∃ c : Basis (Fin (finrank ℝ V₃)) ℝ V₃,
      (∀ i, A ((b₁.prod b₂).reindex (_root_.Orientation.finSumFinrankEquiv ℝ V₁ V₂) i) =
        c (Fin.cast A.finrank_eq i)) ∧
      c (Fin.cast h 0) = A (b₁ (Fin.cast h₁ 0), 0) ∧ ∀ i, c (Fin.cast h i.succ) = A (0, b₂ i) := by
  set B := (b₁.prod b₂).reindex (_root_.Orientation.finSumFinrankEquiv ℝ V₁ V₂)
  have hc : ∀ i, (B.map A).reindex (finCongr A.finrank_eq) (Fin.cast A.finrank_eq i) = A (B i) :=
    fun i => by
      rw [Basis.reindex_apply, Basis.map_apply]
      rfl
  refine ⟨(B.map A).reindex (finCongr A.finrank_eq), fun i => (hc i).symm, ?_, fun i => ?_⟩
  · have e : Fin.cast h 0 = Fin.cast A.finrank_eq (_root_.Orientation.finSumFinrankEquiv ℝ V₁ V₂
        (Sum.inl (Fin.cast h₁ 0))) := Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv])
    rw [e, hc, Basis.reindex_apply, Equiv.symm_apply_apply]
    exact congrArg A (Prod.ext (by simp) (by simp))
  · have e : Fin.cast h i.succ = Fin.cast A.finrank_eq
        (_root_.Orientation.finSumFinrankEquiv ℝ V₁ V₂ (Sum.inr i)) :=
      Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv, ← h₁, add_comm])
    rw [e, hc, Basis.reindex_apply, Equiv.symm_apply_apply]
    exact congrArg A (Prod.ext (by simp) (by simp))

/-- The map of the product of the circle and the fibre to the collar preserves orientation. -/
theorem preservesAt_collarMap {o : Manifold.Orientation (𝓡 3) Y}
    {oS : Manifold.Orientation (𝓡 2) S} {j : S → Y} (hj : IsOrientedFibre o oS θ 1 j)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ y, ‖θ y‖ = 1) (hJ : IsCollar θ J ρ)
    (hρ : ρ ≤ Real.pi) (hJ0 : ∀ s, J (s, 0) = j s) (hp : p ∈ arcSet S ρ) :
    (Surface.circleOrientation.prod oS).PreservesAt o (collarMap J) p := by
  obtain ⟨z, s⟩ := p
  have hl : ∀ t ∈ Ioo (-ρ) ρ, (Circle.exp t, s) ∈ arcSet S ρ := fun t ht => by
    rw [mem_arcSet_iff hJ.pos.le hρ, Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2])]
    exact ht
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  -- at the points of the fibre
  have h2 : (Surface.circleOrientation.prod oS).PreservesAt o (collarMap J) (1, s) := by
    have hp1 : ((1 : Circle), s) ∈ arcSet S ρ := by simpa using hl 0 h0
    have hf : collarMap J (1, s) = j s := by simp [collarMap, hJ0]
    have hlJ := isLocalDiffeomorphAt_collarMap hJ hρ hp1
    let A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      hlJ.mfderivToContinuousLinearEquiv (by simp)
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := ⟨⟨0, by simp⟩⟩
    let oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := oS.toFun s
    let oY : Y → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := o.toFun
    let η : Y → EuclideanSpace ℝ (Fin 3) → ℝ := fun y v => angularForm (𝓡 3) θ y fun _ => v
    let b₀ : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) := Surface.circleFrame 1
    let b₁ := b₀.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
    let b₂ := oE.someBasis (Fintype.card_fin _)
    have hb₂ : b₂.orientation = oE := oE.someBasis_orientation _
    have h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      simp
    obtain ⟨c, hc, hc0, hc1⟩ := exists_basis_of_prod A.toLinearEquiv b₁ b₂ (by simp) h
    refine Orientation.preservesAt_of_basis A.toLinearEquiv.finrank_eq _
      ((_root_.Orientation.prod_basis_orientation b₁ b₂).symm.trans
        (congrArg (_root_.Orientation.prod b₁.orientation) hb₂)) c ?_ hc
    refine Eq.trans ((hj.orientation_iff s b₂ c h ?_ fun i => (hc1 i).trans ?_).1 hb₂)
      (congrArg oY hf.symm)
    · have h4 := pullback_collarMap (h1 := h1) hJ hρ hp1 hθ circleForm
      rw [pullback_toCircle hθ] at h4
      have h5 : η (collarMap J (1, s)) (A (Surface.circleTangent 1, 0)) = (2 * Real.pi)⁻¹ := by
        refine (DFunLike.congr_fun h4 fun _ => (Surface.circleTangent 1, 0)).trans
          (Eq.trans ?_ (circleForm_circleTangent 1))
        show circleForm 1 (fun _ => mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 1) Prod.fst ((1 : Circle), s)
          (Surface.circleTangent 1, 0)) = _
        rw [mfderiv_fst]
        rfl
      have h6 : η (j s) (c (Fin.cast h 0)) = (2 * Real.pi)⁻¹ := by
        rw [hc0, ← hf, ← h5]
        exact congrArg (fun w => η (collarMap J (1, s)) (A (w, 0)))
          ((b₀.reindex_apply _ _).trans (Surface.circleFrame_apply 1 _))
      exact (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹).trans_eq h6.symm
    · have h4 := (hlJ.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
        ((hasMFDerivAt_const (1 : Circle) s).prodMk (hasMFDerivAt_id s))
      rw [show collarMap J ∘ Prod.mk (1 : Circle) = j from funext fun y => by
        simp [collarMap, hJ0]] at h4
      rw [h4.mfderiv]
      rfl
  have hz := (mem_arcSet_iff hJ.pos.le hρ).1 hp
  refine h2.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (U := (fun t : ℝ => (Circle.exp t, s)) '' Ioo (-ρ) ρ)
    (isPreconnected_Ioo.image _ (by fun_prop)) ?_ ⟨0, h0, by simp⟩
    ⟨_, hz, by simp [Circle.exp_arg]⟩
  rintro _ ⟨t, ht, rfl⟩
  exact isLocalDiffeomorphAt_collarMap hJ hρ (hl t ht)

end RefinedNotions

end
