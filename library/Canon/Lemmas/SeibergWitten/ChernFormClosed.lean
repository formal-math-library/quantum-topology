/-
The two-form of the first Chern class of the determinant line of a spin-c structure is closed.
-/
import Canon.SeibergWitten.Chamber
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.SeibergWitten.ChernFormClosed.Basic
import Canon.Lemmas.SeibergWitten.SphereField
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The Chern form of a spin-c structure is closed

For a vector field `u` without zeros on a three-manifold with a frame, the two-form
`n^* (area form) / 2π` of `SeibergWitten.detChernForm` is the pull-back, by the unit vector field
`n = u / |u|` read in the frame, of the two-form
`Ω = ∑ i, y i • (d(y (i+1)) ∧ d(y (i+2)))` of the space of triples of real numbers, divided by
`2π` (`SeibergWitten.detChernForm_eq_pullback`).  The exterior derivative of `Ω` is three times
the determinant, and the differential of `n` takes its values in the plane orthogonal to `n`,
where the determinant vanishes.  Since the exterior derivative commutes with pull-backs, the
forms `n^* (area form) / 2π` and `n^* (area form) / 4π` are closed
(`SeibergWitten.extDeriv_detChernForm`, `SeibergWitten.extDeriv_halfChernForm`), on every
manifold, with corners or not, and for every frame, as soon as `n` is a smooth map to the space
of triples.

The direction of a smooth vector field without zeros is such a map
(`SeibergWitten.contMDiff_direction`, in `Canon/Lemmas/SeibergWitten/Direction.lean`).  Hence
the two forms of a smooth vector field without zeros are closed
(`SeibergWitten.extDeriv_detChernForm_of_contMDiff`,
`SeibergWitten.extDeriv_halfChernForm_of_contMDiff`), and they are smooth forms
(`SeibergWitten.isSmoothForm_halfChernForm_of_contMDiff`), being pull-backs of a smooth form by a
smooth map.
-/

open scoped Manifold ContDiff
open Set Manifold

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

/-- The triple product: the value of the two-form at `a` on `b, c` is the determinant of
`a, b, c`, which vanishes when the three vectors are orthogonal to a non-zero vector. -/
theorem solidAngleForm_apply_eq_zero {n a b c : Fin 3 → ℝ} (hn : n ≠ 0)
    (ha : ∑ i, n i * a i = 0) (hb : ∑ i, n i * b i = 0) (hc : ∑ i, n i * c i = 0) :
    solidAngleForm a ![b, c] = 0 := by
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h12 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [solidAngleForm_apply, Fin.sum_univ_three, h01, h02, h11, h12, h21, h22]
  rw [Fin.sum_univ_three] at ha hb hc
  have hex : n 0 ≠ 0 ∨ n 1 ≠ 0 ∨ n 2 ≠ 0 := by
    by_contra h
    rw [not_or, not_or, not_not, not_not, not_not] at h
    apply hn
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  rcases hex with h | h | h
  · refine (mul_eq_zero.mp ?_).resolve_left h
    linear_combination (b 1 * c 2 - c 1 * b 2) * ha - (a 1 * c 2 - a 2 * c 1) * hb
      + (a 1 * b 2 - a 2 * b 1) * hc
  · refine (mul_eq_zero.mp ?_).resolve_left h
    linear_combination (b 2 * c 0 - c 2 * b 0) * ha - (a 2 * c 0 - a 0 * c 2) * hb
      + (a 2 * b 0 - a 0 * b 2) * hc
  · refine (mul_eq_zero.mp ?_).resolve_left h
    linear_combination (b 0 * c 1 - c 0 * b 1) * ha - (a 0 * c 1 - a 1 * c 0) * hb
      + (a 0 * b 1 - a 1 * b 0) * hc

/-- The two-form `∑ i, y i • (d(y (i+1)) ∧ d(y (i+2)))` as a differential form on the space of
triples of real numbers. -/
def solidAngle : (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y [⋀^Fin 2]→L[ℝ] ℝ :=
  fun y => solidAngleForm y

/-- The two-form of the space of triples is smooth. -/
theorem isSmoothForm_solidAngle : IsSmoothForm 𝓘(ℝ, Fin 3 → ℝ) solidAngle :=
  (isSmoothForm_self_iff _).2 solidAngleForm.contDiff

theorem extDeriv_solidAngle_apply (y : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    (show (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ from
      Manifold.extDeriv 𝓘(ℝ, Fin 3 → ℝ) solidAngle y) v =
      ∑ i : Fin 3, (-1) ^ i.val • solidAngleForm (v i) (i.removeNth v) := by
  have h : Manifold.extDeriv 𝓘(ℝ, Fin 3 → ℝ) solidAngle =
      _root_.extDeriv (fun y => solidAngleForm y) := extDeriv_self _
  refine (DFunLike.congr_fun (congrFun h y) v).trans ?_
  refine (extDeriv_apply (solidAngleForm.differentiableAt (x := y)) v).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [fderiv_continuousAlternatingMap_apply_const_apply solidAngleForm.differentiableAt,
    ContinuousLinearMap.fderiv]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The two-form `n^* (area form) / 2π` is the pull-back by the direction `n` of the two-form
`∑ i, y i • (d(y (i+1)) ∧ d(y (i+2)))` of the space of triples, divided by `2π`. -/
theorem detChernForm_eq_pullback (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hn : MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) (direction he u)) :
    detChernForm he u = (2 * Real.pi)⁻¹ •
      Manifold.pullback I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) solidAngle := by
  funext x
  ext v
  obtain ⟨v0, v1, rfl⟩ : ∃ v0 v1 : E, v = ![v0, v1] :=
    ⟨v 0, v 1, by funext i; fin_cases i <;> rfl⟩
  set L : E →L[ℝ] (Fin 3 → ℝ) := mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x with hL
  let A : Fin 3 → E →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 1)) x
  let B : Fin 3 → E →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 2)) x
  have hA : ∀ i w, A i w = L w (i + 1) := fun i w =>
    mfderiv_direction_apply he u (hn x) (i + 1) w
  have hB : ∀ i w, B i w = L w (i + 2) := fun i w =>
    mfderiv_direction_apply he u (hn x) (i + 2) w
  have hr : ((2 * Real.pi)⁻¹ • Manifold.pullback I 𝓘(ℝ, Fin 3 → ℝ) (direction he u)
      solidAngle) x ![v0, v1] =
      (2 * Real.pi)⁻¹ * solidAngleForm (direction he u x) ![L v0, L v1] := by
    have h1 : (fun i => L ((![v0, v1] : Fin 2 → E) i)) = ![L v0, L v1] := by
      funext i
      fin_cases i <;> rfl
    show (2 * Real.pi)⁻¹ * solidAngleForm (direction he u x)
      (fun i => L ((![v0, v1] : Fin 2 → E) i)) = _
    rw [h1]
  refine ((smul_sum_smul_wedgeOneAt_apply (E := E) (2 * Real.pi)⁻¹ (direction he u x) A B
    v0 v1).trans ?_).trans hr.symm
  rw [solidAngleForm_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA, hA, hB, hB]

/-- The derivative of the direction of a nowhere vanishing vector field takes its values in the
plane orthogonal to the direction. -/
theorem sum_direction_mul_mfderiv (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ x, u x ≠ 0) {x : M}
    (hn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x) (w : TangentSpace I x) :
    ∑ i, direction he u x i * (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x w : Fin 3 → ℝ) i
      = 0 := by
  set L : E →L[ℝ] (Fin 3 → ℝ) := mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x with hL
  have hg : HasFDerivAt (fun y : Fin 3 → ℝ => ∑ i, y i ^ 2)
      (∑ i, (2 * direction he u x i) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ))
      (direction he u x) := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => y i)
        (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) (direction he u x) :=
      hasFDerivAt_apply i _
    have h2 := h1.pow 2
    refine h2.congr_fderiv ?_
    have h5 : (2 • direction he u x i ^ (2 - 1) : ℝ) = 2 * direction he u x i := by
      norm_num
    rw [h5]
  have hc : ((fun y : Fin 3 → ℝ => ∑ i, y i ^ 2) ∘ direction he u) = fun _ => (1 : ℝ) :=
    funext fun y => sum_direction_sq he u (hu y)
  have h3 := mfderiv_comp x hg.differentiableAt.mdifferentiableAt hn
  rw [hc, mfderiv_const, mfderiv_eq_fderiv, hg.fderiv] at h3
  have h4 : (∑ i, (2 * direction he u x i) •
      (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) (L w) = 0 := by
    have := congrArg (fun T : E →L[ℝ] ℝ => T w) h3
    exact this.symm
  rw [sum_apply] at h4
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum] at h4
  exact (mul_eq_zero.mp h4).resolve_left two_ne_zero

/-- **The two-form `n^* (area form) / 2π` is closed.** -/
theorem extDeriv_detChernForm (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ x, u x ≠ 0)
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    Manifold.extDeriv I (detChernForm he u) = 0 := by
  have hmd : MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) :=
    hn.mdifferentiable (by simp)
  rw [detChernForm_eq_pullback he u hmd, Manifold.extDeriv_smul,
    extDeriv_pullback isSmoothForm_solidAngle hn]
  funext x
  ext v
  set L : E →L[ℝ] (Fin 3 → ℝ) := mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x with hL
  have hn0 : direction he u x ≠ 0 := by
    intro h0
    have h1 := sum_direction_sq he u (hu x)
    rw [h0] at h1
    simp at h1
  have horth : ∀ w : E, ∑ i, direction he u x i * (L w) i = 0 := fun w =>
    sum_direction_mul_mfderiv he u hu (hmd x) w
  have hz : ∀ i : Fin 3, solidAngleForm (L (v i)) (i.removeNth fun j => L (v j)) = 0 := by
    intro i
    have h2 : (i.removeNth fun j => L (v j)) =
        ![L (v (i.succAbove 0)), L (v (i.succAbove 1))] := by
      funext j
      fin_cases j <;> rfl
    rw [h2]
    exact solidAngleForm_apply_eq_zero hn0 (horth _) (horth _) (horth _)
  show (2 * Real.pi)⁻¹ • (Manifold.pullback I 𝓘(ℝ, Fin 3 → ℝ) (direction he u)
    (Manifold.extDeriv 𝓘(ℝ, Fin 3 → ℝ) solidAngle) x v) = 0
  rw [pullback_apply]
  have h3 := extDeriv_solidAngle_apply (direction he u x) (fun j => L (v j))
  have h4 : (Manifold.extDeriv 𝓘(ℝ, Fin 3 → ℝ) solidAngle (direction he u x))
      (fun i => mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x (v i)) = 0 := by
    refine h3.trans ?_
    simp [hz]
  rw [h4, smul_zero]

/-- **The two-form `n^* (area form) / 4π` is closed.** -/
theorem extDeriv_halfChernForm (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ x, u x ≠ 0)
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    Manifold.extDeriv I (halfChernForm he u) = 0 := by
  have h : halfChernForm he u = (2 : ℝ)⁻¹ • detChernForm he u := rfl
  rw [h, Manifold.extDeriv_smul, extDeriv_detChernForm he u hu hn, smul_zero]

/-- **The two-form `n^* (area form) / 2π` of a smooth vector field without zeros is closed.** -/
theorem extDeriv_detChernForm_of_contMDiff (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) : Manifold.extDeriv I (detChernForm he u) = 0 :=
  extDeriv_detChernForm he u hu0 (contMDiff_direction he u hu hu0)

/-- **The two-form `n^* (area form) / 4π` of a smooth vector field without zeros is closed.** -/
theorem extDeriv_halfChernForm_of_contMDiff (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) : Manifold.extDeriv I (halfChernForm he u) = 0 :=
  extDeriv_halfChernForm he u hu0 (contMDiff_direction he u hu hu0)

/-- The two-form `n^* (area form) / 2π` is smooth when the direction `n` is. -/
theorem isSmoothForm_detChernForm (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    IsSmoothForm I (detChernForm he u) := by
  rw [detChernForm_eq_pullback he u (hn.mdifferentiable (by simp))]
  exact (isSmoothForm_solidAngle.pullback hn).const_smul _

/-- The two-form `n^* (area form) / 4π` is smooth when the direction `n` is. -/
theorem isSmoothForm_halfChernForm (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    IsSmoothForm I (halfChernForm he u) := by
  have h : halfChernForm he u = (2 : ℝ)⁻¹ • detChernForm he u := rfl
  rw [h]
  exact (isSmoothForm_detChernForm he u hn).const_smul _

/-- The two-form `n^* (area form) / 4π` of a smooth vector field without zeros is smooth. -/
theorem isSmoothForm_halfChernForm_of_contMDiff (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) : IsSmoothForm I (halfChernForm he u) :=
  isSmoothForm_halfChernForm he u (contMDiff_direction he u hu hu0)

end SeibergWitten
