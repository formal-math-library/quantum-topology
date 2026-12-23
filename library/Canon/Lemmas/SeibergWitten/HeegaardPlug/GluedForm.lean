/-
The one-form of an ellipsoid with a Heegaard plug.
-/
import Canon.Lemmas.Manifold.CutAlongExact
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedField

/-!
# The one-form of an ellipsoid with a plug

Forms on the plug and on the ellipsoid that agree on the shell of the box define a form on the
manifold.  In the shell the one-form of the ellipsoid is that of the plug, and the scalar product
with the field is the differential of the time.  So both extend to the manifold.

## Main definitions

* `SeibergWitten.HeegaardPlug.ExactField.coform`: the scalar product with the field.
* `SeibergWitten.HeegaardPlug.IsPlugPair`: both one-forms on the manifold.

## Main results

* `SeibergWitten.HeegaardPlug.Plug.exists_gluedForm`: forms on the manifold.
* `SeibergWitten.HeegaardPlug.Plug.exists_isPlugPair`: both one-forms exist.
-/

open Complex Filter Manifold Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The pull-back of a one-form. -/
theorem pullback_apply_one {E H E' H' A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H' B] (f : A → B) (x : A)
    (σ : (y : B) → TangentSpace I' y [⋀^Fin 1]→L[ℝ] ℝ) (v : E) :
    pullback I I' f σ x ![v] = σ (f x) ![mfderiv I I' f x v] := by
  refine (pullback_apply f σ x _).trans (congrArg (σ (f x)) (funext fun i => ?_))
  rw [Subsingleton.elim i 0]
  rfl

/-- Forms with the same pull-back along a map with a surjective derivative are the same. -/
theorem eq_of_pullback_eq {E H E' H' A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H' B] {f : A → B} {x : A} {k : ℕ}
    (hf : Function.Surjective (mfderiv I I' f x))
    {σ τ : (y : B) → TangentSpace I' y [⋀^Fin k]→L[ℝ] ℝ}
    (h : pullback I I' f σ x = pullback I I' f τ x) : σ (f x) = τ (f x) := by
  ext v
  choose w hw using fun i => hf (v i)
  have h1 := congrArg (fun A => A w) h
  simp only [pullback_apply, hw] at h1
  exact h1

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}
  {β : OpenPartialHomeomorph (ℂ × ℝ) X}

/-- Forms on the plug and on the rest of the manifold that agree on the shell of the box define a
form on the manifold. -/
theorem Plug.exists_gluedForm [T2Space M] [CompactSpace X]
    (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β) (hβs : cylinder 1 0 3 ⊆ β.source)
    (P : Plug o ι a b c μ β) {k : ℕ} {τ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
    {σ : (x : X) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ} (hτ : IsSmoothForm (𝓡 3) τ)
    (hσ : IsSmoothForm (𝓡 3) σ)
    (h : ∀ p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2),
      pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) τ p = pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β σ p) :
    ∃ η, IsSmoothForm (𝓡 3) η ∧ (∀ x ∈ core β P.outer, η x = τ x) ∧
      ∀ x ∈ P.outer.source, pullback (𝓡 3) (𝓡 3) P.outer η x = σ x := by
  classical
  have hP := P.isSmoothChart_outer.mdifferentiable
  let η (x : M) : TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ :=
    if x ∈ core β P.outer then τ x else pullback (𝓡 3) (𝓡 3) P.outer.symm σ x
  have h1 (x : X) (hx : x ∈ P.outer.source) :
      pullback (𝓡 3) (𝓡 3) P.outer (pullback (𝓡 3) (𝓡 3) P.outer.symm σ) x = σ x := by
    rw [pullback_pullback_apply (hP.mdifferentiableAt hx)
      (hP.mdifferentiableAt_symm (P.outer.map_source hx)), pullback_congr (g := id), pullback_id]
    filter_upwards [P.outer.open_source.mem_nhds hx] with y hy using P.outer.left_inv hy
  have h2 (x : X) (hx : x ∈ P.outer.source) : pullback (𝓡 3) (𝓡 3) P.outer η x = σ x := by
    by_cases hxc : P.outer x ∈ core β P.outer
    · obtain ⟨p, hp, rfl⟩ := P.exists_of_mem_core hx hxc
      have hp' := hβs hp.1
      refine eq_of_pullback_eq (hβ.mdifferentiable.mfderiv_surjective hp')
        (σ := pullback (𝓡 3) (𝓡 3) P.outer η) ?_
      rw [← h p hp, ← pullback_pullback_apply (hβ.mdifferentiable.mdifferentiableAt hp')
        (hP.mdifferentiableAt hx)]
      have h3 : η (P.outer (β p)) = τ (P.outer (β p)) := if_pos hxc
      ext v
      simp only [pullback_apply, h3]
    · have h3 : η (P.outer x) = pullback (𝓡 3) (𝓡 3) P.outer.symm σ (P.outer x) := if_neg hxc
      rw [← h1 x hx]
      ext v
      rw [pullback_apply, h3]
      rfl
  refine ⟨η, isSmoothForm_of_eventually_eq fun x => ?_, fun x hx => if_pos hx, h2⟩
  by_cases hx : x ∈ P.outer.target
  · refine ⟨pullback (𝓡 3) (𝓡 3) P.outer.symm σ, contDiffWithinAt_formInChart_pullback ?_
      (hσ.contDiffWithinAt _), ?_⟩
    · filter_upwards [P.outer.open_target.mem_nhds hx] with y hy using
        P.isSmoothChart_outer.contMDiffOn_symm.contMDiffAt (P.outer.open_target.mem_nhds hy)
    · filter_upwards [P.outer.open_target.mem_nhds hx] with y hy
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ P.outer.source, P.outer z = y :=
        ⟨P.outer.symm y, P.outer.map_target hy, P.outer.right_inv hy⟩
      exact eq_of_pullback_eq (hP.mfderiv_surjective hz) ((h2 z hz).trans (h1 z hz).symm)
  · refine ⟨τ, hτ.contDiffWithinAt x, ?_⟩
    filter_upwards [P.core_mem_nhds hβs hx] with y hy using if_pos hy

/-- The scalar product with the field. -/
def ExactField.coform (F : ExactField o) : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ofFrame F.isFrame fun k x => F.field x k

theorem ExactField.coform_apply (F : ExactField o) (x : M) (v : EuclideanSpace ℝ (Fin 3)) :
    F.coform x ![v] = F.field x ⬝ᵥ F.coord x v := by
  refine (ofFrame_apply F.isFrame _ x v).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [F.isFrame.coeff_apply_of_mem (mem_univ x) (fun _ => v) k, smul_eq_mul, mul_comm]
  rfl

theorem ExactField.isSmoothForm_coform (F : ExactField o) : IsSmoothForm (𝓡 3) F.coform :=
  isSmoothForm_ofFrame F.isFrame fun k => contMDiff_pi_space.1 F.contMDiff k

variable {o' : Manifold.Orientation (𝓡 3) X} {T s : ℝ} {E : Ellipsoid o' T}

omit [IsManifold (𝓡 3) ∞ X] in
/-- The time on the shell of the box. -/
theorem Plug.mfderiv_time_shell (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β)
    (hβs : cylinder 1 0 3 ⊆ β.source) (P : Plug o ι a b c μ β) {p : ℂ × ℝ}
    (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) (v : ℂ × ℝ) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time (P.outer (β p))
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) p v)) = v.2 := by
  have hx : β p ∈ P.outer.source := by
    rw [P.outer_source]
    rintro ⟨q, hq, hqp⟩
    refine hp.2 (β.injOn (hβs ?_) (hβs hp.1) hqp ▸ hq)
    exact prod_mono (closedBall_subset_closedBall (by norm_num)) (Icc_subset_Icc (by norm_num)
      (by norm_num)) hq
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) p :=
    (P.isSmoothChart_outer.mdifferentiable.mdifferentiableAt hx).comp p
      (hβ.mdifferentiable.mdifferentiableAt (hβs hp.1))
  have h2 := P.contMDiff_time.mdifferentiableAt (by simp) (x := (P.outer ∘ β) p)
  let A : ℂ × ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) (P.time ∘ P.outer ∘ β) p
  have h3 : HasFDerivAt (P.time ∘ P.outer ∘ β) A p := (h2.comp p h1).hasMFDerivAt.hasFDerivAt
  have h4 : UniqueDiffWithinAt ℝ (cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) p := by
    have h4 : UniqueDiffOn ℝ (cylinder 1 0 3) := by
      refine uniqueDiffOn_convex ((convex_closedBall 0 1).prod (convex_Icc 0 3)) ⟨(0, 1), ?_⟩
      rw [cylinder, interior_prod_eq, interior_Icc]
      exact ⟨ball_subset_interior_closedBall (mem_ball_self one_pos), by norm_num, by norm_num⟩
    exact (h4 p hp.1).inter ((isClosed_closedBall.prod isClosed_Icc).isOpen_compl.mem_nhds hp.2)
  have h5 : A = .snd ℝ ℂ ℝ := h4.eq h3.hasFDerivWithinAt
    (hasFDerivWithinAt_snd.congr (fun q hq => P.time_outer q hq) (P.time_outer p hp))
  exact (congrArg (fun A => A v) (mfderiv_comp p h2 h1)).symm.trans (congrArg (fun A => A v) h5)

/-- The derivative of the coordinates of a box. -/
theorem Ellipsoid.IsBox.mfderiv_apply {E : Ellipsoid o' T} (hβ : E.IsBox s β) {p : ℂ × ℝ}
    (hp : p ∈ β.source) (v : ℂ × ℝ) : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β p v =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line (1 / 2 + s * p.1, p.2)
        ((s * v.1, v.2) : ℂ × ℝ) := by
  let φ (p : ℂ × ℝ) : ℂ × ℝ := (1 / 2 + s * p.1, p.2)
  have h1 : β =ᶠ[𝓝 p] E.line ∘ φ := eventually_of_mem (β.open_source.mem_nhds hp) hβ.apply
  let A : ℂ × ℝ →L[ℝ] ℂ × ℝ := ((s : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℝ).prod (.snd ℝ ℂ ℝ)
  have h2 : HasFDerivAt φ A p :=
    ((hasFDerivAt_fst.const_mul (s : ℂ)).const_add (1 / 2)).prodMk hasFDerivAt_snd
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) E.line (φ p) := by
    have h := E.contMDiff_line.mdifferentiableAt (by simp) (x := φ p)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have h4 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) E.line (φ p) =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line (φ p) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  rw [h1.mfderiv_eq, mfderiv_comp p h3 h2.differentiableAt.mdifferentiableAt]
  exact (congrArg (fun B => B (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) φ p v)) h4).trans
    (congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line (φ p))
      (congrArg (fun B => B v) h2.hasMFDerivAt.mfderiv))

/-- The scalar product with the field on the lines near the one of zero. -/
theorem Ellipsoid.coform_line (E : Ellipsoid o' T) {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) (v : ℂ × ℝ) :
    E.coform (E.line q) ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line q v] = v.2 := by
  have h0 (w : ℂ) : (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) E.height q.1 w) = 0 := by
    have h1 : E.height =ᶠ[𝓝 q.1] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hq] with w hw using
        E.height_eq_zero w hw
    rw [h1.mfderiv_eq, mfderiv_const]
    rfl
  have h1 := E.isProductAt q
  have h2 := congrArg Prod.fst (h1.leftMul_apply v.1)
  rw [ExactField.leftMul_eq] at h2
  simp only [h0] at h2
  let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line q
  let C : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Fin 3 → ℝ := (E.coord (E.line q)).toLinearMap
  have h3 : E.field (E.line q) ⬝ᵥ C (D (v.1, 0)) = 0 := by
    rw [← neg_eq_zero]
    exact h2.trans neg_zero
  have h4 : C (D (0, 1)) = E.field (E.line q) := by
    have h4 : D (0, 1) = E.vector (E.field (E.line q)) (E.line q) := h1.mfderiv_apply
    rw [h4]
    exact E.coord_vector _ _
  have h5 : v = (v.1, 0) + v.2 • ((0, 1) : ℂ × ℝ) := by simp
  have h6 : C (D v) = C (D (v.1, 0)) + v.2 • E.field (E.line q) := by
    conv_lhs => rw [h5, map_add, map_smul, map_add, map_smul, h4]
  refine (E.coform_apply (E.line q) (D v)).trans ?_
  change E.field (E.line q) ⬝ᵥ C (D v) = v.2
  rw [h6, dotProduct_add, dotProduct_smul, h3, E.dotProduct_self, zero_add, smul_eq_mul, mul_one]

omit [IsManifold (𝓡 3) ∞ X] in
theorem norm_scale_lt (hs : 0 < s) (hs1 : s < 1 / 8) {p : ℂ × ℝ} (hp : p ∈ cylinder 1 0 3) :
    ‖(s * p.1 : ℂ)‖ < 1 / 8 := by
  have h1 := mem_closedBall_zero_iff.1 hp.1
  rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le]
  nlinarith [norm_nonneg p.1]

section Box

variable (hs : 0 < s) (hβ : E.IsBox s β) {p : ℂ × ℝ} (hp : p ∈ β.source)

include hs hβ hp

theorem Ellipsoid.IsBox.norm_scale_lt : ‖(s * p.1 : ℂ)‖ < 1 / 4 := by
  rw [hβ.source_eq] at hp
  rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le, ← lt_div_iff₀' hs, div_div]
  exact mem_ball_zero_iff.1 hp.1

/-- The scalar product with the field in a box. -/
theorem Ellipsoid.IsBox.coform_apply (v : ℂ × ℝ) :
    E.coform (β p) ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β p v] = v.2 := by
  have h2 : ‖(1 / 2 + s * p.1 : ℂ)‖ < 1 := by
    refine (norm_add_le _ _).trans_lt ?_
    have h3 := hβ.norm_scale_lt hs hp
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  rw [hβ.mfderiv_apply hp]
  refine Eq.trans ?_ (E.coform_line (q := (1 / 2 + s * p.1, p.2)) h2 (s * v.1, v.2))
  rw [hβ.apply p hp]

/-- The one-form in a box. -/
theorem Ellipsoid.IsBox.form_apply (v : ℂ × ℝ) :
    E.form (β p) ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β p v] =
      v.2 + s ^ 2 / (8 * π) * (conj p.1 * v.1).im := by
  have h1 := hp
  rw [hβ.source_eq] at h1
  have h2 := E.form_line (s * p.1) (hβ.norm_scale_lt hs hp) p.2 h1.2 (s * v.1, v.2)
  have h3 : (conj (s * p.1) * (s * v.1)).im / (8 * π) =
      s ^ 2 / (8 * π) * (conj p.1 * v.1).im := by
    have h3 : conj (s * p.1) * (s * v.1) = ((s ^ 2 : ℝ) : ℂ) * (conj p.1 * v.1) := by
      rw [map_mul, conj_ofReal]
      push_cast
      ring
    rw [h3, im_ofReal_mul, mul_div_right_comm]
  rw [hβ.mfderiv_apply hp, ← h3, ← h2, hβ.apply p hp]
  refine congrArg (E.form (E.line (1 / 2 + s * p.1, p.2))) (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  rfl

end Box

/-- The one-form `α` is `dt` plus `u` times the one-form of the plug, in the plug, and the one-form
of the ellipsoid outside.  The one-form `η` is `dt` in the plug and the scalar product with the
field of the ellipsoid outside. -/
structure IsPlugPair (E : Ellipsoid o' T) (P : Plug o ι a b c μ β) (u : ℝ)
    (α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  isSmoothForm : IsSmoothForm (𝓡 3) α
  isSmoothForm_coform : IsSmoothForm (𝓡 3) η
  coform_core (x : M) (hx : x ∈ core β P.outer) : η x = differential (𝓡 3) P.time x
  form_core (x : M) (hx : x ∈ core β P.outer) :
    α x = differential (𝓡 3) P.time x + u • P.form x
  coform_outer (x : X) (hx : x ∈ P.outer.source) :
    pullback (𝓡 3) (𝓡 3) P.outer η x = E.coform x
  form_outer (x : X) (hx : x ∈ P.outer.source) : pullback (𝓡 3) (𝓡 3) P.outer α x = E.form x

/-- **The one-forms on the manifold** exist. -/
theorem Plug.exists_isPlugPair [T2Space M] [CompactSpace X] (hs : 0 < s) (hs1 : s < 1 / 8)
    (hβ : E.IsBox s β) (P : Plug o ι a b c μ β) : ∃ α η, IsPlugPair E P (s ^ 2 / (4 * π)) α η := by
  have hβs := hβ.cylinder_subset hs hs1
  have ht := isSmoothForm_differential P.contMDiff_time
  have h1 (p : ℂ × ℝ) (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) (v : ℂ × ℝ) :
      differential (𝓡 3) P.time (P.outer (β p))
        ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) p v] = v.2 :=
    (differential_apply (P.contMDiff_time.mdifferentiableAt (by simp)) _).trans
      (P.mfderiv_time_shell hβ.isSmoothChart hβs hp v)
  obtain ⟨α, hα, hαc, hαo⟩ := P.exists_gluedForm hβ.isSmoothChart hβs
    (ht.add (P.isSmoothForm.const_smul (s ^ 2 / (4 * π)))) E.isSmoothForm fun p hp => by
      refine ContinuousAlternatingMap.ext_fin_one fun (v : ℂ × ℝ) => ?_
      refine (pullback_apply_one _ p _ v).trans (Eq.trans ?_ (pullback_apply_one _ p _ v).symm)
      rw [hβ.form_apply hs (hβs hp.1), ← h1 p hp v]
      have h2 : P.form (P.outer (β p)) ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) p v] =
          (conj p.1 * v.1).im / 2 := by
        refine Eq.trans (congrArg (P.form (P.outer (β p))) (funext fun i => ?_))
          (P.form_outer p hp v)
        rw [Subsingleton.elim i 0]
        rfl
      have h3 : s ^ 2 / (8 * π) * (conj p.1 * v.1).im =
          s ^ 2 / (4 * π) * P.form (P.outer (β p))
            ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) p v] := by
        rw [h2]
        ring
      rw [h3]
      rfl
  obtain ⟨η, hη, hηc, hηo⟩ := P.exists_gluedForm hβ.isSmoothChart hβs ht E.isSmoothForm_coform
    fun p hp => by
      refine ContinuousAlternatingMap.ext_fin_one fun (v : ℂ × ℝ) => ?_
      refine (pullback_apply_one _ p _ v).trans (Eq.trans ?_ (pullback_apply_one _ p _ v).symm)
      exact (h1 p hp v).trans (hβ.coform_apply hs (hβs hp.1) v).symm
  exact ⟨α, η, hα, hη, hηc, hαc, hηo, hαo⟩

end SeibergWitten.HeegaardPlug
