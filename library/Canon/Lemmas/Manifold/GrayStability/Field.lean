/-
The vector field of Gray's trick for a family of one-forms on a manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.GrayStability.Linear

/-!
# The field of Gray's trick on a manifold

For a family `A t` of one-forms, smooth in time and point together and non-degenerate, the field
`V` with `A t V = 0` and `∂ₜA + ι_V dA = μ A` is defined in the chart at each point; read in any
chart it is the solution of the same linear equation, so it and `μ` are smooth in time and point.

## Main results

* `GrayTrick.solve_coordForm`: the field in any chart.
* `GrayTrick.contMDiff_multiplier`, `GrayTrick.contMDiff_field`: smoothness.
-/

open Function Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace GrayTrick

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A form of degree one as a linear map. -/
def toLinear : (E [⋀^Fin 1]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm

/-- The value of `GrayTrick.toLinear`. -/
theorem toLinear_apply (η : E [⋀^Fin 1]→L[ℝ] ℝ) (v : E) : toLinear η v = η ![v] :=
  congrArg η (funext fun i => by fin_cases i; rfl)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable (A : ℝ → (x : M) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ)

/-- The family read in the chart at `x₁`, as linear maps. -/
def coordForm (x₁ : M) (p : ℝ × E) : E →L[ℝ] ℝ :=
  toLinear (Manifold.formInChartB 𝓘(ℝ, E) x₁ (A p.1) p.2)

/-- The solution of the equation of Gray's trick in the chart at `x₁`. -/
def coordSolve (x₁ : M) (p : ℝ × E) : E × ℝ :=
  solve (coordForm A x₁ p) (curl (coordForm A x₁) p) (fderiv ℝ (coordForm A x₁) p (1, 0))

/-- The field of Gray's trick. -/
def field (t : ℝ) (x : M) : E :=
  (coordSolve A x (t, extChartAt 𝓘(ℝ, E) x x)).1

/-- The multiplier of Gray's trick. -/
def multiplier (t : ℝ) (x : M) : ℝ :=
  (coordSolve A x (t, extChartAt 𝓘(ℝ, E) x x)).2

/-- A family of one-forms is smooth in time and point together and non-degenerate. -/
structure IsGrayFamily : Prop where
  /-- Joint smoothness. -/
  contDiffOn : ∀ x₀ : M, ContDiffOn ℝ ∞
    (fun p : ℝ × E => Manifold.formInChartB 𝓘(ℝ, E) x₀ (A p.1) p.2)
    (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)
  /-- No form vanishes at a point. -/
  exists_ne_zero : ∀ t x, ∃ v, A t x ![v] ≠ 0
  /-- The differential is non-degenerate on the kernel. -/
  eq_zero : ∀ t x u, A t x ![u] = 0 →
    (∀ v, A t x ![v] = 0 → Manifold.extDeriv 𝓘(ℝ, E) (A t) x ![u, v] = 0) → u = 0

variable {A}

/-- The family read in a chart, at a tangent vector. -/
theorem coordForm_apply (x₁ : M) (t : ℝ) (z v : E) :
    coordForm A x₁ (t, z) v = A t ((extChartAt 𝓘(ℝ, E) x₁).symm z)
      ![tangentCoordChange 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₁).symm z)
        ((extChartAt 𝓘(ℝ, E) x₁).symm z) v] := by
  rw [coordForm, toLinear_apply]
  show A t ((extChartAt 𝓘(ℝ, E) x₁).symm z) (fun i =>
    tangentCoordChange 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₁).symm z)
      ((extChartAt 𝓘(ℝ, E) x₁).symm z) (![v] i)) = _
  exact congrArg _ (funext fun i => by fin_cases i; rfl)

variable (h : IsGrayFamily A)
include h

/-- Each form of the family is smooth. -/
theorem IsGrayFamily.isSmoothForm (t : ℝ) : Manifold.IsSmoothForm 𝓘(ℝ, E) (A t) := fun x₀ =>
  (h.contDiffOn x₀).comp ((contDiff_prodMk_right t).contDiffOn) fun _ hz => ⟨trivial, hz⟩

/-- The family read in a chart is smooth. -/
theorem IsGrayFamily.contDiffAt_coordForm (x₁ : M) {p : ℝ × E}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, E) x₁).target) : ContDiffAt ℝ ∞ (coordForm A x₁) p := by
  have h1 := ((h.contDiffOn x₁) p ⟨trivial, hp⟩).contDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_target x₁)).mem_nhds ⟨trivial, hp⟩)
  exact ((toLinear (E := E)).contDiff.contDiffAt).comp p h1

/-- The curl of the family in a chart is the exterior derivative read in that chart. -/
theorem IsGrayFamily.curl_coordForm (x₁ : M) {t : ℝ} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₁).target) (u v : E) :
    curl (coordForm A x₁) (t, z) u v = Manifold.extDeriv 𝓘(ℝ, E) (A t)
      ((extChartAt 𝓘(ℝ, E) x₁).symm z)
      ![tangentCoordChange 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₁).symm z)
          ((extChartAt 𝓘(ℝ, E) x₁).symm z) u,
        tangentCoordChange 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₁).symm z)
          ((extChartAt 𝓘(ℝ, E) x₁).symm z) v] := by
  set η := Manifold.formInChartB 𝓘(ℝ, E) x₁ (A t) with hη
  have hd : DifferentiableAt ℝ η z :=
    ((h.isSmoothForm t x₁ z hz).contDiffAt
      ((isOpen_extChartAt_target x₁).mem_nhds hz)).differentiableAt (by simp)
  have hF := (h.contDiffAt_coordForm x₁ (p := (t, z)) hz).differentiableAt (by simp)
  have key : ∀ a b : E, fderiv ℝ (fun z' => η z' ![b]) z a =
      fderiv ℝ (coordForm A x₁) (t, z) (0, a) b := by
    intro a b
    have h1 : HasFDerivAt (fun z' => coordForm A x₁ (t, z'))
        ((fderiv ℝ (coordForm A x₁) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z :=
      hF.hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp z h1).fderiv
    have h3 : (ContinuousLinearMap.apply ℝ ℝ b) ∘ (fun z' => coordForm A x₁ (t, z')) =
        fun z' => η z' ![b] := funext fun z' => by simp [coordForm, toLinear_apply, η]
    rw [h3] at h2
    rw [h2]
    rfl
  have h4 := congrArg (fun w : E [⋀^Fin 2]→L[ℝ] ℝ => w ![u, v])
    (Manifold.formInChart_extDeriv (h.isSmoothForm t) x₁ hz)
  have hr : range (𝓘(ℝ, E)) = univ := by simp
  simp only [hr, extDerivWithin_univ] at h4
  have r0 : (Fin.removeNth (0 : Fin 2) ![u, v] : Fin 1 → E) = ![v] := by
    ext i; fin_cases i; rfl
  have r1 : (Fin.removeNth (1 : Fin 2) ![u, v] : Fin 1 → E) = ![u] := by
    ext i; fin_cases i; rfl
  rw [← hη, extDeriv_apply hd, Fin.sum_univ_two, r0, r1] at h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, key] at h4
  rw [curl_apply]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h4
  rw [sub_eq_add_neg, ← h4]
  show Manifold.extDeriv 𝓘(ℝ, E) (A t) ((extChartAt 𝓘(ℝ, E) x₁).symm z) (fun i => tangentCoordChange 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₁).symm z) ((extChartAt 𝓘(ℝ, E) x₁).symm z) (![u, v] i)) = _
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- The equation is non-degenerate in every chart. -/
theorem IsGrayFamily.isNondegenerate (x₁ : M) {t : ℝ} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₁).target) :
    IsNondegenerate (coordForm A x₁ (t, z)) (curl (coordForm A x₁) (t, z)) := by
  set p := (extChartAt 𝓘(ℝ, E) x₁).symm z with hp
  have hp1 : p ∈ (extChartAt 𝓘(ℝ, E) x₁).source := (extChartAt 𝓘(ℝ, E) x₁).map_target hz
  have hpp : p ∈ (extChartAt 𝓘(ℝ, E) p).source := mem_extChartAt_source p
  have inv : ∀ v : E, tangentCoordChange 𝓘(ℝ, E) x₁ p p
      (tangentCoordChange 𝓘(ℝ, E) p x₁ p v) = v := fun v => by
    rw [tangentCoordChange_comp ⟨⟨hpp, hp1⟩, hpp⟩, tangentCoordChange_self hpp]
  constructor
  · obtain ⟨v, hv⟩ := h.exists_ne_zero t p
    refine ⟨tangentCoordChange 𝓘(ℝ, E) p x₁ p v, ?_⟩
    rw [coordForm_apply, ← hp]
    exact fun h0 => hv ((congrArg (fun w : E => A t p ![w]) (inv v)).symm.trans h0)
  · intro u hu hv
    have hu0 : tangentCoordChange 𝓘(ℝ, E) x₁ p p u = 0 := by
      refine h.eq_zero t p _ (by rwa [coordForm_apply, ← hp] at hu) fun (v : E) hv0 => ?_
      have h1 := hv (tangentCoordChange 𝓘(ℝ, E) p x₁ p v) (by
        rw [coordForm_apply, ← hp]
        exact (congrArg (fun w : E => A t p ![w]) (inv v)).trans hv0)
      rw [h.curl_coordForm x₁ hz, ← hp] at h1
      exact (congrArg (fun w : E => Manifold.extDeriv 𝓘(ℝ, E) (A t) p
        ![tangentCoordChange 𝓘(ℝ, E) x₁ p p u, w]) (inv v)).symm.trans h1
    have h2 := congrArg (tangentCoordChange 𝓘(ℝ, E) p x₁ p) hu0
    rw [map_zero, tangentCoordChange_comp ⟨⟨hp1, hpp⟩, hp1⟩, tangentCoordChange_self hp1] at h2
    exact h2

variable [FiniteDimensional ℝ E]

/-- The solution in a chart depends smoothly on time and coordinates. -/
theorem IsGrayFamily.contDiffAt_coordSolve (x₁ : M) {p : ℝ × E}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, E) x₁).target) : ContDiffAt ℝ ∞ (coordSolve A x₁) p := by
  have ha := h.contDiffAt_coordForm x₁ hp
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ (coordForm A x₁)) p := ha.fderiv_right (by simp)
  have hN : ContDiffAt ℝ ∞
      (fun q => (fderiv ℝ (coordForm A x₁) q).comp (ContinuousLinearMap.inr ℝ ℝ E)) p :=
    hD.clm_comp contDiffAt_const
  refine contDiffAt_solve ha ?_ (hD.clm_apply contDiffAt_const) (h.isNondegenerate x₁ hp)
  let Fl : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact hN.sub (hN.continuousLinearMap_comp (G := E →L[ℝ] E →L[ℝ] ℝ) Fl)

omit [FiniteDimensional ℝ E] in
/-- The time derivative of the family in two charts. -/
theorem IsGrayFamily.fderiv_coordForm_time (x₁ : M) {t : ℝ} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₁).target) (u : E) :
    fderiv ℝ (coordForm A x₁) (t, z) (1, 0) u =
      fderiv ℝ (coordForm A ((extChartAt 𝓘(ℝ, E) x₁).symm z))
        (t, extChartAt 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₁).symm z)
          ((extChartAt 𝓘(ℝ, E) x₁).symm z)) (1, 0)
        (tangentCoordChange 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₁).symm z)
          ((extChartAt 𝓘(ℝ, E) x₁).symm z) u) := by
  set p := (extChartAt 𝓘(ℝ, E) x₁).symm z with hp
  have hpp : p ∈ (extChartAt 𝓘(ℝ, E) p).source := mem_extChartAt_source p
  have hline : ∀ (x : M) (y : E), y ∈ (extChartAt 𝓘(ℝ, E) x).target → ∀ w : E,
      HasDerivAt (fun s => coordForm A x (s, y) w)
        (fderiv ℝ (coordForm A x) (t, y) (1, 0) w) t := by
    intro x y hy w
    have hl : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have h1 := HasFDerivAt.comp_hasDerivAt (l := coordForm A x) (f := fun s : ℝ => (s, y)) t
      ((h.contDiffAt_coordForm x (p := (t, y)) hy).differentiableAt (by simp)).hasFDerivAt hl
    exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t h1)
  have e : (fun s => coordForm A x₁ (s, z) u) = fun s =>
      coordForm A p (s, extChartAt 𝓘(ℝ, E) p p)
        (tangentCoordChange 𝓘(ℝ, E) x₁ p p u) := by
    funext s
    rw [coordForm_apply, coordForm_apply, ← hp, (extChartAt 𝓘(ℝ, E) p).left_inv hpp,
      tangentCoordChange_self hpp]
  have h2 := hline x₁ z hz u
  rw [e] at h2
  exact h2.unique (hline p _ ((extChartAt 𝓘(ℝ, E) p).map_source hpp) _)

/-- **The field and the multiplier in any chart.** -/
theorem solve_coordForm (x₁ : M) {t : ℝ} {p : M}
    (hp1 : p ∈ (extChartAt 𝓘(ℝ, E) x₁).source) :
    coordSolve A x₁ (t, extChartAt 𝓘(ℝ, E) x₁ p) =
      (tangentCoordChange 𝓘(ℝ, E) p x₁ p (field A t p), multiplier A t p) := by
  set z := extChartAt 𝓘(ℝ, E) x₁ p with hzdef
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₁).target := (extChartAt 𝓘(ℝ, E) x₁).map_source hp1
  have hzp : (extChartAt 𝓘(ℝ, E) x₁).symm z = p := (extChartAt 𝓘(ℝ, E) x₁).left_inv hp1
  have hpp : p ∈ (extChartAt 𝓘(ℝ, E) p).source := mem_extChartAt_source p
  have hzz := (extChartAt 𝓘(ℝ, E) p).map_source hpp
  have hsol := fun u => solve_apply (h.isNondegenerate p (t := t) hzz)
    (fderiv ℝ (coordForm A p) (t, extChartAt 𝓘(ℝ, E) p p) (1, 0)) u
  have inv : tangentCoordChange 𝓘(ℝ, E) x₁ p p
      (tangentCoordChange 𝓘(ℝ, E) p x₁ p (field A t p)) = field A t p := by
    rw [tangentCoordChange_comp ⟨⟨hpp, hp1⟩, hpp⟩, tangentCoordChange_self hpp]
  have hnat : ∀ v, coordForm A x₁ (t, z) v = coordForm A p (t, extChartAt 𝓘(ℝ, E) p p)
      (tangentCoordChange 𝓘(ℝ, E) x₁ p p v) := fun v => by
    rw [coordForm_apply, coordForm_apply, hzp, (extChartAt 𝓘(ℝ, E) p).left_inv hpp,
      tangentCoordChange_self hpp]
  refine solve_eq (h.isNondegenerate x₁ hz) (Prod.ext ?_ ?_)
  · refine ContinuousLinearMap.ext fun u => ?_
    have h1 := (hsol (tangentCoordChange 𝓘(ℝ, E) x₁ p p u)).1
    rw [h.curl_coordForm p hzz, (extChartAt 𝓘(ℝ, E) p).left_inv hpp,
      tangentCoordChange_self hpp, tangentCoordChange_self hpp] at h1
    rw [operator_apply]
    simp only [sub_apply, smul_apply, neg_apply, smul_eq_mul]
    rw [h.curl_coordForm x₁ hz, hzp, inv, hnat, h.fderiv_coordForm_time x₁ hz, hzp]
    rw [field, multiplier, coordSolve]
    linarith
  · rw [operator_apply]
    change coordForm A x₁ (t, z) (tangentCoordChange 𝓘(ℝ, E) p x₁ p (field A t p)) = 0
    rw [hnat, inv]
    exact (hsol 0).2

/-- The multiplier is smooth in time and point together. -/
theorem contMDiff_multiplier :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => multiplier A p.1 p.2 := by
  intro p
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ × E)) ∞
      (fun q : ℝ × M => (q.1, extChartAt 𝓘(ℝ, E) p.2 q.2)) p :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt (x := p.2)).comp p contMDiffAt_snd)
  have hs : ContDiffAt ℝ ∞ (fun y => (coordSolve A p.2 y).2) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) :=
    (h.contDiffAt_coordSolve p.2 (mem_extChartAt_target p.2)).snd
  refine (hs.contMDiffAt.comp p hc).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p.2)] with q hq
  rw [comp_apply, solve_coordForm h p.2 hq]

/-- The field is smooth in time and point together. -/
theorem contMDiff_field :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).tangent) ∞
      fun p : ℝ × M => (⟨p.2, (field A p.1 p.2 : E)⟩ : TangentBundle 𝓘(ℝ, E) M) := by
  intro p
  refine (Bundle.contMDiffAt_totalSpace).2 ⟨contMDiffAt_snd, ?_⟩
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ × E)) ∞
      (fun q : ℝ × M => (q.1, extChartAt 𝓘(ℝ, E) p.2 q.2)) p :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt (x := p.2)).comp p contMDiffAt_snd)
  have hs : ContDiffAt ℝ ∞ (fun y => (coordSolve A p.2 y).1) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) :=
    (h.contDiffAt_coordSolve p.2 (mem_extChartAt_target p.2)).fst
  refine (hs.contMDiffAt.comp p hc).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p.2)] with q hq
  rw [comp_apply, solve_coordForm h p.2 hq]
  have hq' : q.2 ∈ (chartAt E p.2).source := by rwa [← extChartAt_source 𝓘(ℝ, E)]
  rfl

end GrayTrick
