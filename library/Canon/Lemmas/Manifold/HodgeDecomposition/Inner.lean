/-
The inner product of smooth forms and the adjointness of the codifferential.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Symmetry

/-!
# The inner product of forms on a closed manifold

The inner product of two forms of degree `k` is that of the families of all degrees in which
they are the only components.  The derivative and the codifferential are adjoint for it, and
the star squares to a sign.

## Main definitions

* `Manifold.formSingle k η`: the family whose only component is `η`.
* `Manifold.formInner g o η ζ`: the inner product of two forms of the same degree.

## Main results

* `Manifold.hodgeStar_hodgeStar`: `⋆⋆ = (-1) ^ (k (n - k))`.
* `Manifold.formInner_extDeriv_left`: the codifferential is the adjoint of the derivative.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M}

/-- The family of forms of all degrees whose only component is `η`. -/
def formSingle (k : ℕ) (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) (x : M) :
    FormsAt n x :=
  Pi.single k (η x)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The component of `η` in the family. -/
theorem formSingle_same (k : ℕ) (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    (fun x => formSingle k η x k) = η :=
  funext fun x => Pi.single_eq_same (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) k (η x)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The other components of the family vanish. -/
theorem formSingle_of_ne {k q : ℕ} (h : q ≠ k)
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    (fun x => formSingle k η x q) = 0 :=
  funext fun x =>
    Pi.single_eq_of_ne (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) h (η x)

/-- The family of a smooth form is smooth. -/
theorem isSmoothForm_formSingle {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η) (q : ℕ) :
    IsSmoothForm (𝓡 n) fun x => formSingle k η x q := by
  rcases eq_or_ne q k with rfl | h
  · rw [formSingle_same]
    exact hη
  · rw [formSingle_of_ne h]
    exact isSmoothForm_zero

/-- The derivative of a family with one component. -/
theorem totalD_formSingle (k : ℕ) (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    totalD (formSingle k η) = formSingle (k + 1) (extDeriv (𝓡 n) η) := by
  funext x q
  rcases eq_or_ne q (k + 1) with rfl | h
  · rw [congrFun (formSingle_same (k + 1) _) x, totalD, formSingle_same]
  · rw [congrFun (formSingle_of_ne h _) x]
    match q, h with
    | 0, _ => rfl
    | j + 1, h =>
      rw [totalD, formSingle_of_ne (fun h' : j = k => h (by rw [h'])) η]
      simpa using congrFun (extDeriv_smul (I := 𝓡 n) (k := j) (V := ℝ) 0
        (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ)) x

omit [IsManifold (𝓡 n) ∞ M] in
/-- A form of a degree above the dimension vanishes. -/
theorem eq_zero_of_lt {k : ℕ} (h : n < k) (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    η = 0 := by
  funext x
  refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
  refine Basis.ext_alternating (FormCoeff.stdBasis n : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x))
    fun v hv => ?_
  exact absurd (Fintype.card_le_of_injective v hv) (by simpa using h)

variable [NeZero n]

/-- Two forms at a point with the same coefficients in a positive frame are equal. -/
theorem formsAt_ext {x : M} {w w' : FormsAt n x}
    (h : pointCoeff (positiveFrameMap g o x x) w = pointCoeff (positiveFrameMap g o x x) w') :
    w = w' := by
  have hx := mem_extChartAt_source (I := 𝓡 n) x
  rw [← (formCharts g o).vector_coord x x hx w Submodule.mem_top,
    ← (formCharts g o).vector_coord x x hx w' Submodule.mem_top]
  exact congrArg _ h

/-- **The star squares to the sign of the product of the degrees.** -/
theorem hodgeStar_hodgeStar {k l : ℕ} (h : l + k = n)
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    hodgeStar g o k (hodgeStar g o l η) = (-1 : ℝ) ^ (k * l) • η := by
  subst h
  funext x
  have hL := isPosOrthoFrame_positiveFrameMap (g := g) (o := o)
    (mem_extChartAt_source (I := 𝓡 (l + k)) x)
  have hz : pointStar g o x (pointStar g o x (formSingle k η x)) =
      formSingle k ((-1 : ℝ) ^ (k * l) • η) x := by
    refine formsAt_ext (g := g) (o := o) (PiLp.ext fun S => ?_)
    rw [pointCoeff_apply, hL.formCoeff_pointStar, hL.formCoeff_pointStar, FormCoeff.star_apply,
      FormCoeff.star_apply, compl_compl, pointCoeff_apply, ← mul_assoc,
      mul_comm (FormCoeff.starSign Sᶜ), FormCoeff.starSign_mul_starSign_compl]
    rcases eq_or_ne S.card k with hS | hS
    · rw [FormCoeff.formCoeff_apply hS, FormCoeff.formCoeff_apply hS, Finset.card_compl,
        Fintype.card_fin, hS, show l + k - k = l by omega,
        congrFun (formSingle_same k _) x, congrFun (formSingle_same k _) x,
        ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    · rw [FormCoeff.formCoeff_apply (k := S.card) rfl, FormCoeff.formCoeff_apply (k := S.card) rfl,
        congrFun (formSingle_of_ne hS _) x, congrFun (formSingle_of_ne hS _) x]
      simp
  have h2 : ∀ {ξ : (x : M) → TangentSpace (𝓡 (l + k)) x [⋀^Fin k]→L[ℝ] ℝ},
      ξ x = formSingle k ξ x k := fun {ξ} => (congrFun (formSingle_same k ξ) x).symm
  rw [h2 (ξ := (-1 : ℝ) ^ (k * l) • η), ← hz]
  unfold pointStar
  rw [show l + k - k = l by omega, show l + k - l = k by omega, congrFun (formSingle_same k η) x]
  rfl

omit [NeZero n] in
/-- The codifferential of the zero form vanishes. -/
theorem codiff_zero (j : ℕ) :
    codiff g o j (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ) = 0 := by
  simpa using codiff_smul (g := g) (o := o) (0 : ℝ)
    (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ)

omit [NeZero n] in
/-- The codifferential of a family with one component of positive degree. -/
theorem totalCodiff_formSingle_succ {j : ℕ}
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ) :
    totalCodiff g o (formSingle (j + 1) η) = formSingle j (codiff g o j η) := by
  funext x q
  rcases eq_or_ne q j with rfl | h
  · rw [congrFun (formSingle_same q _) x, totalCodiff, formSingle_same]
  · rw [congrFun (formSingle_of_ne h _) x, totalCodiff,
      formSingle_of_ne (fun h' : q + 1 = j + 1 => h (by omega)) η, codiff_zero]

omit [NeZero n] in
/-- The codifferential of a family with only a function vanishes. -/
theorem totalCodiff_formSingle_zero (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ) :
    totalCodiff g o (formSingle 0 η) = 0 := by
  funext x q
  rw [totalCodiff, formSingle_of_ne (Nat.succ_ne_zero q) η, codiff_zero]
  rfl

variable (g o) in
/-- A smooth form as a smooth section of forms of all degrees. -/
def formSection {k : ℕ} (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ)
    (hη : IsSmoothForm (𝓡 n) η) : (formCharts g o).SmoothSection :=
  ⟨formSingle k η, (mem_sections_formCharts_iff g o _).2 (isSmoothForm_formSingle hη)⟩

variable [T2Space M] [CompactSpace M]

variable (g o) in
/-- The inner product of two forms of the same degree. -/
def formInner {k : ℕ} (η ζ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  (formCharts g o).sectionInner volume (formSingle k η) (formSingle k ζ)

/-- Families with components in different degrees are orthogonal. -/
theorem sectionInner_formSingle_of_ne {k l : ℕ} (h : k ≠ l)
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ)
    (ζ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin l]→L[ℝ] ℝ) :
    (formCharts g o).sectionInner volume (formSingle k η) (formSingle l ζ) = 0 := by
  have h0 : (formCharts g o).innerDensity (formSingle k η) (formSingle l ζ) = fun _ => 0 :=
    funext fun x => by
      show volumeDensity g o x * ⟪pointCoeff _ _, pointCoeff _ _⟫ = 0
      rw [PiLp.inner_apply, Finset.sum_eq_zero, mul_zero]
      intro S _
      rw [pointCoeff_apply, pointCoeff_apply, FormCoeff.formCoeff_apply (k := S.card) rfl,
        FormCoeff.formCoeff_apply (k := S.card) rfl]
      rcases eq_or_ne S.card k with hS | hS
      · rw [congrFun (formSingle_of_ne (fun h' => h (hS.symm.trans h')) ζ) x]
        simp
      · rw [congrFun (formSingle_of_ne hS η) x]
        simp
  simp [DiracSystem.SectionCharts.sectionInner, chartIntegral, h0]

/-- The inner product is symmetric. -/
theorem formInner_comm {k : ℕ} {η ζ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 n) η) (hζ : IsSmoothForm (𝓡 n) ζ) :
    formInner g o η ζ = formInner g o ζ η := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  exact real_inner_comm (formSection g o ζ hζ) (formSection g o η hη)

/-- The inner product is additive. -/
theorem formInner_add_right {k : ℕ} {η ζ ξ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 n) η) (hζ : IsSmoothForm (𝓡 n) ζ) (hξ : IsSmoothForm (𝓡 n) ξ) :
    formInner g o η (ζ + ξ) = formInner g o η ζ + formInner g o η ξ := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  have h : formSection g o (ζ + ξ) (hζ.add hξ) = formSection g o ζ hζ + formSection g o ξ hξ :=
    Subtype.ext (funext fun x => Pi.single_add (f := fun q => TangentSpace (𝓡 n) x
      [⋀^Fin q]→L[ℝ] ℝ) k (ζ x) (ξ x))
  show ⟪formSection g o η hη, formSection g o (ζ + ξ) (hζ.add hξ)⟫ =
    ⟪formSection g o η hη, formSection g o ζ hζ⟫ + ⟪formSection g o η hη, formSection g o ξ hξ⟫
  rw [h, inner_add_right]

/-- The zero form is orthogonal to every form. -/
theorem formInner_zero_left {k : ℕ} (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    formInner g o 0 η = 0 := by
  have h0 : (formCharts g o).innerDensity (formSingle k 0) (formSingle k η) = fun _ => 0 :=
    funext fun x => by
      show volumeDensity g o x * ⟪pointCoeff _ _, pointCoeff _ _⟫ = 0
      rw [show formSingle (n := n) k (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) x = 0
        from Pi.single_zero (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) k,
        map_zero, inner_zero_left, mul_zero]
  simp [formInner, DiracSystem.SectionCharts.sectionInner, chartIntegral, h0]

/-- A smooth form orthogonal to itself vanishes. -/
theorem eq_zero_of_formInner_self {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η)
    (h : formInner g o η η = 0) : η = 0 := by
  have h0 := congrArg Subtype.val
    ((formCharts g o).eq_zero_of_sectionInner_self volume (formSection g o η hη) h)
  funext x
  rw [← congrFun (formSingle_same k η) x]
  exact congrFun (congrFun h0 x) k

/-- The codifferential of a form is orthogonal to the forms of one degree more. -/
theorem sectionInner_totalCodiff_formSingle : ∀ (j : ℕ)
    (α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ),
    (formCharts g o).sectionInner volume (totalCodiff g o (formSingle j α))
      (formSingle (j + 1) β) = 0
  | 0, α, β => by
    rw [totalCodiff_formSingle_zero, show (0 : ∀ x : M, FormsAt n x) = formSingle 0 0 from
      funext fun x => (Pi.single_zero (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) 0).symm]
    exact sectionInner_formSingle_of_ne (by omega) _ β
  | i + 1, α, β => by
    rw [totalCodiff_formSingle_succ]
    exact sectionInner_formSingle_of_ne (by omega) _ β

/-- **The codifferential is the adjoint of the exterior derivative.** -/
theorem formInner_extDeriv_left {j : ℕ} {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ}
    {β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α)
    (hβ : IsSmoothForm (𝓡 n) β) :
    formInner g o (extDeriv (𝓡 n) α) β = formInner g o α (codiff g o j β) := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  set a := formSection g o α hα
  set b := formSection g o β hβ
  have hs := (isDirac_totalOperator g o).isSymmetric a b
  have hb : totalOperator g o b = formSection g o (extDeriv (𝓡 n) β) hβ.extDeriv +
      formSection g o (codiff g o j β) hβ.codiff := Subtype.ext <| by
    show totalD (formSingle (j + 1) β) + totalCodiff g o (formSingle (j + 1) β) = _
    rw [totalD_formSingle, totalCodiff_formSingle_succ]
    rfl
  have h1 : ⟪a, formSection g o (extDeriv (𝓡 n) β) hβ.extDeriv⟫ = 0 :=
    sectionInner_formSingle_of_ne (by omega) α (extDeriv (𝓡 n) β)
  rw [hb, inner_add_right, h1, zero_add] at hs
  set c : (formCharts g o).SmoothSection := ⟨totalCodiff g o (formSingle j α),
    (mem_sections_formCharts_iff g o _).2 fun q => (isSmoothForm_formSingle hα (q + 1)).codiff⟩
  have ha : totalOperator g o a = formSection g o (extDeriv (𝓡 n) α) hα.extDeriv + c :=
    Subtype.ext <| by
      show totalD (formSingle j α) + totalCodiff g o (formSingle j α) = _
      rw [totalD_formSingle]
      rfl
  rw [ha, inner_add_left, show ⟪c, b⟫ = 0 from sectionInner_totalCodiff_formSingle j α β,
    add_zero] at hs
  exact hs

end Manifold

end
