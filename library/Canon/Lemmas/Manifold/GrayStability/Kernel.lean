/-
The field of Gray's trick at a point where the forms of the family have a common kernel vector.
-/
import Canon.Lemmas.Manifold.GrayStability.Field

/-!
# Common kernel vectors in Gray's trick

Let `v` be a vector on which all forms `A t` of a family vanish.  The field `V` of Gray's trick lies
in the kernel of `A t` and `dA t (V, v) = 0`.  So in dimension three `V` is a multiple of `v`, and
`V` is zero where all forms have the same kernel.

## Main results

* `GrayTrick.IsGrayFamily.field_eq_zero`: the field vanishes where the kernel rests.
* `GrayTrick.IsGrayFamily.exists_field_eq_smul`: the field has the direction of a common vector.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace GrayTrick

/-- In dimension three, two vectors in the kernel of a one-form on which a two-form vanishes are
parallel, if the two-form is non-degenerate on the kernel. -/
theorem exists_eq_smul_of_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {a : E [⋀^Fin 1]→L[ℝ] ℝ}
    {D : E [⋀^Fin 2]→L[ℝ] ℝ} (ha : ∃ w, a ![w] ≠ 0)
    (hD : ∀ u, a ![u] = 0 → (∀ w, a ![w] = 0 → D ![u, w] = 0) → u = 0) {u v : E} (hv0 : v ≠ 0)
    (hu : a ![u] = 0) (hv : a ![v] = 0) (huv : D ![u, v] = 0) : ∃ c : ℝ, u = c • v := by
  by_contra! hc
  have hli : LinearIndependent ℝ ![v, u] :=
    (LinearIndependent.pair_iff' hv0).2 fun c => (hc c).symm
  obtain ⟨w₀, hw₀⟩ := ha
  have hker : finrank ℝ (LinearMap.ker (toLinear a).toLinearMap) = 2 := by
    have h1 := (toLinear a).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective fun h0 => hw₀
      ((toLinear_apply a w₀).symm.trans (congrArg (· w₀) h0))), finrank_top, finrank_self, hE] at h1
    omega
  have hspan : Submodule.span ℝ {v, u} = LinearMap.ker (toLinear a).toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ (rfl | rfl)
      exacts [(toLinear_apply a _).trans hv, (toLinear_apply a _).trans hu]
    · rw [hker, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli, Fintype.card_fin]
  refine hc 0 ((hD u hu fun w hw => ?_).trans (zero_smul ℝ v).symm)
  have h1 : w ∈ Submodule.span ℝ {v, u} := by
    rw [hspan, LinearMap.mem_ker]
    exact (toLinear_apply a w).trans hw
  obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.1 h1
  have h2 : ∀ w, D ![u, w] = toLinear (D.curryLeft u) w := fun w =>
    (toLinear_apply (D.curryLeft u) w).symm
  rw [h2, map_add, map_smul, map_smul, ← h2, ← h2, huv,
    D.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp), smul_zero, smul_zero, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {A : ℝ → (x : M) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ} (h : IsGrayFamily A)
include h

/-- The field of Gray's trick lies in the kernels. -/
theorem IsGrayFamily.apply_field (t : ℝ) (x : M) : A t x ![(field A t x : E)] = 0 := by
  have h1 := (solve_apply (h.isNondegenerate x (t := t) (mem_extChartAt_target x))
    (fderiv ℝ (coordForm A x) (t, extChartAt 𝓘(ℝ, E) x x) (1, 0)) 0).2
  rw [coordForm_apply, extChartAt_to_inv, tangentCoordChange_self (mem_extChartAt_source _)] at h1
  exact h1

/-- The field of Gray's trick is orthogonal, for the exterior derivative, to a vector in all
kernels. -/
theorem IsGrayFamily.extDeriv_field_apply {x : M} {v : E} (hv : ∀ s, A s x ![v] = 0) (t : ℝ) :
    Manifold.extDeriv 𝓘(ℝ, E) (A t) x ![(field A t x : E), v] = 0 := by
  set z := extChartAt 𝓘(ℝ, E) x x
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  have hx : (extChartAt 𝓘(ℝ, E) x).symm z = x := extChartAt_to_inv x
  have hc : ∀ s, coordForm A x (s, z) v = 0 := fun s => by
    rw [coordForm_apply, hx, tangentCoordChange_self (mem_extChartAt_source _)]
    exact hv s
  have h1 := (solve_apply (h.isNondegenerate x (t := t) hz)
    (fderiv ℝ (coordForm A x) (t, z) (1, 0)) v).1
  have h2 : fderiv ℝ (coordForm A x) (t, z) (1, 0) v = 0 := by
    have h3 : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have h4 := HasFDerivAt.comp_hasDerivAt (l := coordForm A x) (f := fun s : ℝ => (s, z)) t
      ((h.contDiffAt_coordForm x (p := (t, z)) hz).differentiableAt (by simp)).hasFDerivAt h3
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t h4).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall hc))
  rw [hc, h2, mul_zero, zero_add, h.curl_coordForm x hz, hx,
    tangentCoordChange_self (mem_extChartAt_source _),
    tangentCoordChange_self (mem_extChartAt_source _)] at h1
  exact h1

/-- **The field of Gray's trick vanishes where the kernel rests.** -/
theorem IsGrayFamily.field_eq_zero {x : M} {t : ℝ}
    (hx : ∀ v, A t x ![v] = 0 → ∀ s, A s x ![v] = 0) : field A t x = 0 :=
  h.eq_zero t x _ (h.apply_field t x) fun v hv => h.extDeriv_field_apply (hx v hv) t

/-- **In dimension three the field of Gray's trick has the direction of a vector in all
kernels.** -/
theorem IsGrayFamily.exists_field_eq_smul (hE : finrank ℝ E = 3) {x : M} {v : E} (hv0 : v ≠ 0)
    (hv : ∀ s, A s x ![v] = 0) (t : ℝ) : ∃ c : ℝ, field A t x = c • v :=
  exists_eq_smul_of_apply_eq_zero (E := E) hE (h.exists_ne_zero t x) (h.eq_zero t x) hv0
    (h.apply_field t x) (hv t) (h.extDeriv_field_apply hv t)

end GrayTrick
