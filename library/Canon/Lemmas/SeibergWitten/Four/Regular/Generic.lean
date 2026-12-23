/-
Generic perturbations make every irreducible solution on the slice regular.
-/
import Canon.Lemmas.SeibergWitten.Four.Regular.Obstruction
import Canon.Lemmas.SpectralFlow.RegularScale.Generic

/-!
# Generic perturbations

If solutions bounded in square mean over convergent parameters subconverge, the abstract density
theorem applies with the bounded map to the part off the one-forms, whose kernel on the unknowns
is the reducible sections.  So by transversality at irreducible monopoles the parameters at which
all irreducible solutions on the slice are regular are dense.

## Main results

* `Manifold.SpincStructureFour.norm_slicePoint_oneFormPart_le`: the one-form part is bounded.
* `Manifold.SpincStructureFour.DeterminantConnection.dense_setOf_forall_isRegularAt`: density.
-/

open Module Set Filter Matrix MeasureTheory UniformSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix

noncomputable section

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The part of a section in the one-forms, as a linear map. -/
def oneFormPart : S.sliceCharts.sections →ₗ[ℝ] S.sliceCharts.sections where
  toFun p := S.slicePoint 0 (S.isSmoothForm_sliceForm p)
  map_add' p q := Subtype.ext <| funext fun x => by
    show (((0 : Fin 2 → ℂ), S.sliceForm (p + q) x.base), (0 : (Fin 2 → ℂ) × TwoFormScalarAt x)) =
      (((0 : Fin 2 → ℂ) + 0, S.sliceForm p x.base + S.sliceForm q x.base), 0 + 0)
    simp only [map_add, Pi.add_apply, add_zero]
  map_smul' r p := Subtype.ext <| funext fun x => by
    show (((0 : Fin 2 → ℂ), S.sliceForm (r • p) x.base), (0 : (Fin 2 → ℂ) × TwoFormScalarAt x)) =
      ((r • (0 : Fin 2 → ℂ), r • S.sliceForm p x.base), r • 0)
    simp only [map_smul, Pi.smul_apply, smul_zero]

/-- A section equal to its one-form part has no spinor. -/
theorem sliceSpinor_eq_zero_of_eq_oneFormPart {p : S.sliceCharts.sections}
    (h : p = S.oneFormPart p) : S.sliceSpinor p = 0 := by
  rw [h]
  exact S.sliceSpinor_slicePoint 0 (S.isSmoothForm_sliceForm p)

/-- The one-form part is bounded by the section. -/
theorem norm_slicePoint_oneFormPart_le [T2Space M] [CompactSpace M]
    (p : S.sliceCharts.sections) : ‖S.oneFormPart p‖ ≤ 1 * ‖p‖ := by
  have h : ⟪p, S.oneFormPart p⟫ = ‖S.oneFormPart p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (DeterminantConnection.inner_slicePoint_zero p (S.isSmoothForm_sliceForm p)).trans
      (DeterminantConnection.inner_slicePoint_zero (S.oneFormPart p)
        (S.isSmoothForm_sliceForm p)).symm
  rw [one_mul]
  have h' := real_inner_le_norm p (S.oneFormPart p)
  rw [h, sq] at h'
  rcases (norm_nonneg (S.oneFormPart p)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg p
  · exact le_of_mul_le_mul_right h' h0

/-- The part of a section off the one-forms. -/
def offOneFormPart : S.sliceCharts.sections →ₗ[ℝ] S.sliceCharts.sections where
  toFun p := p - S.oneFormPart p
  map_add' p q := by rw [map_add]; abel
  map_smul' r p := by rw [map_smul, RingHom.id_apply]; module

/-- The value of the part off the one-forms. -/
theorem offOneFormPart_apply (p : S.sliceCharts.sections) :
    S.offOneFormPart p = p - S.oneFormPart p := rfl

/-- The part off the one-forms is bounded by twice the section. -/
theorem norm_sub_oneFormPart_le [T2Space M] [CompactSpace M] (p : S.sliceCharts.sections) :
    ‖S.offOneFormPart p‖ ≤ 2 * ‖p‖ := by
  rw [offOneFormPart_apply]
  refine (norm_sub_le p (S.oneFormPart p)).trans ?_
  linarith [S.norm_slicePoint_oneFormPart_le p]

/-- A section of unknowns without spinor is its one-form part. -/
theorem eq_oneFormPart_of_sliceSpinor_eq_zero {p : S.sliceCharts.sections}
    (hp : S.domainCharts.fstGrading S.codomainCharts p = p) (h : S.sliceSpinor p = 0) :
    p = S.oneFormPart p := by
  conv_lhs => rw [S.eq_slicePoint_of_fstGrading hp]
  rw [h]
  rfl

namespace DeterminantConnection

variable {S} [T2Space M] [CompactSpace M] (A : DeterminantConnection S)
  {ξ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
  (hξ : IsSmoothForm (𝓡 4) ξ) (hsd : IsSelfDual g o ξ)

/-- The perturbations are values of the equations. -/
theorem sliceEquation_Q_sliceValue {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡 4) β) (hβs : IsSelfDual g o β) :
    (A.sliceEquation hξ hsd).Q (S.sliceValue 0 hβ hβs) = S.sliceValue 0 hβ hβs := by
  simp only [sliceEquation_Q, S.fstGrading_sliceValue,
    SpectralFlow.SolvableOperator.lineProjection_apply, S.inner_constSection_sliceValue,
    mul_zero, zero_smul, sub_zero]

/-- The spinor row of the operator on a section of unknowns. -/
theorem sliceOperator_apply_minus {p : S.sliceCharts.sections}
    (hp : S.domainCharts.fstGrading S.codomainCharts p = p) (x : S.Cover) :
    ((A.sliceOperator p).1 x).2.1 = (A.diracPlus (S.sliceSpinor p)).1 x.base := by
  conv_lhs => rw [S.eq_slicePoint_of_fstGrading hp]
  exact congrArg (fun r : S.SliceFibre x => r.2.1) (A.sliceOperator_slicePoint _ _ x)

/-- The spinor row of the equations of a section without one. -/
theorem sliceEquation_Q_apply_minus {s : S.sliceCharts.sections} {x : S.Cover}
    (hs : (s.1 x).2.1 = 0) : (((A.sliceEquation hξ hsd).Q s).1 x).2.1 = 0 := by
  simp only [sliceEquation_Q, SpectralFlow.SolvableOperator.lineProjection_apply]
  show (s.1 x).2.1 - 0 - _ • (0 : Fin 2 → ℂ) = 0
  rw [hs, smul_zero, sub_zero, sub_zero]

/-- At a solution with the constant moved by a perturbation the spinor is harmonic for its
connection. -/
theorem diracPlus_add_eq_zero_of_solution {p : S.sliceCharts.sections}
    (hp : (A.sliceEquation hξ hsd).P p = p) {s : S.sliceCharts.sections}
    (hs : ∀ x, (s.1 x).2.1 = 0)
    (h0 : A.sliceOperator p + (A.sliceEquation hξ hsd).B p p +
      ((A.sliceEquation hξ hsd).translate s).src = 0) (y : M) :
    (A.diracPlus (S.sliceSpinor p)).1 y + (Complex.I / 2) •
      (S.oneFormAction (S.indexAt y) y (S.sliceForm p y) *ᵥ (S.sliceSpinor p).1 y) = 0 := by
  have h1 : ((A.sliceOperator p).1 (Refined.toBase.symm y)).2.1 +
      (S.quadAt (Refined.toBase.symm y) (p.1 _) (p.1 _)).2.1 +
        (0 + (((A.sliceEquation hξ hsd).Q s).1 (Refined.toBase.symm y)).2.1) = 0 := by
    simp only [sliceEquation_B] at h0
    exact congrArg (fun r : S.sliceCharts.sections => (r.1 (Refined.toBase.symm y)).2.1) h0
  simp only [A.sliceOperator_apply_minus hp, A.sliceEquation_Q_apply_minus hξ hsd (hs _),
    add_zero] at h1
  exact h1

/-- **Transversality at an irreducible solution of a perturbed equation.** -/
theorem exists_linearised_eq_add_of_solution [PreconnectedSpace M] {p : S.sliceCharts.sections}
    (hp : (A.sliceEquation hξ hsd).P p = p) (hne : S.sliceSpinor p ≠ 0)
    {s : S.sliceCharts.sections} (hs : ∀ x, (s.1 x).2.1 = 0)
    (h0 : A.sliceOperator p + (A.sliceEquation hξ hsd).B p p +
      ((A.sliceEquation hξ hsd).translate s).src = 0) {z : S.sliceCharts.sections}
    (hz : (A.sliceEquation hξ hsd).Q z = z) :
    ∃ v β hβ hβs, (A.sliceEquation hξ hsd).P v = v ∧ (A.sliceEquation hξ hsd).linearised p v +
      (A.sliceEquation hξ hsd).Q (S.sliceValue 0 (β := β) hβ hβs) = z := by
  have hirr : ∃ x, (S.sliceSpinor p).1 x ≠ 0 :=
    Function.ne_iff.1 fun h => hne (Subtype.ext h)
  obtain ⟨v, β, hβ, hβs, hv, hvz⟩ := A.exists_linearised_eq_add_sliceValue hξ hsd
    (A.diracPlus_add_eq_zero_of_solution hξ hsd hp hs h0) hirr hz
  exact ⟨v, β, hβ, hβs, hv,
    (congrArg (fun r => _ + r) (A.sliceEquation_Q_sliceValue hξ hsd hβ hβs)).trans hvz⟩

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- **Transversality for parameters.**  At a solution off the one-forms the parameters reach every
obstruction when they give all self-dual forms. -/
theorem exists_linearised_eq_add_param [PreconnectedSpace M] (q : G →ₗ[ℝ] S.sliceCharts.sections)
    (hq : ∀ η x, ((q η).1 x).2.1 = 0)
    (hsurj : ∀ β hβ hβs, ∃ η, q η = S.sliceValue 0 (β := β) hβ hβs)
    {η : G} {p : S.sliceCharts.sections} (hp : (A.sliceEquation hξ hsd).P p = p)
    (hne : S.offOneFormPart p ≠ 0)
    (h0 : A.sliceOperator p + (A.sliceEquation hξ hsd).B p p +
      ((A.sliceEquation hξ hsd).translate (q η)).src = 0) {z : S.sliceCharts.sections}
    (hz : (A.sliceEquation hξ hsd).Q z = z) :
    ∃ v η', (A.sliceEquation hξ hsd).P v = v ∧ (A.sliceEquation hξ hsd).linearised p v +
      (A.sliceEquation hξ hsd).Q (q η') = z := by
  obtain ⟨v, β, hβ, hβs, hv, hvz⟩ := A.exists_linearised_eq_add_of_solution hξ hsd hp
    (fun h => hne ((S.offOneFormPart_apply p).trans
      (sub_eq_zero.2 (S.eq_oneFormPart_of_sliceSpinor_eq_zero hp h)))) (hq η) h0 hz
  obtain ⟨η', hη'⟩ := hsurj β hβ hβs
  exact ⟨v, η', hv, hη'.symm ▸ hvz⟩

variable [TopologicalSpace G] [FirstCountableTopology G] [ContinuousAdd G] [ContinuousSMul ℝ G]
  [BaireSpace G]

/-- **Generic perturbations.**  Let the parameters move the constant by self-dual forms, all of
them, continuously in order three, and let solutions bounded in square mean over convergent
parameters subconverge in order four.  Then the parameters at which all solutions on the slice
with spinor not identically zero are regular are dense. -/
theorem dense_setOf_forall_isRegularAt [PreconnectedSpace M]
    (q : G →ₗ[ℝ] S.sliceCharts.sections)
    (hq : ∀ η x, ((q η).1 x).2.1 = 0)
    (hsurj : ∀ β hβ hβs, ∃ η, q η = S.sliceValue 0 (β := β) hβ hβs)
    (hcont : Continuous fun η => (A.sliceEquation hξ hsd).translation 3 (q η))
    (hcompact : ∀ (R : ℝ) (η : ℕ → G) (η₀ : G) (p : ℕ → S.sliceCharts.sections),
      Tendsto η atTop (𝓝 η₀) → (∀ n, (A.sliceEquation hξ hsd).P (p n) = p n ∧ ‖p n‖ ≤ R ∧
        A.sliceOperator (p n) + (A.sliceEquation hξ hsd).B (p n) (p n) +
          ((A.sliceEquation hξ hsd).translate (q (η n))).src = 0) →
      ∃ (φ : ℕ → ℕ) (p₀ : S.sliceCharts.sections), StrictMono φ ∧
        Tendsto (fun n => A.solvable_sliceOperator.embed 4 (p (φ n))) atTop
          (𝓝 (A.solvable_sliceOperator.embed 4 p₀))) :
    Dense {η : G | ∀ p, (A.sliceEquation hξ hsd).P p = p → (∃ x, (S.sliceSpinor p).1 x ≠ 0) →
      A.sliceOperator p + (A.sliceEquation hξ hsd).B p p +
          ((A.sliceEquation hξ hsd).translate (q η)).src = 0 →
        (A.sliceEquation hξ hsd).IsRegularAt p} := by
  refine ((A.sliceEquation hξ hsd).dense_setOf_forall_regular_of_ne_zero (q := q)
    S.offOneFormPart 2 S.norm_sub_oneFormPart_le (hcont.congr fun η => congrArg _ ?_)
    (fun B η η₀ p hη hp => hcompact B η η₀ p hη fun n => ⟨(hp n).1, (hp n).2.1, ?_⟩)
    fun η p hp hne h0 z hz => ?_).mono fun η hη => ?_
  · rfl
  · refine Eq.trans ?_ (hp n).2.2
    congr 3
  · obtain ⟨v, η', hv, hvz⟩ := A.exists_linearised_eq_add_param hξ hsd q hq hsurj (η := η) hp hne
      (Eq.trans (by congr 3) h0) hz
    exact ⟨v, η', hv, Eq.trans (by congr 3) hvz⟩
  · intro p hp ⟨x, hx⟩ h0
    exact hη p hp (fun h => hx (congrFun (congrArg Subtype.val
      (S.sliceSpinor_eq_zero_of_eq_oneFormPart
        (sub_eq_zero.1 ((S.offOneFormPart_apply p).symm.trans h)))) x)) h0

end DeterminantConnection

end Manifold.SpincStructureFour
