/-
Lemmas only: the graded harmonic forms of a four-manifold count the signature.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.GradingFour
import Canon.Lemmas.Manifold.HodgeDecomposition.Signature

/-!
# The index of the graded Hodge–de Rham operator

On a closed oriented Riemannian four-manifold the signature grading exchanges the harmonic forms
of degree `k` with those of degree `4 - k` and is the star on degree two.  An eigenfamily of the
grading is therefore given by its components of degree zero and one and an eigenform of the star,
so the two eigenspaces differ in dimension as the self-dual and the anti-self-dual harmonic
two-forms do, which is the signature.

## Main definitions

* `Manifold.signatureStar g o`: the signature grading on families of forms.
* `Manifold.gradedHarmonic g o e`: the harmonic families on which the grading is `e`.

## Main results

* `Manifold.pointCoeff_signatureStar`: in a positive frame it is `FormCoeff.signatureGrading`.
* `Manifold.mem_gradedHarmonic_iff_totalOperator`: they are the graded kernel of `d + δ`.
* `Manifold.finrank_gradedHarmonic_sub_finrank`: their difference is the signature.
-/

open Module Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x))
  (o : Manifold.Orientation (𝓡 4) M)

/-- The sign between the signature grading and the star in degree `q`. -/
def gradingFactor (q : ℕ) : ℝ := -(-1) ^ ((4 - q) * (4 - q + 1) / 2 + q * (4 - q))

/-- The signature grading of families of forms. -/
def signatureStar : (∀ x : M, FormsAt 4 x) →ₗ[ℝ] ∀ x : M, FormsAt 4 x where
  toFun s x q := gradingFactor q • hodgeStar g o q (fun y => s y (4 - q)) x
  map_add' s t := funext fun x => funext fun q => by
    have h := map_add (hodgeStar g o q) (fun y => s y (4 - q)) fun y => t y (4 - q)
    exact (congrArg (gradingFactor q • ·) (congrFun h x)).trans (smul_add _ _ _)
  map_smul' r s := funext fun x => funext fun q => by
    have h := map_smul (hodgeStar g o q) r fun y => s y (4 - q)
    exact (congrArg (gradingFactor q • ·) (congrFun h x)).trans (smul_comm (gradingFactor q) r _)

/-- The value of the signature grading in one degree. -/
theorem signatureStar_apply (s : ∀ x : M, FormsAt 4 x) (q : ℕ) :
    (fun x => signatureStar g o s x q) =
      gradingFactor q • hodgeStar g o q (fun y => s y (4 - q)) :=
  rfl

/-- **In a positive frame it is the signature grading of the coefficients.** -/
theorem pointCoeff_signatureStar (s : ∀ x : M, FormsAt 4 x) (x : M)
    {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x} (hL : IsPosOrthoFrame g o x L) :
    pointCoeff L (signatureStar g o s x) = FormCoeff.signatureGrading (pointCoeff L (s x)) := by
  refine PiLp.ext fun S => ?_
  have h := congrArg (fun u : FormCoeff.Coeff 4 => u S) (hL.formCoeff_pointStar (s x))
  simp only [FormCoeff.star_apply] at h
  rw [FormCoeff.formCoeff_apply (k := S.card) rfl] at h
  rw [FormCoeff.signatureGrading_apply, pointCoeff_apply, pointCoeff_apply,
    FormCoeff.formCoeff_apply (k := S.card) rfl]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h ⊢
  show gradingFactor S.card * pointStar g o x (s x) S.card _ = _
  rw [h, FormCoeff.gradingSign, gradingFactor, pow_add]
  have h1 := FormCoeff.starSign_mul_starSign_compl S
  rw [Finset.card_compl, Fintype.card_fin] at h1
  rw [← h1, Finset.card_compl, Fintype.card_fin]
  linear_combination (-((-1 : ℝ) ^ ((4 - S.card) * (4 - S.card + 1) / 2)) * FormCoeff.starSign S *
    FormCoeff.formCoeff (fun q => (s x q).compContinuousLinearMap L) Sᶜ) *
      FormCoeff.starSign_mul_self Sᶜ

/-- The harmonic families of forms on which the signature grading is `e`. -/
def gradedHarmonic (e : ℝ) : Submodule ℝ (∀ x : M, FormsAt 4 x) where
  carrier := {s | (∀ k, (fun x => s x k) ∈ harmonicForms g o k) ∧ signatureStar g o s = e • s}
  add_mem' := fun hs ht => ⟨fun k => add_mem (hs.1 k) (ht.1 k),
    by rw [map_add, hs.2, ht.2, smul_add]⟩
  zero_mem' := ⟨fun k => zero_mem _, by rw [map_zero, smul_zero]⟩
  smul_mem' := fun r _ hs => ⟨fun k => Submodule.smul_mem _ r (hs.1 k),
    by rw [map_smul, hs.2, smul_comm]⟩

/-- The harmonic two-forms on which the star is `e`. -/
def starEigenHarmonic (e : ℝ) :
    Submodule ℝ ((x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
  harmonicForms g o 2 ⊓ LinearMap.ker (hodgeStar g o (k := 2) 2 - e • LinearMap.id)

variable {g o}

/-- Membership in the eigenspace of the star. -/
theorem mem_starEigenHarmonic_iff {e : ℝ}
    {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} :
    η ∈ starEigenHarmonic g o e ↔ η ∈ harmonicForms g o 2 ∧ hodgeStar g o 2 η = e • η :=
  and_congr_right fun _ => sub_eq_zero

/-- The star of a harmonic form is harmonic. -/
theorem hodgeStar_mem_harmonicForms {k l : ℕ} (h : l + k = 4)
    {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin k]→L[ℝ] ℝ} (hη : η ∈ harmonicForms g o k) :
    hodgeStar g o l η ∈ harmonicForms g o l := by
  have hk : 4 - l = k := by omega
  have hl : 4 - k = l := by omega
  refine ⟨hη.1.hodgeStar l, ?_, ?_⟩
  · subst hl
    exact hη.2.2
  · subst hk
    rw [hodgeStar_hodgeStar h, extDeriv_smul, hη.2.1, smul_zero]

variable (g o) in
/-- The family with given components of degree zero, one and two on which the grading is `e`. -/
def gradedFamily (e : ℝ) (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 0]→L[ℝ] ℝ)
    (b : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ)
    (c : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) : FormsAt 4 x
  | 0 => a x
  | 1 => b x
  | 2 => c x
  | 3 => -e • hodgeStar g o 3 b x
  | 4 => -e • hodgeStar g o 4 a x
  | _ + 5 => 0

/-- The family is harmonic and graded. -/
theorem gradedFamily_mem {e : ℝ} (he : e * e = 1)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 0]→L[ℝ] ℝ} (ha : a ∈ harmonicForms g o 0)
    {b : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (hb : b ∈ harmonicForms g o 1)
    {c : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hc : c ∈ starEigenHarmonic g o e) :
    gradedFamily g o e a b c ∈ gradedHarmonic g o e := by
  obtain ⟨hc, hcs⟩ := mem_starEigenHarmonic_iff.1 hc
  refine ⟨fun k => ?_, funext fun x => funext fun q => ?_⟩
  · match k with
    | 0 => exact ha
    | 1 => exact hb
    | 2 => exact hc
    | 3 => exact Submodule.smul_mem _ (-e) (hodgeStar_mem_harmonicForms (l := 3) (by norm_num) hb)
    | 4 => exact Submodule.smul_mem _ (-e) (hodgeStar_mem_harmonicForms (l := 4) (by norm_num) ha)
    | k + 5 => exact zero_mem _
  · refine congrFun (?_ : (fun y => signatureStar g o (gradedFamily g o e a b c) y q) =
      e • fun y => gradedFamily g o e a b c y q) x
    rw [signatureStar_apply]
    match q with
    | 0 =>
      show gradingFactor 0 • hodgeStar g o 0 (-e • hodgeStar g o 4 a) = e • a
      rw [map_smul, hodgeStar_hodgeStar (k := 0) (l := 4) (by norm_num) a, smul_smul, smul_smul]
      congr 1
      norm_num [gradingFactor]
    | 1 =>
      show gradingFactor 1 • hodgeStar g o 1 (-e • hodgeStar g o 3 b) = e • b
      rw [map_smul, hodgeStar_hodgeStar (k := 1) (l := 3) (by norm_num) b, smul_smul, smul_smul]
      congr 1
      norm_num [gradingFactor]
    | 2 =>
      show gradingFactor 2 • hodgeStar g o 2 c = e • c
      rw [hcs, smul_smul]
      congr 1
      norm_num [gradingFactor]
    | 3 =>
      show gradingFactor 3 • hodgeStar g o 3 b = e • (-e • hodgeStar g o 3 b)
      rw [smul_smul]
      congr 1
      rw [mul_neg, he]
      norm_num [gradingFactor]
    | 4 =>
      show gradingFactor 4 • hodgeStar g o 4 a = e • (-e • hodgeStar g o 4 a)
      rw [smul_smul]
      congr 1
      rw [mul_neg, he]
      norm_num [gradingFactor]
    | q + 5 =>
      rw [hodgeStar_eq_zero_of_ne (by omega), smul_zero]
      exact (smul_zero e).symm

variable (g o) in
/-- A graded harmonic family is its components of degree zero, one and two. -/
def gradedHarmonicEquiv {e : ℝ} (he : e * e = 1) :
    gradedHarmonic g o e ≃ₗ[ℝ]
      (harmonicForms g o 0 × harmonicForms g o 1) × starEigenHarmonic g o e where
  toFun s := ((⟨_, s.2.1 0⟩, ⟨_, s.2.1 1⟩), ⟨_, mem_starEigenHarmonic_iff.2 ⟨s.2.1 2, by
    have h := congrArg (fun t : ∀ x : M, FormsAt 4 x => fun x => t x 2) s.2.2
    simp only [signatureStar_apply] at h
    rw [show gradingFactor 2 = 1 by norm_num [gradingFactor], one_smul] at h
    exact h⟩⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨_, gradedFamily_mem he p.1.1.2 p.1.2.2 p.2.2⟩
  left_inv s := Subtype.ext <| funext fun x => funext fun q => by
    have hval : ∀ q, s.1 x q =
        (e * gradingFactor q) • hodgeStar g o q (fun y => s.1 y (4 - q)) x := fun q => by
      have h : gradingFactor q • hodgeStar g o q (fun y => s.1 y (4 - q)) x = e • s.1 x q :=
        congrFun (congrFun s.2.2 x) q
      rw [mul_smul, h, smul_smul, he, one_smul]
    match q with
    | 0 | 1 | 2 => rfl
    | 3 =>
      refine Eq.trans ?_ (hval 3).symm
      show -e • hodgeStar g o 3 (fun y => s.1 y 1) x = _
      congr 1
      norm_num [gradingFactor]
    | 4 =>
      refine Eq.trans ?_ (hval 4).symm
      show -e • hodgeStar g o 4 (fun y => s.1 y 0) x = _
      congr 1
      norm_num [gradingFactor]
    | q + 5 =>
      exact (congrFun (eq_zero_of_lt (by omega) fun y => s.1 y (q + 5)) x).symm
  right_inv _ := rfl

/-- A graded harmonic family has smooth components. -/
theorem isSmoothForm_of_mem_gradedHarmonic {e : ℝ} {s : ∀ x : M, FormsAt 4 x}
    (hs : s ∈ gradedHarmonic g o e) (k : ℕ) : IsSmoothForm (𝓡 4) fun x => s x k :=
  (hs.1 k).1

variable [T2Space M] [CompactSpace M]

variable (g o) in
/-- **The graded harmonic families have finite dimension.** -/
theorem finiteDimensional_gradedHarmonic {e : ℝ} (he : e * e = 1) :
    FiniteDimensional ℝ (gradedHarmonic g o e) :=
  have := finiteDimensional_harmonicForms g o 0
  have := finiteDimensional_harmonicForms g o 1
  have := finiteDimensional_harmonicForms g o 2
  have : FiniteDimensional ℝ (starEigenHarmonic g o e) :=
    Submodule.finiteDimensional_of_le inf_le_left
  (gradedHarmonicEquiv g o he).symm.finiteDimensional

/-- **The graded harmonic families are the graded kernel of `d + δ`.** -/
theorem mem_gradedHarmonic_iff_totalOperator {e : ℝ} (s : (formCharts g o).sections) :
    s.1 ∈ gradedHarmonic g o e ↔
      totalOperator g o s = 0 ∧ signatureStar g o s.1 = e • s.1 := by
  refine ⟨fun h => ⟨Subtype.ext <| funext fun x => funext fun q => ?_, h.2⟩,
    fun h => ⟨mem_harmonicForms_of_totalOperator_eq_zero h.1, h.2⟩⟩
  show totalD s.1 x q + codiff g o q (fun y => s.1 y (q + 1)) x = 0
  rw [congrFun (codiff_eq_zero_of_mem_harmonicForms (h.1 (q + 1))) x, Pi.zero_apply, add_zero]
  match q with
  | 0 => rfl
  | q + 1 => exact congrFun (h.1 q).2.1 x

variable (g o) in
/-- **The difference of the dimensions of the graded harmonic families is the signature.** -/
theorem finrank_gradedHarmonic_sub_finrank :
    (finrank ℝ (gradedHarmonic g o 1) : ℤ) - finrank ℝ (gradedHarmonic g o (-1)) =
      signature 1 o := by
  have := finiteDimensional_harmonicForms g o 0
  have := finiteDimensional_harmonicForms g o 1
  have := finiteDimensional_harmonicForms g o 2
  have hfin : ∀ e, FiniteDimensional ℝ (starEigenHarmonic g o e) := fun e =>
    Submodule.finiteDimensional_of_le inf_le_left
  have := hfin 1
  have := hfin (-1)
  have hpos : starEigenHarmonic g o 1 = closedSelfDualForms g o := by
    ext η
    rw [mem_starEigenHarmonic_iff, one_smul, mem_closedSelfDualForms_iff]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.1⟩, fun h => ⟨closedSelfDualForms_le_harmonicForms g o
      ((mem_closedSelfDualForms_iff g o).2 h), h.2.1⟩⟩
  have hneg : starEigenHarmonic g o (-1) = closedAntiSelfDualForms g o := by
    ext η
    rw [mem_starEigenHarmonic_iff, neg_one_smul, mem_closedAntiSelfDualForms_iff]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.1⟩, fun h => ⟨closedAntiSelfDualForms_le_harmonicForms g o
      ((mem_closedAntiSelfDualForms_iff g o).2 h), h.2.1⟩⟩
  rw [signature_eq_finrank_closedSelfDualForms_sub g o, ← hpos, ← hneg,
    (gradedHarmonicEquiv g o (e := 1) (one_mul 1)).finrank_eq,
    (gradedHarmonicEquiv g o (e := -1) (by norm_num)).finrank_eq, finrank_prod (R := ℝ),
    finrank_prod (R := ℝ) (M := harmonicForms g o 0 × harmonicForms g o 1)]
  push_cast
  ring

end Manifold

end
