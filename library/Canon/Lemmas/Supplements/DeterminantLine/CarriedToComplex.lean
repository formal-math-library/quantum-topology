/-
Borders carried to a complex framing, by the orientations of determinant lines.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.Supplements.DeterminantLine.ComplexFraming

/-!
# Orientations carried to the complex one

A border is carried along a path of linear maps to a complex framing exactly if the orientation that
it induces on the first determinant line is carried to the complex orientation of the last one.

## Main result

* `Supplements.DeterminantLine.isCarriedToComplex_iff_exists_ray`
-/

open FarFloer.Taubes (IsCarriedToComplex)
open Module (Ray)
open Set SingularInstanton

namespace Supplements.DeterminantLine

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : ℝ → U → T} {J : U → U}
  {JT : T →ₗ[ℝ] T} {I : U0 →ₗ[ℝ] U0} {K : T0 →ₗ[ℝ] T0}

/-- **Borders carried to a complex framing** along the path `D t`, `0 ≤ t ≤ 1`, are the framings of
`D 0` for which there are orientations `o t` of the determinant lines of the maps `D t`, continuous
in `t`, such that the framing induces `o 0` and `o 1` is the orientation by the complex
structure. -/
theorem isCarriedToComplex_iff_exists_ray (hJ : ∀ u : U0, J u = I u) (hJT : ∀ x : T0, JT x = K x)
    (hI : ∀ u, I (I u) = -u) (hK : ∀ x, K (K x) = -x) (hcomm : ∀ u ∈ U0, D 1 (J u) = JT (D 1 u))
    {c : Border U T} (hc : c.IsComplexFraming (D 1) J JT U0 T0 Q0) (b : Border U T) :
    IsCarriedToComplex D J JT U0 T0 Q0 b ↔ b.IsFraming (D 0) U0 T0 Q0 ∧
      ∃ (hD : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
        (o : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), Ray ℝ (Line (hD t ht) T0)),
        IsContinuousOrientation Q0 o ∧ IsInducedBy b (o 0 (by simp)) ∧
          IsComplexOrientation I K (o 1 (by simp)) := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨h₀, -, hD, o, ho, ho₀, ho₁⟩ := (transportSign_iff_exists_ray 1).1 h
    rw [one_smul] at ho₁
    exact ⟨h₀, hD, o, ho, ho₀,
      (isInducedBy_iff_isComplexOrientation hJ hJT hI hK (fun x => hJT x) hcomm hc _).1 ho₁⟩
  · rintro ⟨h₀, hD, o, ho, ho₀, ho₁⟩
    obtain ⟨-, -, -, -, -, -, -, hc'⟩ := id hc
    refine ⟨c, hc, (transportSign_iff_exists_ray 1).2 ⟨h₀, hc', hD, o, ho, ho₀, ?_⟩⟩
    rw [one_smul]
    exact (isInducedBy_iff_isComplexOrientation hJ hJT hI hK (fun x => hJT x) hcomm hc _).2 ho₁

end Supplements.DeterminantLine
