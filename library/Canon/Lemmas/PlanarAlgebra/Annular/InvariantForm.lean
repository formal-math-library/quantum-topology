/-
Invariant forms on the lowest weight modules of the annular Temperley-Lieb category.
-/
import Canon.Lemmas.Checks.AnnularTL.LowestWeightQuotient

/-!
# Invariant forms on lowest weight modules

An invariant form is one for which the action of the reflected diagram is adjoint to that of the
diagram, on all vectors.

## Main results

* `AnnularTL.Invariant.isInvariantForm_iff`
-/

namespace AnnularTL.Invariant

open Checks.LowestWeightQuotient

/-- **A form is invariant exactly when reflected diagrams act by adjoints** on all vectors. -/
theorem isInvariantForm_iff (inv : Invariant) (δ : ℝ)
    (B : ∀ x, inv.LowestWeightModule x →ₗ⋆[ℂ] inv.LowestWeightModule x →ₗ[ℂ] ℂ) :
    inv.IsInvariantForm δ B ↔ ∀ (x y : ShadedObj) (T : ShadedDiagram x y)
      (v : inv.LowestWeightModule x) (w : inv.LowestWeightModule y),
        B y (inv.act δ T v) w = B x v (inv.act δ ⟨T.1.adjoint, T.2.adjoint⟩ w) := by
  constructor
  · intro h x y T v w
    have key (D : ShadedDiagram inv.base x) : B y (inv.act δ T (inv.classOf D)) =
        B x (inv.classOf D) ∘ₗ inv.act δ ⟨T.1.adjoint, T.2.adjoint⟩ := ext_classOf fun D' => by
      simpa only [LinearMap.comp_apply, act_classOf, map_smul, LinearMap.map_smulₛₗ,
        LinearMap.smul_apply, smul_eq_mul, map_pow, Complex.conj_ofReal] using
        h x y T D D' _ _ rfl rfl
    obtain ⟨f, rfl⟩ := (inv.relations x).mkQ_surjective v
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
    | single D c =>
      have e : (inv.relations x).mkQ (Finsupp.single D c) = c • inv.classOf D := by
        rw [classOf, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        rfl
      rw [e, map_smul, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
        LinearMap.smul_apply, key, LinearMap.comp_apply]
  · intro h x y T D D' TD T'D' hTD hT'D'
    obtain rfl : TD = ⟨T.1.comp D.1, T.2.comp D.2⟩ := Subtype.ext hTD
    obtain rfl : T'D' = ⟨T.1.adjoint.comp D'.1, T.2.adjoint.comp D'.2⟩ := Subtype.ext hT'D'
    simpa only [act_classOf, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      map_pow, Complex.conj_ofReal] using h x y T (inv.classOf D) (inv.classOf D')

end AnnularTL.Invariant
