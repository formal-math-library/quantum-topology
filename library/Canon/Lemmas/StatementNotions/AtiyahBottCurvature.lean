/-
The curvature form of the prequantum line bundle on all tangent vectors.
-/
import Canon.Lemmas.Supplements.QuantumRep.AtiyahBottForm
import Canon.Lemmas.FurtherNotions.TangentCurves
import Canon.StatementNotions.AtiyahBottCurvature

/-!
# The curvature form of the prequantum line bundle on all tangent vectors

The condition that relates the curvature of the prequantum line bundle to the symplectic form of
Atiyah and Bott speaks of velocities of curves of representations.  As every tangent vector of the
moduli space is one, it is an equation of two-forms.

## Main result

* `StatementNotions.hasAtiyahBottCurvature_iff_form_apply`
-/

open FurtherTheory.Faithful FlatConnection Supplements QuantumRep.SUn
open scoped Manifold

namespace StatementNotions

variable {g n : ℕ} {d : ZMod n} [hg : Fact (2 ≤ g)] (Q : QuantumModuli g n d)

/-- The line bundle has the curvature `-√-1 c ω` exactly when its curvature form is `c ω` on all
tangent vectors. -/
theorem hasAtiyahBottCurvature_iff_form_apply {c : ℝ} : HasAtiyahBottCurvature Q c ↔
    ∀ (m : irreducibleModuli g n d) (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))),
      (prequantumCircleBundle Q).form m X Y = c * atiyahBottForm n d m X Y := by
  constructor
  · intro h m X Y
    obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
    have hL := (ModuliTangent.ofCocycle ρ).2
    obtain ⟨u, hu⟩ := hL.surjective X
    obtain ⟨v, hv⟩ := hL.surjective Y
    obtain ⟨γ, hγ, rfl, rfl⟩ := FurtherNotions.exists_velocityCocycle_eq ρ u
    obtain ⟨γ', hγ', h₀, rfl⟩ := FurtherNotions.exists_velocityCocycle_eq (γ 0) v
    rw [atiyahBottForm_eq, moduliForm_eq_atiyahBottPairing hg.out hL rfl hu hv, ← hu, ← hv,
      ← hL.mfderiv_eq γ hγ rfl, ← hL.mfderiv_eq γ' hγ' h₀]
    exact h γ γ' hγ hγ' h₀.symm
  · intro h γ γ' hγ hγ' h₀
    refine (h _ _ _).trans (congrArg (c * ·) ?_)
    rw [atiyahBottForm_eq]
    exact (moduliForm hg.out n d).2.2 γ γ' hγ hγ' h₀

end StatementNotions
