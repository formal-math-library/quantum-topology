import Canon.Lemmas.GromovWitten.Proofs.CoverContribution
import Canon.Lemmas.FurtherNotions.StableMap.Line
import Canon.Lemmas.StatementNotions.GromovWitten.DegreeOneMaps

/-!
# The invariant of genus zero and degree one

The stable maps of genus zero and degree one to the line are the isomorphisms onto it, and each
family of them is trivial.  So the moduli stack is a point, the bundle `R¹π_* f^* O(-1)` has rank
zero, and the integral of its Euler class is the number of these maps.

## Main results

* `StatementNotions.GromovWitten.isStableMap_zero_one_iff`: the stable maps of genus zero and degree
  one.
* `StatementNotions.GromovWitten.conifoldInvariant_eq_sum_stableMaps`: the invariant is their number.
-/

open CategoryTheory AlgebraicGeometry FurtherNotions.StableMap

namespace StatementNotions.GromovWitten

/-- The stable maps of genus zero and degree one are the isomorphisms onto the line. -/
theorem isStableMap_zero_one_iff {C : Scheme.{0}} {φ : C ⟶ (projectiveLine ℂ).left} :
    IsStableMap φ 0 1 ↔ IsIso φ :=
  have := projectiveLine.isSmoothProjectiveCurve_hom ℂ
  ⟨IsStableMap.isIso, fun _ => ⟨inferInstance, connectedSpace_of_isIso φ, hasAxesChart_of_isIso φ,
    finrank_cohomology_of_isIso φ, fun η _ => congrFun (Scheme.Hom.finrank_eq_one_of_isIso φ) η,
    finite_automorphisms_of_mono φ⟩⟩

/-- **The invariant of genus zero and degree one is the number of stable maps**: if each such map
is isomorphic to exactly one of the maps `φ i`, the invariant is the sum of `1 / |Aut (φ i)|`. -/
theorem conifoldInvariant_eq_sum_stableMaps {ι : Type} [Fintype ι] {C : ι → Scheme.{0}}
    (φ : ∀ i, C i ⟶ (projectiveLine ℂ).left) (hφ : ∀ i, IsStableMap (φ i) 0 1)
    (h : ∀ {D : Scheme.{0}} (ψ : D ⟶ (projectiveLine ℂ).left), IsStableMap ψ 0 1 →
      ∃! i, ∃ e : C i ≅ D, e.hom ≫ ψ = φ i) :
    conifoldInvariant 0 1 = ∑ i, 1 / (Nat.card {e : C i ≅ C i // e.hom ≫ φ i = φ i} : ℚ) := by
  obtain ⟨i₀, -, hi₀⟩ := h (𝟙 _) (isStableMap_zero_one_iff.2 inferInstance)
  have hi (i) : i = i₀ := have := (hφ i).isIso
    hi₀ i ⟨asIso (φ i), Category.comp_id _⟩
  have := (hφ i₀).isIso
  have hc : Nat.card {e : C i₀ ≅ C i₀ // e.hom ≫ φ i₀ = φ i₀} = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (Iso.ext
      ((cancel_mono (φ i₀)).1 (a.2.trans b.2.symm)))⟩, ⟨Iso.refl _, Category.id_comp _⟩⟩
  rw [conifoldInvariant_eq_one_div one_pos, Nat.cast_one, one_pow,
    Fintype.sum_eq_single i₀ fun i h => (h (hi i)).elim, hc, Nat.cast_one]

end StatementNotions.GromovWitten
