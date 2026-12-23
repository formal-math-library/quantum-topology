/-
The two geometric bases of the stated skein algebra of the bigon as bases of the module.
-/
import Canon.Lemmas.Skein.BigonModuleBasis
import Canon.Lemmas.Skein.BigonIso

/-!
# The geometric bases of the bigon are bases

The isomorphism of the stated skein algebra of the bigon with `O_{q²}(SL(2))` and the coproduct
both exist, so the conditional results of `Canon.Lemmas.Skein.BigonModuleBasis` apply: for both
height orders the diagrams of parallel arcs with sorted states form a basis.

## Main results

* `StandardForms.BigonBases.linearIndependent_basisDiagram`: the family is linearly independent,
  so in particular injective.
* `StandardForms.BigonBases.span_range_basisDiagram`: it spans.
* `StandardForms.BigonBases.range_basisDiagram_one`,
  `StandardForms.BigonBases.range_basisDiagram_neg_one`: its members are the canonical basis,
  and the positively ordered one.
* `StandardForms.BigonBases.exists_basis_positiveBasis`,
  `StandardForms.BigonBases.exists_basis_canonicalBasis`: both are bases of the module.
-/

open scoped Manifold TensorProduct
open Set Skein Skein.Bigon

noncomputable section

namespace StandardForms.BigonBases

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The members of the family with the height order `1` are the canonical basis. -/
theorem range_basisDiagram_one : range (basisDiagram R r 1) = canonicalBasis R r :=
  ((canonicalBasis_eq_image R r).trans (basis_eq_range_basisDiagram R r 1)).symm

/-- The members of the family with the height order `-1` are the positively ordered basis. -/
theorem range_basisDiagram_neg_one : range (basisDiagram R r (-1)) = positiveBasis R r :=
  (basis_eq_range_basisDiagram R r (-1)).symm

/-- The sorted diagrams of parallel arcs are linearly independent, for both height orders. -/
theorem linearIndependent_basisDiagram (ε : ℤˣ) :
    LinearIndependent R (basisDiagram R r ε) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_oqSL2 R r
  obtain ⟨Δ, hΔ⟩ := exists_isCoproduct R r
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact linearIndependent_basisDiagram_one R r φ hφ
  · obtain ⟨u, hu⟩ := exists_basisDiagram_neg_one_eq_smul R r φ hφ Δ hΔ
    rw [show basisDiagram R r (-1) = u • basisDiagram R r 1 from funext hu]
    exact (linearIndependent_basisDiagram_one R r φ hφ).units_smul u

/-- The sorted diagrams of parallel arcs span, for both height orders. -/
theorem span_range_basisDiagram (ε : ℤˣ) :
    Submodule.span R (range (basisDiagram R r ε)) = ⊤ := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_oqSL2 R r
  obtain ⟨Δ, hΔ⟩ := exists_isCoproduct R r
  rw [← basis_eq_range_basisDiagram]
  exact span_basis_eq_top R r φ hφ Δ hΔ ε

/-- The sorted diagrams form a basis, indexed by themselves, for both height orders. -/
theorem exists_basis_range (ε : ℤˣ) :
    ∃ b : Module.Basis (range (basisDiagram R r ε)) R (StatedSkein orientation R r),
      ∀ x, b x = x.1 :=
  have h : Submodule.span R (range fun x : range (basisDiagram R r ε) => x.1) = ⊤ :=
    (congrArg (Submodule.span R) Subtype.range_coe).trans (span_range_basisDiagram R r ε)
  ⟨.mk (linearIndependent_basisDiagram R r ε).linearIndepOn_id h.ge,
    fun x => Module.Basis.mk_apply _ _ x⟩

/-- **The positively ordered basis is a basis** of the stated skein algebra of the bigon. -/
theorem exists_basis_positiveBasis :
    ∃ b : Module.Basis (positiveBasis R r) R (StatedSkein orientation R r), ∀ x, b x = x.1 := by
  rw [← range_basisDiagram_neg_one]
  exact exists_basis_range R r (-1)

/-- **The canonical basis is a basis** of the stated skein algebra of the bigon. -/
theorem exists_basis_canonicalBasis :
    ∃ b : Module.Basis (canonicalBasis R r) R (StatedSkein orientation R r), ∀ x, b x = x.1 := by
  rw [← range_basisDiagram_one]
  exact exists_basis_range R r 1

end StandardForms.BigonBases
