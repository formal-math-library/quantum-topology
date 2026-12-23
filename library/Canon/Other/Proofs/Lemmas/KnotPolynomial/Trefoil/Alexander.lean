import Canon.Other.Proofs.KnotPolynomial.Alexander
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.Curve
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.KnotGroup
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderTransport
import Canon.Other.Proofs.Lemmas.KnotPolynomial.FittingIdeal
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Trefoil.Group

/-!
# The Alexander polynomial of the trefoil

The Alexander polynomials of the trefoil curve are the unit multiples of `T² - T + 1`, whichever
base point and generator are used.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial Canon.KnotExample

namespace Canon

lemma span_invert_trefoilOrder :
    Ideal.span {invert trefoilOrder} = Ideal.span {trefoilOrder} := by
  refine Ideal.span_singleton_eq_span_singleton.2 ⟨(isUnit_T 2).unit, ?_⟩
  rw [IsUnit.unit_spec, trefoilOrder]
  simp only [map_add, map_sub, map_one, invert_T, add_mul, sub_mul, one_mul, ← T_add]
  norm_num [T_zero]
  abel

lemma eval_neg_one_trefoilOrder :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) trefoilOrder = 3 := by
  simp [trefoilOrder, eval₂_T]

lemma not_isUnit_trefoilOrder : ¬ IsUnit trefoilOrder := fun h => by
  have := h.map (eval₂ (RingHom.id ℤ) (-1 : ℤˣ))
  rw [eval_neg_one_trefoilOrder, Int.isUnit_iff] at this
  omega

theorem isAlexanderPolynomial_trefoilKnot_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ⟨trefoilKnot, trefoilKnot_isKnot⟩ Δ ↔ Associated Δ trefoilOrder := by
  have hgroup : ∀ x : ↥(trefoilKnot.sphereImage)ᶜ,
      Nonempty (knotGroup trefoilKnot.sphereImage x ≃* LinkDiagram.trefoil.WirtingerGroup) :=
    LinkDiagram.Represents.nonempty_wirtingerGroup_mulEquiv
      ⟨trefoilKnot, Link.isIsotopic_refl _, trefoil_isProjectionOf⟩
  constructor
  · rintro ⟨x, t, ht, hord⟩
    obtain ⟨e⟩ := hgroup x
    obtain ⟨t₀, hfit, -, φ, hφ⟩ := LinkDiagram.fittingIdeal_of_trefoilGroup e
    exact Ideal.span_singleton_eq_span_singleton.1 (hord.span_eq (isModuleOrder_of_fittingIdeal_eq
      (AlexanderModule.fittingIdeal_eq_of_generator hφ hfit span_invert_trefoilOrder ht)))
  · intro h
    let x : ↥(trefoilKnot.sphereImage)ᶜ :=
      ⟨SphereThree.northPole, Link.northPole_notMem_sphereImage trefoilKnot⟩
    obtain ⟨e⟩ := hgroup x
    obtain ⟨t, hfit, hgen, -⟩ := LinkDiagram.fittingIdeal_of_trefoilGroup e
    exact ⟨x, t, hgen, isModuleOrder_of_fittingIdeal_eq
      (hfit.trans (Ideal.span_singleton_eq_span_singleton.2 h).symm)⟩

end Canon
