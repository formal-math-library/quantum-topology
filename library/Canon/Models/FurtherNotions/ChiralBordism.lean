/-
A closed bordism that is not equivalent to itself with the opposite orientation.
-/
import Canon.Lemmas.FurtherTheory.DijkgraafWitten.LensBordism
import Canon.Manifold.LinkingForm.Sanity

/-!
# A chiral closed bordism

The lens space `L(4, 1)` has no diffeomorphism that reverses its orientation: such a diffeomorphism
would carry a class of order four in the first homology group, whose linking number with itself is
`1/4`, to a class whose linking number with itself is `-1/4`, and both classes of order four have
the linking number `1/4`.

So the diffeomorphisms in the equivalence of bordisms cannot be arbitrary: the lens space and the
lens space with the opposite orientation are the same manifold and not equivalent as bordisms from
the empty surface to itself.

## Main results

* `FurtherTheory.LensFourOne.not_preserves_neg`: no diffeomorphism of the lens space reverses the
  orientation.
* `BordismB.exists_diffeomorph_not_equiv`: diffeomorphic bordisms that are not equivalent.
-/

open CategoryTheory AlgebraicTopology Manifold3 Manifold.LinkingFormSanity
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

namespace FurtherTheory.LensFourOne

/-- **The lens space `L(4, 1)` is chiral**: it has no diffeomorphism that reverses its
orientation. -/
theorem not_preserves_neg (ψ : Lens ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Lens) :
    ¬ (SphereQuotient.orientation Quaternion.quarterSubgroup).Preserves
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) ψ := by
  intro hψ
  obtain ⟨g, hg, h⟩ := exists_isLinkingValue_lens
  have h1 := isLinkingValue_map_diffeomorph ψ hψ g g _ h
  set f := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨ψ, ψ.continuous⟩)
  have hψ' : IsIso (TopCat.ofHom (⟨ψ, ψ.continuous⟩ : C(Lens, Lens))) :=
    inferInstanceAs (IsIso (TopCat.isoOfHomeo (X := TopCat.of Lens) (Y := TopCat.of Lens)
      ψ.toHomeomorph).hom)
  have hiso : IsIso f := inferInstance
  have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 inferInstance
  have hg' : 2 • f.hom g ≠ 0 := by
    rw [← map_nsmul]
    exact fun h0 => hg (hinj (h0.trans (map_zero _).symm))
  have h2 := isLinkingValue_neg _ _ _ _ ((isLinkingValue_lens_iff _ hg' _).2 rfl)
  have h3 := isLinkingValue_unique _ _ _ _ _ h1 h2
  refine AddCircle.nsmul_coe_inv_four_ne_zero (k := 2) (by norm_num) (by norm_num) ?_
  rw [two_nsmul]
  nth_rewrite 1 [h3]
  exact neg_add_cancel _

end FurtherTheory.LensFourOne

namespace BordismB

open FurtherTheory.LensFourOne

/-- **Equivalence of bordisms is oriented.**  The lens space `L(4, 1)` with its two orientations
gives two bordisms from the empty surface to itself that are diffeomorphic and not equivalent. -/
theorem exists_diffeomorph_not_equiv :
    ∃ W W' : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2),
      Nonempty (W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) ∧ ¬ W.Equiv W' := by
  have := SphereQuotient.boundarylessManifold Quaternion.quarterSubgroup
  have : IsManifold (𝓡∂ (2 + 1)) ∞ (Manifold.OverHalfSpace 3 Lens) :=
    inferInstanceAs (IsManifold (𝓡∂ 3) ∞ (Manifold.OverHalfSpace 3 Lens))
  let o := SphereQuotient.orientation Quaternion.quarterSubgroup
  refine ⟨bordism, .ofClosed (Manifold.OverHalfSpace 3 Lens)
    (Manifold.OverHalfSpace.orientation 3 (-o)), ⟨Diffeomorph.refl _ _ _⟩, ?_⟩
  rintro ⟨ψ, hψ, -⟩
  let e := Manifold.OverHalfSpace.diffeomorph 3 Lens ∞
  let χ : Lens ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Lens := (e.trans ψ).trans e.symm
  refine not_preserves_neg χ ?_
  have h1 : o.Preserves (Manifold.OverHalfSpace.orientation 3 (-o)) (e.trans ψ) :=
    (Manifold.ModelChange.preserves_comp_equiv_symm_iff _ _
      ((e.trans ψ).mdifferentiable (by simp))).1 hψ
  exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _ (χ.mdifferentiable (by simp))).1 h1

end BordismB

end
