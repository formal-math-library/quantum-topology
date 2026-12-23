import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.Hecke.RootLifts
import Canon.Lemmas.MainEquivalence.VacuumCharacter.FreeCoproducts
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt

/-!
# Coefficients at square roots over polynomial rings

Over a polynomial ring with coefficients in an algebraically closed field, any two square roots of
the line at a bundle are isomorphic. So the coefficients of half-twisted crystals at a bundle that
is changed by a loop do not depend on the root.

## Main results

* `SatakeTheory.MainEquivalence.RegluedRoot.nonempty_coefficient_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  HopfAlgebra SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))}
  {L : StackLine (bunStack X (hopfGroup k H))} {C : DiscCover X} {P : OffPoint (hopfGroup k H) C}
  {A : CommAlgCat.{u} k} {f : P.algebra ⟶ A} {g : C.meet.obj (.op A) ⟶ hopfGroup k H}
  [Algebra.Smooth k P.algebra] (c c' : RegluedRoot L P f g)
  [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)]
  [Algebra.Smooth k ((squareRootGerbe L).p.obj c'.point)]

/-- **The coefficient does not depend on the square root** over a polynomial ring. -/
theorem RegluedRoot.nonempty_coefficient_iso {K τ : Type*} [Field K] [IsAlgClosed K]
    (e : A ≃+* MvPolynomial τ K) (ψ : A) : Nonempty (c.coefficient ψ ≅ c'.coefficient ψ) := by
  let i : A ≅ (squareRootGerbe L).p.obj c.point := @asIso _ _ _ _ c.hom.map c.isIso
  let i' : A ≅ (squareRootGerbe L).p.obj c'.point := @asIso _ _ _ _ c'.hom.map c'.isIso
  let m : c.glueing.toBun ⟶ (squareRootGerbeProj L).obj c'.point :=
    c.glueing.hom c'.glueing (𝟙 _) ≫ c'.hom
  have hm : m.map = i'.hom := Category.id_comp i'.hom
  obtain ⟨n, ⟨hn, -⟩, -⟩ := ClassicalPrestack.existsUnique_comp_eq
    (X := bunStack X (hopfGroup k H)) c.hom m (i.inv ≫ i'.hom)
      (hm.trans (Iso.hom_inv_id_assoc i i'.hom).symm)
  obtain ⟨t, ht⟩ := exists_squareRootHom (L := L) (P := c.point) (Q := c'.point) n
    ((CommAlgCat.algEquivOfIso i).symm.toRingEquiv.trans e)
    ((CommAlgCat.algEquivOfIso i').symm.toRingEquiv.trans e)
  have hti : (squareRootGerbe L).p.map t = i.inv ≫ i'.hom :=
    (congrArg (bunStack X (hopfGroup k H)).p.map ht).trans hn
  have hfree : BunUnipotent.IsFreeExtension ((squareRootGerbe L).p.map t)
      (Fin.elim0 : Fin 0 → (squareRootGerbe L).p.obj c'.point) := fun B g y ↦ by
    rw [hti]
    exact ⟨i'.inv ≫ i.hom ≫ g, ⟨by simp, fun t ↦ t.elim0⟩, fun r hr ↦ by simp [← hr.1]⟩
  obtain ⟨j⟩ := hfree.nonempty_coefficient_iso t (f ≫ i.hom).hom (i.hom ψ)
  have hf : ((squareRootGerbe L).p.map t).hom.comp (f ≫ i.hom).hom = (f ≫ i'.hom).hom := by
    rw [hti]
    exact congrArg CommAlgCat.Hom.hom (show (f ≫ i.hom) ≫ i.inv ≫ i'.hom = f ≫ i'.hom by simp)
  have hψ : (squareRootGerbe L).p.map t (i.hom ψ) = i'.hom ψ := by
    rw [hti]
    exact congrArg (fun φ : A ⟶ _ ↦ φ ψ) (Iso.hom_inv_id_assoc i i'.hom)
  rw [hf, hψ] at j
  exact ⟨Functor.isoWhiskerLeft (ofHalfTwisted L) j⟩

end SatakeTheory.MainEquivalence
