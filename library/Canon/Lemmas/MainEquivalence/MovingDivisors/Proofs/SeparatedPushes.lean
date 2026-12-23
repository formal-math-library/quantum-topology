import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ModificationPositions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushedMaps
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SeparatedModifications
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.UniqueMaps

/-!
# Bundles with a push are separated

Let `s` be a section of a line over a family with finitely many zeros. Two bundles for a closed
subgroup of an affine group whose pushes along `s` are the same bundle are isomorphic over a closed
part of the parameters.

## Main results

* `MainEquivalence.TypePush.SectionMap.faithful_pushPrestack`: maps of bundles with a push.
* `MainEquivalence.TypePush.SectionMap.exists_ideal_hom`: two bundles with a push are isomorphic
  over a closed part.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry LanglandsStatement
open LanglandsTheory.BunPicard (inducedFunctor)
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence

namespace MainEquivalence.TypePush.SectionMap

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X P M : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj P] [GrpObj M] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom]
  [Flat M.hom] [LocallyOfFinitePresentation M.hom] {c : Contraction P} {c' : Contraction M}
  {V V₀ : BunPoint X M} {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) {E₀ : BundlesOfType X π V₀} (j : P ⟶ hopfGroup k H) [IsMonHom j]
  [IsClosedImmersion j.left] {g : E₀.right.algebra ⟶ S}
  (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base) {m : ℕ}
  (hs : s.HasDegree m)

include j hg hs

/-- **Bundles with a push** have at most one map over each map of algebras. -/
theorem faithful_pushPrestack : (t.pushPrestack c E₀).p.Faithful where
  map_injective {a b n n'} h := by
    have := hs.faithful_modifications ((inducedFunctor X j).obj E₀.right) g
    let Q := s.modifications ((inducedFunctor X j).obj E₀.right) g
    have h' : Q.p.map ((r.pushedPairs j hg).map n) = Q.p.map ((r.pushedPairs j hg).map n') := h
    exact r.injective_map_pushedPairs j hg a b (Q.p.map_injective h')

/-- **Two bundles with a push** are isomorphic over a closed part. -/
theorem exists_ideal_hom [IsIso r.base] (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)
    {y z : (t.pushPrestack c E₀).obj} {B : CommAlgCat.{u} k} {φ : y.1.right.algebra ⟶ B}
    {ζ : z.1.right.algebra ⟶ B}
    (h : (r.base ≫ y.1.hom.map) ≫ φ = (r.base ≫ z.1.hom.map) ≫ ζ) :
    ∃ I : Ideal B, ∀ {w : (t.pushPrestack c E₀).obj} (n : z ⟶ w) (u : B ⟶ w.1.right.algebra),
      ζ ≫ u = n.1.right.map → ((∃ f : y ⟶ w, f.1.right.map = φ ≫ u) ↔ I ≤ RingHom.ker u.hom) := by
  let Θ := r.pushedPairs j hg
  let Q := s.modifications ((inducedFunctor X j).obj E₀.right) g
  obtain ⟨b, m', hm⟩ := Q.exists_lift (Θ.obj z) ζ
  obtain rfl : Q.p.obj b = B := @IsHomLift.codomain_eq _ _ _ _ Q.p _ _ _ _ ζ m' hm
  obtain rfl : ζ = Q.p.map m' :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ Q.p (Θ.obj z) b ζ m' hm
  obtain ⟨T, hT⟩ := hs.exists_finset_hom_of_base (a := Θ.obj y) (b := b) (i := φ)
    ((congrArg (· ≫ φ) (r.modificationBase_pushedPairs (j := j) hg y)).trans (h.trans
      ((congrArg (· ≫ _) (r.modificationBase_pushedPairs (j := j) hg z).symm).trans
        (modificationBase_comp m'))))
  refine ⟨Ideal.span {x : Q.p.obj b | x ∈ T}, fun {w} n u hu => ?_⟩
  obtain ⟨β, ⟨hβ, hβ'⟩, -⟩ := Q.existsUnique_factor m' (Θ.map n) u hu
  rw [Ideal.span_le]
  subst hβ
  refine Iff.trans ⟨fun ⟨f, hf⟩ => ⟨Θ.map f, hf⟩, fun ⟨f, hf⟩ => ?_⟩ (hT β)
  obtain ⟨f, rfl⟩ := (r.bijective_map_pushedPairs hc' hc hg hs y w).2 f
  exact ⟨f, hf⟩

end MainEquivalence.TypePush.SectionMap

end
