import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.UniqueMaps
import Canon.Lemmas.MainEquivalence.Zeros.DivisorDegree

/-!
# The number of zeros of a section

Let a section of a line on a family of curves have `m` zeros on all geometric fibres.  If over a
further base its zeros are a tuple of points, then this tuple has `m` members.

## Main result

* `MainEquivalence.SectionOfLine.HasDegree.card_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands

namespace MainEquivalence

/-- A section of degree `m` with zeros over an extension of the parameters has `m` of them. -/
theorem SectionOfLine.HasDegree.card_eq {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {S A : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {m : ℕ} (hs : s.HasDegree m) {f : S ⟶ A} [Nontrivial A] {κ : Type*} [Fintype κ]
    {x : κ → ((algSpec (.of k)).obj (op A) ⟶ X)}
    (h : (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros x) : Fintype.card κ = m := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
  obtain ⟨K, _, _, c, y, -⟩ := ((algSpec (.of k)).obj (op A)).exists_geometricPoint z
  obtain ⟨c, rfl⟩ : ∃ c', Spec.map c' = c := ⟨_, Spec.map_preimage c⟩
  let := c.hom.toAlgebra
  let T := (algSpec (.of k)).obj (op (.of k K))
  let y : T ⟶ (algSpec (.of k)).obj (op A) := y
  obtain ⟨x', hx'⟩ := hs.pullback f K y
  let L := (ℓ.pullback (X ◁ (algSpec (.of k)).map f.op)).pullback (X ◁ y)
  have := L.flat
  have := L.surjective
  have : IsIntegral T.left := inferInstanceAs (IsIntegral (Spec (.of K)))
  have e := (graphsIdeal_comp_equiv (Fintype.equivFin κ).symm fun i ↦ y ≫ x i).trans
    (Scheme.IdealSheafData.eq_of_comap_eq L.proj.left ((h.pullback y).trans hx'.symm))
  exact (length_le_of_graphsIdeal_eq e).antisymm (length_le_of_graphsIdeal_eq e.symm)

end MainEquivalence

end
