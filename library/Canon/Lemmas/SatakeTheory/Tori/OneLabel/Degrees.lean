import Canon.Lemmas.LanglandsStatement.RankOne.BidegreePieces
import Canon.Lemmas.SatakeTheory.Tori.BundleCoordinates

/-!
# The degrees of a bundle along characters

A character of a group sends a bundle on `X_R` to a line bundle, which may have one degree on the
fibres.  On a curve every bundle has such degrees along finitely many characters on the parts of a
finite decomposition of the spectrum into clopens.

## Main definitions

* `SatakeTheory.Tori.HasDegrees χ d P`: the bundle `P` has the degrees `d` along the characters `χ`.

## Main results

* `SatakeTheory.Tori.HasDegrees.of_hom`, `SatakeTheory.Tori.HasDegrees.eq`: degrees pass to inverse
  images and are unique over a non-zero algebra.
* `SatakeTheory.Tori.exists_degrees_cover`: every bundle has degrees on clopen parts.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsStatement.RankOne

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {ι : Type*}

/-- The lines of a bundle along characters have these degrees on the fibres. -/
def HasDegrees (χ : ι → (AddMonoidAlgebra k ℤ →ₐc[k] H)) (d : ι → ℤ)
    (P : BunPoint X (hopfGroup k H)) : Prop :=
  ∀ i, HasFibreDegree (X := X)
    (S := (algSpec (CommRingCat.of k)).obj (op ((bunCharacter X (χ i)).obj P).base))
    ((bunCharacter X (χ i)).obj P).fiber.of.obj (d i)

variable {χ : ι → (AddMonoidAlgebra k ℤ →ₐc[k] H)} {d d' : ι → ℤ} {P Q : BunPoint X (hopfGroup k H)}

/-- The degrees of a bundle are those of its inverse images. -/
theorem HasDegrees.of_hom (m : P ⟶ Q) (h : HasDegrees χ d P) : HasDegrees χ d Q := fun i =>
  hasFibreDegree_of_hom ((bunCharacter X (χ i)).map m) (h i)

/-- A bundle over a non-zero algebra has at most one family of degrees. -/
theorem HasDegrees.eq (hP : Nontrivial P.algebra) (h : HasDegrees χ d P)
    (h' : HasDegrees χ d' P) : d = d' := funext fun i =>
  have : Nontrivial ((bunStack X (hopfGroup k H)).p.obj P) := hP
  have : Nontrivial ((bunCharacter X (χ i)).obj P).base :=
    (CommAlgCat.algEquivOfIso (eqToIso ((bunCharacter X (χ i)).w_obj P))).surjective.nontrivial
  eq_of_hasFibreDegree (h i) (h' i)

/-- **On a curve a bundle has degrees along finitely many characters** on the parts of a finite
decomposition of the spectrum into clopens. -/
theorem exists_degrees_cover [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {r : ℕ}
    (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H)) (P : BunPoint X (hopfGroup k H)) :
    ∃ (n : ℕ) (e : Fin n → P.algebra), CompleteOrthogonalIdempotents e ∧
      ∀ (l : Fin n) (Q : BunPoint X (hopfGroup k H)) (m : P ⟶ Q),
        (BunPoint.Hom.map m).hom (e l) = 1 → ∃ d, HasDegrees χ d Q := by
  induction r with
  | zero =>
    refine ⟨1, fun _ => 1, CompleteOrthogonalIdempotents.unique_iff.2 rfl, fun _ _ _ _ =>
      ⟨0, fun i => i.elim0⟩⟩
  | succ r ih =>
    obtain ⟨n, e, he, hd⟩ := ih fun i => χ i.succ
    obtain ⟨n', e', he', hd'⟩ := exists_degree_cover ((bunCharacter X (χ 0)).obj P)
    let t := CommAlgCat.algEquivOfIso (eqToIso ((bunCharacter X (χ 0)).w_obj P))
    have hc := (CompleteOrthogonalIdempotents.equiv finProdFinEquiv.symm).2
      (he.mul_prod (he'.map t.toRingEquiv.toRingHom))
    refine ⟨_, _, hc, fun l Q m hl => ?_⟩
    obtain ⟨d, h⟩ := hd _ Q m (IsIdempotentElem.map_eq_one_of_map_mul_eq_one
      (BunPoint.Hom.map m).hom (he.idem _) hl)
    obtain ⟨d', z, ⟨ψ⟩⟩ := hd' _ ((bunCharacter X (χ 0)).obj Q) ((bunCharacter X (χ 0)).map m)
      (ClassicalPrestack.map_hom_eq_one (bunCharacter X (χ 0)) m _
        (IsIdempotentElem.map_eq_one_of_map_mul_eq_one (BunPoint.Hom.map m).hom
          ((he'.map t.toRingEquiv.toRingHom).idem _)
          ((congrArg (BunPoint.Hom.map m).hom (mul_comm _ _)).trans hl)))
    exact ⟨Fin.cons d' d, Fin.cases (hasFibreDegree_of_hom ψ z.fiber.property) h⟩

end SatakeTheory.Tori

end
