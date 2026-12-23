/-
Consequences of the naturality laws of a system of fields.
-/
import Canon.BlobComplex.Fields

/-!
# Naturality of boundary values and of product fields

An isotopy relative to the boundary keeps the boundary value of every field, so extended isotopy
never changes it, and a product field is unchanged when the interval is reversed.

## Main results

* `QuantisationTheory.BlobFields.bd_map_of_isIsotopicRelBoundary`
* `QuantisationTheory.BlobFields.bd_eq_of_extendedIsotopic`
* `QuantisationTheory.BlobFields.map_prod_symm`
-/

noncomputable section

namespace QuantisationTheory.BlobFields

open BlobComplex

variable {n k : ℕ} (S : SystemOfFields n)

/-- A homeomorphism isotopic to the identity relative to the boundary keeps boundary values. -/
theorem bd_map_of_isIsotopicRelBoundary {M : Manifold (k + 1)} {e : M ≃ₜ M}
    (h : IsIsotopicRelBoundary e) (x : S.Field M) : S.bd (S.map e x) = S.bd x := by
  obtain ⟨H, -, -, h1, hb⟩ := h
  rw [S.bd_map, show Manifold.boundaryMap e = Homeomorph.refl _ from
    Homeomorph.ext fun p => Subtype.ext ((h1 p.1).symm.trans (hb 1 p))]
  exact S.map_refl _ _

/-- Extended isotopy keeps boundary values. -/
theorem bd_eq_of_extendedIsotopic {M : Manifold (k + 1)} {x y : S.Field M}
    (h : S.ExtendedIsotopic x y) : S.bd x = S.bd y := by
  induction h with
  | rel a b hab => exact hab.1
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- A product field is unchanged when the interval is reversed. -/
theorem map_prod_symm (Y : Manifold k) (hk : k < n) (c : S.Field Y) :
    let f : Y.prodInterval ≃ₜ Y.prodInterval :=
      (Homeomorph.refl Y).prodCongr unitInterval.symmHomeomorph
    S.map f (S.prod Y hk c) = S.prod Y hk c := by
  intro f
  exact (S.map_prod hk (Homeomorph.refl Y) f (fun _ => rfl) c).trans
    (congrArg (S.prod Y hk) (S.map_refl Y c))

end QuantisationTheory.BlobFields
