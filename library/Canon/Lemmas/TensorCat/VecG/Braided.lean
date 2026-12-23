/-
Graded vector spaces in the matrix model: the braiding of an abelian 3-cocycle.
-/
import Canon.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.Basic

/-!
# The braiding of `Vec_G^ω` given by an abelian 3-cocycle: entries

For an abelian group `G` and an abelian 3-cocycle `ζ = (ω, c)` with values in the units of
`k`, the braiding of `VecG k (toCocycle ζ)` (`TensorCat.VecG.braidedCategory`) exchanges the
two factors of a pair of basis vectors `(i, j)` and multiplies by `c (deg i) (deg j)`.

* `TensorCat.VecG.braiding_hom_eq`, `TensorCat.VecG.braiding_inv_eq`: the braiding and its
  inverse as monomial morphisms.
* `TensorCat.VecG.double_braiding_eq`: the double braiding multiplies the basis vector
  `(i, j)` by `c (deg i) (deg j) * c (deg j) (deg i)`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace groupCohomology

/-- The values of the underlying 3-cocycle. -/
theorem mulAbelianCocycles₃.toCocycle_apply {G A : Type*} [CommGroup G] [CommGroup A]
    (ζ : mulAbelianCocycles₃ G A) (a b c : G) :
    (mulAbelianCocycles₃.toCocycle ζ).1 a b c = ζ.1.1 a b c := rfl

/-- The underlying 3-cocycle of the trivial abelian 3-cocycle is trivial. -/
theorem mulAbelianCocycles₃.toCocycle_one {G A : Type*} [CommGroup G] [CommGroup A] :
    mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G A) = 1 := rfl

end groupCohomology

namespace TensorCat

namespace VecG

open groupCohomology

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G]
  {ζ : mulAbelianCocycles₃ G kˣ}

/-- The braiding as a monomial morphism. -/
theorem braiding_hom_eq (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (β_ X Y).hom = mono (Equiv.prodComm X.ι Y.ι) (degPreserving_prodComm X Y)
      (fun p : X.ι × Y.ι => (ζ.1.2 (X.deg p.1) (Y.deg p.2) : k)) := rfl

/-- The inverse of the braiding as a monomial morphism. -/
theorem braiding_inv_eq (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (β_ X Y).inv = mono (Equiv.prodComm X.ι Y.ι).symm (degPreserving_prodComm X Y).symm
      (fun q : Y.ι × X.ι => (((ζ.1.2 (X.deg q.2) (Y.deg q.1))⁻¹ : kˣ) : k)) := rfl

/-- The entries of the braiding. -/
theorem mat_braiding_hom (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (p : X.ι × Y.ι)
    (q : Y.ι × X.ι) :
    mat (β_ X Y).hom p q =
      if (p.2, p.1) = q then (ζ.1.2 (X.deg p.1) (Y.deg p.2) : k) else 0 := rfl

/-- The double braiding multiplies the basis vector `(i, j)` by
`c (deg i) (deg j) * c (deg j) (deg i)`. -/
theorem double_braiding_eq (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (β_ X Y).hom ≫ (β_ Y X).hom =
      mono (Equiv.refl (X.ι × Y.ι)) (Obj.DegPreserving.refl (X ⊗ Y))
        (fun p : X.ι × Y.ι =>
          ((ζ.1.2 (X.deg p.1) (Y.deg p.2) * ζ.1.2 (Y.deg p.2) (X.deg p.1) : kˣ) : k)) := by
  rw [braiding_hom_eq, braiding_hom_eq, mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => (Units.val_mul _ _).symm)

end VecG

end TensorCat
