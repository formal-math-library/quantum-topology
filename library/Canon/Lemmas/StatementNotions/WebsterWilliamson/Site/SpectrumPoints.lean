import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumPoints

/-!
# The geometric points of an affine variety

The maps of the geometric points of an affine variety preserve the coordinates, and a point on a
scheme over the variety has a unique map to the point of the variety with the same coordinates. A
point is isomorphic to its image under the `n`-th power of the Frobenius map, if and only if its
coordinates lie in the field with `q ^ n` elements.

## Main definitions

* `WebsterWilliamson.spectrum k L`: the spectrum of an algebra, as a quotient by the trivial group.
* `WebsterWilliamson.spectrum.affinePoint F e`: the geometric point with the coordinates `e`.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale QuotientStack.GeometricPoint

variable (k L : Type) [Field k] [CommRing L] [Algebra k L]

/-- The spectrum of an algebra, as a quotient by the trivial group. -/
def spectrum : QuotientStack k :=
  mk ((Functor.const _).obj (GrpCat.of PUnit))
    { obj A := L →ₐ[k] A
      map f := ↾f.hom.comp }
    (fun _ ↦ { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }) fun _ _ _ ↦ rfl

variable {k L}

/-- The identity is a smooth map to the spectrum. -/
theorem isSmooth_spectrum : IsSmooth (S := spectrum k L) (A := L) (AlgHom.id k L) :=
  fun B _ _ _ _ (y : L →ₐ[k] B) _ _ h ↦
    ⟨y, 1, h.symm, Subsingleton.elim (α := PUnit) _ _, AlgHom.comp_id y⟩

variable {F : Type} [Field F] [Algebra k F]

namespace spectrum

section

variable [Algebra.IsSeparable k F]

/-- The functions on a scheme over the spectrum that belong to the elements of the algebra. -/
def functions (p : LisseEtale (spectrum k L) F) : L →ₐ[k] p.ring := p.point

theorem algHom_comp_functions {p q : LisseEtale (spectrum k L) F} (f : p ⟶ q) :
    f.algHom.comp (functions q) = functions p :=
  f.translation_smul.symm

/-- The coordinates of a geometric point. -/
def coordinates (P : GeometricPoint (spectrum k L) F) : L →ₐ[k] F :=
  P.value.comp (functions P.scheme)

theorem coordinates_eq {P Q : GeometricPoint (spectrum k L) F} (f : P ⟶ Q) :
    coordinates P = coordinates Q := by
  rw [coordinates, ← algHom_comp_functions f.1, ← AlgHom.comp_assoc, f.2.2]
  rfl

/-- The maps of the stalks at geometric points preserve the coordinates. -/
theorem coordinates_eq_of_hom [IsAlgClosure k F] {P Q : GeometricPoint (spectrum k L) F}
    (π : P.toPoint ⟶ Q.toPoint) : coordinates P = coordinates Q := by
  obtain ⟨V, g, hg⟩ := exists_mapGerm_eq (π.hom.app _ (mapGerm (Over.mk (𝟙 Q)) (𝟙 _)))
  exact (coordinates_eq V.hom).symm.trans
    ((congrArg V.left.value.comp (algHom_comp_functions g).symm).trans
      (congrArg (AlgHom.comp · (functions Q.scheme)) (value_comp_eq_of_hom π hg.symm)))

end

variable [Fintype k] [IsAlgClosure k F] [Algebra.FiniteType k L]

/-- The map from a scheme over the spectrum. -/
def toSpectrum (p : LisseEtale (spectrum k L) F) : p ⟶ isSmooth_spectrum.scheme F :=
  .mk (q := isSmooth_spectrum.scheme F)
    (Algebra.TensorProduct.productMap p.structureMap (functions p))
    (Algebra.TensorProduct.productMap_left ..) 1
    ((one_smul _ _).trans (Algebra.TensorProduct.productMap_right ..).symm)

theorem hom_ext {p : LisseEtale (spectrum k L) F} (f g : p ⟶ isSmooth_spectrum.scheme F) : f = g :=
  Hom.ext (Algebra.TensorProduct.ext (f.comp_structureMap.trans g.comp_structureMap.symm)
    ((algHom_comp_functions f).trans (algHom_comp_functions g).symm))
      (Subsingleton.elim (α := PUnit) _ _)

/-- The germs of maps to an étale scheme are determined by their values. -/
theorem mapGerm_eq {P : GeometricPoint (spectrum k L) F} {q : LisseEtale (spectrum k L) F}
    (hq : IsEtale (toSpectrum q)) {V W : Over P} {g : V.left.scheme ⟶ q} {h : W.left.scheme ⟶ q}
    (e : V.left.value.comp g.algHom = W.left.value.comp h.algHom) : mapGerm V g = mapGerm W h := by
  refine mapGerm_eq_of_comp hq e ?_
  rw [hom_ext (g ≫ toSpectrum q) (V.hom.1 ≫ toSpectrum P.scheme),
    hom_ext (h ≫ toSpectrum q) (W.hom.1 ≫ toSpectrum P.scheme), mapGerm_hom_comp, mapGerm_hom_comp]

variable (F) in
/-- The geometric point with the given coordinates. -/
def affinePoint (e : L →ₐ[k] F) : GeometricPoint (spectrum k L) F :=
  atlasPoint F isSmooth_spectrum e

variable {e : L →ₐ[k] F}

theorem coordinates_affinePoint : coordinates (affinePoint F e) = e :=
  AlgHom.ext fun a ↦ (value_atlasPoint F isSmooth_spectrum e 1 a).trans (one_mul _)

theorem isEtale_toSpectrum (W : Over (affinePoint F e)) : IsEtale (toSpectrum W.left.scheme) :=
  hom_ext W.hom.1 (toSpectrum _) ▸ W.hom.2.1

variable {P : GeometricPoint (spectrum k L) F}

/-- A map from a point to the point with the given coordinates is unique. -/
theorem hom_affinePoint_ext (π π' : P.toPoint ⟶ (affinePoint F e).toPoint) : π = π' := by
  refine GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun X ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ ?_))
  obtain ⟨W, f, rfl⟩ := exists_mapGerm_eq y
  obtain ⟨V, g, hg⟩ := exists_mapGerm_eq (π.hom.app _ (mapGerm W (𝟙 _)))
  obtain ⟨V', g', hg'⟩ := exists_mapGerm_eq (π'.hom.app _ (mapGerm W (𝟙 _)))
  have h := mapGerm_eq (isEtale_toSpectrum W) ((value_comp_eq_of_hom π hg.symm).trans
    (value_comp_eq_of_hom π' hg'.symm).symm)
  have e : mapGerm W f = (affinePoint F e).toPoint.fiber.map f (mapGerm W (𝟙 _)) :=
    (congrArg (mapGerm W) (Category.id_comp f).symm).trans (map_mapGerm ..).symm
  rw [e, NatTrans.naturality_apply, NatTrans.naturality_apply, ← hg, ← hg', h]

theorem value_comp_toSpectrum (P : GeometricPoint (spectrum k L) F) :
    P.value.comp (toSpectrum P.scheme).algHom = (affinePoint F (coordinates P)).value :=
  Algebra.TensorProduct.ext' fun c a ↦ (map_mul P.value _ _).trans
    ((congrArg (· * _) congr($P.value_comp_structureMap c)).trans
      (value_atlasPoint F isSmooth_spectrum (coordinates P) c a).symm)

variable (P) in
/-- Every point has a map to the point with the same coordinates. -/
theorem nonempty_hom_affinePoint :
    Nonempty (P.toPoint ⟶ (affinePoint F (coordinates P)).toPoint) :=
  have ⟨π, _⟩ := exists_hom (Q := affinePoint F _) (toSpectrum P.scheme) (value_comp_toSpectrum P)
  ⟨π⟩

variable {n : ℕ}

/-- The coordinates of a point that is isomorphic to its image under the `n`-th power of the
Frobenius map lie in the field with `q ^ n` elements. -/
theorem coordinates_pow (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) (a : L) :
    coordinates P a ^ Nat.card k ^ n = coordinates P a := by
  obtain ⟨π⟩ := nonempty_hom_affinePoint P
  obtain ⟨π', -⟩ := exists_iterate_frobeniusPoint_hom ℤ n π
  obtain ⟨j⟩ := nonempty_iterate_frobeniusPoint_iso F isSmooth_spectrum (coordinates P) n
  have h := (coordinates_eq_of_hom (f.inv ≫ π' ≫ j.hom)).trans coordinates_affinePoint
  rw [Nat.card_eq_fintype_card]
  exact (frobenius_pow_apply F n (coordinates P a)).symm.trans congr($h.symm a)

/-- A point with coordinates in the field with `q ^ n` elements is isomorphic to its image under the
`n`-th power of the Frobenius map. -/
theorem nonempty_iterate_affinePoint_iso (h : ∀ a, e a ^ Nat.card k ^ n = e a) :
    Nonempty (frobeniusPoint^[n] (affinePoint F e).toPoint ≅ (affinePoint F e).toPoint) :=
  nonempty_iterate_atlasPoint_iso F isSmooth_spectrum e (Nat.card_eq_fintype_card (α := k) ▸ h)

end spectrum

end WebsterWilliamson
