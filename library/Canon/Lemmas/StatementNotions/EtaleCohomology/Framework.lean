/-
Complexes of functors on algebras that compute étale cohomology.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Flasque complexes of functors on algebras

Étale cohomology of all algebras over a ring `k` at once, without sites: an injective resolution of
the sheaf of units, evaluated at algebras, is a complex of functors with the properties of
`UnitsResolution`, and everything about the cohomology of units and of roots of unity follows from
these properties.
-/

universe u v

open CategoryTheory TensorProduct

namespace StatementNotions.EtaleCohomology

variable {k : Type u} [CommRing k]

/-- A functor from `k`-algebras to abelian groups that commutes with filtered colimits and finite
products and has, for every étale cover `A → B`, a retraction of `F(E) → F(E ⊗[A] B)` that is
natural in the `A`-algebra `E`. Injective étale sheaves have these properties. -/
structure IsFlasque (F : CommAlgCat.{u} k ⥤ AddCommGrpCat.{v}) : Prop where
  preservesFilteredColimits : Limits.PreservesFilteredColimitsOfSize.{u, u} F
  bijective_prod (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] :
    Function.Bijective fun x : F.obj (.of k (R × S)) ↦
      (F.map (CommAlgCat.ofHom (AlgHom.fst k R S)) x, F.map (CommAlgCat.ofHom (AlgHom.snd k R S)) x)
  exists_retraction (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra A B]
    [Algebra.Etale A B] [Module.FaithfullyFlat A B] :
    ∃ ρ : ∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E],
        F.obj (.of k (E ⊗[A] B)) →+ F.obj (.of k E),
      (∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        (x : F.obj (.of k E)),
        ρ E (F.map (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := k))) x) = x) ∧
      ∀ (E E' : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        [CommRing E'] [Algebra k E'] [Algebra A E'] [IsScalarTower k A E'] (f : E →ₐ[A] E')
        (x : F.obj (.of k (E ⊗[A] B))),
        F.map (CommAlgCat.ofHom (f.restrictScalars k)) (ρ E x) =
          ρ E' (F.map (CommAlgCat.ofHom
            ((Algebra.TensorProduct.map f (AlgHom.id A B)).restrictScalars k)) x)

variable (k) in
/-- A complex of functors from `k`-algebras to abelian groups as in `IsFlasque`. -/
structure FlasqueComplex where
  /-- The functor in degree `n`. -/
  X (n : ℕ) : CommAlgCat.{u} k ⥤ AddCommGrpCat.{v}
  /-- The differential. -/
  differential (n : ℕ) : X n ⟶ X (n + 1)
  differential_comp (n : ℕ) : differential n ≫ differential (n + 1) = 0
  isFlasque (n : ℕ) : IsFlasque (X n)

namespace FlasqueComplex

variable (J : FlasqueComplex k)

section

variable (n : ℕ) (R S T : Type u) [CommRing R] [CommRing S] [CommRing T] [Algebra k R] [Algebra k S]
  [Algebra k T]

/-- The value of a complex of functors at an algebra. -/
abbrev obj : Type v := (J.X n).obj (.of k R)

/-- The differential at an algebra. -/
def d : J.obj n R →+ J.obj (n + 1) R := ((J.differential n).app (.of k R)).hom

variable {R S T}

/-- The map of a homomorphism of algebras. -/
def map (f : R →ₐ[k] S) : J.obj n R →+ J.obj n S := ((J.X n).map (CommAlgCat.ofHom f)).hom

lemma map_id (x : J.obj n R) : J.map n (AlgHom.id k R) x = x := by
  simp [map]

lemma map_comp (g : S →ₐ[k] T) (f : R →ₐ[k] S) (x : J.obj n R) :
    J.map n (g.comp f) x = J.map n g (J.map n f x) := by
  simp [map]

lemma d_map (f : R →ₐ[k] S) (x : J.obj n R) :
    J.d n S (J.map n f x) = J.map (n + 1) f (J.d n R x) := by
  simp [map, d]

lemma d_d (x : J.obj n R) : J.d (n + 1) R (J.d n R x) = 0 := by
  simpa [d] using ConcreteCategory.congr_hom (congr_arg (fun f ↦ f.app (.of k R))
    (J.differential_comp n)) x

end

end FlasqueComplex

variable (k) in
/-- A resolution of the functor of units by functors as in `IsFlasque`, for the étale topology. -/
structure UnitsResolution extends FlasqueComplex k where
  /-- The augmentation. -/
  ε (R : Type u) [CommRing R] [Algebra k R] : Additive Rˣ →+ toFlasqueComplex.obj 0 R
  map_ε {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (f : R →ₐ[k] S)
    (a : Rˣ) : toFlasqueComplex.map 0 f (ε R (.ofMul a)) =
      ε S (.ofMul (Units.map (f : R →* S) a))
  ε_injective (R : Type u) [CommRing R] [Algebra k R] : Function.Injective (ε R)
  d_eq_zero_iff {R : Type u} [CommRing R] [Algebra k R] (x : toFlasqueComplex.obj 0 R) :
    toFlasqueComplex.d 0 R x = 0 ↔ ∃ a, ε R a = x
  exists_cover {n : ℕ} {R : Type u} [CommRing R] [Algebra k R] (x : toFlasqueComplex.obj (n + 1) R)
    (hx : toFlasqueComplex.d (n + 1) R x = 0) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra R S) (_ : IsScalarTower k R S)
      (_ : Algebra.Etale R S) (_ : Module.FaithfullyFlat R S) (y : toFlasqueComplex.obj n S),
      toFlasqueComplex.d n S y = toFlasqueComplex.map (n + 1) (IsScalarTower.toAlgHom k R S) x
  exists_nsmul_eq {N : ℕ} (hN : N ≠ 0) {n : ℕ} {R : Type u} [CommRing R] [Algebra k R]
    (x : toFlasqueComplex.obj n R) : ∃ y, N • y = x

end StatementNotions.EtaleCohomology
