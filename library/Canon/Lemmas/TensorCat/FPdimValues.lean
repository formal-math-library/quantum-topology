import Canon.Lemmas.Grothendieck.PerronValues
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.FPdim
import Canon.TensorCat.Invertible

/-!
# Frobenius–Perron dimensions: basic properties and values

Properties of `TensorCat.FPdim` and `TensorCat.FPdimCat` that hold for the definition through
the Grothendieck ring, and their values in the basic examples.

The lemmas are in the namespace `TensorCat.FrobeniusPerron`.

* Non-negativity, invariance under isomorphism, the value `0` on zero objects.
* In a fusion category (`FPdim_tensor`, `FPdim_unit`, `FPdim_shortExact`, `one_le_FPdim`,
  `exists_ringHom_eq_FPdim`, `FPdim_eq_of_ringHom_nonneg`): `FPdim` is multiplicative,
  additive, at least `1` on non-zero objects, and the unique character of the Grothendieck
  ring that is non-negative on simple objects; an object is invertible exactly when its
  dimension is `1`, and the category is pointed exactly when `FPdimCat` is the rank.
* `FPdim_map_obj`: an exact monoidal functor between fusion categories preserves `FPdim`.
* Vector spaces: `FPdim V = dim V` and, over an algebraically closed field, `FPdimCat = 1`.
* Representations of a finite group of invertible order: `FPdim V = dim V`.
-/

namespace TensorCat

namespace FrobeniusPerron

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u v' u'

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The Frobenius–Perron dimension of an object is non-negative. -/
theorem FPdim_nonneg (X : C) : 0 ≤ FPdim X :=
  ZPlusRingB.perronEigenvalue_nonneg _

/-- Isomorphic objects have the same Frobenius–Perron dimension. -/
theorem FPdim_eq_of_iso {X Y : C} (e : X ≅ Y) : FPdim X = FPdim Y :=
  GrothendieckRing.perronEigenvalue_mk_eq_of_iso e

/-- A zero object has Frobenius–Perron dimension `0`. -/
theorem FPdim_of_isZero {X : C} (h : IsZero X) : FPdim X = 0 :=
  GrothendieckRing.perronEigenvalue_mk_of_isZero h

end ZeroMorphisms

section Vec

variable (k : Type w) [Field k]

/-- The Frobenius–Perron dimension of a finite-dimensional vector space is its dimension. -/
theorem FPdim_fgModuleCat (V : FGModuleCat.{w} k) : FPdim V = finrank k V :=
  GrothendieckRing.perronEigenvalue_mk_fgModuleCat k V

attribute [local instance] fgModuleCat_isFusion in
/-- The Frobenius–Perron dimension of the fusion category of finite-dimensional vector spaces
is `1`. -/
theorem FPdimCat_fgModuleCat [IsAlgClosed k] : FPdimCat k (FGModuleCat.{w} k) = 1 :=
  GrothendieckRing.finsum_simpleClass_fgModuleCat k

end Vec

section Rep

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G] [NeZero (Nat.card G : k)]

/-- The Frobenius–Perron dimension of a representation of a finite group whose order is
invertible in `k` is its dimension. -/
theorem FPdim_fdRep (V : FDRep k G) : FPdim V = finrank k V :=
  GrothendieckRing.perronEigenvalue_mk_fdRep V

end Rep

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k

/-- **Multiplicativity.** In a fusion category, `FPdim (X ⊗ Y) = FPdim X * FPdim Y`. -/
theorem FPdim_tensor (X Y : C) : FPdim (X ⊗ Y) = FPdim X * FPdim Y :=
  GrothendieckRing.perronEigenvalue_mk_tensor_of_isFusion k X Y

/-- In a fusion category the unit object has Frobenius–Perron dimension `1`. -/
theorem FPdim_unit : FPdim (𝟙_ C) = 1 :=
  GrothendieckRing.perronEigenvalue_mk_unit_of_isFusion k

/-- **Additivity.** In a fusion category, `FPdim` is additive on short exact sequences. -/
theorem FPdim_shortExact {T : ShortComplex C} (hT : T.ShortExact) :
    FPdim T.X₂ = FPdim T.X₁ + FPdim T.X₃ :=
  GrothendieckRing.perronEigenvalue_mk_shortExact_of_isFusion k hT

/-- In a fusion category a non-zero object has Frobenius–Perron dimension at least `1`. -/
theorem one_le_FPdim (X : C) (hX : ¬ IsZero X) : 1 ≤ FPdim X :=
  GrothendieckRing.one_le_perronEigenvalue_mk_of_isFusion k X hX

/-- **The Frobenius–Perron dimension is a character**: in a fusion category it is the
restriction to classes of objects of a ring homomorphism from the Grothendieck ring to the
reals. -/
theorem exists_ringHom_eq_FPdim :
    ∃ χ : GrothendieckRing C →+* ℝ, ∀ X : C, χ (GrothendieckRing.mk X) = FPdim X :=
  GrothendieckRing.exists_ringHom_eq_perronEigenvalue_mk_of_isFusion k

/-- **Uniqueness of the dimension character.** In a fusion category, a ring homomorphism from
the Grothendieck ring to the reals that is non-negative on the classes of the simple objects
is the Frobenius–Perron dimension. -/
theorem FPdim_eq_of_ringHom_nonneg (χ : GrothendieckRing C →+* ℝ)
    (hχ : ∀ X : C, Simple X → 0 ≤ χ (GrothendieckRing.mk X)) (X : C) :
    FPdim X = χ (GrothendieckRing.mk X) :=
  GrothendieckRing.perronEigenvalue_mk_eq_of_ringHom_nonneg k χ hχ X

/-- The Frobenius–Perron dimension of a fusion category is non-negative. -/
theorem FPdimCat_nonneg [IsAlgClosed k] : 0 ≤ FPdimCat k C :=
  finsum_nonneg fun _ => sq_nonneg _

/-- **Invertible objects are the objects of dimension one.** In a fusion category an object is
invertible exactly when its Frobenius–Perron dimension is `1`. -/
theorem isInvertible_iff_FPdim_eq_one (X : C) : IsInvertible X ↔ FPdim X = 1 := by
  constructor
  · rintro ⟨Y, p, -, hη⟩
    exact GrothendieckRing.perronEigenvalue_mk_eq_one_of_isIso_coevaluation k X Y
  · exact GrothendieckRing.exists_exactPairing_isIso_of_perronEigenvalue_mk_eq_one k X

/-- A fusion category is pointed exactly when all its simple objects have Frobenius–Perron
dimension `1`. -/
theorem isPointed_iff_forall_simple_FPdim_eq_one :
    IsPointed C ↔ ∀ X : C, Simple X → FPdim X = 1 :=
  forall₂_congr fun X _ => isInvertible_iff_FPdim_eq_one k X

/-- A fusion category is pointed exactly when its Frobenius–Perron dimension is its rank. -/
theorem isPointed_iff_FPdimCat_eq_rank [IsAlgClosed k] : IsPointed C ↔ FPdimCat k C = rank C :=
  (isPointed_iff_forall_simple_FPdim_eq_one k).trans
    (GrothendieckRing.forall_simple_perronEigenvalue_mk_eq_one_iff k)

end Fusion

section Functor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] (k' : Type w) [Field k'] {D : Type u'} [Category.{v'} D]
  [Preadditive D] [Linear k' D] [MonoidalCategory D] [IsFusion k' D]

include k k'

/-- **Exact monoidal functors preserve Frobenius–Perron dimensions.** For a monoidal functor
`F` between fusion categories that preserves zero morphisms, finite limits and finite colimits,
`FPdim (F.obj X) = FPdim X`: the dimension of the target composed with `F` is a character of
the Grothendieck ring of the source that is non-negative on simple objects. -/
theorem FPdim_map_obj (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : C) :
    FPdim (F.obj X) = FPdim X := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_eq_FPdim k' (C := D)
  have h := FPdim_eq_of_ringHom_nonneg k (χ.comp (GrothendieckRing.map F)) (fun Y _ => by
    rw [RingHom.comp_apply, GrothendieckRing.map_mk, hχ]
    exact FPdim_nonneg _) X
  rw [h, RingHom.comp_apply, GrothendieckRing.map_mk, hχ]

end Functor

end FrobeniusPerron

end TensorCat
