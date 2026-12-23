/-
The quantum Frobenius map descends to the closed surface.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Equivariance

/-!
# Descent of the quantum Frobenius to the closed surface

The map `Fr` of the surface with boundary carries the relations of the closed surface into the
moment ideal and functions with invariant restriction to invariant classes, so it descends to a map
`FrS` between the two reductions, with central image when that of `Fr` is central.

* `ShortProofs.CharacterVariety.exists_isReducedFrobeniusMap_of_bicharacter`: the descent.
-/

open TensorProduct QuantumGroup Coalgebra
open ChainFactorization ChainFactorization.ClassicalCharacterVariety

noncomputable section

namespace ShortProofs.CharacterVariety

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- Functions with the same restriction to the representations of the closed surface have images
with the same class. -/
theorem mk_map_eq (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr)
    {f f' : FramedRing (ClassicalFunctions G) g}
    (h : RepRing.mk (ClassicalFunctions G) g f = RepRing.mk (ClassicalFunctions G) g f') :
    (Submodule.Quotient.mk (Fr f) : moduliAlgebra D g ⧸ momentIdeal D g) =
      Submodule.Quotient.mk (Fr f') := by
  rw [Submodule.Quotient.eq, ← map_sub]
  exact IsFrobeniusMap.map_relationIdeal_le_of_bicharacter hFr hD (Ideal.Quotient.eq.1 h)

/-- A chosen extension to `G ^ (2 g)` of a function on the character variety. -/
def extension (x : CoordinateRing (ClassicalFunctions G) g) :
    FramedRing (ClassicalFunctions G) g :=
  Classical.choose
    (Ideal.Quotient.mkₐ_surjective ℂ (relationIdeal (ClassicalFunctions G) g) x.1)

theorem mk_extension (x : CoordinateRing (ClassicalFunctions G) g) :
    RepRing.mk (ClassicalFunctions G) g (extension x) = x.1 :=
  Classical.choose_spec
    (Ideal.Quotient.mkₐ_surjective ℂ (relationIdeal (ClassicalFunctions G) g) x.1)

/-- The class of the image of an extension of `x`. -/
def descend (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D g Fr)
    (x : CoordinateRing (ClassicalFunctions G) g) : quantumCharacterVariety D g :=
  ⟨Submodule.Quotient.mk (Fr (extension x)), mk_mem_invariantsModulo_iff.2 fun h =>
    act_map_sub_mem hD hFr (by rw [mk_extension]; exact x.2) h⟩

/-- The class does not depend on the extension. -/
theorem coe_descend (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr)
    {x : CoordinateRing (ClassicalFunctions G) g} {f : FramedRing (ClassicalFunctions G) g}
    (h : RepRing.mk (ClassicalFunctions G) g f = x.1) :
    (descend hD hFr x).1 = Submodule.Quotient.mk (Fr f) :=
  mk_map_eq hD hFr ((mk_extension x).trans h.symm)

/-- The map of the closed surface to which `Fr` descends. -/
def reducedMap (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D g Fr) :
    CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g where
  toFun := descend hD hFr
  map_one' := Subtype.ext <|
    (coe_descend hD hFr (f := 1) (map_one _)).trans (congrArg Submodule.Quotient.mk (map_one Fr))
  map_mul' x y := Subtype.ext <| by
    refine (coe_descend hD hFr (f := extension x * extension y) ?_).trans ?_
    · rw [map_mul, mk_extension, mk_extension]; rfl
    · rw [map_mul]; rfl
  map_zero' := Subtype.ext <|
    (coe_descend hD hFr (f := 0) (map_zero _)).trans (congrArg Submodule.Quotient.mk (map_zero Fr))
  map_add' x y := Subtype.ext <| by
    refine (coe_descend hD hFr (f := extension x + extension y) ?_).trans ?_
    · rw [map_add, mk_extension, mk_extension]; rfl
    · rw [map_add]; rfl
  commutes' c := Subtype.ext <| by
    refine (coe_descend hD hFr (f := algebraMap ℂ _ c) (AlgHom.commutes _ c)).trans ?_
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rfl

/-- The descended map is induced by the quantum Frobenius. -/
theorem isReducedFrobeniusMap_reducedMap (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr) : IsReducedFrobeniusMap D g (reducedMap hD hFr) :=
  ⟨Fr, hFr, fun _ _ => coe_descend hD hFr rfl⟩

/-- The image of the descended map is central when that of `Fr` is. -/
theorem range_reducedMap_le_center (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr)
    (hZ : Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g)) :
    (reducedMap hD hFr).range ≤ Subalgebra.center ℂ (quantumCharacterVariety D g) := by
  rintro _ ⟨x, rfl⟩
  rw [Subalgebra.mem_center_iff]
  rintro ⟨⟨b⟩, hb⟩
  refine Subtype.ext (congrArg Submodule.Quotient.mk ?_)
  exact Subalgebra.mem_center_iff.1 (hZ ⟨extension x, rfl⟩) b

/-- **Descent**: a map induced by the quantum Frobenius with central image descends to the closed
surface, with central image. -/
theorem exists_isReducedFrobeniusMap_of_bicharacter
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr)
    (hZ : Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g)) :
    ∃ FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g,
      IsReducedFrobeniusMap D g FrS ∧
        FrS.range ≤ Subalgebra.center ℂ (quantumCharacterVariety D g) :=
  ⟨reducedMap hD hFr, isReducedFrobeniusMap_reducedMap hD hFr,
    range_reducedMap_le_center hD hFr hZ⟩

/-- The same when the root of `q` has `ℓ`-th power one. -/
theorem exists_isReducedFrobeniusMap (hr : D.qRoot ^ orderOf q = 1) (hFr : IsFrobeniusMap D g Fr)
    (hZ : Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g)) :
    ∃ FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g,
      IsReducedFrobeniusMap D g FrS ∧
        FrS.range ≤ Subalgebra.center ℂ (quantumCharacterVariety D g) :=
  exists_isReducedFrobeniusMap_of_bicharacter (RibbonDatum.bicharacter_nsmul_left hr) hFr hZ

end ShortProofs.CharacterVariety

end
