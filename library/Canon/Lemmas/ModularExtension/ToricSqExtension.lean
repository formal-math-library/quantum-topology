import Canon.Lemmas.ModularExtension.VecG

/-!
# The square of the toric code as an extension of `sVec ⊠ D`

The product `B = sVec ⊠ D` of super vector spaces and the toric code `D` is the category of
graded vector spaces on `(ℤ/2)^3` with braiding `(-1)^(a a' + b c')`; its Müger centre is
`sVec`.  The square `T ⊠ D` of the toric code, the graded vector spaces on `(ℤ/2)^4` with
braiding `(-1)^(a₁ a₂' + b c')`, is a unitary modular category in which `B` is embedded by
`(a, b, c) ↦ (a, a, b, c)`, and this embedding is a minimal extension.

## Main results

* `TensorCat.VecG.toricSqCocycle`, `TensorCat.VecG.sVecToricToToricSq`: the square of the
  toric code on `(ℤ/2)^4` and the embedding `(a, b, c) ↦ (a, a, b, c)` of `sVec ⊠ D` in it.
* `TensorCat.VecG.isMinimalExtension_sVecToricToToricSq`: the embedding is a minimal
  extension.
* `TensorCat.VecG.sVecRepToToricSq`, `TensorCat.VecG.isMinimalExtension_sVecRepToToricSq`: the
  embedding `(a, b) ↦ (a, a, b, 0)` of the product `sVec ⊠ Rep(ℤ/2)` of super vector spaces
  and the representations of `ℤ/2` (`TensorCat.VecG.sVecRepCocycle`), all of whose objects
  are transparent, in the square of the toric code is a minimal extension as well.
-/

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TensorCat

namespace VecG

section ToricSq

variable (k : Type*) [CommRing k]

/-- The abelian 3-cocycle of the square of the toric code: `(ℤ/2)^4` with trivial associator
and braiding `(-1)^(a₁ a₂' + b c')` on the pair `(a₁, a₂, b, c)`, `(a₁', a₂', b', c')`. -/
def toricSqCocycle :
    mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)) kˣ :=
  signCocycle k (fun p q => p.1 * q.2.1 + p.2.2.1 * q.2.2.2)
    (fun a b x => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun x a b => by simp only [Prod.fst_add, Prod.snd_add]; ring)

/-- The embedding `(a, b, c) ↦ (a, a, b, c)` of the product of super vector spaces and the
toric code in the square of the toric code: the diagonal embedding of super vector spaces in
the first factor and the identity of the second. -/
def sVecToricToToricSq : AbelianCocycleHom (sVecToricCocycle k) (toricSqCocycle k) where
  toMonoidHom := AddMonoidHom.toMultiplicative
    ((AddMonoidHom.fst (ZMod 2) (ZMod 2 × ZMod 2)).prod (AddMonoidHom.id _))
  map_cocycle _ _ _ := rfl
  map_braid _ _ := rfl

variable {k}

/-- The double braiding scalars of the square of the toric code. -/
theorem toricSqCocycle_pairing (p q : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)) :
    (toricSqCocycle k).1.2 p q * (toricSqCocycle k).1.2 q p =
      zsign k (p.toAdd.1 * q.toAdd.2.1 + q.toAdd.1 * p.toAdd.2.1 +
        (p.toAdd.2.2.1 * q.toAdd.2.2.2 + q.toAdd.2.2.1 * p.toAdd.2.2.2)) := by
  rw [toricSqCocycle, signCocycle_pairing]
  congr 1
  ring

/-- The double braiding of the square of the toric code is non-degenerate when `2 ≠ 0`. -/
theorem toricSqCocycle_nondegenerate (h2 : (2 : k) ≠ 0)
    (g : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
    (hg : ∀ h, (toricSqCocycle k).1.2 g h * (toricSqCocycle k).1.2 h g = 1) : g = 1 := by
  have h1 := hg (Multiplicative.ofAdd (0, 1, 0, 0))
  have h3 := hg (Multiplicative.ofAdd (1, 0, 0, 0))
  have h4 := hg (Multiplicative.ofAdd (0, 0, 0, 1))
  have h5 := hg (Multiplicative.ofAdd (0, 0, 1, 0))
  rw [toricSqCocycle_pairing, zsign_eq_one_iff k h2] at h1 h3 h4 h5
  simp only [toAdd_ofAdd, mul_one, zero_mul, add_zero, mul_zero, one_mul, zero_add] at h1 h3 h4 h5
  exact Multiplicative.toAdd.injective (Prod.ext h1 (Prod.ext h3 (Prod.ext h4 h5)))

variable (k)

/-- The embedding of the product of super vector spaces and the toric code in the square of
the toric code is full. -/
theorem pushforward_sVecToricToToricSq_full :
    (pushforward (sVecToricToToricSq k).toCocycleHom).Full :=
  pushforward_full _ (fun a b h => by
    have h' := congrArg
      (fun p : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) => p.toAdd.2) h
    exact Multiplicative.toAdd.injective h')

/-- In the square of the toric code the centralizer of the image of the Müger centre of the
product of super vector spaces and the toric code is the image of that product, when
`2 ≠ 0`: the lines that centralize the fermion `(1, 1, 0, 0)` are those of degrees
`(a, a, b, c)`. -/
theorem centralizer_map_mugerCenter_sVecToricToToricSq [Nontrivial k] (h2 : (2 : k) ≠ 0) :
    centralizer ((mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k)))).map
        (pushforward (sVecToricToToricSq k).toCocycleHom)) =
      (pushforward (sVecToricToToricSq k).toCocycleHom).essImage := by
  refine centralizer_map_mugerCenter_eq _ (fun g => ⟨fun hg => ?_, ?_⟩)
  · have h1 := hg (Multiplicative.ofAdd (1, 0, 0)) (fun h' => by
      rw [sVecToricCocycle_pairing]
      change zsign k (0 * h'.toAdd.2.2 + h'.toAdd.2.1 * 0) = 1
      rw [zero_mul, mul_zero, add_zero, zsign_zero])
    rw [toricSqCocycle_pairing, zsign_eq_one_iff k h2] at h1
    have h3 : g.toAdd.1 * 1 + 1 * g.toAdd.2.1 + (g.toAdd.2.2.1 * 0 + 0 * g.toAdd.2.2.2) = 0 := h1
    rw [mul_one, one_mul, mul_zero, zero_mul, add_zero, add_zero, CharTwo.add_eq_zero] at h3
    exact ⟨Multiplicative.ofAdd g.toAdd.2, Multiplicative.toAdd.injective (Prod.ext h3.symm rfl)⟩
  · rintro ⟨a, rfl⟩ h hh
    rw [(sVecToricToToricSq k).map_braid, (sVecToricToToricSq k).map_braid, mul_comm]
    exact hh a

/-- The abelian 3-cocycle of the square of the toric code has values of absolute value
one. -/
instance isUnitaryAbelianCocycle_toricSqCocycle :
    IsUnitaryAbelianCocycle (toricSqCocycle ℂ) :=
  isUnitaryAbelianCocycle_signCocycle _ _ _

/-- The square of the toric code is a unitary modular category. -/
instance isUnitaryModular_toricSq :
    IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricSqCocycle ℂ))) :=
  isUnitaryModular (toricSqCocycle_nondegenerate two_ne_zero)

/-- The embedding `(a, b, c) ↦ (a, a, b, c)` of the product of super vector spaces and the
toric code in the square of the toric code is a minimal extension. -/
theorem isMinimalExtension_sVecToricToToricSq :
    IsMinimalExtension (pushforward (sVecToricToToricSq ℂ).toCocycleHom) where
  isFusion := inferInstance
  hasTrivialMugerCenter := isUnitaryModular_toricSq.hasTrivialMugerCenter
  additive := inferInstance
  linear := inferInstance
  full := pushforward_sVecToricToToricSq_full ℂ
  faithful := inferInstance
  centralizer_map_mugerCenter := centralizer_map_mugerCenter_sVecToricToToricSq ℂ two_ne_zero

end ToricSq

/-! ### The square of the toric code as an extension of `sVec ⊠ Rep(ℤ/2)` -/

section SVecRep

variable (k : Type*) [CommRing k]

/-- The embedding `(a, b) ↦ (a, a, b, 0)` of the product of super vector spaces and the
representations of `ℤ/2` in the square of the toric code: the diagonal embedding of super
vector spaces in the first factor and the electric line of the second. -/
def sVecRepToToricSq : AbelianCocycleHom (sVecRepCocycle k) (toricSqCocycle k) where
  toMonoidHom := AddMonoidHom.toMultiplicative
    ((AddMonoidHom.fst (ZMod 2) (ZMod 2)).prod ((AddMonoidHom.fst (ZMod 2) (ZMod 2)).prod
      ((AddMonoidHom.snd (ZMod 2) (ZMod 2)).prod 0)))
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change zsign k (a.toAdd.1 * b.toAdd.1 + a.toAdd.2 * 0) = zsign k (a.toAdd.1 * b.toAdd.1)
    rw [mul_zero, add_zero]

/-- The embedding of the product of super vector spaces and the representations of `ℤ/2` in
the square of the toric code is full. -/
theorem pushforward_sVecRepToToricSq_full :
    (pushforward (sVecRepToToricSq k).toCocycleHom).Full :=
  pushforward_full _ (fun a b h => by
    have h1 := congrArg
      (fun p : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) => p.toAdd.1) h
    have h2 := congrArg
      (fun p : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) => p.toAdd.2.2.1) h
    exact Multiplicative.toAdd.injective (Prod.ext h1 h2))

/-- In the square of the toric code the centralizer of the image of the Müger centre of the
product of super vector spaces and the representations of `ℤ/2`, all of whose objects are
transparent, is the image of that product, when `2 ≠ 0`: the lines that centralize the
fermion `(1, 1, 0, 0)` and the boson `(0, 0, 1, 0)` are those of degrees `(a, a, b, 0)`. -/
theorem centralizer_map_mugerCenter_sVecRepToToricSq [Nontrivial k] (h2 : (2 : k) ≠ 0) :
    centralizer ((mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecRepCocycle k)))).map
        (pushforward (sVecRepToToricSq k).toCocycleHom)) =
      (pushforward (sVecRepToToricSq k).toCocycleHom).essImage := by
  refine centralizer_map_mugerCenter_eq _ (fun g => ⟨fun hg => ?_, ?_⟩)
  · have h1 := hg (Multiplicative.ofAdd (1, 0)) (fun h' => sVecRepCocycle_pairing _ _)
    have h3 := hg (Multiplicative.ofAdd (0, 1)) (fun h' => sVecRepCocycle_pairing _ _)
    rw [toricSqCocycle_pairing, zsign_eq_one_iff k h2] at h1 h3
    have h4 : g.toAdd.1 * 1 + 1 * g.toAdd.2.1 + (g.toAdd.2.2.1 * 0 + 0 * g.toAdd.2.2.2) = 0 := h1
    have h5 : g.toAdd.1 * 0 + 0 * g.toAdd.2.1 + (g.toAdd.2.2.1 * 0 + 1 * g.toAdd.2.2.2) = 0 := h3
    rw [mul_one, one_mul, mul_zero, zero_mul, add_zero, add_zero, CharTwo.add_eq_zero] at h4
    rw [mul_zero, zero_mul, mul_zero, one_mul, add_zero, zero_add, zero_add] at h5
    exact ⟨Multiplicative.ofAdd (g.toAdd.1, g.toAdd.2.2.1), Multiplicative.toAdd.injective
      (Prod.ext rfl (Prod.ext h4 (Prod.ext rfl h5.symm)))⟩
  · rintro ⟨a, rfl⟩ h hh
    rw [(sVecRepToToricSq k).map_braid, (sVecRepToToricSq k).map_braid, mul_comm]
    exact hh a

/-- The embedding `(a, b) ↦ (a, a, b, 0)` of the product of super vector spaces and the
representations of `ℤ/2` in the square of the toric code is a minimal extension. -/
theorem isMinimalExtension_sVecRepToToricSq :
    IsMinimalExtension (pushforward (sVecRepToToricSq ℂ).toCocycleHom) where
  isFusion := inferInstance
  hasTrivialMugerCenter := isUnitaryModular_toricSq.hasTrivialMugerCenter
  additive := inferInstance
  linear := inferInstance
  full := pushforward_sVecRepToToricSq_full ℂ
  faithful := inferInstance
  centralizer_map_mugerCenter := centralizer_map_mugerCenter_sVecRepToToricSq ℂ two_ne_zero

end SVecRep

end VecG

end TensorCat
