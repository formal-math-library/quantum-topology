import Canon.Lemmas.ModularExtension.VecG

/-!
# The three fermion category times the toric code as a modular extension of `sVec ⊠ D`

Let `D` be the toric code and `B = sVec ⊠ D` the product of super vector spaces and `D`, the
graded vector spaces on `(ℤ/2)^3` with braiding `(-1)^(a a' + b c')`
(`TensorCat.VecG.sVecToricCocycle`).  Besides the square of the toric code, `B` has the
modular extension `F ⊠ D`, for the three fermion category `F`.

* `TensorCat.VecG.threeFermionToricCocycle`, `TensorCat.VecG.sVecToricToThreeFermionToric`:
  the product `F ⊠ D` on `(ℤ/2)^4` and the embedding `(a, b, c) ↦ (a, a, b, c)` of `sVec ⊠ D`
  in it;
* `TensorCat.VecG.isMinimalExtension_sVecToricToThreeFermionToric`: it is a minimal
  extension;
* `TensorCat.VecG.eq_one_of_threeFermionToricCocycle`: in `F ⊠ D` the unit object is the only
  line with trivial self-braiding that centralizes the factor `D`.
-/

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

section ThreeFermionToric

variable (k : Type*) [CommRing k]

/-- The abelian 3-cocycle of the product of the three fermion category and the toric code:
`(ℤ/2)^4` with trivial associator and braiding `(-1)^(a₁ a₁' + a₂ a₂' + a₁ a₂' + b c')` on the
pair `(a₁, a₂, b, c)`, `(a₁', a₂', b', c')`. -/
def threeFermionToricCocycle :
    mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)) kˣ :=
  signCocycle k (fun p q => p.1 * q.1 + p.2.1 * q.2.1 + p.1 * q.2.1 + p.2.2.1 * q.2.2.2)
    (fun a b x => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun x a b => by simp only [Prod.fst_add, Prod.snd_add]; ring)

/-- The embedding `(a, b, c) ↦ (a, a, b, c)` of the product of super vector spaces and the
toric code in the product of the three fermion category and the toric code: the diagonal
embedding of super vector spaces in the first factor and the identity of the second.  On the
diagonal the braiding of the three fermion category is `(-1)^(a a' + a a' + a a')`, that of
super vector spaces. -/
def sVecToricToThreeFermionToric :
    AbelianCocycleHom (sVecToricCocycle k) (threeFermionToricCocycle k) where
  toMonoidHom := AddMonoidHom.toMultiplicative
    ((AddMonoidHom.fst (ZMod 2) (ZMod 2 × ZMod 2)).prod (AddMonoidHom.id _))
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change zsign k (a.toAdd.1 * b.toAdd.1 + a.toAdd.1 * b.toAdd.1 + a.toAdd.1 * b.toAdd.1 +
        a.toAdd.2.1 * b.toAdd.2.2) = zsign k (a.toAdd.1 * b.toAdd.1 + a.toAdd.2.1 * b.toAdd.2.2)
    rw [CharTwo.add_self_eq_zero, zero_add]

variable {k}

/-- The self-braiding scalars of the product of the three fermion category and the toric
code. -/
theorem threeFermionToricCocycle_braid_self
    (p : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)) :
    (threeFermionToricCocycle k).1.2 p p =
      zsign k (p.toAdd.1 * p.toAdd.1 + p.toAdd.2.1 * p.toAdd.2.1 + p.toAdd.1 * p.toAdd.2.1 +
        p.toAdd.2.2.1 * p.toAdd.2.2.2) := rfl

/-- The double braiding scalars of the product of the three fermion category and the toric
code are those of the square of the toric code. -/
theorem threeFermionToricCocycle_pairing
    (p q : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)) :
    (threeFermionToricCocycle k).1.2 p q * (threeFermionToricCocycle k).1.2 q p =
      zsign k (p.toAdd.1 * q.toAdd.2.1 + q.toAdd.1 * p.toAdd.2.1 +
        (p.toAdd.2.2.1 * q.toAdd.2.2.2 + q.toAdd.2.2.1 * p.toAdd.2.2.2)) := by
  rw [threeFermionToricCocycle, signCocycle_pairing]
  congr 1
  have h1 := CharTwo.add_self_eq_zero (p.toAdd.1 * q.toAdd.1)
  have h2 := CharTwo.add_self_eq_zero (p.toAdd.2.1 * q.toAdd.2.1)
  linear_combination h1 + h2

/-- The double braiding of the product of the three fermion category and the toric code is
non-degenerate when `2 ≠ 0`. -/
theorem threeFermionToricCocycle_nondegenerate (h2 : (2 : k) ≠ 0)
    (g : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
    (hg : ∀ h, (threeFermionToricCocycle k).1.2 g h * (threeFermionToricCocycle k).1.2 h g = 1) :
    g = 1 := by
  have h1 := hg (Multiplicative.ofAdd (0, 1, 0, 0))
  have h3 := hg (Multiplicative.ofAdd (1, 0, 0, 0))
  have h4 := hg (Multiplicative.ofAdd (0, 0, 0, 1))
  have h5 := hg (Multiplicative.ofAdd (0, 0, 1, 0))
  rw [threeFermionToricCocycle_pairing, zsign_eq_one_iff k h2] at h1 h3 h4 h5
  simp only [toAdd_ofAdd, mul_one, zero_mul, add_zero, mul_zero, one_mul, zero_add] at h1 h3 h4 h5
  exact Multiplicative.toAdd.injective (Prod.ext h1 (Prod.ext h3 (Prod.ext h4 h5)))

/-- In the product of the three fermion category and the toric code, when `2 ≠ 0`, the unit
is the only element with trivial self-braiding whose double braidings with the two generators
`(0, 0, 1, 0)` and `(0, 0, 0, 1)` of the toric code factor are trivial: such an element lies
in the three fermion factor, whose non-trivial elements are fermions. -/
theorem eq_one_of_threeFermionToricCocycle (h2 : (2 : k) ≠ 0)
    (g : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
    (hg : (threeFermionToricCocycle k).1.2 g g = 1)
    (he : (threeFermionToricCocycle k).1.2 g (Multiplicative.ofAdd (0, 0, 1, 0)) *
      (threeFermionToricCocycle k).1.2 (Multiplicative.ofAdd (0, 0, 1, 0)) g = 1)
    (hm : (threeFermionToricCocycle k).1.2 g (Multiplicative.ofAdd (0, 0, 0, 1)) *
      (threeFermionToricCocycle k).1.2 (Multiplicative.ofAdd (0, 0, 0, 1)) g = 1) : g = 1 := by
  rw [threeFermionToricCocycle_braid_self, zsign_eq_one_iff k h2] at hg
  rw [threeFermionToricCocycle_pairing, zsign_eq_one_iff k h2] at he hm
  simp only [toAdd_ofAdd, mul_one, zero_mul, add_zero, mul_zero, one_mul, zero_add] at he hm
  have h : ∀ x : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
      x.1 * x.1 + x.2.1 * x.2.1 + x.1 * x.2.1 + x.2.2.1 * x.2.2.2 = 0 → x.2.2.2 = 0 →
        x.2.2.1 = 0 → x = 0 := by decide
  exact Multiplicative.toAdd.injective (h g.toAdd hg he hm)

variable (k)

/-- The embedding of the product of super vector spaces and the toric code in the product of
the three fermion category and the toric code is full. -/
theorem pushforward_sVecToricToThreeFermionToric_full :
    (pushforward (sVecToricToThreeFermionToric k).toCocycleHom).Full :=
  pushforward_full _ (fun a b h => by
    have h' := congrArg
      (fun p : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) => p.toAdd.2) h
    exact Multiplicative.toAdd.injective h')

/-- In the product of the three fermion category and the toric code the centralizer of the
image of the Müger centre of the product of super vector spaces and the toric code is the
image of that product, when `2 ≠ 0`: the lines that centralize the fermion `(1, 1, 0, 0)` are
those of degrees `(a, a, b, c)`. -/
theorem centralizer_map_mugerCenter_sVecToricToThreeFermionToric [Nontrivial k]
    (h2 : (2 : k) ≠ 0) :
    centralizer ((mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k)))).map
        (pushforward (sVecToricToThreeFermionToric k).toCocycleHom)) =
      (pushforward (sVecToricToThreeFermionToric k).toCocycleHom).essImage := by
  refine centralizer_map_mugerCenter_eq _ (fun g => ⟨fun hg => ?_, ?_⟩)
  · have h1 := hg (Multiplicative.ofAdd (1, 0, 0)) (fun h' => by
      rw [sVecToricCocycle_pairing]
      change zsign k (0 * h'.toAdd.2.2 + h'.toAdd.2.1 * 0) = 1
      rw [zero_mul, mul_zero, add_zero, zsign_zero])
    rw [threeFermionToricCocycle_pairing, zsign_eq_one_iff k h2] at h1
    have h3 : g.toAdd.1 * 1 + 1 * g.toAdd.2.1 + (g.toAdd.2.2.1 * 0 + 0 * g.toAdd.2.2.2) = 0 := h1
    rw [mul_one, one_mul, mul_zero, zero_mul, add_zero, add_zero, CharTwo.add_eq_zero] at h3
    exact ⟨Multiplicative.ofAdd g.toAdd.2, Multiplicative.toAdd.injective (Prod.ext h3.symm rfl)⟩
  · rintro ⟨a, rfl⟩ h hh
    rw [(sVecToricToThreeFermionToric k).map_braid, (sVecToricToThreeFermionToric k).map_braid,
      mul_comm]
    exact hh a

/-- The abelian 3-cocycle of the product of the three fermion category and the toric code has
values of absolute value one. -/
instance isUnitaryAbelianCocycle_threeFermionToricCocycle :
    IsUnitaryAbelianCocycle (threeFermionToricCocycle ℂ) :=
  isUnitaryAbelianCocycle_signCocycle _ _ _

/-- The product of the three fermion category and the toric code is a unitary modular
category. -/
instance isUnitaryModular_threeFermionToric :
    IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionToricCocycle ℂ))) :=
  isUnitaryModular (threeFermionToricCocycle_nondegenerate two_ne_zero)

/-- The embedding `(a, b, c) ↦ (a, a, b, c)` of the product of super vector spaces and the
toric code in the product of the three fermion category and the toric code is a minimal
extension. -/
theorem isMinimalExtension_sVecToricToThreeFermionToric :
    IsMinimalExtension (pushforward (sVecToricToThreeFermionToric ℂ).toCocycleHom) where
  isFusion := inferInstance
  hasTrivialMugerCenter := isUnitaryModular_threeFermionToric.hasTrivialMugerCenter
  additive := inferInstance
  linear := inferInstance
  full := pushforward_sVecToricToThreeFermionToric_full ℂ
  faithful := inferInstance
  centralizer_map_mugerCenter :=
    centralizer_map_mugerCenter_sVecToricToThreeFermionToric ℂ two_ne_zero

end ThreeFermionToric

end VecG

end TensorCat
