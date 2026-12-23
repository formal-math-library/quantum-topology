/-
The chains, differentials and products of the signed numbers of discs and triangles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.SignRule

/-!
# Linear maps of signed counts

On sets of common points of the tori of three families of circles, the signed numbers of the discs
that avoid the basepoint are the matrices of endomorphisms of free abelian groups, and those of the
triangles are the matrix of a bilinear map.

## Main definitions

* `RefinedNotions.SignedNaturality.matrixMap`, `RefinedNotions.SignedNaturality.productMap`,
  `RefinedNotions.SignedNaturality.tripleMap`: linear, bilinear and trilinear maps with given matrices.
* `RefinedNotions.SignedNaturality.SignRule.differential`,
  `RefinedNotions.SignedNaturality.SignRule.product`: those of discs and triangles.
* `RefinedNotions.SignedNaturality.SignRule.involution`: the sign change of the odd points.
-/

open HeegaardFloer FloerAnalysis
open scoped Manifold

noncomputable section

namespace RefinedNotions.SignedNaturality

section Matrix

variable {R G₁ G₂ G₃ G : Type*} [CommRing R]

/-- The linear map with the matrix `c`. -/
def matrixMap (c : G₁ → G → R) : (G₁ →₀ R) →ₗ[R] (G →₀ R) :=
  Finsupp.linearCombination R fun x => ∑ᶠ v, Finsupp.single v (c x v)

/-- The bilinear map with the matrix `c`. -/
def productMap (c : G₁ → G₂ → G → R) : (G₁ →₀ R) →ₗ[R] (G₂ →₀ R) →ₗ[R] (G →₀ R) :=
  Finsupp.linearCombination R fun x => matrixMap (c x)

/-- The trilinear map with the matrix `c`. -/
def tripleMap (c : G₁ → G₂ → G₃ → G → R) :
    (G₁ →₀ R) →ₗ[R] (G₂ →₀ R) →ₗ[R] (G₃ →₀ R) →ₗ[R] (G →₀ R) :=
  Finsupp.linearCombination R fun x => productMap (c x)

/-- The entries of a linear map. -/
theorem matrixMap_single_apply [Finite G] (c : G₁ → G → R) (x : G₁) (r : R) (v : G) :
    matrixMap c (Finsupp.single x r) v = r * c x v := by
  classical
  have := Fintype.ofFinite G
  rw [matrixMap, Finsupp.linearCombination_single, finsum_eq_sum_of_fintype, Finsupp.smul_apply,
    Finsupp.finsetSum_apply, smul_eq_mul]
  simp [Finsupp.single_apply]

/-- The coordinates of an image. -/
theorem matrixMap_apply [Finite G₁] [Finite G] (c : G₁ → G → R) (s : G₁ →₀ R) (v : G) :
    matrixMap c s v = ∑ᶠ x, s x * c x v := by
  have := Fintype.ofFinite G₁
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, Finsupp.add_apply, hs, ht, add_mul, finsum_eq_sum_of_fintype,
      Finset.sum_add_distrib]
  | single x r =>
    classical
    rw [matrixMap_single_apply, finsum_eq_sum_of_fintype]
    simp [Finsupp.single_apply]

/-- Products with a multiple of a basis vector. -/
theorem productMap_single (c : G₁ → G₂ → G → R) (x : G₁) (r : R) :
    productMap c (Finsupp.single x r) = r • matrixMap (c x) :=
  Finsupp.linearCombination_single ..

/-- The coordinates of a product. -/
theorem productMap_apply [Finite G₁] (c : G₁ → G₂ → G → R) (s : G₁ →₀ R) (t : G₂ →₀ R) (v : G) :
    productMap c s t v = ∑ᶠ x, s x * matrixMap (c x) t v := by
  have := Fintype.ofFinite G₁
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s s' hs hs' =>
    simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hs, hs', add_mul,
      finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  | single x r =>
    classical
    rw [productMap_single, finsum_eq_sum_of_fintype]
    simp [Finsupp.single_apply]

/-- Threefold products with a multiple of a basis vector. -/
theorem tripleMap_single (c : G₁ → G₂ → G₃ → G → R) (x : G₁) (r : R) :
    tripleMap c (Finsupp.single x r) = r • productMap (c x) :=
  Finsupp.linearCombination_single ..

/-- The coordinates of a threefold product. -/
theorem tripleMap_apply [Finite G₁] (c : G₁ → G₂ → G₃ → G → R) (s : G₁ →₀ R) (t : G₂ →₀ R)
    (u : G₃ →₀ R) (v : G) : tripleMap c s t u v = ∑ᶠ x, s x * productMap (c x) t u v := by
  have := Fintype.ofFinite G₁
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s s' hs hs' =>
    simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hs, hs', add_mul,
      finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  | single x r =>
    classical
    rw [tripleMap_single, finsum_eq_sum_of_fintype]
    simp [Finsupp.single_apply]

end Matrix

namespace SignRule

variable {N : ℕ} {D : MultiDiagram N} (σ : SignRule D.Surface D.d) (m : Fin D.k) {i j l : Fin N}

/-- The differential of the discs between points of `S` that avoid the basepoint. -/
def differential (P : D.PathOn) (S : Set (D.Generator i j)) : (S →₀ ℤ) →ₗ[ℤ] (S →₀ ℤ) :=
  matrixMap fun x x' => σ.discs m P x.1 x'.1

/-- The product of the triangles with corners in `S₁`, `S₂` and `S` that avoid the basepoint. -/
def product (K : D.FamilyOn) (S₁ : Set (D.Generator i j)) (S₂ : Set (D.Generator j l))
    (S : Set (D.Generator i l)) : (S₁ →₀ ℤ) →ₗ[ℤ] (S₂ →₀ ℤ) →ₗ[ℤ] (S →₀ ℤ) :=
  productMap fun x y v => σ.triangles m K x.1 y.1 v.1

/-- The change of the signs of the odd points of `S`. -/
def involution (S : Set (D.Generator i j)) : (S →₀ ℤ) →ₗ[ℤ] (S →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => Finsupp.single x ((-1) ^ (σ.parity _ _ x.1).val)

end SignRule

end RefinedNotions.SignedNaturality
