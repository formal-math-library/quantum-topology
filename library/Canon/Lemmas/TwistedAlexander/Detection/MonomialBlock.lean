/-
Group rings as matrices over the group ring of a quotient of a normal subgroup.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Matrix.Composition
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index

/-!
# Monomial block matrices

Let `K` be a normal subgroup of finite index of a group `G` and `f : K →* H` a homomorphism into
another group.  With representatives of the cosets, every element of `G` acts on the cosets
by a monomial matrix over the group ring of `H`; this extends to the group ring of `G` and to
matrices over it.  It is the representation induced from `f`.

## Main definitions

* `TwistedAlexanderB.Detection.blockRep`: the algebra homomorphism.
* `TwistedAlexanderB.Detection.blockMat`: its extension to matrices.
-/

noncomputable section

open MonoidAlgebra Matrix

namespace TwistedAlexanderB.Detection

variable {G : Type*} [Group G] {K : Subgroup G} [K.Normal] {H : Type*} [Group H]
variable (f : K →* H) (s : G ⧸ K → G) (hs : ∀ a, (s a : G ⧸ K) = a)

/-- The element of `K` by which `g` moves the representative of a coset. -/
def shiftElt (a : G ⧸ K) (g : G) : K :=
  ⟨s a * g * (s (a * (g : G ⧸ K)))⁻¹, by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, hs, hs, mul_inv_cancel]⟩

theorem shiftElt_mul (a : G ⧸ K) (g g' : G) :
    shiftElt s hs a (g * g') = shiftElt s hs a g * shiftElt s hs (a * (g : G ⧸ K)) g' :=
  Subtype.ext (by simp [shiftElt, mul_assoc])

theorem shiftElt_one (a : G ⧸ K) : shiftElt s hs a 1 = 1 :=
  Subtype.ext (by simp [shiftElt])

theorem coe_shiftElt_one_mul (h1 : s 1 = 1) (g : G) :
    (shiftElt s hs 1 g : G) * s (g : G ⧸ K) = g := by
  simp [shiftElt, h1]

variable (R : Type*) [CommSemiring R] [Fintype (G ⧸ K)] [DecidableEq (G ⧸ K)]

/-- An element of `G` as a monomial matrix over the group ring of `H`. -/
def monomialRep : G →* Matrix (G ⧸ K) (G ⧸ K) (MonoidAlgebra R H) where
  toFun g := Matrix.of fun a b =>
    if a * (g : G ⧸ K) = b then single (f (shiftElt s hs a g)) 1 else 0
  map_one' := by
    ext a b : 1
    simp [shiftElt_one, Matrix.one_apply, MonoidAlgebra.one_def]
  map_mul' g g' := by
    ext a b : 1
    rw [Matrix.mul_apply, Finset.sum_eq_single (a * (g : G ⧸ K))]
    · simp [shiftElt_mul, single_mul_single, mul_assoc]
    · intro c _ hc
      simp [Ne.symm hc]
    · simp

theorem monomialRep_apply (g : G) (a b : G ⧸ K) :
    monomialRep f s hs R g a b =
      if a * (g : G ⧸ K) = b then single (f (shiftElt s hs a g)) 1 else 0 := rfl

/-- The group ring of `G` as matrices over the group ring of `H`. -/
def blockRep : MonoidAlgebra R G →ₐ[R] Matrix (G ⧸ K) (G ⧸ K) (MonoidAlgebra R H) :=
  MonoidAlgebra.lift R _ G (monomialRep f s hs R)

open Classical in
/-- The coefficients of a block. -/
theorem coeff_blockRep (x : MonoidAlgebra R G) (a b : G ⧸ K) (h : H) :
    (blockRep f s hs R x a b).coeff h = ∑ g ∈ x.coeff.support,
      if a * (g : G ⧸ K) = b ∧ f (shiftElt s hs a g) = h then x.coeff g else 0 := by
  rw [blockRep, MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.smul_apply, monomialRep_apply]
  by_cases hab : a * (g : G ⧸ K) = b
  · simp [hab, Finsupp.single_apply]
  · simp [hab]

variable {l m n : Type*}

/-- A matrix over the group ring of `G` as a block matrix over that of `H`. -/
def blockMat (M : Matrix m n (MonoidAlgebra R G)) :
    Matrix (m × (G ⧸ K)) (n × (G ⧸ K)) (MonoidAlgebra R H) :=
  Matrix.of fun p q => blockRep f s hs R (M p.1 q.1) p.2 q.2

theorem blockMat_apply (M : Matrix m n (MonoidAlgebra R G)) (p : m × (G ⧸ K)) (q : n × (G ⧸ K)) :
    blockMat f s hs R M p q = blockRep f s hs R (M p.1 q.1) p.2 q.2 := rfl

/-- The row of the identity coset of a row vector. -/
def firstRow (u : n → MonoidAlgebra R G) : n × (G ⧸ K) → MonoidAlgebra R H :=
  fun p => blockRep f s hs R (u p.1) 1 p.2

theorem firstRow_add (u v : n → MonoidAlgebra R G) :
    firstRow f s hs R (u + v) = firstRow f s hs R u + firstRow f s hs R v := by
  funext p
  simp [firstRow]

/-- Taking the first row commutes with multiplication by a matrix. -/
theorem firstRow_vecMul [Fintype m] (u : m → MonoidAlgebra R G)
    (M : Matrix m n (MonoidAlgebra R G)) :
    firstRow f s hs R (u ᵥ* M) = firstRow f s hs R u ᵥ* blockMat f s hs R M := by
  funext q
  simp [firstRow, Matrix.vecMul, dotProduct, blockMat_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, Matrix.mul_apply]

variable {R} {S : Type*} [CommSemiring S]

/-- The block representation commutes with a change of coefficients. -/
theorem blockRep_mapRingHom (φ : R →+* S) (x : MonoidAlgebra R G) :
    blockRep f s hs S (mapRingHom G φ x) = (blockRep f s hs R x).map (mapRingHom H φ) := by
  change ((blockRep f s hs S).toRingHom.comp (mapRingHom G φ)) x =
    ((mapRingHom H φ).mapMatrix.comp (blockRep f s hs R).toRingHom) x
  congr 1
  apply MonoidAlgebra.ringHom_ext
  · intro r
    ext a b : 1
    by_cases hab : a = b <;>
      simp [blockRep, MonoidAlgebra.one_def, hab]
  · intro g
    ext a b : 1
    by_cases hab : a * (g : G ⧸ K) = b <;>
      simp [blockRep, monomialRep_apply, hab]

/-- Block matrices commute with a change of coefficients. -/
theorem blockMat_mapRingHom (φ : R →+* S) (M : Matrix m n (MonoidAlgebra R G)) :
    blockMat f s hs S (M.map (mapRingHom G φ)) = (blockMat f s hs R M).map (mapRingHom H φ) := by
  ext p q : 1
  simp [blockMat_apply, blockRep_mapRingHom]

variable {A : Type*} [Group A]

/-- The block representation commutes with a homomorphism of the coefficient group. -/
theorem blockRep_comp (χ : H →* A) (x : MonoidAlgebra R G) :
    blockRep (χ.comp f) s hs R x = (blockRep f s hs R x).map (mapDomainRingHom R χ) := by
  change (blockRep (χ.comp f) s hs R).toRingHom x =
    ((mapDomainRingHom R χ).mapMatrix.comp (blockRep f s hs R).toRingHom) x
  congr 1
  apply MonoidAlgebra.ringHom_ext
  · intro r
    ext a b : 1
    by_cases hab : a = b <;>
      simp [blockRep, MonoidAlgebra.one_def, hab]
  · intro g
    ext a b : 1
    by_cases hab : a * (g : G ⧸ K) = b <;>
      simp [blockRep, monomialRep_apply, hab]

end TwistedAlexanderB.Detection
