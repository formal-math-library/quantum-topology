/-
Values of twisted products of cochains on chains.
-/
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.TwistedCup
import Mathlib.Algebra.Module.Opposite

/-!
# Values of twisted products on chains

The value on a chain of the twisted product of two cochains is additive in both, conjugate linear
in the first and linear in the second for scalars on the right; it vanishes on a chain carried by
`S` when one of the cochains vanishes on `S`, and it satisfies the formula of Stokes.  These are
the rules by which linking and intersection numbers are computed on cochains.

## Main results

* `TopologicalFour.InfiniteRank.cupValue_singularChainBoundary`: the formula of Stokes.
* `TopologicalFour.InfiniteRank.twistedCoboundary_twistedCoboundary`: the twisted coboundary
  squares to zero.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing MulOpposite
open TopManifold TopManifold.IsEquivariantL2Signature SingularSimplex

noncomputable section

namespace TopologicalFour.InfiniteRank

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}
  {p q n : ℕ} {S : Set X}

/-- The value on a chain of a cochain multiplied on the right. -/
theorem linearCombination_mul_right
    (f : singularCochain X (MonoidAlgebra ℂ Γ) n) (r : MonoidAlgebra ℂ Γ)
    (c : singularChain X n) :
    Finsupp.linearCombination ℤ (fun σ => f σ * r) c = Finsupp.linearCombination ℤ f c * r := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_mul, smul_mul_assoc]

/-- The value on a chain of a cochain multiplied on the left. -/
theorem linearCombination_mul_left
    (f : singularCochain X (MonoidAlgebra ℂ Γ) n) (r : MonoidAlgebra ℂ Γ)
    (c : singularChain X n) :
    Finsupp.linearCombination ℤ (fun σ => r * f σ) c = r * Finsupp.linearCombination ℤ f c := by
  simp only [Finsupp.linearCombination_apply, Finsupp.mul_sum, mul_smul_comm]

/-- The twisted coboundary, as a map of right modules. -/
def twistedCoboundary (a : singularCochain X Γ 1) (n : ℕ) :
    singularCochain X (MonoidAlgebra ℂ Γ) n →ₗ[(MonoidAlgebra ℂ Γ)ᵐᵒᵖ]
      singularCochain X (MonoidAlgebra ℂ Γ) (n + 1) where
  toFun := equivariantCoboundary a
  map_add' φ φ' := funext fun σ => by
    simp only [equivariantCoboundary, Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' r φ := funext fun σ => by
    simp only [equivariantCoboundary, RingHom.id_apply, Pi.smul_apply,
      MulOpposite.smul_eq_mul_unop, add_mul, Finset.sum_mul, mul_assoc, smul_mul_assoc]

/-- The linear map is the twisted coboundary. -/
@[simp] theorem twistedCoboundary_apply (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) :
    twistedCoboundary a n φ = equivariantCoboundary a φ := rfl

/-- The value on the chain `c` of the twisted product with the cochain `φ`, as a map of right
modules in the second cochain. -/
def cupValue (a : singularCochain X Γ 1) (p q n : ℕ) (c : singularChain X n)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) :
    singularCochain X (MonoidAlgebra ℂ Γ) q →ₗ[(MonoidAlgebra ℂ Γ)ᵐᵒᵖ] MonoidAlgebra ℂ Γ where
  toFun ψ := Finsupp.linearCombination ℤ (twistedCup a p q n φ ψ) c
  map_add' ψ ψ' := by
    have h : twistedCup a p q n φ (ψ + ψ') = twistedCup a p q n φ ψ + twistedCup a p q n φ ψ' :=
      funext fun σ => by simp [twistedCup, mul_add]
    simp only [h, Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add]
  map_smul' r ψ := by
    have h : twistedCup a p q n φ (r • ψ) = fun σ => twistedCup a p q n φ ψ σ * r.unop :=
      funext fun σ => by simp [twistedCup, MulOpposite.smul_eq_mul_unop, mul_assoc]
    simp [h, linearCombination_mul_right, MulOpposite.smul_eq_mul_unop]

/-- The value is the one of the twisted product. -/
theorem cupValue_apply (c : singularChain X n) (φ : singularCochain X (MonoidAlgebra ℂ Γ) p)
    (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue a p q n c φ ψ = Finsupp.linearCombination ℤ (twistedCup a p q n φ ψ) c := rfl

/-- The equivariant intersection number is a value of a twisted product. -/
theorem equivariantPairing_eq_cupValue (z : singularChain X 4)
    (φ ψ : singularCochain X (MonoidAlgebra ℂ Γ) 2) :
    equivariantPairing a z φ ψ = cupValue a 2 2 4 z φ ψ := rfl

/-- The value is additive in the first cochain. -/
theorem cupValue_add_left (c : singularChain X n) (φ φ' : singularCochain X (MonoidAlgebra ℂ Γ) p)
    (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue a p q n c (φ + φ') ψ = cupValue a p q n c φ ψ + cupValue a p q n c φ' ψ := by
  have h : twistedCup a p q n (φ + φ') ψ = twistedCup a p q n φ ψ + twistedCup a p q n φ' ψ :=
    funext fun σ => by simp [twistedCup, adjointElement_add, add_mul]
  simp only [cupValue_apply, h, Finsupp.linearCombination_apply, Pi.add_apply, smul_add,
    Finsupp.sum_add]

/-- The value respects differences in the first cochain. -/
theorem cupValue_sub_left (c : singularChain X n) (φ φ' : singularCochain X (MonoidAlgebra ℂ Γ) p)
    (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue a p q n c (φ - φ') ψ = cupValue a p q n c φ ψ - cupValue a p q n c φ' ψ := by
  rw [eq_sub_iff_add_eq, ← cupValue_add_left, sub_add_cancel]

/-- The value is conjugate linear in the first cochain. -/
theorem cupValue_smul_left (c : singularChain X n) (r : (MonoidAlgebra ℂ Γ)ᵐᵒᵖ)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue a p q n c (r • φ) ψ = adjointElement r.unop * cupValue a p q n c φ ψ := by
  have h : twistedCup a p q n (r • φ) ψ =
      fun σ => adjointElement r.unop * twistedCup a p q n φ ψ σ := funext fun σ => by
    simp [twistedCup, MulOpposite.smul_eq_mul_unop, adjointElement_mul, mul_assoc]
  simp [cupValue_apply, h, linearCombination_mul_left]

/-! ### Cochains vanishing on a subspace -/

omit [Group Γ] in
/-- A face of a simplex of `S` lies in `S`. -/
theorem forall_toMap_map_mem {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (hσ : ∀ s, toMap σ s ∈ S)
    (s : stdSimplex ℝ (Fin (m + 1))) :
    toMap ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) s ∈ S := by
  rw [toMap_map_op_apply]
  exact hσ _

/-- The value on a chain of `S` is zero when the first cochain vanishes on `S`. -/
theorem cupValue_eq_zero_of_left {c : singularChain X n} (hc : c ∈ singularChainsIn X S n)
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) p} (hφ : φ ∈ vanishingCochains S p)
    (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) : cupValue a p q n c φ ψ = 0 := by
  refine linearCombination_eq_zero_of_mem_relativeCochains (R := ℤ)
    (mem_relativeCochains_iff_forall.2 fun σ hσ => ?_) hc
  rw [twistedCup, mem_relativeCochains_iff_forall.1 hφ _ (forall_toMap_map_mem _ hσ),
    adjointElement_zero, zero_mul]

/-- The value on a chain of `S` is zero when the second cochain vanishes on `S`. -/
theorem cupValue_eq_zero_of_right {c : singularChain X n} (hc : c ∈ singularChainsIn X S n)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) {ψ : singularCochain X (MonoidAlgebra ℂ Γ) q}
    (hψ : ψ ∈ vanishingCochains S q) : cupValue a p q n c φ ψ = 0 := by
  refine linearCombination_eq_zero_of_mem_relativeCochains (R := ℤ)
    (mem_relativeCochains_iff_forall.2 fun σ hσ => ?_) hc
  rw [twistedCup, mem_relativeCochains_iff_forall.1 hψ _ (forall_toMap_map_mem _ hσ),
    mul_zero, mul_zero]

/-- The value on a chain of `S` sees only the restriction of the first cochain to `S`. -/
theorem cupValue_congr_left {c : singularChain X n} (hc : c ∈ singularChainsIn X S n)
    {φ φ' : singularCochain X (MonoidAlgebra ℂ Γ) p} (h : φ - φ' ∈ vanishingCochains S p)
    (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue a p q n c φ ψ = cupValue a p q n c φ' ψ := by
  rw [← sub_eq_zero, ← cupValue_sub_left, cupValue_eq_zero_of_left hc h]

/-- The value on a chain of `S` sees only the restriction of the second cochain to `S`. -/
theorem cupValue_congr_right {c : singularChain X n} (hc : c ∈ singularChainsIn X S n)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) {ψ ψ' : singularCochain X (MonoidAlgebra ℂ Γ) q}
    (h : ψ - ψ' ∈ vanishingCochains S q) :
    cupValue a p q n c φ ψ = cupValue a p q n c φ ψ' := by
  rw [← sub_eq_zero, ← map_sub, cupValue_eq_zero_of_right hc φ h]

/-! ### The formula of Stokes -/

/-- **The formula of Stokes** for the twisted product. -/
theorem cupValue_singularChainBoundary (ha : IsGroupCocycle a) (p q : ℕ)
    (w : singularChain X (p + q + 1)) (φ : singularCochain X (MonoidAlgebra ℂ Γ) p)
    (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue a p q (p + q) (singularChainBoundary X (p + q + 1) w) φ ψ =
      cupValue a (p + 1) q (p + q + 1) w (equivariantCoboundary a φ) ψ +
        (-1 : ℤ) ^ p • cupValue a p (q + 1) (p + q + 1) w φ (equivariantCoboundary a ψ) := by
  rw [cupValue_apply, cupValue_apply, cupValue_apply,
    ← linearCombination_singularCoboundary_eq (R := ℤ), singularCoboundary_twistedCup ha]
  simp only [Finsupp.linearCombination_apply, Pi.add_apply, Pi.smul_apply, smul_add,
    Finsupp.sum_add, Finsupp.smul_sum, smul_comm ((-1 : ℤ) ^ p)]

/-- The twisted coboundary squares to zero. -/
theorem twistedCoboundary_twistedCoboundary (ha : IsGroupCocycle a)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) :
    equivariantCoboundary a (equivariantCoboundary a φ) = 0 := by
  funext σ
  have key := alternating_faces_sq (SSet.stdSimplex.{0}.obj ⦋n + 2⦌) n (trivialised a σ φ)
    (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  simp only [sum_trivialised_δ ha] at key
  simpa [trivialised, edgeFromZero, edgeValue_self ha, ← MonoidAlgebra.one_def] using key

end TopologicalFour.InfiniteRank

end
