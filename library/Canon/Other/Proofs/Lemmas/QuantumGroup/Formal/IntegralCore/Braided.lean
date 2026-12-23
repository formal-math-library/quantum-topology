import Canon.Other.Proofs.Lemmas.Algebra.CompletedBaseChange
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CorePowers
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Completion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.IntegralPart
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RootWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.LegTensor

/-!
# The braided tensor powers of the integral core

In the transmuted, or braided, tensor power the leg `i` of a homogeneous tensor carries the
element `K` of the sum of the weights of the legs to its right. The braid operators and the
closure by caps act on it, where on the plain tensor power they change the parity of the
exponents of the `K`.

For a family of homogeneous elements `e` of `U_ℏ` with weights `wt` and scaling factors `s` the
braided core is the integral part of the lattice spanned by the transmuted tensors of the `e`; with
all weights taken zero it is the plain module of the family. Its completion along the `(q; q)ₖ`
takes the place of the completed modules of Habiro and Lê, Section 7.

## Main definitions

* `Canon.FormalQuantumGroup.transmutedTensor`: tensors with the tails of the weights.
* `Canon.FormalQuantumGroup.braidedCore`, `braidedCompletion`: the core and its completion.

## Main results

* `Canon.FormalQuantumGroup.transmutedTensor_mul`: products up to powers of `v`.
* `Canon.FormalQuantumGroup.mul_mem_braidedCore`: the core is closed under products.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*} {a : I → I → ℤ} {D : CartanDatum I} {d : I → ℂˣ} {n : ℕ}

variable [Fintype I]

variable (a d) in
/-- The element `K` of the sum of the weights to the right of the leg `i`. -/
def weightTail (γ : Fin n → I →₀ ℤ) (i : Fin n) : RootPower a d 1 :=
  rootLeg a d 0 (K a d (∑ j ∈ Finset.Ioi i, γ j))

variable (a d) in
/-- The transmuted tensor of elements of weights `γ`: the leg `i` carries the tail of the weights
to its right. -/
def transmutedTensor (γ : Fin n → I →₀ ℤ) :
    MultilinearMap (PowerSeries ℂ) (fun _ : Fin n ↦ RootPower a d 1) (RootPower a d n) :=
  (legTensor a d n).compLinearMap
    fun i ↦ LinearMap.mulRight (PowerSeries ℂ) (weightTail a d γ i)

theorem transmutedTensor_apply (γ : Fin n → I →₀ ℤ) (x : Fin n → RootPower a d 1) :
    transmutedTensor a d γ x = legTensor a d n fun i ↦ x i * weightTail a d γ i := by
  simp [transmutedTensor]

theorem weightTail_add [DecidableEq I] (γ δ : Fin n → I →₀ ℤ) (i : Fin n) :
    weightTail a d (γ + δ) i = weightTail a d γ i * weightTail a d δ i := by
  simp only [weightTail, ← map_mul, K_mul_K, Pi.add_apply, Finset.sum_add_distrib]

/-- Without weights the transmuted tensor is the plain one. -/
theorem transmutedTensor_zero [DecidableEq I] (x : Fin n → RootPower a d 1) :
    transmutedTensor a d 0 x = legTensor a d n x := by
  simp [transmutedTensor_apply, weightTail, K_zero_eq_one]

/-- Transmuted tensors multiply leg by leg up to powers of `v`. -/
theorem transmutedTensor_mul [DecidableEq I] (γ δ : Fin n → I →₀ ℤ)
    (x y : Fin n → RootPower D.a d 1) (hd : ∀ i, (d i : ℂ) = D.d i)
    (hy : ∀ i, IsRootWeight D d (δ i) (y i)) :
    transmutedTensor D.a d γ x * transmutedTensor D.a d δ y =
      parameterHom (T (∑ i, D.form (∑ j ∈ Finset.Ioi i, γ j) (δ i))) •
        transmutedTensor D.a d (γ + δ) fun i ↦ x i * y i := by
  have hT : parameterHom (T (∑ i, D.form (∑ j ∈ Finset.Ioi i, γ j) (δ i))) =
      ∏ i, parameterHom (T (D.form (∑ j ∈ Finset.Ioi i, γ j) (δ i))) := by
    classical
    rw [← map_prod]
    congr 1
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi,
      LaurentPolynomial.T_add, ih]
  rw [transmutedTensor_apply, transmutedTensor_apply, transmutedTensor_apply, legTensor_mul, hT,
    ← MultilinearMap.map_smul_univ]
  congr 1
  funext i
  rw [weightTail_add, mul_assoc (x i), ← mul_assoc (weightTail D.a d γ i) (y i)]
  conv_lhs => rw [show weightTail D.a d γ i * y i = _ from (hy i).K_mul hd _, ← parameterHom_T]
  rw [smul_mul_assoc, mul_smul_comm]
  simp only [weightTail, mul_assoc]

section Core

variable {ι : Type*} (e : ι → FormalQuantumGroup a d) (wt : ι → I →₀ ℤ) (s : ι → PowerSeries ℂ)

/-- The transmuted tensors of a family. -/
def braidedBasis (J : Fin n → ι) : RootPower a d n :=
  transmutedTensor a d (wt ∘ J) fun i ↦ rootLeg a d 0 (e (J i))

/-- The braided core: the integral part of the lattice of the transmuted tensors. -/
def braidedCore (n : ℕ) : AddSubgroup (RootPower a d n) :=
  integralPart (braidedBasis e wt (n := n)) fun J ↦ ∏ i, s (J i)

/-- The completion of the braided core along the `(q; q)ₖ`. -/
def braidedCompletion (n : ℕ) : AddSubgroup (RootPower a d n) :=
  integralCompletion (braidedCore e wt s n)

/-- The part of weight `γ` of the lattice of a family in one leg. -/
def weightLattice (γ : I →₀ ℤ) : Submodule ↥rootCyclotomicRing (RootPower a d 1) :=
  dilatation (fun J : {J // wt J = γ} ↦ rootLeg a d 0 (e J)) fun J ↦ s J

/-- The part of weight `γ` of the integral lattice of a family in one leg. -/
def weightSpan (γ : I →₀ ℤ) : Submodule ↥parameterHom.range (RootPower a d 1) :=
  parameterSpan fun J : {J // wt J = γ} ↦ rootLeg a d 0 (e J)

variable {e wt s}

/-- A transmuted tensor of elements of the weight lattices is in the lattice of the braided
core. -/
theorem transmutedTensor_mem_dilatation {γ : Fin n → I →₀ ℤ} {x : Fin n → RootPower a d 1}
    (hx : ∀ i, x i ∈ weightLattice e wt s (γ i)) :
    transmutedTensor a d γ x ∈ dilatation (braidedBasis e wt (n := n)) fun J ↦ ∏ i, s (J i) := by
  refine Submodule.span_mono ?_ (multilinearMap_mem_span (transmutedTensor a d γ) _ _ hx)
  rintro _ ⟨J, rfl⟩
  refine ⟨fun i ↦ (J i).1, ?_⟩
  simp only [MultilinearMap.map_smul_univ, braidedBasis]
  congr
  exact funext fun i ↦ (J i).2

/-- A transmuted tensor of elements of the integral weight lattices is in the integral lattice of
the braided core. -/
theorem transmutedTensor_mem_parameterSpan {γ : Fin n → I →₀ ℤ} {x : Fin n → RootPower a d 1}
    (hx : ∀ i, x i ∈ weightSpan e wt (γ i)) :
    transmutedTensor a d γ x ∈ parameterSpan (braidedBasis e wt (n := n)) := by
  refine Submodule.span_mono ?_ (multilinearMap_mem_span (transmutedTensor a d γ) _ _ hx)
  rintro _ ⟨J, rfl⟩
  refine ⟨fun i ↦ (J i).1, ?_⟩
  simp only [braidedBasis]
  congr
  exact funext fun i ↦ (J i).2

/-- A transmuted tensor of elements that lie in both weight lattices of their legs is in the
braided core. -/
theorem transmutedTensor_mem_braidedCore {γ : Fin n → I →₀ ℤ} {x : Fin n → RootPower a d 1}
    (h1 : ∀ i, x i ∈ weightLattice e wt s (γ i)) (h2 : ∀ i, x i ∈ weightSpan e wt (γ i)) :
    transmutedTensor a d γ x ∈ braidedCore e wt s n :=
  ⟨transmutedTensor_mem_dilatation h1, transmutedTensor_mem_parameterSpan h2⟩

/-- The braided core is stable under the `(q; q)ₖ`, as `ℤ[v, v⁻¹]` contains them. -/
theorem rootPochhammer_smul_mem_braidedCore (j : ℕ) {x : RootPower a d n}
    (hx : x ∈ braidedCore e wt s n) : rootPochhammer ℂ j • x ∈ braidedCore e wt s n := by
  rw [show rootPochhammer ℂ j = parameterHom (qPochhammer (T 2) j) by
    simp only [rootPochhammer, qPochhammer, map_prod, map_sub, map_one, map_pow, parameterHom_T]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 4
    simp]
  exact parameterHom_smul_mem_integralPart _ hx

end Core

/-- The braided core is closed under products when both weight lattices are. -/
theorem mul_mem_braidedCore [DecidableEq I] {ι : Type*} {e : ι → FormalQuantumGroup D.a d}
    {wt : ι → I →₀ ℤ} {s : ι → PowerSeries ℂ}
    (hd : ∀ i, (d i : ℂ) = D.d i) (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J)))
    (h1 : ∀ J K, rootLeg D.a d 0 (e J * e K) ∈ weightSpan e wt (wt J + wt K))
    (h2 : ∀ J K, (s J * s K) • rootLeg D.a d 0 (e J * e K) ∈ weightLattice e wt s (wt J + wt K))
    {x y : RootPower D.a d n} (hx : x ∈ braidedCore e wt s n) (hy : y ∈ braidedCore e wt s n) :
    x * y ∈ braidedCore e wt s n := by
  refine map₂_mem_integralPart (LinearMap.mul (PowerSeries ℂ) (RootPower D.a d n))
    (fun J K ↦ ?_) (fun J K ↦ ?_) hx hy <;>
    rw [LinearMap.mul_apply', braidedBasis, braidedBasis,
      transmutedTensor_mul (wt ∘ J) (wt ∘ K) _ _ hd fun i ↦ hwt (K i)]
  · refine (parameterSpan _).smul_mem (⟨_, _, rfl⟩ : ↥parameterHom.range)
      (transmutedTensor_mem_parameterSpan fun i ↦ ?_)
    simpa only [← map_mul, Pi.add_apply, Function.comp_apply] using h1 (J i) (K i)
  · rw [smul_comm, ← Finset.prod_mul_distrib, ← MultilinearMap.map_smul_univ]
    refine (dilatation _ _).smul_mem (⟨_, parameterHom_mem _⟩ : rootCyclotomicRing)
      (transmutedTensor_mem_dilatation fun i ↦ ?_)
    simpa only [← map_mul, Pi.add_apply, Function.comp_apply] using h2 (J i) (K i)

end Canon.FormalQuantumGroup

end
