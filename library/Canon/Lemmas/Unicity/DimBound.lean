import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The dimension of an irreducible representation is bounded by the rank over the centre

Let `R` be a prime algebra over an algebraically closed field `k` that is a finitely generated
module over its centre `Z`, and let `M` be a simple `R`-module of finite dimension `s` over `k`.
Then `s ^ 2` is at most the rank of `R` over `Z`, that is the dimension of `Frac Z ⊗[Z] R`
over `Frac Z`.

The proof uses the Capelli sum in `d + 1` alternating arguments, `d` the rank: it vanishes on
`R`, because any `d + 1` elements of `R` are linearly dependent over `Z` and `R` is torsion-free
over the domain `Z`; it does not vanish on `s × s` matrices if `d + 1 ≤ s ^ 2`; and by
Burnside's theorem (`Unicity.exists_smul_eq_of_isSimpleModule`) `R` maps onto the ring of
`s × s` matrices.

Primeness is taken in the bare form `∀ a b, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0`.

The file holds Burnside's theorem, the Capelli sum and the bound, in this order.
-/

/-!
### Burnside's theorem

On a simple module of finite dimension over an algebraically closed field `k`, every
`k`-linear endomorphism is the action of an element of the algebra.
-/

namespace Unicity

variable (k : Type*) {R M : Type*} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] [IsSimpleModule R M]
  [FiniteDimensional k M]

/-- Burnside's theorem: on a simple module of finite dimension over an algebraically closed
field, every linear endomorphism is the action of a ring element. -/
theorem exists_smul_eq_of_isSimpleModule (g : Module.End k M) :
    ∃ r : R, ∀ m : M, g m = r • m := by
  classical
  let g' : Module.End (Module.End R M) M :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun φ m => by
        obtain ⟨c, hc⟩ :=
          (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := R) (V := M) k).2 φ
        subst hc
        simp }
  obtain ⟨b, hb⟩ := Module.Finite.fg_top (R := k) (M := M)
  obtain ⟨r, hr⟩ := jacobson_density g' b
  refine ⟨r, fun m => ?_⟩
  have hm : m ∈ Submodule.span k (b : Set M) := hb ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => exact hr x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

/-- Burnside's theorem: the action map of an algebra on a simple module of finite dimension
over an algebraically closed field is onto the algebra of all linear endomorphisms. -/
theorem lsmul_surjective :
    Function.Surjective (Algebra.lsmul k k M : R →ₐ[k] Module.End k M) := by
  intro g
  obtain ⟨r, hr⟩ := exists_smul_eq_of_isSimpleModule k (R := R) g
  exact ⟨r, LinearMap.ext fun m => (hr m).symm⟩

end Unicity

/-!
### The Capelli sum

For a ring `S` and two families `x y : Fin m → S` the Capelli sum is
`∑ σ, sign σ • (x (σ 0) * y 0 * x (σ 1) * y 1 * ⋯ * x (σ (m - 1)) * y (m - 1))`.
It is alternating and multilinear in `x`, hence vanishes on linearly dependent families
in a torsion-free algebra over a domain, while it does not vanish on a matrix ring as
soon as the family `x` may be chosen among `m` different matrix units.
-/

namespace Capelli

open Equiv Finset

variable {S : Type*} [Ring S]

/-- The Capelli sum of two families `x y : Fin m → S`:
`∑ σ, sign σ • ∏ i, (x (σ i) * y i)` with the product taken in the order of `Fin m`. -/
def capelliSum {m : ℕ} (x y : Fin m → S) : S :=
  ∑ σ : Perm (Fin m), Perm.sign σ • (List.ofFn fun i => x (σ i) * y i).prod

/-- Ring homomorphisms commute with the Capelli sum. -/
theorem map_capelliSum {T : Type*} [Ring T] (f : S →+* T) {m : ℕ} (x y : Fin m → S) :
    f (capelliSum x y) = capelliSum (f ∘ x) (f ∘ y) := by
  unfold capelliSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_list_prod, List.map_ofFn]
  congr 3
  funext i
  simp

section Algebra

variable {C : Type*} [CommRing C] [Algebra C S]

/-- The multilinear map `x ↦ x 0 * y 0 * x 1 * y 1 * ⋯`. -/
noncomputable def interleave (C : Type*) [CommRing C] [Algebra C S] {m : ℕ} (y : Fin m → S) :
    MultilinearMap C (fun _ : Fin m => S) S :=
  (MultilinearMap.mkPiAlgebraFin C m S).compLinearMap fun i => LinearMap.mulRight C (y i)

theorem interleave_apply {m : ℕ} (y x : Fin m → S) :
    interleave C y x = (List.ofFn fun i => x i * y i).prod := by
  simp [interleave, MultilinearMap.mkPiAlgebraFin_apply]

/-- The Capelli sum is the alternatization of the interleaved product. -/
theorem capelliSum_eq_alternatization {m : ℕ} (x y : Fin m → S) :
    capelliSum x y = MultilinearMap.alternatization (interleave C y) x := by
  rw [MultilinearMap.alternatization_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, interleave_apply]

/-- The Capelli sum vanishes on families `x` that are linearly dependent over a central
domain `C` over which the ring is torsion-free. -/
theorem capelliSum_eq_zero_of_not_linearIndependent [IsDomain C] [Module.IsTorsionFree C S]
    {m : ℕ} (x y : Fin m → S) (hx : ¬ LinearIndependent C x) : capelliSum x y = 0 := by
  rw [capelliSum_eq_alternatization (C := C)]
  exact AlternatingMap.map_linearDependent _ _ hx

end Algebra

section Matrix

open Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Ring K]

/-- A basis row vector times a matrix unit is a basis row vector or zero. -/
theorem single_one_vecMul_single (c i j : ι) :
    Pi.single c (1 : K) ᵥ* Matrix.single i j (1 : K) = if c = i then Pi.single j 1 else 0 := by
  ext t
  rw [Matrix.single_one_vecMul]
  by_cases h : c = i
  · subst h
    by_cases h' : j = t
    · subst h'
      simp
    · simp [h', Ne.symm h']
  · simp [h, Ne.symm h]

variable {n : ℕ} (p : Fin (n + 1) → ι × ι)

/-- The matrix units `E (p l).1 (p l).2` used as the alternating arguments. -/
def unitX (K : Type*) [Ring K] (p : Fin (n + 1) → ι × ι) (l : Fin (n + 1)) : Matrix ι ι K :=
  Matrix.single (p l).1 (p l).2 1

/-- The matrix units `E (p l).2 (p (l + 1)).1` that link consecutive arguments. -/
def unitY (K : Type*) [Ring K] (p : Fin (n + 1) → ι × ι) (l : Fin (n + 1)) : Matrix ι ι K :=
  Matrix.single (p l).2 (p (l + 1)).1 1

/-- The partial products of the permuted interleaved word, followed from the basis row vector
at `(p 0).1`: the walk survives exactly when the permutation fixes the indices used so far. -/
theorem vecMul_prod_take (hp : Function.Injective p) (σ : Perm (Fin (n + 1))) (l : ℕ)
    (hl : l ≤ n + 1) :
    Pi.single (p 0).1 (1 : K) ᵥ*
        ((List.ofFn fun i => unitX K p (σ i) * unitY K p i).take l).prod =
      if ∀ i : Fin (n + 1), i.val < l → σ i = i then Pi.single (p (Fin.ofNat (n + 1) l)).1 1
      else 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hl' : l < n + 1 := hl
    rw [List.prod_take_succ _ _ (by simpa using hl'), ← Matrix.vecMul_vecMul, ih hl'.le,
      List.getElem_ofFn]
    have hcast : Fin.ofNat (n + 1) l = ⟨l, hl'⟩ := by
      ext
      simp [Fin.ofNat, Nat.mod_eq_of_lt hl']
    have hcast' : Fin.ofNat (n + 1) (l + 1) = ⟨l, hl'⟩ + 1 := by
      ext
      simp [Fin.ofNat, Fin.val_add]
    by_cases hc : ∀ i : Fin (n + 1), i.val < l → σ i = i
    · have hX : unitX K p (σ ⟨l, hl'⟩) =
          Matrix.single (p (σ ⟨l, hl'⟩)).1 (p (σ ⟨l, hl'⟩)).2 1 := rfl
      have hY : unitY K p ⟨l, hl'⟩ =
          Matrix.single (p ⟨l, hl'⟩).2 (p (⟨l, hl'⟩ + 1)).1 1 := rfl
      rw [if_pos hc, hcast, hcast', ← Matrix.vecMul_vecMul, hX, hY, single_one_vecMul_single]
      by_cases h1 : (p ⟨l, hl'⟩).1 = (p (σ ⟨l, hl'⟩)).1
      · rw [if_pos h1, single_one_vecMul_single]
        by_cases h2 : (p (σ ⟨l, hl'⟩)).2 = (p ⟨l, hl'⟩).2
        · have hfix : σ ⟨l, hl'⟩ = ⟨l, hl'⟩ := hp (Prod.ext h1.symm h2)
          rw [if_pos h2, if_pos]
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact hc i h
          · have : i = ⟨l, hl'⟩ := Fin.ext h
            rw [this, hfix]
        · rw [if_neg h2, if_neg]
          intro hall
          exact h2 (by rw [hall ⟨l, hl'⟩ (Nat.lt_succ_self l)])
      · rw [if_neg h1, Matrix.zero_vecMul, if_neg]
        intro hall
        exact h1 (by rw [hall ⟨l, hl'⟩ (Nat.lt_succ_self l)])
    · rw [if_neg hc, Matrix.zero_vecMul, if_neg]
      intro hall
      exact hc fun i hi => hall i (Nat.lt_succ_of_lt hi)

/-- Only the identity permutation contributes to the Capelli sum of the matrix units of an
injective family of index pairs, seen from the basis row vector at `(p 0).1`. -/
theorem vecMul_capelliSum_units (hp : Function.Injective p) :
    Pi.single (p 0).1 (1 : K) ᵥ* capelliSum (unitX K p) (unitY K p) = Pi.single (p 0).1 1 := by
  unfold capelliSum
  rw [Matrix.vecMul_sum]
  have key : ∀ σ : Perm (Fin (n + 1)),
      Pi.single (p 0).1 (1 : K) ᵥ*
          (Perm.sign σ • (List.ofFn fun i => unitX K p (σ i) * unitY K p i).prod) =
        if σ = 1 then Pi.single (p 0).1 1 else 0 := by
    intro σ
    have h := vecMul_prod_take (K := K) p hp σ (n + 1) le_rfl
    rw [List.take_of_length_le (by simp)] at h
    rw [Units.smul_def, Matrix.vecMul_smul, h]
    by_cases hσ : σ = 1
    · subst hσ
      simp
    · rw [if_neg hσ, if_neg, smul_zero]
      intro hall
      exact hσ (Equiv.ext fun i => hall i i.isLt)
  rw [Finset.sum_congr rfl fun σ _ => key σ]
  simp

/-- The Capelli sum does not vanish identically on matrices over a nontrivial ring, as long as
the number of alternating arguments is at most the number of matrix units. -/
theorem exists_capelliSum_ne_zero [Nontrivial K] (hp : Function.Injective p) :
    ∃ x y : Fin (n + 1) → Matrix ι ι K, capelliSum x y ≠ 0 := by
  refine ⟨unitX K p, unitY K p, fun h => ?_⟩
  have h1 := vecMul_capelliSum_units (K := K) p hp
  rw [h, Matrix.vecMul_zero] at h1
  have h2 := congrFun h1 (p 0).1
  simp at h2

end Matrix

end Capelli

/-!
### The bound
-/

namespace Unicity

open TensorProduct

section Prime

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

/-- The centre of a prime ring has no zero divisors. -/
theorem center_noZeroDivisors_of_prime
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) :
    NoZeroDivisors (Subalgebra.center k R) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro z w h
    have h' : (z : R) * (w : R) = 0 := by
      have := congrArg Subtype.val h
      simpa using this
    have key : ∀ r : R, (z : R) * r * (w : R) = 0 := by
      intro r
      have hz : r * (z : R) = (z : R) * r := Subalgebra.mem_center_iff.mp z.2 r
      rw [← hz, mul_assoc, h', mul_zero]
    rcases hprime _ _ key with h0 | h0
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext h0)

/-- The centre of a nontrivial prime ring is a domain. -/
theorem center_isDomain_of_prime [Nontrivial R]
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) :
    IsDomain (Subalgebra.center k R) :=
  have := center_noZeroDivisors_of_prime (k := k) hprime
  NoZeroDivisors.to_isDomain _

/-- A prime ring has no torsion over its centre. -/
theorem center_smul_eq_zero_of_prime
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (z : Subalgebra.center k R) (x : R) (h : z • x = 0) : z = 0 ∨ x = 0 := by
  have h' : (z : R) * x = 0 := h
  have key : ∀ r : R, (z : R) * r * x = 0 := by
    intro r
    have hz : r * (z : R) = (z : R) * r := Subalgebra.mem_center_iff.mp z.2 r
    rw [← hz, mul_assoc, h', mul_zero]
  rcases hprime _ _ key with h0 | h0
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr h0

end Prime

section DimBound

variable {k R M : Type*} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R] [Nontrivial R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] [IsSimpleModule R M]
  [FiniteDimensional k M]

/-- The square of the dimension of a finite-dimensional simple module over a prime algebra
that is a finite module over its centre is at most the rank of the algebra over its centre
(rank in the sense of the maximal number of linearly independent elements). -/
theorem finrank_mul_self_le_finrank_center
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    [Module.Finite (Subalgebra.center k R) R] :
    Module.finrank k M * Module.finrank k M ≤ Module.finrank (Subalgebra.center k R) R := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  set d := Module.finrank (Subalgebra.center k R) R with hd
  set s := Module.finrank k M with hs
  have : IsDomain (Subalgebra.center k R) := center_isDomain_of_prime hprime
  let _ : Algebra (Subalgebra.center k R) R := Algebra.ofModule
    (fun z x y => mul_assoc (z : R) x y)
    (fun z x y => by
      change x * ((z : R) * y) = (z : R) * (x * y)
      rw [← mul_assoc, Subalgebra.mem_center_iff.mp z.2 x, mul_assoc])
  have : Module.IsTorsionFree (Subalgebra.center k R) R :=
    Module.IsTorsionFree.of_smul_eq_zero (center_smul_eq_zero_of_prime hprime)
  -- the representation as a surjective ring homomorphism onto a matrix ring
  let b := Module.finBasis k M
  let e : Module.End k M ≃ₐ[k] Matrix (Fin s) (Fin s) k := LinearMap.toMatrixAlgEquiv b
  let π : R →+* Matrix (Fin s) (Fin s) k :=
    e.toRingEquiv.toRingHom.comp (Module.toModuleEnd k (S := R) M)
  have hπ : Function.Surjective π := by
    intro A
    obtain ⟨g, hg⟩ := e.surjective A
    obtain ⟨r, hr⟩ := exists_smul_eq_of_isSimpleModule k (R := R) g
    refine ⟨r, ?_⟩
    have : Module.toModuleEnd k (S := R) M r = g := LinearMap.ext fun m => (hr m).symm
    simp [π, this, hg]
  -- an injective family of `d + 1` index pairs
  have hcard : Fintype.card (Fin (d + 1)) ≤ Fintype.card (Fin s × Fin s) := by
    simpa using hlt
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨X, Y, hXY⟩ := Capelli.exists_capelliSum_ne_zero (K := k)
    (p : Fin (d + 1) → Fin s × Fin s) p.injective
  choose x hx using fun i => hπ (X i)
  choose y hy using fun i => hπ (Y i)
  have hdep : ¬ LinearIndependent (Subalgebra.center k R) x := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
    omega
  have h0 := Capelli.capelliSum_eq_zero_of_not_linearIndependent
    (C := Subalgebra.center k R) x y hdep
  apply hXY
  have := Capelli.map_capelliSum π x y
  rw [h0, map_zero] at this
  rw [this]
  congr 1 <;> funext i <;> simp [hx, hy]

/-- The square of the dimension of a finite-dimensional simple module over a prime algebra
that is a finite module over its centre `Z` is at most the dimension of `Frac Z ⊗[Z] R` over
the fraction field `Frac Z`. -/
theorem finrank_sq_le_finrank_fractionRing_center
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    [Module.Finite (Subalgebra.center k R) R] :
    Module.finrank k M ^ 2 ≤
      Module.finrank (FractionRing (Subalgebra.center k R))
        (FractionRing (Subalgebra.center k R) ⊗[Subalgebra.center k R] R) := by
  have : IsDomain (Subalgebra.center k R) := center_isDomain_of_prime hprime
  rw [(TensorProduct.isBaseChange (Subalgebra.center k R) R
    (FractionRing (Subalgebra.center k R))).finrank_eq, sq]
  exact finrank_mul_self_le_finrank_center hprime

/-- The same bound, with module-finiteness over the centre given by a finite spanning set. -/
theorem finrank_sq_le_of_span_eq_top
    (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (t : Finset R) (ht : Submodule.span (Subalgebra.center k R) (t : Set R) = ⊤) :
    Module.finrank k M ^ 2 ≤
      Module.finrank (FractionRing (Subalgebra.center k R))
        (FractionRing (Subalgebra.center k R) ⊗[Subalgebra.center k R] R) :=
  have : Module.Finite (Subalgebra.center k R) R := ⟨⟨t, ht⟩⟩
  finrank_sq_le_finrank_fractionRing_center hprime

end DimBound

end Unicity
