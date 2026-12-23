/-
Tensor powers of lattices in coordinate spaces: finite generation, spanning and fractions.
-/
import Canon.Lemmas.QuantumInvariant.TensorLattice
import Canon.QuantumInvariant.LinkValue
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Tensor powers of lattices: finite generation, spanning and fractions

Let `A` be a commutative ring, `K` a field that is an `A`-algebra and `M` an `A`-submodule of a
coordinate space `ι → K`.  Its `n`-fold tensor power `QuantumInvariant.tpow M n` is spanned by
the pure tensors `f ↦ ∏ j, x j (f j)` of families of `n` elements of `M`.  The pure tensor is
multilinear in the family, so a property that passes to linear combinations can be checked on
pure tensors of generators.

## Main results

* `QuantumInvariant.tpow_fg`: the tensor powers of a finitely generated lattice are finitely
  generated.
* `QuantumInvariant.span_tpow_eq_top`: if the lattice spans the coordinate space over `K`, then
  so do its tensor powers.
* `QuantumInvariant.tpow_descent`: if a matrix sends the lattice to vectors whose coordinates
  are fractions of elements of `A`, then so do its tensor powers on the tensor powers of the
  lattice.
-/

namespace QuantumInvariant

open IsLinkValue

/-- A multilinear map sends a family of elements of the spans of given sets into the span of its
values on the families of elements of these sets. -/
theorem multilinear_mem_span_of_forall_mem_span {R : Type*} [CommSemiring R] {κ : Type*} [Fintype κ]
    {E F : Type*} [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
    (φ : MultilinearMap R (fun _ : κ => E) F) (s : κ → Set E) (x : κ → E)
    (hx : ∀ j, x j ∈ Submodule.span R (s j)) :
    φ x ∈ Submodule.span R {z | ∃ y : κ → E, (∀ j, y j ∈ s j) ∧ z = φ y} := by
  classical
  suffices h : ∀ (T : Finset κ) (x : κ → E), (∀ j ∈ T, x j ∈ Submodule.span R (s j)) →
      (∀ j ∉ T, x j ∈ s j) →
      φ x ∈ Submodule.span R {z | ∃ y : κ → E, (∀ j, y j ∈ s j) ∧ z = φ y} from
    h Finset.univ x (fun j _ => hx j) fun j hj => absurd (Finset.mem_univ j) hj
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro x _ hx
    exact Submodule.subset_span ⟨x, fun j => hx j (Finset.notMem_empty j), rfl⟩
  | insert a T ha ih =>
    intro x hx hx'
    have key : ∀ u ∈ Submodule.span R (s a), φ (Function.update x a u) ∈
        Submodule.span R {z | ∃ y : κ → E, (∀ j, y j ∈ s j) ∧ z = φ y} := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        refine ih _ (fun j hj => ?_) fun j hj => ?_
        · have hja : j ≠ a := fun h => ha (h ▸ hj)
          rw [Function.update_of_ne hja]
          exact hx j (Finset.mem_insert_of_mem hj)
        · by_cases hja : j = a
          · subst hja
            rw [Function.update_self]
            exact hu
          · rw [Function.update_of_ne hja]
            exact hx' j fun h => (Finset.mem_insert.1 h).elim hja hj
      | zero =>
        rw [φ.map_update_zero]
        exact Submodule.zero_mem _
      | add u v _ _ hu hv =>
        rw [φ.map_update_add]
        exact Submodule.add_mem _ hu hv
      | smul c u _ hu =>
        rw [φ.map_update_smul]
        exact Submodule.smul_mem _ c hu
    have h := key (x a) (hx a (Finset.mem_insert_self a T))
    rwa [Function.update_eq_self] at h

variable {K : Type*} [Field K] {ι : Type*}

/-- The pure tensor of a family of `n` vectors of a coordinate space, as a function on
`Fin n → ι`; it is multilinear in the family over every ring of scalars of the field. -/
def pureTensorMap (R : Type*) [CommSemiring R] [Algebra R K] (n : ℕ) :
    MultilinearMap R (fun _ : Fin n => ι → K) ((Fin n → ι) → K) :=
  MultilinearMap.pi fun f : Fin n → ι =>
    (MultilinearMap.mkPiAlgebra R (Fin n) K).compLinearMap fun j => LinearMap.proj (f j)

/-- The value of a pure tensor. -/
theorem pureTensorMap_apply (R : Type*) [CommSemiring R] [Algebra R K] (n : ℕ)
    (x : Fin n → ι → K) (f : Fin n → ι) : pureTensorMap R n x f = ∏ j, x j (f j) :=
  rfl

variable {A : Type*} [CommRing A] [Algebra A K] [Fintype ι] {M : Submodule A (ι → K)}

/-- The tensor power of the span of a set is spanned by the pure tensors of families of elements
of the set. -/
theorem tpow_span_eq (G : Set (ι → K)) (n : ℕ) :
    tpow (Submodule.span A G) n =
      Submodule.span A {z | ∃ y : Fin n → ι → K, (∀ j, y j ∈ G) ∧ z = pureTensorMap A n y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact multilinear_mem_span_of_forall_mem_span (pureTensorMap A n) (fun _ => G) x hx
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, fun j => Submodule.subset_span (hy j), rfl⟩

/-- The tensor powers of a finitely generated lattice are finitely generated. -/
theorem tpow_fg (hfg : M.FG) (n : ℕ) : (tpow M n).FG := by
  obtain ⟨G, hG, rfl⟩ := Submodule.fg_def.1 hfg
  rw [tpow_span_eq]
  refine Submodule.fg_span ?_
  have h : {z | ∃ y : Fin n → ι → K, (∀ j, y j ∈ G) ∧ z = pureTensorMap A n y} =
      pureTensorMap A n '' Set.pi Set.univ fun _ : Fin n => G := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, fun j _ => hy j, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, fun j => hy j (Set.mem_univ j), rfl⟩
  rw [h]
  exact (Set.Finite.pi fun _ => hG).image _

/-- If a lattice spans its coordinate space over the field, so do its tensor powers. -/
theorem span_tpow_eq_top (hspan : Submodule.span K (M : Set (ι → K)) = ⊤) (n : ℕ) :
    Submodule.span K ((tpow M n : Submodule A ((Fin n → ι) → K)) : Set ((Fin n → ι) → K)) =
      ⊤ := by
  classical
  rw [eq_top_iff, ← (Pi.basisFun K (Fin n → ι)).span_eq, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  have h1 : Pi.basisFun K (Fin n → ι) f =
      pureTensorMap K n fun j => (Pi.single (f j) 1 : ι → K) := by
    ext g
    rw [Pi.basisFun_apply, pureTensorMap_apply]
    simp only [Pi.single_apply]
    rw [Finset.prod_ite_zero]
    simp only [Finset.mem_univ, forall_true_left, Finset.prod_const_one]
    congr 1
    exact propext funext_iff
  rw [h1]
  have h2 := multilinear_mem_span_of_forall_mem_span (pureTensorMap K n)
    (fun _ => (M : Set (ι → K))) (fun j => (Pi.single (f j) 1 : ι → K)) fun j => by
      rw [hspan]
      exact Submodule.mem_top
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨y, hy, rfl⟩
  exact Submodule.subset_span ⟨y, hy, rfl⟩

/-- The tensor power of a matrix acts on a pure tensor factor by factor. -/
theorem powOp_mulVec_pureTensorMap (h : Matrix ι ι K) (n : ℕ) (x : Fin n → ι → K)
    (f : Fin n → ι) :
    (powOp h : Matrix (Fin n → ι) (Fin n → ι) K).mulVec (pureTensorMap K n x) f =
      ∏ j, h.mulVec (x j) (f j) := by
  simp only [Matrix.mulVec, dotProduct, powOp, Matrix.of_apply, pureTensorMap_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun g _ => Finset.prod_mul_distrib.symm

/-- If a matrix sends the elements of a lattice to vectors whose coordinates are fractions of
elements of the ring, then its tensor powers send the elements of the tensor powers of the
lattice to such vectors. -/
theorem tpow_descent [IsDomain A] (hinj : Function.Injective (algebraMap A K))
    (h : Matrix ι ι K)
    (hdesc : ∀ m ∈ M, ∀ i, ∃ a b : A, b ≠ 0 ∧
      h.mulVec m i = algebraMap A K a / algebraMap A K b) (n : ℕ) :
    ∀ z ∈ tpow M n, ∀ f, ∃ a b : A, b ≠ 0 ∧
      (powOp h : Matrix (Fin n → ι) (Fin n → ι) K).mulVec z f =
        algebraMap A K a / algebraMap A K b := by
  have hne : ∀ b : A, b ≠ 0 → algebraMap A K b ≠ 0 := fun b hb =>
    (map_ne_zero_iff _ hinj).2 hb
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    intro f
    choose a b hb hab using fun j => hdesc (x j) (hx j) (f j)
    refine ⟨∏ j, a j, ∏ j, b j, Finset.prod_ne_zero_iff.2 fun j _ => hb j, ?_⟩
    refine (powOp_mulVec_pureTensorMap h n x f).trans ?_
    rw [map_prod, map_prod, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => hab j
  | zero =>
    intro f
    refine ⟨0, 1, one_ne_zero, ?_⟩
    rw [Matrix.mulVec_zero, map_zero, zero_div]
    rfl
  | add z w _ _ hz hw =>
    intro f
    obtain ⟨a, b, hb, hab⟩ := hz f
    obtain ⟨a', b', hb', hab'⟩ := hw f
    refine ⟨a * b' + b * a', b * b', mul_ne_zero hb hb', ?_⟩
    rw [Matrix.mulVec_add, Pi.add_apply, hab, hab', div_add_div _ _ (hne b hb) (hne b' hb'),
      map_add, map_mul, map_mul, map_mul]
  | smul c z _ hz =>
    intro f
    obtain ⟨a, b, hb, hab⟩ := hz f
    refine ⟨c * a, b, hb, ?_⟩
    rw [Matrix.mulVec_smul, Pi.smul_apply, hab, Algebra.smul_def, map_mul, mul_div_assoc]

end QuantumInvariant
