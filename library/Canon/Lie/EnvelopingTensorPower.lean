import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Canon.Lemmas.PiTensorProduct.LiftCommute

/-!
# Tensor powers of the universal enveloping algebra

The `n`-th tensor power `U(g)^{⊗ n}` of the universal enveloping algebra of a Lie algebra `g`
over a commutative ring `k` is Mathlib's `⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g`, with
Mathlib's algebra structure; formal series in `ℏ` with such coefficients are Mathlib's
`PowerSeries` of it.  This file defines the operations between these tensor powers that come
from the Hopf algebra structure of `U(g)`.

## Main definitions

* `UniversalEnvelopingAlgebra.legs`: leg notation `a ↦ a_{e 1, …, e m}`.
* `UniversalEnvelopingAlgebra.comul`, `UniversalEnvelopingAlgebra.counit`: the coproduct and
  the counit of `U(g)`.
* `UniversalEnvelopingAlgebra.comulAt`, `UniversalEnvelopingAlgebra.counitAt`: the coproduct
  and the counit applied in one tensor factor.
* `UniversalEnvelopingAlgebra.diag`, `UniversalEnvelopingAlgebra.invariants`: the diagonal copy
  of `g` in a tensor power and the invariants of the diagonal adjoint action.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-- Elements in different tensor factors commute. -/
theorem single_commute (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    (a b : UniversalEnvelopingAlgebra k g) :
    Commute
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i a)
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) j b) := by
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply]
  exact Commute.tprod
    (Pi.mulSingle_commute (f := fun _ : Fin n => UniversalEnvelopingAlgebra k g) hij a b)

/-- The element `x` of `g` placed in the tensor factor `i` of the `n`-th tensor power. -/
noncomputable def legι (n : ℕ) (i : Fin n) :
    g →ₗ[k] ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g :=
  (PiTensorProduct.singleAlgHom (R := k)
    (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i).toLinearMap ∘ₗ
      (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap

theorem legι_apply (n : ℕ) (i : Fin n) (x : g) :
    legι k g n i x = PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i (ι k x) := rfl

theorem legι_commute (n : ℕ) {i j : Fin n} (hij : i ≠ j) (x y : g) :
    Commute (legι k g n i x) (legι k g n j y) :=
  single_commute k g n hij _ _

theorem legι_lie (n : ℕ) (i : Fin n) (x y : g) :
    legι k g n i ⁅x, y⁆ = legι k g n i x * legι k g n i y - legι k g n i y * legι k g n i x := by
  simp only [legι_apply, LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul]

theorem legSum_map_lie (n : ℕ) (s : Finset (Fin n)) (x y : g) :
    (∑ i ∈ s, legι k g n i) ⁅x, y⁆ =
      ⁅(∑ i ∈ s, legι k g n i) x, (∑ i ∈ s, legι k g n i) y⁆ := by
  calc (∑ i ∈ s, legι k g n i) ⁅x, y⁆
      = ∑ i ∈ s, (legι k g n i x * legι k g n i y - legι k g n i y * legι k g n i x) := by
        simp only [LinearMap.sum_apply, legι_lie]
    _ = ∑ i ∈ s, ∑ j ∈ s,
          (legι k g n i x * legι k g n j y - legι k g n j y * legι k g n i x) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_eq_single_of_mem i hi]
        intro j _ hji
        rw [(legι_commute k g n (Ne.symm hji) x y).eq, sub_self]
    _ = ⁅(∑ i ∈ s, legι k g n i) x, (∑ i ∈ s, legι k g n i) y⁆ := by
        simp only [LinearMap.sum_apply, LieRing.of_associative_ring_bracket, Finset.sum_mul,
          Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_comm

/-- The Lie algebra homomorphism `x ↦ ∑ i ∈ s, x⁽ⁱ⁾` from `g` to the `n`-th tensor power of
`U(g)`, where `x⁽ⁱ⁾` is `x` placed in the factor `i`. -/
noncomputable def legSum (n : ℕ) (s : Finset (Fin n)) :
    g →ₗ⁅k⁆ ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g :=
  { (∑ i ∈ s, legι k g n i : g →ₗ[k] ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) with
    map_lie' := fun {x y} => legSum_map_lie k g n s x y }

theorem legSum_apply (n : ℕ) (s : Finset (Fin n)) (x : g) :
    legSum k g n s x = ∑ i ∈ s, legι k g n i x :=
  LinearMap.sum_apply _ _ _

theorem legSum_commute (n : ℕ) {s s' : Finset (Fin n)} (h : Disjoint s s') (x y : g) :
    Commute (legSum k g n s x) (legSum k g n s' y) := by
  rw [legSum_apply, legSum_apply]
  refine Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj => ?_
  exact legι_commute k g n (fun hij : i = j => Finset.disjoint_left.mp h hi (hij ▸ hj)) x y

variable {k g}

/-- If a Lie algebra homomorphism into an algebra takes its values in a subalgebra, so does the
algebra homomorphism that it induces on the universal enveloping algebra. -/
theorem lift_mem_of_forall_mem {S : Type*} [Ring S] [Algebra k S] (ψ : g →ₗ⁅k⁆ S)
    (C : Subalgebra k S) (h : ∀ x, ψ x ∈ C) (a : UniversalEnvelopingAlgebra k g) :
    lift k ψ a ∈ C := by
  let ψC : g →ₗ⁅k⁆ C :=
    { toFun := fun x => ⟨ψ x, h x⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp)
      map_lie' := fun {x y} => Subtype.ext (by
        simp [LieRing.of_associative_ring_bracket]) }
  have hval : C.val.comp (lift k ψC) = lift k ψ := by
    apply hom_ext
    ext x
    simp [ψC]
  rw [← hval]
  exact (lift k ψC a).2

/-- Algebra homomorphisms induced by Lie algebra homomorphisms with commuting values have
commuting values. -/
theorem lift_commute {S : Type*} [Ring S] [Algebra k S] (ψ ψ' : g →ₗ⁅k⁆ S)
    (h : ∀ x y, Commute (ψ x) (ψ' y)) (a b : UniversalEnvelopingAlgebra k g) :
    Commute (lift k ψ a) (lift k ψ' b) := by
  have h1 : ∀ y, ψ' y ∈ Subalgebra.centralizer k (Set.range (lift k ψ)) := by
    intro y
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    have := lift_mem_of_forall_mem ψ (Subalgebra.centralizer k {ψ' y})
      (fun x => by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        exact (h x y).eq.symm) a
    rw [Subalgebra.mem_centralizer_iff] at this
    exact (this _ rfl).symm
  have h2 := lift_mem_of_forall_mem ψ' _ h1 b
  rw [Subalgebra.mem_centralizer_iff] at h2
  exact h2 _ ⟨a, rfl⟩


variable (k g)

/-- The homomorphism between tensor powers of `U(g)` attached to a partial map `f` of the
indices: an element `x` of `g` placed in the factor `j` of the source goes to the sum of `x`
placed in the factors `i` of the target with `f i = some j` (to `0` if there is none). -/
noncomputable def tensorPowerMap {m n : ℕ} (f : Fin n → Option (Fin m)) :
    (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.liftCommute
    (fun j => lift k (legSum k g n (Finset.univ.filter (f · = some j))))
    (fun _ _ hjj' a b => lift_commute _ _ (legSum_commute k g n (Finset.disjoint_filter.mpr
      fun _ _ h1 h2 => hjj' (Option.some.inj (h1.symm.trans h2)))) a b)

/-- Leg notation: for an injection `e` of `Fin m` into `Fin n`, the homomorphism from the `m`-th
to the `n`-th tensor power of `U(g)` that moves the factor `j` to the factor `e j` and puts `1` in
the other factors.  With `m = 3`, `n = 4`: `Φ₁₂₃` is `legs k g Fin.castSuccEmb Φ` and `Φ₂₃₄` is
`legs k g (Fin.succEmb 3) Φ`.

See more: standard textbooks -/
noncomputable def legs {m n : ℕ} (e : Fin m ↪ Fin n) :
    (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.liftCommute (ι := Fin m) (A := fun _ => UniversalEnvelopingAlgebra k g)
    (fun j => PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) (e j))
    (fun _ _ hjj' a b => single_commute k g n (e.injective.ne hjj') a b)

/-- The coproduct of `U(g)`: the algebra homomorphism into the tensor square with
`Δ x = x ⊗ 1 + 1 ⊗ x` for `x` in `g`.

See more: egno-tensor-categories p.116 -/
noncomputable def comul :
    UniversalEnvelopingAlgebra k g →ₐ[k] ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g :=
  lift k (legSum k g _ Finset.univ)

/-- The counit of `U(g)`: the algebra homomorphism to `k` that vanishes on `g`.

See more: egno-tensor-categories p.116 -/
noncomputable def counit : UniversalEnvelopingAlgebra k g →ₐ[k] k :=
  lift k (0 : g →ₗ⁅k⁆ k)

/-- The coproduct applied in the factor `i` of the `n`-th tensor power, that is
`id ⊗ ⋯ ⊗ Δ ⊗ ⋯ ⊗ id`: an element of `g` in the factor `i` goes to itself in the factor `i` plus
itself in the factor `i + 1`, the factors before `i` stay and those after `i` move up by one.

See more: egno-tensor-categories p.128 -/
noncomputable def comulAt {n : ℕ} (i : Fin n) :
    (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin (n+1)), UniversalEnvelopingAlgebra k g :=
  tensorPowerMap k g fun a => some (i.predAbove a)

/-- The counit applied in the factor `i` of the `(n + 1)`-st tensor power, that is
`id ⊗ ⋯ ⊗ ε ⊗ ⋯ ⊗ id`: an element of `g` in the factor `i` goes to `0`, the factors before `i`
stay and those after `i` move down by one.

See more: egno-tensor-categories p.128 -/
noncomputable def counitAt {n : ℕ} (i : Fin (n+1)) :
    (⨂[k] (_ : Fin (n+1)), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g :=
  tensorPowerMap k g fun a => some (i.succAbove a)

/-- The diagonal map `x ↦ x⁽⁰⁾ + ⋯ + x⁽ⁿ⁻¹⁾` of `g` into the `n`-th tensor power of `U(g)`, the
sum of `x` placed in each factor; it is the iterated coproduct of `x`. -/
noncomputable def diag (n : ℕ) : g →ₗ⁅k⁆ ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g :=
  legSum k g n Finset.univ

/-- The invariants `(U(g)^{⊗ n})^g` of the `n`-th tensor power of `U(g)`, a representation of
`g` by the diagonal adjoint action: `x` in `g` sends `a` to the commutator of `diag k g n x`
with `a`.  They are the elements `a` that every `x` sends to `0`, that is, the elements
commuting with `diag k g n x` for every `x` in `g`.

See more: kirillov-jr-lie-groups-lie-algebras p.42
See more: egno-tensor-categories p.285
Convention: the representation of `g` is the `n`-th tensor power of `U(g)`, with `x` acting by `a ↦ d a - a d` for `d = diag k g n x`, the tensor power of the adjoint representation; for `n = 1` it is `U(g)` with `x` acting by `a ↦ x a - a x`. -/
noncomputable def invariants (n : ℕ) :
    Subalgebra k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) :=
  Subalgebra.centralizer k (Set.range (diag k g n))

end UniversalEnvelopingAlgebra
