/-
Endomorphisms that commute with the invariant functions at two independent points of a torus.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CommonCentraliser
import Canon.Lemmas.StatementNotions.GenusOne.InvariantRoots
import Canon.Lemmas.StatementNotions.GenusOne.RadicalFields
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Two independent points of a torus

Let the invariant functions of a torus act in two ways on a module over a central simple algebra
over `L`, such that the `l`-th powers act by the values at two points of the torus over `L`.  The
residue fields of these algebras of endomorphisms contain the `l`-th roots of the points.  If the
points are independent modulo `l`-th powers and the module is small, an endomorphism that commutes
with both algebras is a scalar.

## Main result

* `StatementNotions.GenusOne.exists_forall_apply_eq_smul_of_powerInvariants`
-/

open Module Multiplicative

namespace StatementNotions.GenusOne

universe v

variable {k L Λ : Type*} [Field k] [CharZero k] [Field L] [Algebra k L] [AddCommGroup Λ]
  [Module.Finite ℤ Λ] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {l : ℕ}

/-- The residue fields of an algebra over the invariants of a torus contain the roots of a point if
the invariants of the `l`-th powers have their values at the point. -/
private theorem nonempty_algHom_quotient [NeZero l] {ζ : k} (hζ : IsPrimitiveRoot ζ l) {P : Type v}
    {K : Type*} [CommRing P] [Algebra L P] [Field K] [Algebra L K] {τ : Multiplicative Λ →* Lˣ}
    (hτ : ∀ w ∈ W, movePoint w τ = τ → ∃ N : ℕ, N.Coprime l ∧ w ^ N = 1)
    (hK : ∀ (F : Type v) [Field F] [Algebra L F],
      (∀ x, ∃ z : F, z ^ l = algebraMap L F (τ x)) → Nonempty (K →ₐ[L] F))
    {φ : torusInvariants k W →+* P} (hφ : ∀ a, φ (powerInvariants W l a) = algebraMap L P
      (AddMonoidAlgebra.lift k L Λ ((Units.coeHom L).comp τ) a)) (m : Ideal P) (hm : m.IsMaximal) :
    Nonempty (K →ₐ[L] P ⧸ m) := by
  let _ := Ideal.Quotient.field m
  let _ : Algebra k (P ⧸ m) := Algebra.compHom _ (algebraMap k L)
  have : IsScalarTower k L (P ⧸ m) := .of_algebraMap_eq fun _ => rfl
  let h : torusInvariants k W →ₐ[k] P ⧸ m :=
    { (Ideal.Quotient.mk m).comp φ with
      commutes' := fun c => by
        have h1 := hφ (algebraMap k _ c)
        rw [AlgHom.commutes] at h1
        refine (congrArg (Ideal.Quotient.mk m) h1).trans ?_
        exact congrArg (fun c => Ideal.Quotient.mk m (algebraMap L P c)) (AlgHom.commutes _ c) }
  obtain ⟨c, hc⟩ := exists_monoidHom_pow_eq hζ hτ h fun a => congrArg (Ideal.Quotient.mk m) (hφ a)
  exact hK _ fun x => ⟨c x, hc x⟩

/-- The subalgebra that the image of a commutative ring generates is commutative. -/
private theorem isMulCommutative_adjoin_range {B C : Type*} [CommRing B] [Ring C] [Algebra L C]
    (f : B →+* C) : IsMulCommutative (Algebra.adjoin L (Set.range f)) := by
  refine Algebra.isMulCommutative_adjoin L ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← map_mul, mul_comm, map_mul]

open scoped IsMulCommutative in
/-- **Endomorphisms that commute with the invariants at two independent points are scalars.** -/
theorem exists_forall_apply_eq_smul_of_powerInvariants {X A M : Type*} [IsAlgClosed k]
    (hl : l ≠ 0) [AddCommGroup X] [Module.Free ℤ X] {p₁ p₂ : Λ →+ X} (hp₁ : Function.Surjective p₁)
    (hp₂ : Function.Surjective p₂) [Ring A] [Algebra L A] [IsSimpleRing A] [Algebra.IsCentral L A]
    [FiniteDimensional L A] [AddCommGroup M] [Module L M] [Module A M] [IsScalarTower L A M]
    [Nontrivial M] [FiniteDimensional L M]
    (hM : finrank L M ^ 2 ≤ finrank L A * (l ^ finrank ℤ X) ^ 2)
    {τ₁ τ₂ : AddMonoidAlgebra k Λ →ₐ[k] L}
    (hτ : ∀ x y, (∃ u, τ₁ (.single x 1) * τ₂ (.single y 1) = u ^ l) ↔
      (∃ a, p₁ x = l • a) ∧ ∃ b, p₂ y = l • b)
    (hW₁ : ∀ w ∈ W, (∀ x, τ₁ (.single (w x) 1) = τ₁ (.single x 1)) → ∃ N, N.Coprime l ∧ w ^ N = 1)
    (hW₂ : ∀ w ∈ W, (∀ x, τ₂ (.single (w x) 1) = τ₂ (.single x 1)) → ∃ N, N.Coprime l ∧ w ^ N = 1)
    {f₁ f₂ : torusInvariants k W →+* Module.End A M}
    (hf₁ : ∀ f m, f₁ (powerInvariants W l f) m = τ₁ f • m)
    (hf₂ : ∀ f m, f₂ (powerInvariants W l f) m = τ₂ f • m) {z : Module.End A M}
    (hz₁ : ∀ f, Commute z (f₁ f)) (hz₂ : ∀ f, Commute z (f₂ f)) : ∃ c : L, ∀ m, z m = c • m := by
  have : NeZero l := ⟨hl⟩
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  let t (τ : AddMonoidAlgebra k Λ →ₐ[k] L) : Multiplicative Λ →* Lˣ :=
    ((τ : AddMonoidAlgebra k Λ →* L).comp (AddMonoidAlgebra.of k Λ)).toHomUnits
  have ht (τ : AddMonoidAlgebra k Λ →ₐ[k] L) :
      AddMonoidAlgebra.lift k L Λ ((Units.coeHom L).comp (t τ)) = τ :=
    (AddMonoidAlgebra.lift k L Λ).apply_symm_apply τ
  have hW {τ : AddMonoidAlgebra k Λ →ₐ[k] L} (h : ∀ w ∈ W,
      (∀ x, τ (.single (w x) 1) = τ (.single x 1)) → ∃ N, N.Coprime l ∧ w ^ N = 1)
      (w) (hw : w ∈ W) (hw' : movePoint w (t τ) = t τ) : ∃ N : ℕ, N.Coprime l ∧ w ^ N = 1 := by
    refine h w hw fun x => ?_
    have h1 := DFunLike.congr_fun hw' (ofAdd (w x))
    rw [movePoint_apply, toAdd_ofAdd, LinearEquiv.symm_apply_apply] at h1
    exact congrArg Units.val h1.symm
  obtain ⟨K₁, K₂, _, hK, h₁, h₂, hF₁, hF₂⟩ := exists_intermediateField_of_pow (τ₁ := t τ₁)
    (τ₂ := t τ₂) (hζ.map_of_injective (algebraMap k L).injective) hp₁ hp₂ fun x y => by
      rw [← hτ]
      exact exists_congr fun _ => eq_comm
  have hz {f : torusInvariants k W →+* Module.End A M} (hz : ∀ a, Commute z (f a))
      (a : Algebra.adjoin L (Set.range f)) : Commute z a := by
    have h1 : Algebra.adjoin L (Set.range f) ≤ Subalgebra.centralizer L {z} :=
      Algebra.adjoin_le <| Set.range_subset_iff.2 fun a =>
        Subalgebra.mem_centralizer_iff L |>.2 fun _ h => h ▸ hz a
    exact Subalgebra.mem_centralizer_iff L |>.1 (h1 a.2) z rfl
  let φ (f : torusInvariants k W →+* Module.End A M) := f.codRestrict
    (Algebra.adjoin L (Set.range f)) fun a => Algebra.subset_adjoin ⟨a, rfl⟩
  have := isMulCommutative_adjoin_range (L := L) f₁
  have := isMulCommutative_adjoin_range (L := L) f₂
  refine exists_forall_apply_eq_smul (P₁ := Algebra.adjoin L (Set.range f₁))
    (P₂ := Algebra.adjoin L (Set.range f₂)) hK
    (hM.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2)))
    (hM.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 2)))
    (f₁ := (Algebra.adjoin L (Set.range f₁)).val) (f₂ := (Algebra.adjoin L (Set.range f₂)).val)
    (nonempty_algHom_quotient hζ (hW hW₁) hF₁ (φ := φ f₁) fun a => ?_)
    (nonempty_algHom_quotient hζ (hW hW₂) hF₂ (φ := φ f₂) fun a => ?_) (fun a => hz hz₁ a)
    fun a => hz hz₂ a
  · rw [ht]
    exact Subtype.ext (LinearMap.ext (hf₁ a))
  · rw [ht]
    exact Subtype.ext (LinearMap.ext (hf₂ a))

end StatementNotions.GenusOne
