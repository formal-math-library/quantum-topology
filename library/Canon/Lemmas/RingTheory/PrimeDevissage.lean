import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Nakayama

/-!
# Induction on finite modules through the quotients by primes

A property of the finite modules over a Noetherian ring that is inherited by extensions holds for
all if it passes to each quotient by a prime from the modules with smaller support.  The second
result makes this step for the torsion of an element `g` of an algebra of finite type.

## Main results

* `IsNoetherianRing.induction_on_quotient_prime`
* `Module.exists_pow_smul_eq_zero_of_surjective`
* `Ideal.exists_retraction_quotient`: modules killed by a maximal ideal.
-/

universe u

namespace IsNoetherianRing

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
  {P : ∀ (V : Type u) [AddCommGroup V] [Module A V], Prop}

/-- **Noetherian induction on finite modules.**  A property that holds for the middle term of a
short exact sequence when it holds for the ends holds for all finite modules if it passes to the
quotient by a prime from the finite modules on which the prime and an element outside act by
zero. -/
theorem induction_on_quotient_prime
    (subsingleton : ∀ (V : Type u) [AddCommGroup V] [Module A V] [Subsingleton V], P V)
    (exact : ∀ (U V W : Type u) [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
      [AddCommGroup W] [Module A W] (f : U →ₗ[A] V) (g : V →ₗ[A] W), Function.Injective f →
        Function.Surjective g → Function.Exact f g → P U → P W → P V)
    (prime : ∀ p : Ideal A, p.IsPrime → (∀ (V : Type u) [AddCommGroup V] [Module A V]
      [Module.Finite A V], (∀ b ∈ p, ∀ v : V, b • v = 0) → ∀ a ∉ p, (∀ v : V, a • v = 0) → P V) →
        P (A ⧸ p))
    (V : Type u) [AddCommGroup V] [Module A V] [Module.Finite A V] : P V := by
  have equiv {V W : Type u} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
      (e : V ≃ₗ[A] W) (h : P W) : P V :=
    exact W V PUnit e.symm 0 e.symm.injective (Function.surjective_to_subsingleton _)
      ((e.symm.exact_zero_iff_surjective _).2 e.symm.surjective) h (subsingleton _)
  have key (p : Ideal A) : p.IsPrime → P (A ⧸ p) := by
    induction p using WellFoundedGT.induction with
    | ind p ih =>
      refine fun hp => prime p hp fun V _ _ hV hpV a ha haV => ?_
      induction hV using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
      | subsingleton => exact subsingleton _
      | quotient V q e =>
        have h (b : A) (hb : ∀ v : V, b • v = 0) : b ∈ q.1 := by
          have h1 := congrArg e (hb (e.symm 1))
          rw [map_smul, e.apply_symm_apply, map_zero, Algebra.smul_def, mul_one] at h1
          exact Ideal.Quotient.eq_zero_iff_mem.1 h1
        exact equiv e (ih q.1 (lt_of_le_of_ne (fun b hb => h b (hpV b hb))
          fun hpq => ha (hpq ▸ h a haV)) q.2)
      | exact U V W f g hf hg hfg hU hW =>
        refine exact U V W f g hf hg hfg (hU (fun b hb u => hf ?_) fun u => hf ?_)
          (hW (fun b hb w => ?_) fun w => ?_)
        · rw [map_smul, hpV b hb, map_zero]
        · rw [map_smul, haV, map_zero]
        · obtain ⟨v, rfl⟩ := hg w
          rw [← map_smul, hpV b hb, map_zero]
        · obtain ⟨v, rfl⟩ := hg w
          rw [← map_smul, haV, map_zero]
  induction ‹Module.Finite A V› using
    IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton => exact subsingleton _
  | quotient V q e => exact equiv e (key q.1 q.2)
  | exact U V W f g hf hg hfg hU hW => exact exact U V W f g hf hg hfg hU hW

end IsNoetherianRing

namespace Module

variable {A S X : Type*} [CommRing A] [IsJacobsonRing A] [CommRing S] [Algebra A S]
  [Algebra.FiniteType A S] [AddCommGroup X] [Module S X] [Module.Finite S X]

/-- A finite module over an algebra of finite type, killed by an ideal `p` of the base, is torsion
for an element `g` if the elements of the base outside `p` act on it as surjections up to torsion
and it is torsion when `p` is maximal. -/
theorem exists_pow_smul_eq_zero_of_surjective {p : Ideal A} {g : S}
    (h0 : ∀ a ∈ p, ∀ x : X, algebraMap A S a • x = 0)
    (h1 : p.IsMaximal → ∀ x : X, ∃ e : ℕ, g ^ e • x = 0)
    (h2 : ∀ a ∉ p, ∀ x : X, ∃ (e : ℕ) (y : X), g ^ e • x = algebraMap A S a • y) (x : X) :
    ∃ e : ℕ, g ^ e • x = 0 := by
  by_contra! hx
  have hS : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := A)
  have hg : g ∉ (annihilator S X).radical := fun ⟨e, he⟩ => hx e (mem_annihilator.1 he x)
  rw [← (isJacobsonRing_iff.1 hS) _ (Ideal.radical_isRadical _), Ideal.jacobson,
    Submodule.mem_sInf] at hg
  push Not at hg
  obtain ⟨M, ⟨hM, hmax⟩, hgM⟩ := hg
  replace hM : annihilator S X ≤ M := Ideal.le_radical.trans hM
  let := Ideal.Quotient.field M
  have : Module.Finite A (S ⧸ M) := finite_of_finite_type_of_isJacobsonRing A (S ⧸ M)
  have hm : ((⊥ : Ideal (S ⧸ M)).comap (algebraMap A (S ⧸ M))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
  have hpm : p ≤ (⊥ : Ideal (S ⧸ M)).comap (algebraMap A (S ⧸ M)) := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hM (mem_annihilator.2 (h0 a ha)))
  by_cases hp : p = (⊥ : Ideal (S ⧸ M)).comap (algebraMap A (S ⧸ M))
  · obtain ⟨e, he⟩ := h1 (hp ▸ hm) x
    exact hx e he
  obtain ⟨a, ha, hap⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hpm hp)
  replace ha : algebraMap A S a ∈ M := Ideal.Quotient.eq_zero_iff_mem.1 ha
  have hle : (⊤ : Submodule S X) ≤ M • ⊤ := fun y _ => by
    obtain ⟨e, z, hz⟩ := h2 a hap y
    obtain ⟨s, i, hi, hs⟩ := hmax.exists_inv fun h => hgM (hmax.isPrime.mem_of_pow_mem e h)
    rw [← one_smul S y, ← hs, add_smul, mul_smul, hz, smul_smul]
    exact add_mem (Submodule.smul_mem_smul (Ideal.mul_mem_left M s ha) trivial)
      (Submodule.smul_mem_smul hi trivial)
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M ⊤
    Module.Finite.fg_top hle
  refine hmax.ne_top ((Ideal.eq_top_iff_one M).2 ?_)
  have h3 : r ∈ M := hM (mem_annihilator.2 fun y => hr' y trivial)
  simpa using sub_mem h3 hr

end Module

/-- A nonzero module killed by a maximal ideal has the residue field as a retract. -/
theorem Ideal.exists_retraction_quotient {A L : Type*} [CommRing A] {m : Ideal A} [m.IsMaximal]
    [AddCommGroup L] [Module A L] [Nontrivial L] (h : ∀ a ∈ m, ∀ x : L, a • x = 0) :
    ∃ (i : A ⧸ m →ₗ[A] L) (r : L →ₗ[A] A ⧸ m), r ∘ₗ i = LinearMap.id := by
  let := Ideal.Quotient.field m
  have ht : Module.IsTorsionBySet A L (m : Set A) := fun x a => h a a.2 x
  let : Module (A ⧸ m) L := ht.module
  have : IsScalarTower A (A ⧸ m) L := ht.isScalarTower
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  obtain ⟨r, hr⟩ := (LinearMap.toSpanSingleton (A ⧸ m) L x).exists_leftInverse_of_injective
    (LinearMap.ker_toSpanSingleton (A ⧸ m) hx)
  exact ⟨(LinearMap.toSpanSingleton (A ⧸ m) L x).restrictScalars A, r.restrictScalars A,
    LinearMap.ext fun y => LinearMap.congr_fun hr y⟩
