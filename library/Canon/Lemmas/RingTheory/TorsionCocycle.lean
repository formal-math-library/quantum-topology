import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Cocycles of modules that are torsion along a closed subscheme with affine trace

Let `φ : A → B` be a map of rings and `g` a finite family in `A` whose images generate the unit
ideal of `B`, such that every element of `B` becomes an image after multiplication by a power of
each of them: `Spec B` is closed in the union of the `D(g k)`. Then in a module killed by a power of
the kernel of `φ` a cocycle `m k l / (g k g l) ^ e` is a coboundary. Equations are stated with
cleared denominators.

## Main results

* `RingHom.isFractionCoboundary_of_forall_exists_pow_smul_eq_zero`: the vanishing, by dévissage
  along powers of the kernel.
-/

variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {κ : Type*} [_root_.Finite κ] (g : κ → A)

/-- The fractions `m k l / (g k * g l) ^ e` form a cocycle. -/
def IsFractionCocycle {M : Type*} [AddCommGroup M] [Module A M] (e : ℕ) (m : κ → κ → M) : Prop :=
  ∀ k l p, g p ^ e • m k l + g k ^ e • m l p = g l ^ e • m k p

/-- The fractions `m k l / (g k * g l) ^ e` are differences of fractions over the `g k`. -/
def IsFractionCoboundary {M : Type*} [AddCommGroup M] [Module A M] (e : ℕ) (m : κ → κ → M) : Prop :=
  ∃ (E : ℕ) (x : κ → M), ∀ k l,
    (g k * g l) ^ E • m k l = g l ^ (e + E) • x k - g k ^ (e + E) • x l

variable {g} (hcov : Ideal.span (Set.range fun k => φ (g k)) = ⊤)
  (hlift : ∀ (b : B) (k : κ), ∃ (c : ℕ) (a : A), φ a = b * φ (g k) ^ c)

namespace RingHom

include hcov hlift

/-- Cocycles in a module killed by the kernel are coboundaries. -/
theorem isFractionCoboundary_of_ker_smul_eq_zero {M : Type*} [AddCommGroup M] [Module A M]
    (hM : ∀ a ∈ RingHom.ker φ, ∀ x : M, a • x = 0) {e : ℕ} {m : κ → κ → M}
    (hm : IsFractionCocycle g e m) : IsFractionCoboundary g e m := by
  have := Fintype.ofFinite κ
  obtain ⟨r, hr⟩ : ∃ r : κ → B, ∑ p, r p * φ (g p) ^ e = 1 := by
    have h := Ideal.span_pow_eq_top _ hcov e
    rw [← Set.range_comp] at h
    exact (Ideal.mem_span_range_iff_exists_fun).1
      ((Ideal.eq_top_iff_one _).1 h)
  choose c₀ a₀ ha₀ using fun k p => hlift (r p) k
  let c := (Finset.univ : Finset (κ × κ)).sup fun q => c₀ q.1 q.2
  obtain ⟨a, ha⟩ : ∃ a : κ → κ → A, ∀ k p, φ (a k p) = r p * φ (g k) ^ c :=
    ⟨fun k p => a₀ k p * g k ^ (c - c₀ k p), fun k p => by
      have hle : c₀ k p ≤ c := Finset.le_sup (f := fun q : κ × κ => c₀ q.1 q.2)
        (Finset.mem_univ (k, p))
      rw [map_mul, ha₀, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]⟩
  have hcongr : ∀ {s t : A} (x : M), φ s = φ t → s • x = t • x := fun x h => by
    rw [← sub_eq_zero, ← sub_smul]
    exact hM _ (by rw [RingHom.mem_ker, map_sub, h, sub_self]) x
  refine ⟨c, fun k => ∑ p, a k p • m k p, fun k l => ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ p, g l ^ (e + c) • a k p • m k p - g k ^ (e + c) • a l p • m l p =
      (a k p * g l ^ c * g p ^ e) • m k l := fun p => by
    have h1 : (g k ^ (e + c) * a l p) • m l p = (a k p * g l ^ c * g k ^ e) • m l p :=
      hcongr _ (by rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, ha, ha]; ring)
    have h2 := hm k l p
    rw [smul_smul, smul_smul, h1, show g l ^ (e + c) * a k p = a k p * g l ^ c * g l ^ e by ring,
      mul_smul _ (g l ^ e), ← h2]
    module
  rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.sum_smul]
  refine hcongr _ ?_
  simp only [map_sum, map_mul, map_pow, ha]
  calc (φ (g k) * φ (g l)) ^ c = (φ (g k) * φ (g l)) ^ c * ∑ p, r p * φ (g p) ^ e := by
        rw [hr, mul_one]
    _ = ∑ p, r p * φ (g k) ^ c * φ (g l) ^ c * φ (g p) ^ e := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring

/-- **Cocycles in a module killed by a power of the kernel are coboundaries.** -/
theorem isFractionCoboundary_of_pow_ker_smul_eq_zero {M : Type*} [AddCommGroup M] [Module A M]
    (n : ℕ) (hM : ∀ a ∈ RingHom.ker φ ^ n, ∀ x : M, a • x = 0) {e : ℕ} {m : κ → κ → M}
    (hm : IsFractionCocycle g e m) : IsFractionCoboundary g e m := by
  induction n generalizing M e with
  | zero =>
    refine ⟨0, 0, fun k l => ?_⟩
    simpa using hM 1 (by simp) (m k l)
  | succ n ih =>
    let N : Submodule A M := RingHom.ker φ • ⊤
    obtain ⟨E, x, hx⟩ := φ.isFractionCoboundary_of_ker_smul_eq_zero hcov hlift
      (M := M ⧸ N) (fun a ha y => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul ha Submodule.mem_top)
      (m := fun k l => Submodule.Quotient.mk (m k l)) (e := e) (fun k l p => by
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, hm k l p])
    choose y hy using fun k => Submodule.Quotient.mk_surjective N (x k)
    let m' : κ → κ → N := fun k l =>
      ⟨(g k * g l) ^ E • m k l - (g l ^ (e + E) • y k - g k ^ (e + E) • y l),
        (Submodule.Quotient.mk_eq_zero N).1 (by
          rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
            Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, hy, hy, hx, sub_self])⟩
    obtain ⟨E', z, hz⟩ := ih (M := N) (e := e + E) (m := m') (fun a ha w => by
      refine Subtype.ext ?_
      change a • (w : M) = 0
      refine Submodule.smul_induction_on w.2 (fun r hr u _ => ?_) fun u v hu hv => ?_
      · rw [smul_smul]
        exact hM _ (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hr) u
      · rw [smul_add, hu, hv, add_zero]) (fun k l p => Subtype.ext (by
      have h := congrArg ((g k * g l * g p) ^ E • ·) (hm k l p)
      simp only [m', Submodule.coe_add, Submodule.coe_smul]
      linear_combination (norm := module) h))
    refine ⟨E + E', fun k => g k ^ E' • y k + z k, fun k l => ?_⟩
    have h : (g k * g l) ^ E' •
        ((g k * g l) ^ E • m k l - (g l ^ (e + E) • y k - g k ^ (e + E) • y l)) =
        g l ^ (e + E + E') • (z k : M) - g k ^ (e + E + E') • (z l : M) :=
      congrArg Subtype.val (hz k l)
    linear_combination (norm := module) h

/-- **Vanishing.** Let the kernel of `φ` be finitely generated. A cocycle whose fractions are
killed by some power of each element of the kernel is a coboundary. -/
theorem isFractionCoboundary_of_forall_exists_pow_smul_eq_zero {M : Type*} [AddCommGroup M]
    [Module A M] (hfg : (RingHom.ker φ).FG) {e : ℕ} {m : κ → κ → M}
    (ht : ∀ a ∈ RingHom.ker φ, ∀ k l, ∃ n : ℕ, (g k * g l * a) ^ n • m k l = 0)
    (hm : IsFractionCocycle g e m) : IsFractionCoboundary g e m := by
  have := Fintype.ofFinite κ
  choose n hn using fun q : κ × κ => Ideal.exists_pow_le_of_le_radical_of_fg
    (I := RingHom.ker φ * Ideal.span {g q.1 * g q.2})
    (J := (Submodule.span A {m q.1 q.2}).annihilator) (by
      rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      obtain ⟨n, hn⟩ := ht a ha q.1 q.2
      refine ⟨n, (Submodule.mem_annihilator_span_singleton _ _).2 ?_⟩
      rw [show (a * (b * (g q.1 * g q.2))) ^ n = b ^ n * (g q.1 * g q.2 * a) ^ n by ring,
        mul_smul, hn, smul_zero]) (hfg.mul ⟨{g q.1 * g q.2}, by simp⟩)
  let N := (Finset.univ : Finset (κ × κ)).sup n
  let T : Submodule A M := Submodule.torsionBySet A M ((RingHom.ker φ ^ N : Ideal A) : Set A)
  have hmT : ∀ k l, (g k * g l) ^ N • m k l ∈ T := fun k l =>
    (Submodule.mem_torsionBySet_iff _ _).2 fun a => by
      rw [smul_smul]
      refine (Submodule.mem_annihilator_span_singleton _ _).1
        (hn (k, l) (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ (k, l))) ?_))
      rw [mul_pow]
      exact Ideal.mul_mem_mul a.2 (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) N)
  obtain ⟨E, x, hx⟩ := φ.isFractionCoboundary_of_pow_ker_smul_eq_zero hcov hlift (M := T) N
    (e := e + N) (fun a ha x => Subtype.ext ((Submodule.mem_torsionBySet_iff _ _).1 x.2 ⟨a, ha⟩))
    (m := fun k l => ⟨(g k * g l) ^ N • m k l, hmT k l⟩) (fun k l p => Subtype.ext (by
      have h := congrArg ((g k * g l * g p) ^ N • ·) (hm k l p)
      simp only [Submodule.coe_add, Submodule.coe_smul]
      linear_combination (norm := module) h))
  refine ⟨E + N, fun k => x k, fun k l => ?_⟩
  have h : (g k * g l) ^ E • (g k * g l) ^ N • m k l =
      g l ^ (e + N + E) • (x k : M) - g k ^ (e + N + E) • (x l : M) :=
    congrArg Subtype.val (hx k l)
  linear_combination (norm := module) h

end RingHom
