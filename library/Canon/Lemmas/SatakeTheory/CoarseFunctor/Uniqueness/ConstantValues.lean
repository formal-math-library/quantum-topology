import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Functions on a field at an element of an algebra

An element of an algebra over a field `k` that lies in `k` over every algebraically closed field is
a root of a product of linear factors over `k`.  So every function on `k`, polynomial or not, has a
value at it, which over a reduced algebra is determined by its values over fields.

## Main definitions

* `SatakeTheory.CoarseFunctor.HasConstantValues`: the elements.

## Main results

* `SatakeTheory.CoarseFunctor.exists_prod_sub_eq_zero`: they are roots of such products.
* `SatakeTheory.CoarseFunctor.existsUnique_value`: functions have values at them.
* `SatakeTheory.CoarseFunctor.exists_naturalRoot`: they have natural square roots.
* `SatakeTheory.CoarseFunctor.exists_algebraMap_eq_of_mem_valuationSubring`
-/

universe u

namespace SatakeTheory.CoarseFunctor

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

/-- The values of an element over algebraically closed fields are in `k`. -/
def HasConstantValues (k : Type u) {R : Type u} [Field k] [CommRing R] [Algebra k R] (a : R) :
    Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (f : R →ₐ[k] K),
    ∃ c, f a = algebraMap k K c

/-- A prime ideal is that of a map to an algebraically closed field. -/
theorem exists_algHom_ker_eq (p : Ideal R) [p.IsPrime] :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K) (f : R →ₐ[k] K),
      ∀ x, f x = 0 ↔ x ∈ p := by
  refine ⟨AlgebraicClosure (FractionRing (R ⧸ p)), inferInstance, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom k (R ⧸ p) (AlgebraicClosure (FractionRing (R ⧸ p)))).comp
      (Ideal.Quotient.mkₐ k p), fun x => ?_⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, IsScalarTower.coe_toAlgHom',
    IsScalarTower.algebraMap_apply (R ⧸ p) (FractionRing (R ⧸ p)), map_eq_zero,
    FaithfulSMul.algebraMap_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- **An element with values in `k`** is a root of a product of linear factors. -/
theorem exists_prod_sub_eq_zero {a : R} (ha : HasConstantValues k a) :
    ∃ s : Multiset k, (s.map fun c => a - algebraMap k R c).prod = 0 := by
  let M : Submonoid R := Submonoid.closure (Set.range fun c : k => a - algebraMap k R c)
  by_cases h : (0 : R) ∈ M
  · obtain ⟨l, hl, h₀⟩ := Submonoid.exists_multiset_of_mem_closure h
    choose! g hg using hl
    refine ⟨l.map g, ?_⟩
    rw [Multiset.map_map, ← h₀]
    exact congrArg Multiset.prod ((Multiset.map_congr rfl hg).trans (Multiset.map_id l))
  · obtain ⟨p, hp, -, hd⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) M
      (Set.disjoint_left.2 fun x hx hm => h (by rwa [← show x = 0 from hx]))
    obtain ⟨K, _, _, _, f, hf⟩ := exists_algHom_ker_eq (k := k) p
    obtain ⟨c, hc⟩ := ha K f
    exact (Set.disjoint_left.1 hd ((hf _).1 (by rw [map_sub, hc, f.commutes, sub_self]))
      (Submonoid.subset_closure ⟨c, rfl⟩)).elim

/-- **A function on `k` has a value** at an element of a reduced algebra with values in `k`: the one
that has the values of the function over all fields. -/
theorem existsUnique_value [IsReduced R] {a : R} (ha : HasConstantValues k a) (s : k → k) :
    ∃! b : R, ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (f : R →ₐ[k] K) (c : k),
      f a = algebraMap k K c → f b = algebraMap k K (s c) := by
  classical
  obtain ⟨S, hS⟩ := exists_prod_sub_eq_zero ha
  have hq : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (f : R →ₐ[k] K) (c : k),
      f a = algebraMap k K c →
        f (Polynomial.aeval a (Lagrange.interpolate S.toFinset id s)) = algebraMap k K (s c) := by
    intro K _ _ _ f c hc
    have h₀ : (S.map fun d => algebraMap k K (c - d)).prod = 0 := by
      have := congrArg f hS
      rw [map_multiset_prod, Multiset.map_map, map_zero] at this
      rw [← this]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun d _ => by simp [hc])
    obtain ⟨d, hd, h₁⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h₀)
    obtain rfl : c = d := sub_eq_zero.1 ((map_eq_zero _).1 h₁)
    rw [← Polynomial.aeval_algHom_apply, hc, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval]
    exact congrArg _ (Lagrange.eval_interpolate_at_node (v := id) s (Set.injOn_id _)
      (Multiset.mem_toFinset.2 hd))
  refine ⟨_, hq, fun b hb => ?_⟩
  refine sub_eq_zero.1 (IsReduced.eq_zero _ (mem_nilradical.1 ?_))
  rw [nilradical_eq_sInf]
  refine Ideal.mem_sInf.2 fun {p} hp => ?_
  have : p.IsPrime := hp
  obtain ⟨K, _, _, _, f, hf⟩ := exists_algHom_ker_eq (k := k) p
  obtain ⟨c, hc⟩ := ha K f
  exact (hf _).1 (by rw [map_sub, hb K f c hc, hq K f c hc, sub_self])

theorem HasConstantValues.map {R' : Type u} [CommRing R'] [Algebra k R'] {a : R}
    (ha : HasConstantValues k a) (f : R →ₐ[k] R') : HasConstantValues k (f a) :=
  fun K _ _ _ g => ha K (g.comp f)

/-- **Square roots of the elements of reduced algebras with values in `k`**, naturally in the
algebra. -/
theorem exists_naturalRoot (k : Type u) [Field k] [IsAlgClosed k] :
    ∃ r : ∀ (R : Type u) [CommRing R] [Algebra k R], R → R,
      ∀ (R : Type u) [CommRing R] [Algebra k R] [IsReduced R] (a : R), HasConstantValues k a →
        r R a * r R a = a ∧ ∀ (R' : Type u) [CommRing R'] [Algebra k R'] [IsReduced R']
          (f : R →ₐ[k] R'), f (r R a) = r R' (f a) := by
  choose s hs using fun c : k => IsAlgClosed.exists_pow_nat_eq c two_pos
  have key (R : Type u) [CommRing R] [Algebra k R] (a : R) :
      ∃ b : R, IsReduced R → HasConstantValues k a → ∀ (K : Type u) [Field K] [IsAlgClosed K]
        [Algebra k K] (f : R →ₐ[k] K) (c : k),
          f a = algebraMap k K c → f b = algebraMap k K (s c) := by
    by_cases h : IsReduced R ∧ HasConstantValues k a
    · have := h.1
      exact (existsUnique_value h.2 s).exists.imp fun b hb _ _ => hb
    · exact ⟨0, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose r hr using key
  refine ⟨r, fun R _ _ _ a ha => ⟨?_, fun R' _ _ _ f => ?_⟩⟩
  · refine (existsUnique_value ha id).unique (fun K _ _ _ f c hc => ?_) fun K _ _ _ f c hc => hc
    rw [map_mul, hr R a ‹_› ha K f c hc, ← map_mul, ← sq, hs, id]
  · exact (existsUnique_value (ha.map f) s).unique
      (fun K _ _ _ g c hc => hr R a ‹_› ha K (g.comp f) c hc) (hr R' (f a) ‹_› (ha.map f))

/-- An element of every valuation ring over an algebraically closed field lies in that field. -/
theorem exists_algebraMap_eq_of_mem_valuationSubring {k K : Type*} [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] {a : K}
    (h : ∀ V : ValuationSubring K, (∀ c, algebraMap k K c ∈ V) → a ∈ V) :
    ∃ c, algebraMap k K c = a := by
  have ha : a ∈ (integralClosure (Subring.closure (Set.range (algebraMap k K))) K).toSubring := by
    rw [← iInf_valuationSubring_superset]
    exact Subring.mem_iInf.2 fun V => h V.1 fun c => V.2 ⟨c, rfl⟩
  rw [← RingHom.coe_range, Subring.closure_eq] at ha
  let _ : Algebra k (algebraMap k K).range := (algebraMap k K).rangeRestrict.toAlgebra
  have : IsScalarTower k (algebraMap k K).range K := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral k (algebraMap k K).range :=
    ⟨fun ⟨_, c, hc⟩ => hc ▸ isIntegral_algebraMap (R := k) (x := c)⟩
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := integralClosure k K)).2 ⟨a, isIntegral_trans (A := (algebraMap k K).range) a ha⟩
  exact ⟨c, congrArg Subtype.val hc⟩

end SatakeTheory.CoarseFunctor
