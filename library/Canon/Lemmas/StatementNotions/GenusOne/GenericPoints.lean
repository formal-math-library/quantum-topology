/-
Endomorphisms that commute with the class functions at the two points of a generic commuting pair.
-/
import Canon.Lemmas.StatementNotions.GenusOne.IndependentPoints
import Canon.Lemmas.StatementNotions.GenusOne.LaurentPowers
import Canon.Lemmas.StatementNotions.GenusOne.RegularRoot
import Canon.Lemmas.StatementNotions.GenusOne.TorusFamily

/-!
# Generic commuting pairs

Let `L` be the fractions of the functions on the square of a torus with characters `X`, with
coefficients in a domain `H`.  Two homomorphisms from the characters of the maximal torus onto `X`
and two points of it give the generic points of two cosets (`StatementNotions.GenusOne.torusFamily`),
each in its own variables.  They are independent modulo powers, and if the cosets have regular
points, then the elements of the Weyl group that fix them have an order prime to that of `q`.  So an
endomorphism of a small module over a central simple algebra over `L` is a scalar if it commutes
with the invariant functions of both points.

## Main result

* `StatementNotions.GenusOne.exists_forall_apply_eq_smul_of_torusFamily`
-/

open AddMonoidAlgebra AffineGroup ChainFactorization Module QuantumGroup
open FurtherNotions.QuantumGroup.ReductiveDatum StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

variable {Λ : Type} [AddCommGroup Λ]

theorem characterValue_ne_zero (x : Λ) (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) :
    characterValue x τ ≠ 0 :=
  (((τ.hom : AddMonoidAlgebra ℂ Λ →* ℂ).comp (of ℂ Λ)).toHomUnits (.ofAdd x)).ne_zero

/-- **Two generic points in different variables are independent** modulo powers. -/
theorem exists_torusFamily_mul_eq_pow_iff {H X L : Type*} [CommRing H] [IsDomain H] [Algebra ℂ H]
    [AddCommGroup X] [Module.Free ℤ X] [Field L] [Algebra (AddMonoidAlgebra H (X × X)) L]
    [IsFractionRing (AddMonoidAlgebra H (X × X)) L] {l : ℕ} (hl : l ≠ 0)
    (τ σ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) (a b : Λ →+ X) (x y : Λ) :
    (∃ u, algebraMap (AddMonoidAlgebra H (X × X)) L
        (torusFamily H τ ((AddMonoidHom.inl X X).comp a) (single x 1)) *
      algebraMap (AddMonoidAlgebra H (X × X)) L
        (torusFamily H σ ((AddMonoidHom.inr X X).comp b) (single y 1)) = u ^ l) ↔
      (∃ c, a x = l • c) ∧ ∃ c, b y = l • c := by
  have h := exists_pow_eq_single_iff (B := H) (L := L) hl
    (mul_ne_zero (characterValue_ne_zero x τ) (characterValue_ne_zero y σ)) (a x, b y)
  rw [torusFamily_single, torusFamily_single, ← map_mul, single_mul_single, ← map_mul]
  refine (exists_congr fun u => ?_).trans (h.trans ⟨?_, ?_⟩)
  · rw [eq_comm, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
      AddMonoidHom.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  · rintro ⟨c, hc⟩
    exact ⟨⟨c.1, congrArg Prod.fst hc⟩, c.2, congrArg Prod.snd hc⟩
  · rintro ⟨⟨c, hc⟩, d, hd⟩
    exact ⟨(c, d), Prod.ext hc hd⟩

variable {I : Type*} [Fintype I] [DecidableEq I] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} (hGq : SatisfiesRootOfUnityAssumption G q)

include hGq

/-- **The stabiliser of the generic point of a coset with regular points** consists of elements
whose order is prime to that of `q`. -/
theorem exists_pow_eq_one_of_torusFamily {H X : Type*} [CommRing H] [Nontrivial H] [Algebra ℂ H]
    [AddCommGroup X] [Module.Free ℤ X] {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} {a : Λ →+ X}
    (hτ : ∀ β, a ((rootDatum G).root β) = 0 → characterValue ((rootDatum G).root β) τ ≠ 1)
    {w : Λ ≃ₗ[ℤ] Λ} (hw : w ∈ Subgroup.closure (Set.range (rootDatum G).reflection))
    (h : ∀ x, torusFamily H τ a (single (w x) 1) = torusFamily H τ a (single x 1)) :
    ∃ n : ℕ, n.Coprime (orderOf q) ∧ w ^ n = 1 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨f, -, hf⟩ := exists_mem_forall_apply_ne_zero ⊤
    (fun β : {β // a ((rootDatum G).root β) ≠ 0} => a ((rootDatum G).root β)) fun β => by
      by_contra! h
      exact β.2 ((Module.forall_dual_apply_eq_zero_iff ℤ _).1 fun f => h f.toAddMonoidHom trivial)
  have h1 (x : Λ) : a (w x) = a x ∧ characterValue (w x) τ = characterValue x τ := by
    have h2 := h x
    rw [torusFamily_single, torusFamily_single] at h2
    have h3 := (single_inj.1 h2).resolve_right fun h => characterValue_ne_zero x τ
      ((map_eq_zero _).1 h.2)
    exact ⟨h3.1, (algebraMap ℂ H).injective h3.2⟩
  let s := ((τ.hom : AddMonoidAlgebra ℂ Λ →* ℂ).comp (of ℂ Λ)).toHomUnits
  obtain ⟨n, -, hn, hw⟩ := exists_pow_eq_one_of_fixed (f := f.comp a) (c := s)
    (fun x => congrArg f (h1 x).1) (fun x => Units.ext (h1 x).2)
    (fun β hβ hs => hτ β (by_contra fun h => hf ⟨β, h⟩ hβ) (congrArg Units.val hs)) hGq hw
  exact ⟨n, hn, hw⟩

/-- **Endomorphisms that commute with the class functions of a generic commuting pair** are
scalars. -/
theorem exists_forall_apply_eq_smul_of_torusFamily {H X L A M : Type*} [CommRing H] [IsDomain H]
    [Algebra ℂ H] [AddCommGroup X] [Module.Free ℤ X] [Field L] [Algebra ℂ L]
    [Algebra (AddMonoidAlgebra H (X × X)) L] [IsScalarTower ℂ (AddMonoidAlgebra H (X × X)) L]
    [IsFractionRing (AddMonoidAlgebra H (X × X)) L] {τ σ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ}
    (hτ : ∀ i, characterValue ((rootDatum G).root i) τ ≠ 1)
    (hσ : ∀ i, characterValue ((rootDatum G).root i) σ ≠ 1) {a b : Λ →+ X}
    (ha : Function.Surjective a) (hb : Function.Surjective b) [Ring A] [Algebra L A]
    [IsSimpleRing A] [Algebra.IsCentral L A] [FiniteDimensional L A] [AddCommGroup M] [Module L M]
    [Module A M] [IsScalarTower L A M] [Nontrivial M] [FiniteDimensional L M]
    (hM : finrank L M ^ 2 ≤ finrank L A * (orderOf q ^ finrank ℤ X) ^ 2)
    {f₁ f₂ : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →+*
      Module.End A M}
    (hf₁ : ∀ f m, f₁ (powerInvariants _ (orderOf q) f) m = algebraMap (AddMonoidAlgebra H (X × X)) L
      (torusFamily H τ ((AddMonoidHom.inl X X).comp a) f) • m)
    (hf₂ : ∀ f m, f₂ (powerInvariants _ (orderOf q) f) m = algebraMap (AddMonoidAlgebra H (X × X)) L
      (torusFamily H σ ((AddMonoidHom.inr X X).comp b) f) • m) {z : Module.End A M}
    (hz₁ : ∀ f, Commute z (f₁ f)) (hz₂ : ∀ f, Commute z (f₂ f)) : ∃ c : L, ∀ m, z m = c • m := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have := finite_closure_reflection (P := rootDatum G)
  have hinj := IsFractionRing.injective (AddMonoidAlgebra H (X × X)) L
  have hl := (zero_lt_one.trans hGq.isFrobeniusOrder.one_lt).ne'
  let π := IsScalarTower.toAlgHom ℂ (AddMonoidAlgebra H (X × X)) L
  exact exists_forall_apply_eq_smul_of_powerInvariants hl ha hb hM
    (τ₁ := π.comp (torusFamily H τ ((AddMonoidHom.inl X X).comp a)))
    (τ₂ := π.comp (torusFamily H σ ((AddMonoidHom.inr X X).comp b)))
    (exists_torusFamily_mul_eq_pow_iff hl τ σ a b)
    (fun w hw h => exists_pow_eq_one_of_torusFamily hGq (H := H) (fun β _ => hτ β) hw
      fun x => hinj (h x))
    (fun w hw h => exists_pow_eq_one_of_torusFamily hGq (H := H) (fun β _ => hσ β) hw
      fun x => hinj (h x)) hf₁ hf₂ hz₁ hz₂

end StatementNotions.GenusOne
