/-
The leading terms of products of PBW monomials of the specialised form.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationBasis
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationHom
import Canon.Lemmas.QuantumGroup.DCK.Straightening
import Canon.Lemmas.RingTheory.LeadingExponent.Basic
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# The specialised form has a leading basis

At a good value `ζ` of the parameter the PBW monomials of a longest word form a leading basis of
`U_ζ`: the product of two of them is a power of `ζ` times the monomial of the sum of the indices,
modulo monomials of smaller order.

## Main definitions

* `Uq.dckOrd`: the order of an index: the height, then the two exponents lexicographically, then
  the coefficients of the lattice component.

## Main results

* `Uq.specMonomial_mul_sub_mem`: the straightening in `U_ζ`.
* `Uq.isLeadingBasis_specMonomial`: the leading basis.
-/

noncomputable section

open LeadingExponent

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} [Fintype I] {C : CartanDatum I}

variable (C) in
/-- The order of an index of the monomials, in a linearly ordered group. -/
def dckOrd (w : List I) : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) →+
    ℤ ×ₗ Lex (Fin w.length → ℤ) ×ₗ Lex (Fin w.length → ℤ) ×ₗ
      Lex (Fin (Fintype.card I) → ℤ) where
  toFun p := toLex (dckHeight C w p, toLex (toLex (fun r => (p.1 r : ℤ)),
    toLex (toLex (fun r => (p.2.2 r : ℤ)), toLex fun j => p.2.1 ((Fintype.equivFin I).symm j))))
  map_zero' := by
    rw [map_zero]
    rfl
  map_add' p p' := by
    rw [map_add]
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Nat.cast_add, Finsupp.add_apply]
    rfl

/-- The order separates the indices. -/
theorem dckOrd_injective (w : List I) : Function.Injective (dckOrd C w) := by
  rintro ⟨a, μ, b⟩ ⟨a', μ', b'⟩ h
  simp only [dckOrd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq, funext_iff, Nat.cast_inj] at h
  obtain ⟨-, ha, hb, hμ⟩ := h
  refine Prod.ext (funext ha) (Prod.ext (Finsupp.ext fun i => ?_) (funext hb))
  simpa using hμ (Fintype.equivFin I i)

/-- A smaller index has smaller order. -/
theorem dckOrd_lt_of_isDckLower {w : List I}
    {c p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)} (h : IsDckLower C w c p) :
    dckOrd C w c < dckOrd C w p := by
  have hcast : ∀ {n : ℕ} {a a' : Fin n → ℕ}, toLex a < toLex a' →
      toLex (fun r => (a r : ℤ)) < toLex fun r => (a' r : ℤ) := by
    rintro n a a' ⟨r, h1, h2⟩
    exact ⟨r, fun s hs => show (a s : ℤ) = a' s by exact_mod_cast h1 s hs,
      show (a r : ℤ) < a' r by exact_mod_cast h2⟩
  simp only [dckOrd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h1, h2 | ⟨h2, h3⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Or.inl (hcast h2)⟩
  · exact Or.inr ⟨h1, Or.inr ⟨by rw [h2], Or.inl (hcast h3)⟩⟩

variable [DecidableEq I] {k : Type v} [Field k] {ζ : kˣ} (hC : C.IsFiniteType)
  (hζ : IsGoodValue C ζ)
include hζ

/-- **The straightening of a product of two monomials of `U_ζ`.** -/
theorem specMonomial_mul_sub_mem {w : List I} (hw : C.IsLongestWord w)
    (p p' : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    specMonomial hC hζ hw p * specMonomial hC hζ hw p' -
      ((ζ ^ dckTwist C w p p' : kˣ) : k) • specMonomial hC hζ hw (p + p') ∈
    Submodule.span k (specMonomial hC hζ hw '' {c | IsDckLower C w c (p + p')}) := by
  classical
  let M : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) → dckLocalForm k C ζ :=
    fun q => ⟨_, dckMonomial_mem_dckLocalForm hC hζ hw q⟩
  obtain ⟨t, ht, ht'⟩ := exists_regularAt_zpow ζ (dckTwist C w p p')
  obtain ⟨b, hb⟩ := exists_basis_dckMonomial hC (genericParameter_not_root (k := k)) hw
  set x : dckLocalForm k C ζ := M p * M p' - localSMul t (M (p + p')) with hx
  have hxval : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
      Submodule.span (RatFunc k) (b '' {c | IsDckLower C w c (p + p')}) := by
    rw [hb, hx, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, coe_localSMul, ht]
    exact dckMonomial_mul_sub_mem hC genericParameter_not_root hw p p'
  have hsupp := b.mem_span_image.mp hxval
  choose s hs using fun c => dckMonomial_repr_mem_range hC genericParameter_not_root
    (isFormRing_regularAt hζ) hw b hb (Subalgebra.mem_restrictScalars k |>.mp x.2) c
  have hsum : x = ∑ c ∈ (b.repr x).support, localSMul (s c) (M c) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [← b.linearCombination_repr
      (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)),
      Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [coe_localSMul, ← hs c, hb]
    rfl
  have key : specMonomial hC hζ hw p * specMonomial hC hζ hw p' -
      ((ζ ^ dckTwist C w p p' : kˣ) : k) • specMonomial hC hζ hw (p + p') =
      ∑ c ∈ (b.repr x).support, evalAt k (ζ : k) (s c) • specMonomial hC hζ hw c := by
    have h1 := congrArg (dckLocalMk k C ζ) hsum
    rw [map_sum, hx, map_sub, map_mul, dckLocalMk_localSMul, ht'] at h1
    simp only [dckLocalMk_localSMul] at h1
    exact h1
  rw [key]
  exact Submodule.sum_mem _ fun c hc =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hsupp hc, rfl⟩)

/-- **The monomials are a leading basis of `U_ζ`.** -/
theorem isLeadingBasis_specMonomial {w : List I} (hw : C.IsLongestWord w)
    (b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
      (deConciniKacSpecialization k C ζ))
    (hb : ⇑b = specMonomial hC hζ hw) :
    IsLeadingBasis b (dckOrd C w) fun p p' => ((ζ ^ dckTwist C w p p' : kˣ) : k) where
  ord_injective := dckOrd_injective w
  coeff_ne_zero _ _ := Units.ne_zero _
  mul_sub_mem p p' := by
    have h := specMonomial_mul_sub_mem hC hζ hw p p'
    rw [hb, ← map_add]
    refine Submodule.span_mono ?_ h
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, dckOrd_lt_of_isDckLower hc, congrFun hb c⟩

end Uq

end QuantumGroup
