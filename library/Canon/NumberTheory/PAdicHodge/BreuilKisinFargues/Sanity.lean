import Canon.NumberTheory.PAdicHodge.BreuilKisinFargues
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.WittVector.Teichmuller

noncomputable section

open scoped TensorProduct

universe u v

open Polynomial in
/-- For `φ : X ↦ X²` on `ℤ[X]` and `E = X + 1`, `E_2 = E · φ(E) = (X + 1)(X² + 1)`.
Catalogue: nt-con-tate-twist. -/
theorem frobeniusProd_expand :
    (expand ℤ 2 : ℤ[X] →ₐ[ℤ] ℤ[X]).toRingHom.frobeniusProd (X + 1) 2 =
      (X + 1) * (X ^ 2 + 1) := by
  simp only [RingHom.frobeniusProd, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, iterate_map_add,
    iterate_map_one, Fin.prod_univ_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    Function.iterate_zero, id_eq, Nat.mod_succ, Function.iterate_one, expand_X]

/-- Degenerate case: for `φ = id`, `E_r = E^r` (in particular `E_0 = 1`).
Catalogue: nt-con-tate-twist. -/
theorem frobeniusProd_id {A : Type u} [CommRing A] (E : A) (r : ℕ) :
    (RingHom.id A).frobeniusProd E r = E ^ r := by
  simp only [RingHom.frobeniusProd, RingHom.coe_id, Function.iterate_id, id_eq,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- In the toy case `(ℤ, id, E = 2, p = 2)`, the sequence of classes of
`E_{r+1} ∈ E_{r+1}ℤ/E_{r+1}²ℤ` lies in the twist: `E_{r+2} ↦ 2 · E_{r+1}`.
Catalogue: nt-con-tate-twist. -/
theorem breuilKisinTwist_int_mem :
    (fun r => Ideal.toCotangent _ ⟨(RingHom.id ℤ).frobeniusProd 2 (r + 1),
      Ideal.mem_span_singleton_self _⟩ :
        ∀ r : ℕ, (Ideal.span {(RingHom.id ℤ).frobeniusProd 2 (r + 1)}).Cotangent) ∈
      (RingHom.id ℤ).breuilKisinTwist 2 2 := by
  intro r
  rw [Ideal.mapCotangent_toCotangent, ← map_smul]
  congr 1
  ext
  simp only [AlgHom.id_apply, SetLike.val_smul, smul_eq_mul, frobeniusProd_id, Nat.cast_ofNat]
  ring

/-- Non-instance: in the toy case `(ℤ, id, E = 2, p = 2)`, the sequence that is the class of
`E_3 = 8` in `E_3ℤ/E_3²ℤ` and `0` elsewhere is not in the twist (`8 ≠ 2 · 0` in
`4ℤ/16ℤ`).
Catalogue: nt-con-tate-twist. -/
theorem breuilKisinTwist_int_not_mem :
    (Pi.single 2 (Ideal.toCotangent _ ⟨(RingHom.id ℤ).frobeniusProd 2 3,
      Ideal.mem_span_singleton_self _⟩) :
        ∀ r : ℕ, (Ideal.span {(RingHom.id ℤ).frobeniusProd 2 (r + 1)}).Cotangent) ∉
      (RingHom.id ℤ).breuilKisinTwist 2 2 := by
  intro h
  have h1 := h 1
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : ℕ) ≠ 2 by decide), smul_zero,
    Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero, AlgHom.id_apply,
    frobeniusProd_id, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  revert h1
  decide

/-- Degenerate case `E = 1` (every `E_r = 1`, so `A{1} = 0` and the tolerance ideal is `A`): the
zero map is a Frobenius of the twist.
Catalogue: nt-con-tate-twist. -/
theorem nonempty_breuilKisinTwistFrobenius_unit :
    Nonempty ((RingHom.id ℤ).BreuilKisinTwistFrobenius 1 2) :=
  ⟨{ toLinearMap := 0
     apply_succ := fun _ _ _ _ _ _ => by
       simp only [frobeniusProd_id, one_pow, mul_one, RingHom.id_apply,
         Ideal.span_singleton_one, Submodule.mem_top] }⟩

namespace BKFModel

open Polynomial

/-- `𝔖/(4, u³) = (ℤ/4)[u]/(u³)`. -/
abbrev Q : Type := (ZMod 4)[X] ⧸ Ideal.span {(X ^ 3 : (ZMod 4)[X])}

/-- `φ : u ↦ u²`, induced by the Frobenius of `𝔖`. -/
def frob : Q →+* Q :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (expand (ZMod 4) 2).toRingHom) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, expand_X]
    exact ⟨X ^ 3 * expand (ZMod 4) 2 c, by ring⟩)

/-- The class of `u`. -/
def u : Q := Ideal.Quotient.mk _ X
/-- The constants `ℤ/4 → Q`. -/
def c : ZMod 4 →+* Q := (Ideal.Quotient.mk _).comp Polynomial.C

theorem frob_u : frob u = u ^ 2 := by
  simp only [frob, u, Ideal.Quotient.lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, expand_X, map_pow]

theorem frob_c (z : ZMod 4) : frob (c z) = c z := by
  simp only [frob, c, RingHom.comp_apply, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, expand_C]

theorem u_pow_three : u ^ 3 = 0 := by
  rw [u, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

theorem four : (4 : Q) = 0 := by
  rw [show (4 : Q) = c 4 from (map_ofNat c 4).symm]
  rw [show (4 : ZMod 4) = 0 from rfl, map_zero]

theorem c_two : c 2 = 2 := map_ofNat c 2

theorem coords (a : Q) : ∃ a0 a1 a2 : ZMod 4, a = c a0 + c a1 * u + c a2 * u ^ 2 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hm : (X ^ 3 : (ZMod 4)[X]).Monic := monic_X_pow 3
  refine ⟨(q %ₘ X ^ 3).coeff 0, (q %ₘ X ^ 3).coeff 1, (q %ₘ X ^ 3).coeff 2, ?_⟩
  have hq : Ideal.Quotient.mk (Ideal.span {(X ^ 3 : (ZMod 4)[X])}) q =
      Ideal.Quotient.mk _ (q %ₘ X ^ 3) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨q /ₘ X ^ 3, by linear_combination (modByMonic_add_div q (X ^ 3)).symm⟩
  have hdeg : (q %ₘ X ^ 3).natDegree < 3 := by
    have : Fact (1 < 4) := ⟨by norm_num⟩
    have := natDegree_modByMonic_lt q hm (by
      intro h
      have := congrArg natDegree h
      rw [natDegree_X_pow, natDegree_one] at this
      exact absurd this (by norm_num))
    rwa [natDegree_X_pow] at this
  have hs := as_sum_range' (q %ₘ X ^ 3) 3 hdeg
  rw [hq]
  conv_lhs => rw [hs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, c, u,
    RingHom.comp_apply, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, pow_zero, mul_one, pow_one]

theorem coords_eq_zero {a0 a1 a2 : ZMod 4} (h : c a0 + c a1 * u + c a2 * u ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  simp only [c, u, RingHom.comp_apply, ← map_mul, ← map_pow, ← map_add,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  have h0 := congrArg (coeff · 0) hr
  have h1 := congrArg (coeff · 1) hr
  have h2 := congrArg (coeff · 2) hr
  simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X, coeff_X_pow_mul'] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨h0, h1, h2⟩

instance isEmpty_fin_toNat_neg_one : IsEmpty (Fin (-((1 : ℕ) : ℤ)).toNat) :=
  ⟨fun i => by have := i.2; omega⟩

end BKFModel

/-- `E_{n+1} = E · φ(E_n)`. -/
theorem frobeniusProd_succ' {A : Type*} [CommRing A] (φ : A →+* A) (E : A) (n : ℕ) :
    φ.frobeniusProd E (n + 1) = E * φ (φ.frobeniusProd E n) := by
  simp only [RingHom.frobeniusProd, Fin.prod_univ_succ, Fin.val_zero, Function.iterate_zero,
    id_eq, Fin.val_succ, map_prod, Function.iterate_succ_apply']

/-- The tautological sequence `(E_{r+1} mod E_{r+1}²)_r`, the source's `(a_rE_r)` with all
`a_r = 1`. -/
def taut {A : Type*} [CommRing A] (φ : A →+* A) (E : A) :
    ∀ r : ℕ, (Ideal.span {φ.frobeniusProd E (r + 1)}).Cotangent :=
  fun _ => Ideal.toCotangent _ ⟨_, Ideal.mem_span_singleton_self _⟩

/-- If `L` sends `c • taut` to `φ(c) • taut`, then `L` satisfies the law `apply_succ` at
`x = c • taut`: `E_{r+2}φ(E_{r+1})` absorbs the ambiguity of the representatives. -/
theorem apply_succ_of_smul_taut {A : Type*} [CommRing A] (φ : A →+* A) (E : A) (p : ℕ)
    (ht : taut φ E ∈ φ.breuilKisinTwist E p)
    (L : φ.breuilKisinTwist E p →ₛₗ[φ] φ.breuilKisinTwist E p) (c : A)
    (hL : L (c • ⟨_, ht⟩) = φ c • ⟨_, ht⟩) (r : ℕ)
    (a : Ideal.span {φ.frobeniusProd E (r + 1)}) (b : Ideal.span {φ.frobeniusProd E (r + 1 + 1)})
    (ha : Ideal.toCotangent _ a = (c • (⟨_, ht⟩ : φ.breuilKisinTwist E p)).1 r)
    (hb : Ideal.toCotangent _ b = (L (c • ⟨_, ht⟩)).1 (r + 1)) :
    (b : A) - E * φ a ∈
      Ideal.span {φ.frobeniusProd E (r + 1 + 1) * φ (φ.frobeniusProd E (r + 1))} := by
  rw [hL] at hb
  change Ideal.toCotangent _ b = φ c • Ideal.toCotangent _ ⟨_, _⟩ at hb
  change Ideal.toCotangent _ a = c • Ideal.toCotangent _ ⟨_, _⟩ at ha
  rw [← map_smul, Ideal.toCotangent_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton'] at ha hb
  obtain ⟨k, hk⟩ := hb
  obtain ⟨m, hm⟩ := ha
  simp only [SetLike.val_smul, smul_eq_mul] at hk hm
  generalize (b : A) = B at hk ⊢
  generalize (a : A) = A' at hm ⊢
  have hm' := congrArg φ hm
  rw [frobeniusProd_succ' φ E (r + 1)] at hk ⊢
  simp only [map_mul, map_sub, map_pow] at hm'
  rw [Ideal.mem_span_singleton']
  exact ⟨k * E - φ m, by linear_combination hk - E * hm'⟩

namespace BKFModel

/-- `E = u + 2`, the image of the Eisenstein polynomial `u + 2` of `𝔖 = W(𝔽₂)⟦u⟧`. -/
def bkE : Q := u + 2

theorem frob_E : frob bkE = u ^ 2 + 2 := by rw [bkE, map_add, frob_u, map_ofNat]

theorem E_one : frob.frobeniusProd bkE 1 = u + 2 := by
  rw [frobeniusProd_succ', RingHom.frobeniusProd, Finset.univ_eq_empty, Finset.prod_empty,
    map_one, mul_one, bkE]

theorem E_two : frob.frobeniusProd bkE 2 = 2 * u + 2 * u ^ 2 := by
  rw [frobeniusProd_succ', E_one, map_add, frob_u, map_ofNat, bkE]
  linear_combination u_pow_three + four

theorem E_add_three (n : ℕ) : frob.frobeniusProd bkE (n + 3) = 0 := by
  induction n with
  | zero =>
    rw [frobeniusProd_succ', E_two, map_add, map_mul, map_mul, map_pow, frob_u, map_ofNat, bkE]
    linear_combination (2 + 4 * u + 2 * u ^ 2) * u_pow_three + u ^ 2 * four
  | succ n ih => rw [show n + 1 + 3 = n + 3 + 1 by ring, frobeniusProd_succ', ih, map_zero,
      mul_zero]

theorem E_two_mul_frob_E_one : frob.frobeniusProd bkE 2 * frob (frob.frobeniusProd bkE 1) = 0 := by
  rw [E_two, E_one, map_add, frob_u, map_ofNat]
  linear_combination (2 + 2 * u) * u_pow_three + (u + u ^ 2) * four

/-- Components `r ≥ 2` vanish: `E_{r+1} = 0`. -/
theorem cot_eq_zero (r : ℕ) (y : (Ideal.span {frob.frobeniusProd bkE (r + 2 + 1)}).Cotangent) :
    y = 0 := by
  obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.toCotangent_surjective _ y
  rw [Ideal.toCotangent_eq_zero]
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  change k * frob.frobeniusProd bkE (r + 2 + 1) ∈
    Ideal.span {frob.frobeniusProd bkE (r + 2 + 1)} ^ 2
  rw [show frob.frobeniusProd bkE (r + 2 + 1) = 0 from E_add_three r, mul_zero]
  exact zero_mem _

theorem taut_mem : taut frob bkE ∈ frob.breuilKisinTwist bkE 2 := by
  intro r
  rw [taut, taut, Ideal.mapCotangent_toCotangent, ← map_smul, Ideal.toCotangent_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  simp only [AlgHom.id_apply, SetLike.val_smul, smul_eq_mul, Nat.cast_ofNat]
  rcases r with _ | _ | r
  · refine ⟨2, ?_⟩
    simp only [zero_add, Nat.reduceAdd, E_one, E_two]
    linear_combination (3 + 2 * u) * four
  · refine ⟨0, ?_⟩
    simp only [zero_add, Nat.reduceAdd, E_two, E_add_three 0]
    linear_combination (u + u ^ 2) * four
  · refine ⟨0, ?_⟩
    rw [show r + 1 + 1 + 1 + 1 = (r + 1) + 3 by ring, show r + 1 + 1 + 1 = r + 3 by ring,
      E_add_three, E_add_three, zero_mul, mul_zero, sub_zero]

/-- The tautological element of `A{1}`. -/
def tautElt : frob.breuilKisinTwist bkE 2 := ⟨taut frob bkE, taut_mem⟩

theorem exists_eq_smul_tautElt (x : frob.breuilKisinTwist bkE 2) : ∃ a : Q, x = a • tautElt := by
  obtain ⟨⟨_, hs'⟩, hs⟩ := Ideal.toCotangent_surjective _ (x.1 0)
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hs'
  obtain ⟨⟨_, ht'⟩, ht⟩ := Ideal.toCotangent_surjective _ (x.1 (0 + 1))
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht'
  have hx : Ideal.mapCotangent _ _ (AlgHom.id Q Q) _ (x.1 (0 + 1)) = ((2 : ℕ) : Q) • x.1 0 :=
    x.2 0
  rw [← ht, ← hs, Ideal.mapCotangent_toCotangent, ← map_smul, Ideal.toCotangent_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx
  obtain ⟨k, hk⟩ := hx
  simp only [AlgHom.id_apply, SetLike.val_smul, smul_eq_mul, Nat.cast_ofNat, zero_add,
    Nat.reduceAdd, E_one, E_two] at hk
  obtain ⟨s0, s1, s2, rfl⟩ := coords s
  obtain ⟨t0, t1, t2, rfl⟩ := coords t
  obtain ⟨k0, k1, k2, rfl⟩ := coords k
  have hc := coords_eq_zero (a0 := 0) (a1 := 2 * (t0 - s0))
    (a2 := 2 * t0 + 2 * t1 - 2 * s1 - k0) (by
    simp only [map_zero, map_mul, map_sub, map_add, map_ofNat]
    linear_combination -hk + (c k1 + 4 * c k2 + c k2 * u + 2 * c s2 - 2 * c t1 - 2 * c t2
      - 2 * c t2 * u) * u_pow_three + (c k0 + c k0 * u + c k1 * u + c k1 * u ^ 2
      + c k2 * u ^ 2 + c s0 + c s1 * u + c s2 * u ^ 2) * four)
  have h2 : c 2 * (c t0 - c s0) = 0 := by rw [← map_sub, ← map_mul, hc.2.1, map_zero]
  rw [map_ofNat] at h2
  refine ⟨(c s0 + c s1 * u + c s2 * u ^ 2) + c (t1 - s1) * (u + 2), ?_⟩
  apply Subtype.ext
  funext r
  rcases r with _ | _ | r
  · rw [← hs, Submodule.coe_smul, Pi.smul_apply]
    change _ = _ • taut frob bkE 0
    rw [taut, ← map_smul, Ideal.toCotangent_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    refine ⟨-c (t1 - s1), ?_⟩
    simp only [SetLike.val_smul, smul_eq_mul, zero_add, E_one]
    ring
  · rw [← ht, Submodule.coe_smul, Pi.smul_apply]
    change _ = _ • taut frob bkE (0 + 1)
    rw [taut, ← map_smul, Ideal.toCotangent_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    refine ⟨0, ?_⟩
    simp only [SetLike.val_smul, smul_eq_mul, zero_add, Nat.reduceAdd, E_two, map_sub]
    linear_combination (-(1 + u) * u) * h2 + (2 * c s2 + 2 * c s2 * u - 2 * c t2
      - 2 * c t2 * u) * u_pow_three + (-c s1 * u - c s1 * u ^ 2 + c t1 * u
      + c t1 * u ^ 2) * four
  · exact (cot_eq_zero r _).trans (cot_eq_zero r _).symm

theorem smul_tautElt_eq_zero {a : Q} (h : a • tautElt = 0) : frob a • tautElt = 0 := by
  have h0 := congrArg (fun x : frob.breuilKisinTwist bkE 2 => x.1 0) h
  have h1 := congrArg (fun x : frob.breuilKisinTwist bkE 2 => x.1 (0 + 1)) h
  simp only [Submodule.coe_smul, Pi.smul_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at h0 h1
  change a • taut frob bkE 0 = 0 at h0
  change a • taut frob bkE (0 + 1) = 0 at h1
  rw [taut, ← map_smul, Ideal.toCotangent_eq_zero, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton'] at h0 h1
  obtain ⟨k, hk⟩ := h0
  obtain ⟨k', hk'⟩ := h1
  simp only [SetLike.val_smul, smul_eq_mul, zero_add, Nat.reduceAdd, E_one, E_two] at hk hk'
  obtain ⟨a0, a1, a2, rfl⟩ := coords a
  obtain ⟨k0, k1, k2, rfl⟩ := coords k
  have hE2 : (2 * u + 2 * u ^ 2 : Q) ^ 2 = 0 := by
    linear_combination (8 + 4 * u) * u_pow_three + u ^ 2 * four
  rw [hE2, mul_zero] at hk'
  have hc0 := coords_eq_zero (a0 := 2 * a0) (a1 := a0 + 2 * a1) (a2 := a1 + 2 * a2 - k0) (by
    simp only [map_mul, map_sub, map_add, map_ofNat]
    linear_combination -hk + (-c a2 + c k1 + 4 * c k2 + c k2 * u) * u_pow_three
      + (c k0 + c k0 * u + c k1 * u + c k1 * u ^ 2 + c k2 * u ^ 2) * four)
  have hc1 := coords_eq_zero (a0 := 0) (a1 := 2 * a0) (a2 := 2 * a0 + 2 * a1) (by
    simp only [map_zero, map_mul, map_add, map_ofNat]
    linear_combination -hk' + (-2 * c a1 - 2 * c a2 - 2 * c a2 * u) * u_pow_three)
  have key : a0 = 0 ∧ 2 * a1 = 0 :=
    (by decide : ∀ x y : ZMod 4, x + 2 * y = 0 → 2 * x + 2 * y = 0 → x = 0 ∧ 2 * y = 0)
      a0 a1 hc0.2.1 hc1.2.2
  obtain ⟨rfl, ha1⟩ := key
  have ha1' : 2 * c a1 = 0 := by rw [← map_ofNat c 2, ← map_mul, ha1, map_zero]
  have hfa : frob (c 0 + c a1 * u + c a2 * u ^ 2) = c a1 * u ^ 2 := by
    simp only [map_add, map_mul, map_pow, frob_c, frob_u, map_zero, zero_add]
    linear_combination (c a2 * u) * u_pow_three
  apply Subtype.ext
  funext r
  simp only [Submodule.coe_smul, Pi.smul_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  rcases r with _ | _ | r
  · change _ • taut frob bkE 0 = 0
    rw [taut, ← map_smul, Ideal.toCotangent_eq_zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton']
    refine ⟨0, ?_⟩
    simp only [SetLike.val_smul, smul_eq_mul, zero_add, E_one, hfa]
    linear_combination (-c a1) * u_pow_three + (-u ^ 2) * ha1'
  · change _ • taut frob bkE (0 + 1) = 0
    rw [taut, ← map_smul, Ideal.toCotangent_eq_zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton']
    refine ⟨0, ?_⟩
    simp only [SetLike.val_smul, smul_eq_mul, zero_add, Nat.reduceAdd, E_two, hfa]
    linear_combination (-2 * c a1 - 2 * c a1 * u) * u_pow_three
  · exact cot_eq_zero r _

theorem span_tautElt : Submodule.span Q {tautElt} = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨a, rfl⟩ := exists_eq_smul_tautElt x
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- `φ` as a `φ`-semilinear endomorphism of `Q`. -/
def frobSL : Q →ₛₗ[frob] Q where
  toFun := frob
  map_add' := map_add frob
  map_smul' := map_mul frob

/-- `A{1} ≅ Q ⧸ ann(taut)`. -/
def tautEquiv : (Q ⧸ Ideal.torsionOf Q (frob.breuilKisinTwist bkE 2) tautElt) ≃ₗ[Q]
    frob.breuilKisinTwist bkE 2 :=
  (Ideal.quotTorsionOfEquivSpanSingleton Q _ tautElt).trans
    ((LinearEquiv.ofEq _ _ span_tautElt).trans (LinearEquiv.ofTop _ rfl))

/-- The map `a • taut ↦ φ(a) • taut`. -/
def twistMap : frob.breuilKisinTwist bkE 2 →ₛₗ[frob] frob.breuilKisinTwist bkE 2 :=
  tautEquiv.toLinearMap ∘ₛₗ (Submodule.mapQ _ _ frobSL (fun a ha =>
    smul_tautElt_eq_zero (a := a) ha)) ∘ₛₗ tautEquiv.symm.toLinearMap

theorem tautEquiv_mk_one : tautEquiv (Submodule.Quotient.mk 1) = tautElt := by
  simp only [tautEquiv, LinearEquiv.trans_apply,
    Ideal.quotTorsionOfEquivSpanSingleton_apply_mk, one_smul]
  rfl

theorem twistMap_smul (a : Q) : twistMap (a • tautElt) = frob a • tautElt := by
  rw [LinearMap.map_smulₛₗ]
  congr 1
  have h : tautEquiv.symm tautElt = Submodule.Quotient.mk 1 := by
    rw [LinearEquiv.symm_apply_eq, tautEquiv_mk_one]
  rw [twistMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, h]
  change tautEquiv (Submodule.Quotient.mk (frob 1)) = _
  rw [map_one, tautEquiv_mk_one]

/-- A nondegenerate Frobenius of the twist over a reduction of the Breuil–Kisin prism with
`p ≠ 0`: `A = 𝔖/(4, u³) = (ℤ/4)[u]/(u³)`, `E = u + 2`, `φ : u ↦ u²`, and
`Eφ(a · (E_1, E_2)) = φ(a) · (E_1, E_2)`. Its value on `(E_1, E_2)` has the nonzero component
`E_1` in `E_1A/E_1²A`. -/
def modelFrobenius : frob.BreuilKisinTwistFrobenius bkE 2 where
  toLinearMap := twistMap
  apply_succ x r a b ha hb := by
    obtain ⟨c, rfl⟩ := exists_eq_smul_tautElt x
    exact apply_succ_of_smul_taut frob bkE 2 taut_mem twistMap c (twistMap_smul c) r a b ha hb

theorem modelFrobenius_tautElt : modelFrobenius.toLinearMap tautElt = tautElt := by
  have h := twistMap_smul 1
  rwa [one_smul, map_one, one_smul] at h

end BKFModel

open BKFModel

/-- A nonzero Frobenius of `A{1}` where `p ≠ 0`: over `A = (ℤ/4)[u]/(u³)` (`E = u + 2`,
`φ : u ↦ u²`), `2 ≠ 0` in `A`, and `modelFrobenius` fixes `(E_1, E_2)`, whose component `E_1` in
`E_1A/E_1²A` is nonzero. So `(Eφ x)_0 ≠ 0` here: the source's leading `0` is not a law on the
first description.
Catalogue: nt-con-tate-twist. -/
theorem breuilKisinTwistFrobenius_zmod4_apply_zero_ne_zero :
    (2 : Q) ≠ 0 ∧ (modelFrobenius.toLinearMap tautElt).1 0 ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := (coords_eq_zero (a0 := 2) (a1 := 0) (a2 := 0) (by
      simp only [map_ofNat, map_zero, zero_mul, add_zero]
      exact h)).1
    exact absurd h' (by decide)
  · rw [modelFrobenius_tautElt] at h
    change taut frob bkE 0 = 0 at h
    rw [taut, Ideal.toCotangent_eq_zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton'] at h
    obtain ⟨k, hk⟩ := h
    change k * frob.frobeniusProd bkE 1 ^ 2 = frob.frobeniusProd bkE 1 at hk
    rw [E_one] at hk
    obtain ⟨k0, k1, k2, rfl⟩ := coords k
    have h' := (coords_eq_zero (a0 := 2) (a1 := 1) (a2 := -k0) (by
      simp only [map_ofNat, map_one, map_neg, one_mul]
      linear_combination -hk + (c k1 + 4 * c k2 + c k2 * u) * u_pow_three + (c k0
        + c k0 * u + c k1 * u + c k1 * u ^ 2 + c k2 * u ^ 2) * four)).1
    exact absurd h' (by decide)

/-- Non-instance violating `apply_succ`: over `A = (ℤ/4)[u]/(u³)`, the zero map is not a
Frobenius of `A{1}`: `(Eφ(E_1, E_2))_1 ≡ E·φ(E_1) = E_2 = 2u + 2u² ≠ 0` modulo
`E_2φ(E_1) = 0`.
Catalogue: nt-con-tate-twist. -/
theorem breuilKisinTwistFrobenius_zmod4_ne_zero (F : frob.BreuilKisinTwistFrobenius bkE 2) :
    F.toLinearMap ≠ 0 := by
  intro hF
  have h := F.apply_succ tautElt 0 ⟨_, Ideal.mem_span_singleton_self _⟩ 0 rfl (by
    rw [hF, LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero])
  rw [show ((0 : Ideal.span {frob.frobeniusProd bkE (0 + 1 + 1)}) : Q) = 0 from rfl, zero_sub,
    neg_mem_iff, Ideal.mem_span_singleton'] at h
  obtain ⟨k, hk⟩ := h
  simp only [zero_add, Nat.reduceAdd, E_two_mul_frob_E_one, mul_zero] at hk
  have hE2 : bkE * frob (frob.frobeniusProd bkE 1) = 2 * u + 2 * u ^ 2 := by
    rw [← E_two, show 2 = 1 + 1 from rfl, frobeniusProd_succ' frob bkE 1]
  rw [hE2] at hk
  have h' := (coords_eq_zero (a0 := 0) (a1 := 2) (a2 := 2) (by
    simp only [map_ofNat, map_zero, zero_add]
    linear_combination -hk)).2.1
  exact absurd h' (by decide)

/-- `⨂ g_i` at `⊗ u` (one factor) over `(ℤ/4)[u]/(u³)`, `g = φ`: `⊗ u²`.
Catalogue: nt-con-tate-twist. -/
theorem semilinearPiTensorMap_frobSL :
    PiTensorProduct.mapₛₗ (fun _ : Fin 1 => frobSL)
      (PiTensorProduct.tprod Q fun _ => u) = PiTensorProduct.tprod Q fun _ => u ^ 2 := by
  rw [PiTensorProduct.tprod_eq_tprodCoeff_one]
  change PiTensorProduct.tprodCoeff Q (frob 1) (fun _ => frob u) = _
  rw [map_one, frob_u]

/-- `⨂ g_i` on a pure tensor: `⊗ x_i ↦ ⊗ g_i x_i`.
Catalogue: nt-con-tate-twist. -/
theorem mapₛₗ_tprod {A : Type*} [CommRing A] {φ : A →+* A} {ι : Type*} {s : ι → Type*}
    [∀ i, AddCommMonoid (s i)] [∀ i, Module A (s i)] (g : ∀ i, s i →ₛₗ[φ] s i)
    (x : ∀ i, s i) :
    PiTensorProduct.mapₛₗ g (PiTensorProduct.tprod A x) =
      PiTensorProduct.tprod A fun i => g i (x i) := by
  rw [PiTensorProduct.tprod_eq_tprodCoeff_one]
  change PiTensorProduct.tprodCoeff A (φ 1) _ = _
  rw [map_one]

/-- Degenerate case: on the empty tensor product `⨂_{i ∈ ∅} s_i ≅ A` (`isEmptyEquiv`), `⨂ g_i`
is `φ`.
Catalogue: nt-con-tate-twist. -/
theorem isEmptyEquiv_mapₛₗ {A : Type*} [CommRing A] (φ : A →+* A) {ι : Type*} [IsEmpty ι]
    {s : ι → Type*} [∀ i, AddCommMonoid (s i)] [∀ i, Module A (s i)]
    (g : ∀ i, s i →ₛₗ[φ] s i) (x : ⨂[A] i, s i) :
    PiTensorProduct.isEmptyEquiv ι (PiTensorProduct.mapₛₗ g x) =
      φ (PiTensorProduct.isEmptyEquiv ι x) := by
  induction x using PiTensorProduct.induction_on' with
  | tprodCoeff r f =>
    change PiTensorProduct.isEmptyEquiv ι (PiTensorProduct.tprodCoeff A (φ r) _) = _
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, PiTensorProduct.tprodCoeff_eq_smul_tprod,
      map_smul, map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod,
      PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The Frobenius of `M{n}` on a pure tensor `m ⊗ (x ⊗ ⊗e)` (`⊗e` in the empty tensor power of
`A{1}^∨`): `f m ⊗ ((⨂ Eφ) x ⊗ ⊗e)`. The pure-tensor unfolding lemma, with the types ascribed, so
that no rewrite has to unify the instances of `breuilKisinTwistTensor`.
Catalogue: nt-con-tate-twist. -/
theorem tensorFrobenius_tmul {A : Type u} [CommRing A] {φ : A →+* A} {E : A} {p : ℕ}
    (F : φ.BreuilKisinTwistFrobenius E p) {M : Type v} [AddCommGroup M] [Module A M]
    (f : M →ₛₗ[φ] M) (n : ℕ) (m : M) (x : ⨂[A]^((n : ℤ).toNat) (φ.breuilKisinTwist E p))
    (e : Fin (-(n : ℤ)).toNat → Module.Dual A (φ.breuilKisinTwist E p)) :
    F.tensorFrobenius f n (m ⊗ₜ[A] (x ⊗ₜ[A] PiTensorProduct.tprod A e)) =
      f m ⊗ₜ[A] (PiTensorProduct.mapₛₗ (fun _ => F.toLinearMap) x ⊗ₜ[A]
        PiTensorProduct.tprod A e) := by
  change f m ⊗ₜ[A] (PiTensorProduct.mapₛₗ (fun _ => F.toLinearMap) x ⊗ₜ[A]
    PiTensorProduct.mapₛₗ _ (PiTensorProduct.tprod A e)) = _
  rw [mapₛₗ_tprod]
  congr 3
  funext i
  exact absurd i.2 (by omega)

/-- Degenerate case `n = 0`: on a pure tensor of `M{0} = M ⊗ (A ⊗ A)` the Frobenius is `f`,
`m ⊗ (⊗∅ ⊗ ⊗∅) ↦ f m ⊗ (⊗∅ ⊗ ⊗∅)` (the two empty tensors are the unit `1`).
Catalogue: nt-con-tate-twist. -/
theorem tensorFrobenius_zero_tmul {A : Type u} [CommRing A] {φ : A →+* A} {E : A} {p : ℕ}
    (F : φ.BreuilKisinTwistFrobenius E p) {M : Type v} [AddCommGroup M] [Module A M]
    (f : M →ₛₗ[φ] M) (m : M) (e : Fin ((0 : ℕ) : ℤ).toNat → φ.breuilKisinTwist E p)
    (e' : Fin (-((0 : ℕ) : ℤ)).toNat → Module.Dual A (φ.breuilKisinTwist E p)) :
    F.tensorFrobenius f 0 (m ⊗ₜ[A] (PiTensorProduct.tprod A e ⊗ₜ[A] PiTensorProduct.tprod A e')) =
      f m ⊗ₜ[A] (PiTensorProduct.tprod A e ⊗ₜ[A] PiTensorProduct.tprod A e') := by
  rw [tensorFrobenius_tmul, mapₛₗ_tprod]
  congr 3
  funext i
  exact absurd i.2 (by omega)

/-- The Frobenius of `M{1}` for `M = A = (ℤ/4)[u]/(u³)` (`E = u + 2`, `φ : u ↦ u²`,
`f = φ`, Frobenius `modelFrobenius` of `A{1}`) fixes `1 ⊗ (⊗taut ⊗ ⊗∅)`, an element that is not `0`
(`M{1} ≅ A{1}` sends it to `taut`, whose component `E_1` is nonzero).
Catalogue: nt-con-tate-twist. -/
theorem tensorFrobenius_model_one_tmul :
    modelFrobenius.tensorFrobenius frobSL 1
      ((1 : Q) ⊗ₜ[Q] ((PiTensorProduct.tprod Q fun _ => tautElt) ⊗ₜ[Q]
        (PiTensorProduct.tprod Q isEmptyElim))) =
      (1 : Q) ⊗ₜ[Q] ((PiTensorProduct.tprod Q fun _ => tautElt) ⊗ₜ[Q]
        (PiTensorProduct.tprod Q isEmptyElim)) := by
  rw [tensorFrobenius_tmul, mapₛₗ_tprod, modelFrobenius_tautElt]
  exact congrArg (· ⊗ₜ[Q] _) (map_one frob)

/-- `tensorFrobenius_model_one_tmul` does.)
Catalogue: nt-con-tate-twist. -/
theorem tensorFrobenius_model_one :
    modelFrobenius.tensorFrobenius frobSL 1
      (u ⊗ₜ[Q] ((PiTensorProduct.tprod Q fun _ => tautElt) ⊗ₜ[Q]
        (PiTensorProduct.tprod Q isEmptyElim))) =
      (u ^ 2) ⊗ₜ[Q] ((PiTensorProduct.tprod Q fun _ => tautElt) ⊗ₜ[Q]
        (PiTensorProduct.tprod Q isEmptyElim)) := by
  rw [tensorFrobenius_tmul, mapₛₗ_tprod, modelFrobenius_tautElt]
  exact congrArg (· ⊗ₜ[Q] _) frob_u

section Tensor

variable {A : Type u} [CommRing A] (φ : A →+* A) (E : A) (p : ℕ) (M : Type v) [AddCommGroup M]
  [Module A M]

/-- Degenerate case: `M{0} ≅ M`.
Catalogue: nt-con-tate-twist. -/
theorem breuilKisinTwistTensor_zero : Nonempty (φ.breuilKisinTwistTensor E p M 0 ≃ₗ[A] M) :=
  ⟨(TensorProduct.congr (LinearEquiv.refl A M)
    ((TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0))
      (PiTensorProduct.isEmptyEquiv (Fin 0))).trans (TensorProduct.lid A A))).trans
    (TensorProduct.rid A M)⟩

/-- Characterisation, easiest instance: `M{-1} ≅ M ⊗ A{1}^∨` (the negative twist is the dual).
Catalogue: nt-con-tate-twist. -/
theorem breuilKisinTwistTensor_neg_one :
    Nonempty (φ.breuilKisinTwistTensor E p M (-1) ≃ₗ[A]
      M ⊗[A] Module.Dual A (φ.breuilKisinTwist E p)) :=
  ⟨TensorProduct.congr (LinearEquiv.refl A M)
    ((TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0))
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1))).trans (TensorProduct.lid A _))⟩

end Tensor

section Dieudonne

variable (p : ℕ) [Fact p.Prime]

/-- `pⁿ ≠ 0` in `W(𝔽_p) = ℤ_p`. -/
theorem wittVector_zmod_p_pow_ne_zero (n : ℕ) : ((p : WittVector p (ZMod p)) ^ n) ≠ 0 := by
  intro h
  have := congrArg (WittVector.equiv p) h
  simp only [map_pow, map_natCast, map_zero, pow_eq_zero_iff', Nat.cast_eq_zero] at this
  exact (Fact.out : p.Prime).ne_zero this.1

/-- `𝔽_4` has an element with `a² ≠ a` (`X² - X` has at most two roots). -/
theorem exists_sq_ne_galoisField : ∃ a : GaloisField 2 2, a ^ 2 ≠ a := by
  by_contra h
  simp only [not_exists, ne_eq, not_not] at h
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hc := Polynomial.card_le_degree_of_subset_roots (p := (Polynomial.X ^ 2 - Polynomial.X :
    Polynomial (GaloisField 2 2))) (Z := Finset.univ) (fun a _ => by
      rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ (by norm_num)),
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, h a,
        sub_self])
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ (by norm_num), Finset.card_univ,
    Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)] at hc
  norm_num at hc

/-- The Witt vector Frobenius `σ` as a `σ`-semilinear endomorphism of `W(k)`. -/
def wittVectorFrobeniusSL (k : Type*) [CommRing k] [CharP k p] :
    WittVector p k →ₛₗ[(WittVector.frobenius : WittVector p k →+* _)] WittVector p k where
  toFun x := WittVector.frobenius x
  map_add' := map_add _
  map_smul' := map_mul _

/-- `H⁰_crys` of a point over any perfect field `k`, `W(k)` with
`φ = σ`, is a Dieudonné module (`n = 0`: `σ` is bijective).
Catalogue: nt-def-dieudonn-module. -/
def dieudonneWittVector (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    WittVector.FGDieudonneModule p k (WittVector p k) where
  finite := inferInstance
  frobenius := wittVectorFrobeniusSL p k
  exists_pow := ⟨0, fun m => by
      obtain ⟨x, hx⟩ := (WittVector.frobenius_bijective p k).surjective m
      exact ⟨x, by rw [pow_zero, one_smul]; exact hx⟩,
    fun m hm => by
      rw [pow_zero, one_smul]
      exact (WittVector.frobenius_bijective p k).injective (hm.trans (map_zero _).symm)⟩

/-- The example at `k = 𝔽_4`, where `σ ≠ id`.
Catalogue: nt-def-dieudonn-module. -/
def dieudonneWittVectorGaloisField :
    WittVector.FGDieudonneModule 2 (GaloisField 2 2) (WittVector 2 (GaloisField 2 2)) :=
  dieudonneWittVector 2 (GaloisField 2 2)

/-- Semilinearity is tested: over `k = 𝔽_4` (`σ ≠ id` on `W(𝔽_4)`), no Dieudonné module
structure on `W(𝔽_4)` has `φ = id`.
Catalogue: nt-def-dieudonn-module. -/
theorem not_exists_dieudonne_frobenius_eq_id_galoisField :
    ¬ ∃ D : WittVector.FGDieudonneModule 2 (GaloisField 2 2) (WittVector 2 (GaloisField 2 2)),
      ∀ x, D.frobenius x = x := by
  rintro ⟨D, hD⟩
  obtain ⟨a, ha⟩ := exists_sq_ne_galoisField
  apply ha
  have h := D.frobenius.map_smulₛₗ (WittVector.teichmuller 2 a) 1
  rw [hD, hD, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  have h0 := congrArg (fun w : WittVector 2 (GaloisField 2 2) => w.coeff 0) h
  simp only [WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero] at h0
  exact h0.symm

/-- Invertible only after inverting `p`: `W(𝔽_p)` with `φ = p · σ`, i.e. `x ↦ p · x`, is a
Dieudonné module (`φ(M) = pM`, `n = 1`), though `φ` is not surjective.
Catalogue: nt-def-dieudonn-module. -/
theorem exists_dieudonne_frobenius_eq_p_mul :
    ∃ D : WittVector.FGDieudonneModule p (ZMod p) (WittVector p (ZMod p)),
      ∀ x, D.frobenius x = p * x :=
  ⟨{ finite := inferInstance
     frobenius := (p : WittVector p (ZMod p)) • wittVectorFrobeniusSL p (ZMod p)
     exists_pow := ⟨1, fun m => ⟨m, by
         simp only [wittVectorFrobeniusSL, WittVector.frobenius_zmodp, LinearMap.smul_apply,
           LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, pow_one]⟩,
       fun m hm => by
         simpa only [pow_one, smul_eq_mul, wittVectorFrobeniusSL, WittVector.frobenius_zmodp,
           LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk] using hm⟩ },
    fun x => by
      simp only [wittVectorFrobeniusSL, WittVector.frobenius_zmodp, LinearMap.smul_apply,
        LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]⟩

/-- Torsion and a non-injective `φ` are allowed: `W(𝔽_p)/p = 𝔽_p` with `φ = 0` is a Dieudonné
module (`p` kills everything, `n = 1`).
Catalogue: nt-def-dieudonn-module. -/
theorem nonempty_dieudonne_quotient_zero :
    ∃ D : WittVector.FGDieudonneModule p (ZMod p)
      (WittVector p (ZMod p) ⧸ Ideal.span {(p : WittVector p (ZMod p))}), D.frobenius = 0 :=
  ⟨⟨inferInstance, 0, ⟨1, fun m => ⟨0, by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [LinearMap.zero_apply, pow_one, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        ← map_mul, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)⟩,
    fun m _ => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [pow_one, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)⟩⟩, rfl⟩

/-- Non-instance: `W(𝔽_p)` with `φ = 0` is not a Dieudonné module (`pⁿ · 1 ∉ φ(M) = 0`).
Catalogue: nt-def-dieudonn-module. -/
theorem not_dieudonne_zero
    (D : WittVector.FGDieudonneModule p (ZMod p) (WittVector p (ZMod p))) : D.frobenius ≠ 0 := by
  intro hD
  obtain ⟨n, hn, -⟩ := D.exists_pow
  obtain ⟨x, hx⟩ := hn 1
  rw [hD, LinearMap.zero_apply, smul_eq_mul, mul_one] at hx
  exact wittVector_zmod_p_pow_ne_zero p n hx.symm

end Dieudonne

