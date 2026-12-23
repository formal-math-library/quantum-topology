import Canon.Other.Proofs.Lemmas.Algebra.FiniteTypeInt
import Canon.Other.Proofs.Manifold.Torsion.ChainComplex
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Submodule

/-!
# Complexes over Laurent polynomials without homology above degree one

Let a based complex over `ℤ[T;T⁻¹]` stand for the chains of an infinite cyclic cover. If for
every prime `p` and every `n ≥ 1` its reduction modulo `(p, Tⁿ - 1)`, which computes the homology
mod `p` of the `n`-fold cyclic cover, has no homology above degree two, and its reduction modulo
`(p, T - 1)` none in degree two, then it has no homology above degree one itself
(`BasedChainComplex.subsingleton_homology_of_cyclicCovers`).

The proof rests on three facts: multiplication by a regular element of the ring is surjective,
resp. injective, on homology when the quotient complex has no homology in the same, resp. the next
degree; every maximal ideal of `ℤ[T;T⁻¹]` contains some `p` and some `Tⁿ - 1`, so that Nakayama's
lemma applies; and a prime ideal containing `p` and an element that is `1` modulo `(p, T - 1)` is
maximal, so that a module in degree two would have an element killed by some `Tⁿ - 1`.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Canon.BasedChainComplex

section Reduction

variable {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S'] (C : BasedChainComplex R)
  {q : R →+* S} {i : ℕ}

/-- The differential of a complex with reduced coefficients on a reduced chain. -/
theorem d_reduction (q : R →+* S) (i : ℕ) (x : C.Chains (i + 1)) :
    (C.baseChange q).d i (q ∘ x) = q ∘ C.d i x := by
  ext k
  exact (q.map_mulVec (C.differential i) x k).symm

/-- A reduced complex has no homology in a positive degree exactly when every chain with vanishing
reduced boundary is a boundary up to reduction. -/
theorem subsingleton_reduction_iff (hq : Function.Surjective q) :
    Subsingleton ((C.baseChange q).Homology (i + 1)) ↔
      ∀ z : C.Chains (i + 1), (∀ k, q (C.d i z k) = 0) →
        ∃ w, ∀ k, q (z k - C.d (i + 1) w k) = 0 := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  constructor
  · intro h z hz
    have hcyc : (q ∘ z : (C.baseChange q).Chains (i + 1)) ∈ (C.baseChange q).cycles (i + 1) :=
      LinearMap.mem_ker.2 ((C.d_reduction q i z).trans (funext hz))
    obtain ⟨v, hv⟩ := h (x := ⟨_, hcyc⟩) trivial
    choose w hw using fun k => hq (v k)
    refine ⟨w, fun k => ?_⟩
    have hvw : v = q ∘ w := funext fun k => (hw k).symm
    rw [map_sub, sub_eq_zero]
    have hd := congrFun hv k
    rw [hvw, C.d_reduction q (i + 1) w] at hd
    exact hd.symm
  · rintro h ⟨c, hc⟩ -
    choose z hz using fun k => hq (c k)
    obtain rfl : c = q ∘ z := funext fun k => (hz k).symm
    obtain ⟨w, hw⟩ := h z fun k => congrFun ((C.d_reduction q i z).symm.trans hc) k
    refine ⟨q ∘ w, (C.d_reduction q (i + 1) w).trans (funext fun k => ?_)⟩
    exact (sub_eq_zero.1 ((map_sub q _ _).symm.trans (hw k))).symm

/-- Whether a reduced complex has homology depends only on the kernel of the reduction. -/
theorem subsingleton_reduction_congr {q' : R →+* S'} (hq : Function.Surjective q)
    (hq' : Function.Surjective q') (hker : RingHom.ker q = RingHom.ker q') :
    Subsingleton ((C.baseChange q).Homology (i + 1)) ↔
      Subsingleton ((C.baseChange q').Homology (i + 1)) := by
  simp only [C.subsingleton_reduction_iff hq, C.subsingleton_reduction_iff hq',
    ← RingHom.mem_ker, hker]

/-- If the complex reduced modulo a regular element has no homology in one degree, every class of
that degree is a multiple of the element. -/
theorem exists_smul_eq_of_reduction [IsDomain R] {a : R} (ha : a ≠ 0)
    (hq : Function.Surjective q) (hker : ∀ r, q r = 0 → a ∣ r)
    (h : Subsingleton ((C.baseChange q).Homology (i + 1))) (x : C.Homology (i + 1)) :
    ∃ y, x = a • y := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w, hw⟩ := (C.subsingleton_reduction_iff hq).1 h z fun k => by
    rw [show C.d i z = 0 from hz, Pi.zero_apply, map_zero]
  choose y hy using fun k => hker _ (hw k)
  have hzy : z = C.d (i + 1) w + a • y :=
    funext fun k => (sub_eq_iff_eq_add'.1 (hy k))
  have hy' : y ∈ C.cycles (i + 1) := by
    refine LinearMap.mem_ker.2 (smul_right_injective (C.Chains i) ha ?_)
    have hb : C.d i (C.d (i + 1) w) = 0 :=
      LinearMap.mem_ker.1 (C.boundaries_le_cycles (i + 1) ⟨w, rfl⟩)
    simpa [hzy, map_add, hb] using LinearMap.mem_ker.1 hz
  exact ⟨Submodule.Quotient.mk ⟨y, hy'⟩, (Submodule.Quotient.eq _).2
    ⟨w, by simp [hzy]⟩⟩

/-- If the complex reduced modulo a regular element has no homology one degree higher, the
element acts injectively on the homology. -/
theorem smul_injective_of_reduction [IsDomain R] {a : R} (ha : a ≠ 0)
    (hq : Function.Surjective q) (hker : ∀ r, q r = 0 → a ∣ r) (hqa : q a = 0)
    (h : Subsingleton ((C.baseChange q).Homology (i + 1))) (x : C.Homology i) (hx : a • x = 0) :
    x = 0 := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
  replace hw : C.d i w = a • z := hw
  obtain ⟨v, hv⟩ := (C.subsingleton_reduction_iff hq).1 h w fun k => by
    rw [hw, Pi.smul_apply, smul_eq_mul, map_mul, hqa, zero_mul]
  choose y hy using fun k => hker _ (hv k)
  have hwy : w = C.d (i + 1) v + a • y := funext fun k => sub_eq_iff_eq_add'.1 (hy k)
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨y, smul_right_injective (C.Chains i) ha ?_⟩
  have hb : C.d i (C.d (i + 1) v) = 0 :=
    LinearMap.mem_ker.1 (C.boundaries_le_cycles (i + 1) ⟨v, rfl⟩)
  simpa [hwy, map_add, hb] using hw

end Reduction

/-! ### Modules over a ring of finite type over the integers -/

section Modules

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A finitely generated module on which, for every maximal ideal, some element of the ideal acts
surjectively is zero. -/
theorem subsingleton_of_forall_exists_smul_surjective [Module.Finite R M]
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ a ∈ m, ∀ x : M, ∃ y, x = a • y) : Subsingleton M := by
  by_contra hM
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Module.annihilator R M) fun htop =>
    hM (Module.annihilator_eq_top_iff.1 htop)
  obtain ⟨a, ha, hsurj⟩ := h m hm
  obtain ⟨r, hr, hrM⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
    (⊤ : Submodule R M) Module.Finite.fg_top fun x _ => by
      obtain ⟨y, rfl⟩ := hsurj x
      exact Submodule.smul_mem_smul ha trivial
  have hrm : r ∈ m := hle (Module.mem_annihilator.2 fun x => hrM x trivial)
  exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using m.sub_mem hrm hr))

end Modules

/-- Every maximal ideal of `ℤ[T;T⁻¹]` contains a prime number and some `Tⁿ - 1` with `n ≥ 1`. -/
theorem exists_prime_mem_and_T_sub_one_mem (m : Ideal ℤ[T;T⁻¹]) [m.IsMaximal] :
    ∃ p n : ℕ, p.Prime ∧ 0 < n ∧ (p : ℤ[T;T⁻¹]) ∈ m ∧ (T (n : ℤ) - 1 : ℤ[T;T⁻¹]) ∈ m := by
  have : @Algebra.FiniteType ℤ ℤ[T;T⁻¹] _ _ (Ring.toIntAlgebra ℤ[T;T⁻¹]) := by
    have : AddMonoid.FG ℤ := AddGroup.fg_iff_addMonoid_fg.1 inferInstance
    convert AddMonoidAlgebra.finiteType_of_fg (R := ℤ) (M := ℤ)
    all_goals rfl
  have : Finite (ℤ[T;T⁻¹] ⧸ m) := finite_quotient_of_finiteType_int m
  let := Ideal.Quotient.field m
  let := Fintype.ofFinite (ℤ[T;T⁻¹] ⧸ m)
  obtain ⟨p, hp⟩ := CharP.exists (ℤ[T;T⁻¹] ⧸ m)
  refine ⟨p, Fintype.card (ℤ[T;T⁻¹] ⧸ m) - 1, CharP.char_is_prime (ℤ[T;T⁻¹] ⧸ m) p,
    Nat.sub_pos_of_lt Fintype.one_lt_card, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
  · rw [← Ideal.Quotient.eq, map_one, ← mul_one ((Fintype.card (ℤ[T;T⁻¹] ⧸ m) - 1 : ℕ) : ℤ),
      ← T_pow, map_pow]
    exact FiniteField.pow_card_sub_one_eq_one _
      ((isUnit_T (R := ℤ) 1).map (Ideal.Quotient.mk m)).ne_zero

/-! ### The complex of an infinite cyclic cover -/

section Cyclic

variable (p : ℕ)

/-- The reduction of integral Laurent polynomials modulo `p`. -/
def laurentMod : ℤ[T;T⁻¹] →+* (ZMod p)[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))

/-- The reduction modulo `p` sends the variable to the variable. -/
theorem laurentMod_T (k : ℤ) : laurentMod p (T k) = T k :=
  (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl)

/-- The reduction modulo `p` is surjective. -/
theorem laurentMod_surjective : Function.Surjective (laurentMod p) := fun f => by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    exact ⟨a + b, map_add _ _ _⟩
  | C_mul_T k a =>
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨C c * T k, by rw [map_mul, laurentMod_T, show laurentMod p (C c) = C (c : ZMod p) from
      AddMonoidAlgebra.mapRingHom_single _ _ _]⟩

/-- The kernel of the reduction modulo `p` consists of the multiples of `p`. -/
theorem natCast_dvd_of_laurentMod_eq_zero {f : ℤ[T;T⁻¹]} (h : laurentMod p f = 0) :
    (p : ℤ[T;T⁻¹]) ∣ f := by
  refine ⟨AddMonoidAlgebra.ofCoeff (f.coeff.mapRange (· / (p : ℤ)) (by simp)), ?_⟩
  ext k
  have hk : ((f.coeff k : ℤ) : ZMod p) = 0 := by
    simpa [laurentMod] using congrArg (fun g : (ZMod p)[T;T⁻¹] => g.coeff k) h
  rw [← map_natCast (C : ℤ →+* ℤ[T;T⁻¹]), ← smul_eq_C_mul, AddMonoidAlgebra.coeff_smul]
  exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hk)).symm

variable [Fact p.Prime]

/-- A prime ideal of Laurent polynomials over a finite prime field that is not zero is maximal. -/
theorem isMaximal_of_isPrime_laurent {P : Ideal (ZMod p)[T;T⁻¹]} [P.IsPrime] (hP : P ≠ ⊥) :
    P.IsMaximal := by
  obtain ⟨f, hfP, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  obtain ⟨n, g, hg⟩ := f.exists_T_pow
  let φ : Polynomial (ZMod p) →+* (ZMod p)[T;T⁻¹] := Polynomial.toLaurent
  have hg0 : g ≠ 0 := fun h => hf ((isUnit_T (n : ℤ)).mul_left_eq_zero.1 (by
    rw [← hg, h, map_zero]))
  have hgP : g ∈ P.comap φ := by
    show Polynomial.toLaurent g ∈ P
    rw [hg]
    exact P.mul_mem_right _ hfP
  have hmax : (P.comap φ).IsMaximal :=
    IsPrime.to_maximal_ideal fun h => hg0 ((Submodule.mem_bot _).1 (h ▸ hgP))
  refine Ideal.Quotient.maximal_of_isField _ ⟨exists_pair_ne _, mul_comm, fun {x} hx => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨k, g', hg'⟩ := f.exists_T_pow
  have hg'P : g' ∉ P.comap φ := fun h => hx <| Ideal.Quotient.eq_zero_iff_mem.2 <| by
    have h' : f * T (k : ℤ) ∈ P := hg' ▸ h
    exact (P.mul_unit_mem_iff_mem (isUnit_T _)).1 h'
  obtain ⟨u, i, hi, hu⟩ := hmax.exists_inv hg'P
  refine ⟨Ideal.Quotient.mk P (T (k : ℤ) * φ u), ?_⟩
  rw [← map_mul, ← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq,
    show f * (T (k : ℤ) * φ u) - 1 = -φ i by
      rw [← mul_assoc, ← hg', ← map_one φ, ← hu, map_add, map_mul]; ring]
  exact P.neg_mem hi


/-- `Tⁿ - 1` is not zero for `n ≥ 1`. -/
theorem T_sub_one_ne_zero {n : ℕ} (hn : 0 < n) :
    (T (n : ℤ) - 1 : (ZMod p)[T;T⁻¹]) ≠ 0 := fun h =>
  hn.ne' (Int.natCast_eq_zero.1 ((AddMonoidAlgebra.single_left_inj one_ne_zero).1
    (((sub_eq_zero.1 h).trans AddMonoidAlgebra.one_def : _))))

/-- A reduction modulo `p` followed by one modulo `Tⁿ - 1` is one modulo `(p, Tⁿ - 1)`. -/
theorem ker_mk_comp_laurentMod (n : ℕ) :
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {(T (n : ℤ) - 1 : (ZMod p)[T;T⁻¹])})).comp
      (laurentMod p)) = Ideal.span {(p : ℤ[T;T⁻¹]), T (n : ℤ) - 1} := by
  rw [← RingHom.comap_ker, Ideal.mk_ker,
    show Ideal.span {(T (n : ℤ) - 1 : (ZMod p)[T;T⁻¹])} =
        (Ideal.span {(T (n : ℤ) - 1 : ℤ[T;T⁻¹])}).map (laurentMod p) by
      rw [Ideal.map_span, Set.image_singleton, map_sub, laurentMod_T, map_one],
    Ideal.comap_map_of_surjective' _ (laurentMod_surjective p),
    show RingHom.ker (laurentMod p) = Ideal.span {(p : ℤ[T;T⁻¹])} from le_antisymm
      (fun f hf => Ideal.mem_span_singleton.2 (natCast_dvd_of_laurentMod_eq_zero p hf))
      ((Ideal.span_singleton_le_iff_mem _).2 (by
        rw [RingHom.mem_ker, map_natCast, ← map_natCast (LaurentPolynomial.C : ZMod p →+* _),
          ZMod.natCast_self, map_zero])),
    ← Ideal.span_union, Set.union_singleton]

end Cyclic

variable (C : BasedChainComplex ℤ[T;T⁻¹]) (p : ℕ) [Fact p.Prime]

/-- The mod `p` complex reduced modulo `Tⁿ - 1` has no homology where the integral complex reduced
modulo `(p, Tⁿ - 1)` has none. -/
theorem subsingleton_homology_laurentMod_reduction {n j : ℕ}
    (h : Subsingleton ((C.baseChange (Ideal.Quotient.mk
      (Ideal.span {(p : ℤ[T;T⁻¹]), T (n : ℤ) - 1}))).Homology (j + 1))) :
    Subsingleton (((C.baseChange (laurentMod p)).baseChange (Ideal.Quotient.mk
      (Ideal.span {(T (n : ℤ) - 1 : (ZMod p)[T;T⁻¹])}))).Homology (j + 1)) := by
  have e : (C.baseChange (laurentMod p)).baseChange (Ideal.Quotient.mk
      (Ideal.span {(T (n : ℤ) - 1 : (ZMod p)[T;T⁻¹])})) = C.baseChange ((Ideal.Quotient.mk
        (Ideal.span {(T (n : ℤ) - 1 : (ZMod p)[T;T⁻¹])})).comp (laurentMod p)) := by
    simp [baseChange, Matrix.map_map]
  rw [e]
  refine (C.subsingleton_reduction_congr Ideal.Quotient.mk_surjective ?_ ?_).1 h
  · rw [RingHom.coe_comp]
    exact Ideal.Quotient.mk_surjective.comp (laurentMod_surjective p)
  · rw [Ideal.mk_ker, ker_mk_comp_laurentMod]

/-- Modulo a prime the complex of an infinite cyclic cover has no homology above degree two if the
finite cyclic covers have none. -/
theorem subsingleton_homology_laurentMod_of_three_le
    (hhigh : ∀ n i : ℕ, 0 < n → 3 ≤ i → Subsingleton ((C.baseChange (Ideal.Quotient.mk
      (Ideal.span {(p : ℤ[T;T⁻¹]), T (n : ℤ) - 1}))).Homology i))
    {j : ℕ} (hj : 3 ≤ j + 1) :
    Subsingleton ((C.baseChange (laurentMod p)).Homology (j + 1)) := by
  have : IsNoetherianRing (ZMod p)[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial (ZMod p)))
      (ZMod p)[T;T⁻¹] inferInstance
  refine subsingleton_of_forall_exists_smul_surjective (R := (ZMod p)[T;T⁻¹]) fun m hm => ?_
  have := Ideal.comap_isMaximal_of_surjective (K := m) (laurentMod p) (laurentMod_surjective p)
  obtain ⟨_, n, -, hn, -, hmem⟩ := exists_prime_mem_and_T_sub_one_mem (m.comap (laurentMod p))
  rw [Ideal.mem_comap, map_sub, laurentMod_T, map_one] at hmem
  exact ⟨T (n : ℤ) - 1, hmem, exists_smul_eq_of_reduction _ (T_sub_one_ne_zero p hn)
    Ideal.Quotient.mk_surjective
    (fun r h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
    (C.subsingleton_homology_laurentMod_reduction p (hhigh n (j + 1) hn hj))⟩

/-- Modulo a prime the complex of an infinite cyclic cover has no homology in degree two if its
base has none there and the finite cyclic covers have none in degree three. -/
theorem subsingleton_homology_laurentMod_two
    (hthree : ∀ n : ℕ, 0 < n → Subsingleton ((C.baseChange (Ideal.Quotient.mk
      (Ideal.span {(p : ℤ[T;T⁻¹]), T (n : ℤ) - 1}))).Homology 3))
    (htwo : Subsingleton ((C.baseChange (Ideal.Quotient.mk
      (Ideal.span {(p : ℤ[T;T⁻¹]), T 1 - 1}))).Homology 2)) :
    Subsingleton ((C.baseChange (laurentMod p)).Homology 2) := by
  have : IsNoetherianRing (ZMod p)[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial (ZMod p)))
      (ZMod p)[T;T⁻¹] inferInstance
  set D := C.baseChange (laurentMod p) with hD
  set a : (ZMod p)[T;T⁻¹] := T ((1 : ℕ) : ℤ) - 1 with ha
  have hsurj : ∀ x : D.Homology 2, ∃ y, x = a • y :=
    exists_smul_eq_of_reduction _ (T_sub_one_ne_zero p one_pos) Ideal.Quotient.mk_surjective
      (fun r h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
      (C.subsingleton_homology_laurentMod_reduction p (n := 1) (j := 1) (by simpa using htwo))
  obtain ⟨r, hr, hrM⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {a}) (⊤ : Submodule _ (D.Homology 2)) Module.Finite.fg_top fun x _ => by
      obtain ⟨y, rfl⟩ := hsurj x
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  have hr0 : r ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hr
    have h1 := congrArg (eval₂ (RingHom.id (ZMod p)) (1 : (ZMod p)ˣ)) hc
    simp [ha] at h1
  by_contra hM
  have : Nontrivial (D.Homology 2) := not_subsingleton_iff_nontrivial.1 hM
  obtain ⟨P, hP⟩ := associatedPrimes.nonempty (ZMod p)[T;T⁻¹] (D.Homology 2)
  obtain ⟨hPp, x, rfl⟩ := isAssociatedPrime_iff.1 hP
  have hrP : r ∈ Submodule.colon (⊥ : Submodule _ (D.Homology 2)) {x} := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact hrM x trivial
  have := isMaximal_of_isPrime_laurent p
    (P := Submodule.colon (⊥ : Submodule _ (D.Homology 2)) {x})
    fun h => hr0 ((Submodule.mem_bot _).1 (h ▸ hrP))
  have := Ideal.comap_isMaximal_of_surjective (laurentMod p) (laurentMod_surjective p)
    (K := Submodule.colon (⊥ : Submodule _ (D.Homology 2)) {x})
  obtain ⟨_, n, -, hn, -, hmem⟩ := exists_prime_mem_and_T_sub_one_mem
    (Ideal.comap (laurentMod p) (Submodule.colon (⊥ : Submodule _ (D.Homology 2)) {x}))
  rw [Ideal.mem_comap, map_sub, laurentMod_T, map_one, Submodule.mem_colon_singleton,
    Submodule.mem_bot] at hmem
  have hx0 : x = 0 := smul_injective_of_reduction _ (T_sub_one_ne_zero p hn)
    Ideal.Quotient.mk_surjective
    (fun r h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
    (C.subsingleton_homology_laurentMod_reduction p (hthree n hn)) x hmem
  exact hPp.ne_top ((Ideal.eq_top_iff_one _).2 (by simp [hx0]))

omit p [Fact p.Prime] in
/-- A complex over `ℤ[T;T⁻¹]` whose reductions modulo `(p, Tⁿ - 1)` have no homology above
degree two, and modulo `(p, T - 1)` none in degree two, has none above degree one. -/
theorem subsingleton_homology_of_cyclicCovers
    (hhigh : ∀ p n i : ℕ, p.Prime → 0 < n → 3 ≤ i → Subsingleton
      ((C.baseChange (Ideal.Quotient.mk (Ideal.span {(p : ℤ[T;T⁻¹]), T (n : ℤ) - 1}))).Homology i))
    (htwo : ∀ p : ℕ, p.Prime → Subsingleton
      ((C.baseChange (Ideal.Quotient.mk (Ideal.span {(p : ℤ[T;T⁻¹]), T 1 - 1}))).Homology 2))
    {i : ℕ} (hi : 2 ≤ i) : Subsingleton (C.Homology i) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have : IsNoetherianRing ℤ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℤ))
      ℤ[T;T⁻¹] inferInstance
  refine subsingleton_of_forall_exists_smul_surjective (R := ℤ[T;T⁻¹]) fun m hm => ?_
  obtain ⟨p, -, hp, -, hmem, -⟩ := exists_prime_mem_and_T_sub_one_mem m
  have := Fact.mk hp
  have hne : (p : ℤ[T;T⁻¹]) ≠ 0 := fun h => hp.ne_zero <| by
    simpa using congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  refine ⟨p, hmem, C.exists_smul_eq_of_reduction hne (laurentMod_surjective p)
    (fun r => natCast_dvd_of_laurentMod_eq_zero p) ?_⟩
  rcases (by omega : 3 ≤ j + 1 ∨ j = 1) with h3 | rfl
  · exact C.subsingleton_homology_laurentMod_of_three_le p (fun n i => hhigh p n i hp) h3
  · exact C.subsingleton_homology_laurentMod_two p (fun n hn => hhigh p n 3 hp hn le_rfl)
      (htwo p hp)

end Canon.BasedChainComplex

end
