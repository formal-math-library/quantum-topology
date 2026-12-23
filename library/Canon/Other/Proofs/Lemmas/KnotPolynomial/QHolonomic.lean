import Canon.Other.Proofs.KnotPolynomial.QHolonomic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Monomials and dimensions in the q-Weyl algebra

The monomials `Q ^ a * E ^ b` form a basis of the q-Weyl algebra, the operators of degree at most
`m` are free on those monomials of degree at most `m`, and in one variable the algebra has no zero
divisors. These facts turn the definition of q-holonomicity into counting.
-/

noncomputable section

open LaurentPolynomial

namespace Canon

/-- The additive group of the q-Weyl algebra, recorded for the search for quotient instances. -/
local instance qWeylAddCommGroup {R : Type*} [CommRing R] (q : Rˣ) (r : ℕ) :
    AddCommGroup (QWeylAlgebra R q r) := inferInstance

namespace QWeylAlgebra

variable {R : Type*} [CommRing R] (q : Rˣ) {r : ℕ}

/-- The monomials `Q ^ a * E ^ b` form a basis of the q-Weyl algebra. -/
def monomialBasis :
    Module.Basis ((Fin r → ℕ) × (Fin r → ℕ)) R (QWeylAlgebra R q r) :=
  .ofRepr (((SkewMonoidAlgebra.coeffLinearEquiv (k := MvPolynomial (Fin r) R)
      (G := QShift q (Fin r → ℕ)) (S := R)).trans
    ((Finsupp.mapRange.linearEquiv (MvPolynomial.basisMonomials (Fin r) R).repr).trans
      (Finsupp.curryLinearEquiv R).symm)).trans
    (Finsupp.domLCongr ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr Finsupp.equivFunOnFinite
        ⟨QShift.exp, QShift.of q, fun _ => rfl, fun _ => rfl⟩))))

@[simp] lemma monomialBasis_apply (a b : Fin r → ℕ) :
    monomialBasis q (a, b) = monomial q a b := by
  rw [monomialBasis, Module.Basis.coe_ofRepr]
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, Finsupp.domLCongr_symm,
    Finsupp.domLCongr_single, LinearEquiv.symm_symm]
  simp [Finsupp.curryLinearEquiv, monomial, term, SkewMonoidAlgebra.coeffLinearEquiv,
    MvPolynomial.basisMonomials]
  rfl

lemma monomial_mul_monomial (a b c d : Fin r → ℕ) :
    monomial q a b * monomial q c d =
      (q : R) ^ (∑ i, b i * c i) • monomial q (a + c) (b + d) := by
  rw [monomial, monomial, term_mul_term, monomial, term, term, SkewMonoidAlgebra.smul_single,
    MvPolynomial.smul_eq_C_mul]
  congr 1
  rw [mvPolynomialScale, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← MvPolynomial.C_pow, ← pow_mul, ← map_prod,
    Finset.prod_pow_eq_pow_sum, Finsupp.equivFunOnFinite_symm_apply_apply]
  have h : (∏ i, (MvPolynomial.X i : MvPolynomial (Fin r) R) ^ c i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c) 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
    simp
  have hadd : Finsupp.equivFunOnFinite.symm a + Finsupp.equivFunOnFinite.symm c =
      Finsupp.equivFunOnFinite.symm (a + c) := by ext i; simp
  rw [h, MvPolynomial.C_1, one_mul, mul_left_comm, MvPolynomial.monomial_mul, one_mul, hadd]

lemma monomial_zero_zero : monomial q (0 : Fin r → ℕ) 0 = 1 := by
  rw [monomial, term, QShift.of_zero]
  congr 1
  simp [MvPolynomial.monomial_eq]

/-- The exponents of the monomials of total degree at most `m`. -/
def degreeExponents (r m : ℕ) : Finset ((Fin r → ℕ) × (Fin r → ℕ)) :=
  (Fintype.piFinset (fun _ => Finset.range (m + 1)) ×ˢ
    Fintype.piFinset (fun _ => Finset.range (m + 1))).filter
      fun p => ∑ i, p.1 i + ∑ i, p.2 i ≤ m

lemma mem_degreeExponents {m : ℕ} {p : (Fin r → ℕ) × (Fin r → ℕ)} :
    p ∈ degreeExponents r m ↔ ∑ i, p.1 i + ∑ i, p.2 i ≤ m := by
  simp only [degreeExponents, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro h
  constructor <;> intro i
  · have := Finset.single_le_sum (f := p.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    lia
  · have := Finset.single_le_sum (f := p.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    lia

lemma filtration_eq_span (r m : ℕ) :
    filtration q r m =
      Submodule.span R (Set.range fun p : degreeExponents r m => monomialBasis q p.1) := by
  rw [filtration]
  congr 1
  ext P
  simp [mem_degreeExponents, eq_comm]

/-- The operators of degree at most `m` are free on the monomials of degree at most `m`. -/
def filtrationBasis (r m : ℕ) :
    Module.Basis (degreeExponents r m) R (filtration q r m) :=
  (Module.Basis.span
    ((monomialBasis q).linearIndependent.comp _ Subtype.val_injective)).map
      (LinearEquiv.ofEq _ _ (filtration_eq_span q r m).symm)

lemma finrank_filtration [IsDomain R] (r m : ℕ) :
    Module.finrank R (filtration q r m) = (degreeExponents r m).card := by
  rw [Module.finrank_eq_card_basis (filtrationBasis q r m), Fintype.card_coe]

instance filtration_finite (r m : ℕ) : Module.Finite R (filtration q r m) :=
  Module.Finite.of_basis (filtrationBasis q r m)

lemma monomial_mem_filtration {a b : Fin r → ℕ} {m : ℕ}
    (h : ∑ i, a i + ∑ i, b i ≤ m) : monomial q a b ∈ filtration q r m :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

lemma filtration_mono {m n : ℕ} (h : m ≤ n) : filtration q r m ≤ filtration q r n := by
  refine Submodule.span_le.2 ?_
  rintro P ⟨a, b, hab, rfl⟩
  exact monomial_mem_filtration q (hab.trans h)

lemma mul_mem_filtration {m n : ℕ} {P P' : QWeylAlgebra R q r}
    (hP : P ∈ filtration q r m) (hP' : P' ∈ filtration q r n) :
    P * P' ∈ filtration q r (m + n) := by
  induction hP using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨a, b, hab, rfl⟩ := hx
    induction hP' using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem y hy =>
      obtain ⟨c, d, hcd, rfl⟩ := hy
      rw [monomial_mul_monomial]
      refine Submodule.smul_mem _ _ (monomial_mem_filtration q ?_)
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      lia

lemma exists_mem_filtration (P : QWeylAlgebra R q r) : ∃ m, P ∈ filtration q r m := by
  induction (monomialBasis q).mem_span P using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨max m n, add_mem (filtration_mono q (le_max_left m n) hm)
      (filtration_mono q (le_max_right m n) hn)⟩
  | smul c x _ hx => exact hx.imp fun m hm => Submodule.smul_mem _ c hm
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    exact ⟨_, by rw [monomialBasis_apply]; exact monomial_mem_filtration q le_rfl⟩

lemma mvPolynomialScale_injective {u : Fin r → R} (hu : ∀ i, IsUnit (u i)) :
    Function.Injective (mvPolynomialScale u) :=
  Function.LeftInverse.injective (g := mvPolynomialScale fun i => (((hu i).unit⁻¹ : Rˣ) : R))
    fun p => by rw [← mvPolynomialScale_mul]; simp [mvPolynomialScale_one]

/-- In one variable over a domain the q-Weyl algebra has no zero divisors. -/
theorem mul_ne_zero_one_variable [IsDomain R] {P P' : QWeylAlgebra R q 1} (hP : P ≠ 0)
    (hP' : P' ≠ 0) : P * P' ≠ 0 := by
  classical
  have nonempty : ∀ {X : QWeylAlgebra R q 1}, X ≠ 0 → X.support.Nonempty := fun {X} h => by
    rwa [Finset.nonempty_iff_ne_empty, Ne, SkewMonoidAlgebra.support_eq_empty]
  obtain ⟨b, hb, hb'⟩ := P.support.exists_max_image (fun g => g.exp 0) (nonempty hP)
  obtain ⟨c, hc, hc'⟩ := P'.support.exists_max_image (fun g => g.exp 0) (nonempty hP')
  intro h
  have h1 := congrArg (fun X : QWeylAlgebra R q 1 => X.coeff (b * c)) h
  rw [SkewMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    SkewMonoidAlgebra.coeff_mul, SkewMonoidAlgebra.sum_def', Finset.sum_eq_single b,
    SkewMonoidAlgebra.sum_def', Finset.sum_eq_single c, if_pos rfl] at h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact SkewMonoidAlgebra.mem_support_iff.1 hb h2
    · apply SkewMonoidAlgebra.mem_support_iff.1 hc
      apply mvPolynomialScale_injective (fun i => (q.isUnit.pow (b.exp i)))
      rw [map_zero]
      exact h2
  · intro g _ hg
    rw [if_neg]
    exact fun hh => hg (mul_left_cancel₀' hh)
  · simp [SkewMonoidAlgebra.mem_support_iff.1 hc]
  · intro g hg hgb
    rw [SkewMonoidAlgebra.sum_def']
    refine Finset.sum_eq_zero fun g' hg' => if_neg fun hh => hgb ?_
    have e := congrArg (fun x : QShift q (Fin 1 → ℕ) => x.exp 0) hh
    have e1 := hb' g hg
    have e2 := hc' g' hg'
    simp only [QShift.exp_mul, Pi.add_apply] at e
    rw [← QShift.of_exp g, ← QShift.of_exp b]
    congr 1
    funext i
    obtain rfl := Subsingleton.elim i 0
    lia
  · simp [SkewMonoidAlgebra.mem_support_iff.1 hb]
where
  mul_left_cancel₀' {b g c : QShift q (Fin 1 → ℕ)} (h : b * g = b * c) : g = c := by
    have e := congrArg QShift.exp h
    simp only [QShift.exp_mul] at e
    rw [← QShift.of_exp g, ← QShift.of_exp c, add_left_cancel e]

end QWeylAlgebra

open QWeylAlgebra

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℤ[T;T⁻¹] V]

/-- Operators of degree at most `m` modulo the recursion ideal. -/
private def classMap (f : (Fin r → ℕ) → V) (m : ℕ) :
    filtration laurentVariable r m →ₗ[ℤ[T;T⁻¹]]
      (QWeylAlgebra ℤ[T;T⁻¹] laurentVariable r ⧸
        (recursionIdeal laurentVariable f).restrictScalars ℤ[T;T⁻¹]) :=
  ((recursionIdeal laurentVariable f).restrictScalars ℤ[T;T⁻¹]).mkQ ∘ₗ
    (filtration laurentVariable r m).subtype

private lemma range_classMap (f : (Fin r → ℕ) → V) (m : ℕ) :
    (classMap f m).range = (filtration laurentVariable r m).map
      ((recursionIdeal laurentVariable f).restrictScalars ℤ[T;T⁻¹]).mkQ := by
  rw [classMap, LinearMap.range_comp, Submodule.range_subtype]

lemma holonomicDimension_add_eq_card (f : (Fin r → ℕ) → V) (m : ℕ) :
    holonomicDimension f m + Module.finrank ℤ[T;T⁻¹]
        ↥(((recursionIdeal laurentVariable f).restrictScalars ℤ[T;T⁻¹]).comap
          (filtration laurentVariable r m).subtype) =
      (degreeExponents r m).card := by
  have hk : LinearMap.ker (classMap f m) =
      ((recursionIdeal laurentVariable f).restrictScalars ℤ[T;T⁻¹]).comap
        (filtration laurentVariable r m).subtype := by
    rw [classMap, LinearMap.ker_comp, Submodule.ker_mkQ]
  have h := LinearMap.lift_rank_range_add_rank_ker (classMap f m)
  have hfin := Module.rank_lt_aleph0 ℤ[T;T⁻¹] (filtration laurentVariable r m)
  rw [holonomicDimension, ← range_classMap, ← hk,
    ← finrank_filtration (laurentVariable) r m, Module.finrank, Module.finrank, Module.finrank]
  have hsum := congrArg Cardinal.toNat h
  rw [Cardinal.toNat_add, Cardinal.toNat_lift, Cardinal.toNat_lift, Cardinal.toNat_lift] at hsum
  · exact hsum
  · exact (le_self_add.trans h.le).trans_lt (by simpa using hfin)
  · exact (le_add_self.trans h.le).trans_lt (by simpa using hfin)

lemma holonomicDimension_le_card (f : (Fin r → ℕ) → V) (m : ℕ) :
    holonomicDimension f m ≤ (degreeExponents r m).card :=
  le_of_add_le_of_nonneg_left (holonomicDimension_add_eq_card f m).le (Nat.zero_le _)

lemma holonomicDimension_eq_card_of_eq_bot {f : (Fin r → ℕ) → V}
    (hf : recursionIdeal laurentVariable f = ⊥) (m : ℕ) :
    holonomicDimension f m = (degreeExponents r m).card := by
  have h := holonomicDimension_add_eq_card f m
  rw [hf] at h
  have hb : ((⊥ : Ideal (QWeylAlgebra ℤ[T;T⁻¹] laurentVariable r)).restrictScalars ℤ[T;T⁻¹]).comap
      (filtration laurentVariable r m).subtype = ⊥ := by
    ext x; simp
  rw [hb, finrank_bot, add_zero] at h
  exact h

lemma pow_le_card_degreeExponents (r k : ℕ) :
    (k + 1) ^ (2 * r) ≤ (degreeExponents r (2 * r * k)).card := by
  have hsub : Fintype.piFinset (fun _ : Fin r => Finset.range (k + 1)) ×ˢ
      Fintype.piFinset (fun _ : Fin r => Finset.range (k + 1)) ⊆
        degreeExponents r (2 * r * k) := by
    intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range,
      Nat.lt_succ_iff] at hp
    rw [mem_degreeExponents]
    have h1 := Finset.sum_le_card_nsmul Finset.univ p.1 k fun i _ => hp.1 i
    have h2 := Finset.sum_le_card_nsmul Finset.univ p.2 k fun i _ => hp.2 i
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
    lia
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  simp [Finset.card_product, ← pow_add, two_mul]

/-- A function that no nonzero operator annihilates is not q-holonomic. -/
theorem not_isQHolonomic_of_eq_bot (hr : 1 ≤ r) {f : (Fin r → ℕ) → V}
    (hf : recursionIdeal laurentVariable f = ⊥) : ¬ IsQHolonomic f := by
  rintro ⟨C, hC⟩
  have h1 := hC (2 * r * (C * (2 * r) ^ r))
  rw [holonomicDimension_eq_card_of_eq_bot hf] at h1
  have h2 := (pow_le_card_degreeExponents r (C * (2 * r) ^ r)).trans h1
  set k := C * (2 * r) ^ r with hk
  have h3 : (2 * r * k + 1) ^ r ≤ (2 * r) ^ r * (k + 1) ^ r := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) r
  have h4 : (k + 1) ^ (2 * r) ≤ k * (k + 1) ^ r :=
    h2.trans ((Nat.mul_le_mul_left C h3).trans (le_of_eq (by rw [hk]; ring)))
  rw [two_mul, pow_add] at h4
  have h5 : (k + 1) ^ r ≤ k := Nat.le_of_mul_le_mul_right h4 (by positivity)
  have h6 : k + 1 ≤ (k + 1) ^ r := Nat.le_self_pow (by lia) _
  lia

lemma card_degreeExponents_le {m d : ℕ} (h : d ≤ m) :
    (degreeExponents 1 m).card ≤ (degreeExponents 1 (m - d)).card + d * (m + 1) := by
  have hs : ((degreeExponents 1 m) \ degreeExponents 1 (m - d)).card ≤
      (Finset.range (m + 1) ×ˢ Finset.range d).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1 0, m - (p.1 0 + p.2 0))) ?_ ?_
    · intro p hp
      simp [mem_degreeExponents] at hp ⊢
      lia
    · intro p hp p' hp' e
      simp [mem_degreeExponents] at hp hp' e
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
        obtain rfl := Subsingleton.elim i 0 <;> lia
  have hd := Finset.card_sdiff_add_card_eq_card (s := degreeExponents 1 (m - d))
    (t := degreeExponents 1 m) fun p hp => by
      simp only [mem_degreeExponents] at hp ⊢
      lia
  simp at hs
  lia

/-- In one variable a function with a nontrivial recursion is q-holonomic. -/
theorem isQHolonomic_of_ne_bot {f : (Fin 1 → ℕ) → V}
    (hf : recursionIdeal laurentVariable f ≠ ⊥) : IsQHolonomic f := by
  obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  obtain ⟨d, hd⟩ := exists_mem_filtration laurentVariable P
  refine ⟨d + 1 + (degreeExponents 1 d).card, fun m => ?_⟩
  rw [pow_one]
  rcases lt_or_ge m d with hm | hm
  · refine (holonomicDimension_le_card f m).trans (le_trans (Finset.card_le_card ?_)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos m)).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ (d + 1)))))
    intro p hp
    simp only [mem_degreeExponents] at hp ⊢
    lia
  let g : filtration laurentVariable 1 (m - d) →ₗ[ℤ[T;T⁻¹]]
      ↥(((recursionIdeal laurentVariable f).restrictScalars ℤ[T;T⁻¹]).comap
        (filtration laurentVariable 1 m).subtype) :=
    { toFun := fun X => ⟨⟨X.1 * P, by
          simpa [Nat.sub_add_cancel hm] using mul_mem_filtration _ X.2 hd⟩,
        (recursionIdeal laurentVariable f).smul_mem X.1 hP⟩
      map_add' := fun X X' => Subtype.ext (Subtype.ext (add_mul X.1 X'.1 P))
      map_smul' := fun c X => Subtype.ext (Subtype.ext (smul_mul_assoc c X.1 P)) }
  have hg : Function.Injective g := by
    intro X X' hX
    by_contra hX0
    exact mul_ne_zero_one_variable _ (fun h => hX0 (Subtype.ext (sub_eq_zero.1 h))) hP0
      (by rw [sub_mul, sub_eq_zero]; exact congrArg (fun Y => Y.1.1) hX)
  have hlow : (degreeExponents 1 (m - d)).card ≤ Module.finrank ℤ[T;T⁻¹]
      ↥(((recursionIdeal laurentVariable f).restrictScalars ℤ[T;T⁻¹]).comap
        (filtration laurentVariable 1 m).subtype) := by
    rw [← finrank_filtration laurentVariable 1 (m - d)]
    exact Cardinal.toNat_le_toNat (LinearMap.rank_le_of_injective g hg)
      ((Submodule.rank_le _).trans_lt (Module.rank_lt_aleph0 _ _))
  have h1 := holonomicDimension_add_eq_card f m
  have h2 := card_degreeExponents_le hm
  have h3 : d * (m + 1) ≤ (d + 1 + (degreeExponents 1 d).card) * (m + 1) :=
    Nat.mul_le_mul_right _ (by lia)
  lia

/-- In one variable q-holonomic means annihilated by a nonzero operator. -/
theorem isQHolonomic_iff_recursionIdeal_ne_bot (f : (Fin 1 → ℕ) → V) :
    IsQHolonomic f ↔ recursionIdeal laurentVariable f ≠ ⊥ :=
  ⟨fun h hb => not_isQHolonomic_of_eq_bot le_rfl hb h, isQHolonomic_of_ne_bot⟩

end Canon
