import Canon.Other.Proofs.Lemmas.QuantumGroup.LinkageOrbit
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterExpansion
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Alternating sums of monodromy characters

For a root `s` of unity the characters `η ↦ s ^ (2 g L (x | η))` of the weight lattice pair the
finite quotient of the lattice by the weights with trivial character perfectly with itself. Their
alternating sums over the Weyl group are therefore orthogonal along any system of representatives
of the regular orbits on that quotient: this is the invertibility of the Kac–Peterson matrix.

## Main definitions

* `Canon.CartanDatum.trivialWeights`: the weights with trivial character.
* `Canon.CartanDatum.alternatingCharacter`: the alternating sum of the character over an orbit.

## Main statements

* `Canon.CartanDatum.IsFiniteType.sum_quotient_eq_card_mul`: invariant sums over the quotient.
* `Canon.CartanDatum.IsFiniteType.sum_alternatingCharacter_mul`: orthogonality.
* `Canon.CartanDatum.IsFiniteType.isUnit_alternatingCharacter_matrix`: invertibility.
-/

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] {s : kˣ}

/-- The character is symmetric in its two weights. -/
lemma monodromyCharacter_comm (x η : I → ℤ) :
    D.monodromyCharacter s x (.ofAdd η) = D.monodromyCharacter s η (.ofAdd x) := by
  simp [monodromyCharacter, D.weightExponent_comm x η]

/-- The character multiplies over sums of weights. -/
lemma monodromyCharacter_add (x η η' : I → ℤ) :
    D.monodromyCharacter s x (.ofAdd (η + η')) =
      D.monodromyCharacter s x (.ofAdd η) * D.monodromyCharacter s x (.ofAdd η') := by
  rw [ofAdd_add, map_mul]

/-- The character multiplies in its index too. -/
lemma monodromyCharacter_add_left (x x' η : I → ℤ) :
    D.monodromyCharacter s (x + x') (.ofAdd η) =
      D.monodromyCharacter s x (.ofAdd η) * D.monodromyCharacter s x' (.ofAdd η) := by
  simp only [monodromyCharacter_comm _ η, monodromyCharacter_add]

/-- The Weyl group preserves the characters. -/
lemma IsFiniteType.monodromyCharacter_weylGroup (h : D.IsFiniteType)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ D.weightLattice.weylGroup) (x η : I → ℤ) :
    D.monodromyCharacter s (w x) (.ofAdd (w η)) = D.monodromyCharacter s x (.ofAdd η) := by
  simp [monodromyCharacter, h.weightExponent_weylGroup hw]

variable (D) in
/-- The weights whose character is trivial. -/
def trivialWeights (s : kˣ) : AddSubgroup (I → ℤ) where
  carrier := {t | ∀ η, D.monodromyCharacter s η (.ofAdd t) = 1}
  zero_mem' η := map_one _
  add_mem' ha hb η := by rw [monodromyCharacter_add, ha η, hb η, one_mul]
  neg_mem' {t} ha η := by
    have e := monodromyCharacter_add (D := D) (s := s) η (-t) t
    rw [neg_add_cancel, ha η, mul_one, ofAdd_zero, map_one] at e
    exact e.symm

/-- A weight is trivial exactly when its character is. -/
lemma mem_trivialWeights {t : I → ℤ} :
    t ∈ D.trivialWeights s ↔ ∀ η, D.monodromyCharacter s t (.ofAdd η) = 1 :=
  forall_congr' fun η => by rw [monodromyCharacter_comm]

/-- The Weyl group preserves the trivial weights. -/
lemma IsFiniteType.map_mem_trivialWeights (h : D.IsFiniteType)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ D.weightLattice.weylGroup) {t : I → ℤ}
    (ht : t ∈ D.trivialWeights s) : w t ∈ D.trivialWeights s :=
  mem_trivialWeights.2 fun η => by
    have e := h.monodromyCharacter_weylGroup (s := s) hw t (w⁻¹ η)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel] at e
    exact e.trans (mem_trivialWeights.1 ht _)

/-- Multiples of weights by a multiple of the order of `s` have trivial character. -/
lemma zsmul_mem_trivialWeights {B : ℕ} (hB : s ^ B = 1) (t : I → ℤ) :
    (B : ℤ) • t ∈ D.trivialWeights s :=
  mem_trivialWeights.2 fun η => by
    simp only [monodromyCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      weightExponent_zsmul_left]
    rw [show (2 * ((D.symmetriserGcd : ℤ) * ((B : ℤ) * D.weightExponent t η))) =
      (B : ℤ) * (2 * ((D.symmetriserGcd : ℤ) * D.weightExponent t η)) by ring, zpow_mul,
      zpow_natCast, hB, one_zpow, Units.val_one]

/-- At a root of unity the trivial weights have finite index. -/
lemma finite_quotient_trivialWeights (hs : IsOfFinOrder s) :
    Finite ((I → ℤ) ⧸ D.trivialWeights s) := by
  obtain ⟨N, hN, hN1⟩ := isOfFinOrder_iff_pow_eq_one.1 hs
  have hmul : ∀ t : I → ℤ, (N : ℤ) • t ∈ D.trivialWeights s := zsmul_mem_trivialWeights hN1
  have : NeZero N := ⟨hN.ne'⟩
  refine Finite.of_surjective (fun r : I → ZMod N =>
    (QuotientAddGroup.mk (fun i => ((r i).val : ℤ)) : (I → ℤ) ⧸ D.trivialWeights s)) ?_
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H t =>
    refine ⟨fun i => (t i : ZMod N), QuotientAddGroup.eq.2 ?_⟩
    have : -(fun i => (((t i : ZMod N)).val : ℤ)) + t = (N : ℤ) • fun i => t i / (N : ℤ) :=
      funext fun i => by
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ZMod.val_intCast]
        have := Int.emod_add_mul_ediv (t i) N
        linarith
    rw [this]
    exact hmul _

/-- The characters of the finite quotient are orthogonal. -/
lemma sum_monodromyCharacter [Fintype ((I → ℤ) ⧸ D.trivialWeights s)] (x : I → ℤ) :
    open scoped Classical in
    ∑ q : (I → ℤ) ⧸ D.trivialWeights s, D.monodromyCharacter s x (.ofAdd q.out) =
      if x ∈ D.trivialWeights s then (Fintype.card ((I → ℤ) ⧸ D.trivialWeights s) : k) else 0 := by
  classical
  split_ifs with hx
  · simp [mem_trivialWeights.1 hx]
  · obtain ⟨η, hη⟩ := not_forall.1 (mt mem_trivialWeights.2 hx)
    set S := ∑ q : (I → ℤ) ⧸ D.trivialWeights s, D.monodromyCharacter s x (.ofAdd q.out) with hS
    have : S * D.monodromyCharacter s x (.ofAdd η) = S := by
      rw [hS, Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.addRight (QuotientAddGroup.mk η)) _ _ fun q => ?_
      rw [← monodromyCharacter_add]
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_out_eq_add (D.trivialWeights s) (q.out + η)
      simp only [Equiv.coe_addRight]
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq'] at ht
      rw [ht, monodromyCharacter_add (η' := (t : I → ℤ)), t.2 x, mul_one]
    by_contra h
    exact hη (mul_left_cancel₀ h (this.trans (mul_one S).symm))

variable (D) in
/-- The alternating sum over the Weyl group of the character of `x` on the orbit of `y`. -/
def alternatingCharacter (s : kˣ) (x y : I → ℤ) : k :=
  ∑ᶠ w : D.weightLattice.weylGroup,
    ((LinearEquiv.det w.1 : ℤ) : k) * D.monodromyCharacter s x (.ofAdd (w.1 y))

/-- The alternating sum is unchanged by a trivial weight. -/
lemma IsFiniteType.alternatingCharacter_add_right (h : D.IsFiniteType) (x y : I → ℤ)
    {t : I → ℤ} (ht : t ∈ D.trivialWeights s) :
    D.alternatingCharacter s x (y + t) = D.alternatingCharacter s x y :=
  finsum_congr fun w => by
    rw [map_add, monodromyCharacter_add, h.map_mem_trivialWeights w.2 ht x, mul_one]

/-- The alternating sum changes by the sign under the Weyl group. -/
lemma IsFiniteType.alternatingCharacter_apply_right (h : D.IsFiniteType) (x y : I → ℤ)
    {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ D.weightLattice.weylGroup) :
    D.alternatingCharacter s x (g y) =
      ((LinearEquiv.det g : ℤ) : k) * D.alternatingCharacter s x y := by
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  rw [alternatingCharacter, alternatingCharacter, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : D.weightLattice.weylGroup)) _ _ fun w => ?_
  rw [Equiv.coe_mulRight, Subgroup.coe_mul, LinearEquiv.mul_apply, map_mul, Units.val_mul,
    Int.cast_mul, ← mul_assoc]
  congr 1
  rcases Int.units_eq_one_or (LinearEquiv.det g) with e | e <;> simp [e]

/-- The alternating sum vanishes at a weight that an odd element fixes up to a trivial weight. -/
lemma IsFiniteType.alternatingCharacter_eq_zero [CharZero k] (h : D.IsFiniteType) (x : I → ℤ)
    {y : I → ℤ} {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ D.weightLattice.weylGroup)
    (hdet : (LinearEquiv.det g : ℤ) = -1) (hy : g y - y ∈ D.trivialWeights s) :
    D.alternatingCharacter s x y = 0 := by
  have e := h.alternatingCharacter_apply_right (s := s) x y hg
  rw [show g y = y + (g y - y) by abel, h.alternatingCharacter_add_right x y hy, hdet] at e
  exact self_eq_neg.1 (by simpa using e)

/-- The alternating sum is symmetric. -/
lemma IsFiniteType.alternatingCharacter_comm (h : D.IsFiniteType) (x y : I → ℤ) :
    D.alternatingCharacter s x y = D.alternatingCharacter s y x := by
  refine finsum_eq_of_bijective (f := fun w : D.weightLattice.weylGroup =>
      ((LinearEquiv.det w.1 : ℤ) : k) * D.monodromyCharacter s x (.ofAdd (w.1 y)))
    (g := fun w : D.weightLattice.weylGroup =>
      ((LinearEquiv.det w.1 : ℤ) : k) * D.monodromyCharacter s y (.ofAdd (w.1 x)))
    (fun w => w⁻¹) (Equiv.inv _).bijective fun w => ?_
  rw [Subgroup.coe_inv, map_inv]
  congr 1
  · rcases Int.units_eq_one_or (LinearEquiv.det w.1) with e | e <;> simp [e]
  · rw [← h.monodromyCharacter_weylGroup w.2 y (w.1⁻¹ x), ← LinearEquiv.mul_apply,
      mul_inv_cancel, LinearEquiv.coe_one, id_eq, monodromyCharacter_comm]

/-- A sum over the quotient by the trivial weights of a function that is invariant under the
trivial weights and the Weyl group and vanishes where all alternating sums vanish is the order of
the Weyl group times its sum over a system of representatives of the regular orbits. -/
theorem IsFiniteType.sum_quotient_eq_card_mul (h : D.IsFiniteType)
    [Fintype ((I → ℤ) ⧸ D.trivialWeights s)] {ι : Type*} [Fintype ι] (f : ι → I → ℤ)
    (hfree : ∀ a b, ∀ w ∈ D.weightLattice.weylGroup, w (f a) - f b ∈ D.trivialWeights s →
      a = b ∧ w = 1)
    (hcover : ∀ y, (∀ x, D.alternatingCharacter s x y = 0) ∨
      ∃ a, ∃ w ∈ D.weightLattice.weylGroup, y - w (f a) ∈ D.trivialWeights s)
    (F : (I → ℤ) → k) (hFt : ∀ y, ∀ t ∈ D.trivialWeights s, F (y + t) = F y)
    (hFw : ∀ w ∈ D.weightLattice.weylGroup, ∀ y, F (w y) = F y)
    (hF0 : ∀ y, (∀ x, D.alternatingCharacter s x y = 0) → F y = 0) :
    ∑ q : (I → ℤ) ⧸ D.trivialWeights s, F q.out =
      (Nat.card D.weightLattice.weylGroup : k) * ∑ a, F (f a) := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  set W := D.weightLattice.weylGroup
  rw [Nat.card_eq_fintype_card]
  have hout : ∀ y, F (QuotientAddGroup.mk y : (I → ℤ) ⧸ D.trivialWeights s).out = F y := fun y => by
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_out_eq_add (D.trivialWeights s) y
    rw [ht, hFt _ _ t.2]
  set e : ι × W → (I → ℤ) ⧸ D.trivialWeights s := fun p =>
    QuotientAddGroup.mk (p.2.1 (f p.1)) with he
  have hinj : Function.Injective e := by
    rintro ⟨a, v⟩ ⟨a', v'⟩ hp
    have hm := h.map_mem_trivialWeights (v⁻¹).2 (QuotientAddGroup.eq.1 hp.symm)
    simp only [map_add, map_neg, Subgroup.coe_inv] at hm
    rw [← LinearEquiv.mul_apply v.1⁻¹ v.1, inv_mul_cancel, LinearEquiv.coe_one, id_eq,
      ← LinearEquiv.mul_apply v.1⁻¹ v'.1, neg_add_eq_sub] at hm
    have := hfree a' a (v.1⁻¹ * v'.1) (mul_mem (inv_mem v.2) v'.2) (by
      have hm' := neg_mem hm
      rwa [neg_sub] at hm')
    obtain ⟨rfl, hv⟩ := this
    exact Prod.ext rfl (Subtype.ext (inv_mul_eq_one.1 hv))
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun q _ hq => ?_,
    Finset.sum_image hinj.injOn, Fintype.sum_prod_type, Finset.mul_sum]
  · simp only [he, hout, hFw _ (Subtype.mem _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rcases hcover q.out with h0 | ⟨a, w, hw, ha⟩
    · exact hF0 _ h0
    · refine absurd (Finset.mem_image.2 ⟨(a, ⟨w, hw⟩), Finset.mem_univ _, ?_⟩) hq
      conv_rhs => rw [← QuotientAddGroup.out_eq' q]
      exact QuotientAddGroup.eq.2 (by rwa [neg_add_eq_sub])

/-- The alternating sums are orthogonal along a system of representatives of the regular orbits of
the Weyl group on the quotient by the trivial weights. -/
theorem IsFiniteType.sum_alternatingCharacter_mul (h : D.IsFiniteType)
    [Fintype ((I → ℤ) ⧸ D.trivialWeights s)] [CharZero k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → I → ℤ)
    (hfree : ∀ a b, ∀ w ∈ D.weightLattice.weylGroup, w (f a) - f b ∈ D.trivialWeights s →
      a = b ∧ w = 1)
    (hcover : ∀ y, (∀ x, D.alternatingCharacter s x y = 0) ∨
      ∃ a, ∃ w ∈ D.weightLattice.weylGroup, y - w (f a) ∈ D.trivialWeights s) (b c : ι) :
    ∑ a, D.alternatingCharacter s (f b) (f a) * D.alternatingCharacter s (-f c) (f a) =
      if b = c then (Fintype.card ((I → ℤ) ⧸ D.trivialWeights s) : k) else 0 := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  set W := D.weightLattice.weylGroup
  set F : (I → ℤ) → k := fun y =>
    D.alternatingCharacter s (f b) y * D.alternatingCharacter s (-f c) y with hF
  have hsum : ∑ q : (I → ℤ) ⧸ D.trivialWeights s, F q.out = (Fintype.card W : k) * ∑ a,
    F (f a) := by
    rw [← Nat.card_eq_fintype_card]
    refine h.sum_quotient_eq_card_mul f hfree hcover F (fun y t ht => ?_) (fun w hw y => ?_)
      fun y hy => ?_
    · simp only [hF, h.alternatingCharacter_add_right _ _ ht]
    · simp only [hF, h.alternatingCharacter_apply_right _ _ hw]
      rcases Int.units_eq_one_or (LinearEquiv.det w) with e | e <;> simp [e]
    · simp [hF, hy]
  have hpair : ∀ v v' : W, v.1 (f b) - v'.1 (f c) ∈ D.trivialWeights s ↔ b = c ∧ v = v' := by
    refine fun v v' => ⟨fun hm => ?_, fun ⟨hb, hv⟩ => by subst hb hv; simp⟩
    have hm' := h.map_mem_trivialWeights (v'⁻¹).2 hm
    rw [map_sub, Subgroup.coe_inv, ← LinearEquiv.mul_apply v'.1⁻¹ v'.1, inv_mul_cancel,
      LinearEquiv.coe_one, id_eq, ← LinearEquiv.mul_apply] at hm'
    obtain ⟨rfl, hv⟩ := hfree b c (v'.1⁻¹ * v.1) (mul_mem (inv_mem v'.2) v.2) hm'
    exact ⟨rfl, Subtype.ext (inv_mul_eq_one.1 hv).symm⟩
  have hexp : ∀ x y, D.alternatingCharacter s x y = ∑ w : W,
      ((LinearEquiv.det w.1 : ℤ) : k) * D.monodromyCharacter s (w.1 x) (.ofAdd y) := fun x y => by
    rw [h.alternatingCharacter_comm, alternatingCharacter, finsum_eq_sum_of_fintype]
    simp only [monodromyCharacter_comm y]
    rfl
  have hsum' : ∑ q : (I → ℤ) ⧸ D.trivialWeights s, F q.out =
      (Fintype.card W : k) * if b = c then (Fintype.card ((I → ℤ) ⧸ D.trivialWeights s) : k)
        else 0 := by
    have hprod : ∀ q : (I → ℤ) ⧸ D.trivialWeights s, F q.out = ∑ v : W, ∑ v' : W,
        ((LinearEquiv.det v.1 : ℤ) : k) * ((LinearEquiv.det v'.1 : ℤ) : k) *
          D.monodromyCharacter s (v.1 (f b) - v'.1 (f c)) (.ofAdd q.out) := fun q => by
      rw [hF]
      simp only [hexp, Finset.sum_mul_sum, map_neg, sub_eq_add_neg, monodromyCharacter_add_left]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by ring
    rw [Finset.sum_congr rfl fun q _ => hprod q, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun v _ => Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_monodromyCharacter, hpair]
    split_ifs with hbc
    · simp only [hbc, true_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_congr rfl fun v _ => ?_, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rcases Int.units_eq_one_or (LinearEquiv.det v.1) with e | e <;> simp [e]
    · simp [hbc]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (hsum.symm.trans hsum')

/-- The matrix of alternating sums along such representatives is invertible. -/
theorem IsFiniteType.isUnit_alternatingCharacter_matrix (h : D.IsFiniteType) [CharZero k]
    (hs : IsOfFinOrder s) {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → I → ℤ)
    (hfree : ∀ a b, ∀ w ∈ D.weightLattice.weylGroup, w (f a) - f b ∈ D.trivialWeights s →
      a = b ∧ w = 1)
    (hcover : ∀ y, (∀ x, D.alternatingCharacter s x y = 0) ∨
      ∃ a, ∃ w ∈ D.weightLattice.weylGroup, y - w (f a) ∈ D.trivialWeights s) :
    IsUnit (Matrix.of fun a b => D.alternatingCharacter s (f a) (f b)) := by
  have := finite_quotient_trivialWeights (D := D) hs
  cases nonempty_fintype ((I → ℤ) ⧸ D.trivialWeights s)
  set N : k := (Fintype.card ((I → ℤ) ⧸ D.trivialWeights s) : k)
  have hN : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine IsUnit.of_mul_eq_one (N⁻¹ • Matrix.of fun a c => D.alternatingCharacter s (-f c) (f a)) ?_
  ext b c
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [Matrix.of_apply]
  rw [h.sum_alternatingCharacter_mul f hfree hcover b c, Matrix.one_apply]
  split_ifs <;> simp [hN, N]

end Canon.CartanDatum

end
