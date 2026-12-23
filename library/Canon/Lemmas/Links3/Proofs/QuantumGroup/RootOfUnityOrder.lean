import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove
import Canon.Lemmas.SharedLemmasB.Proofs.HighestShortRoot
import Canon.Other.Proofs.Lemmas.QuantumGroup.AffineWeylGroup
import Canon.Published3.RootSystem.RootOfUnity

/-!
# Cartan data and the order of a root of unity

The definitions of `Canon.CartanDatum` for a root of unity of order `l` divide the symmetrizers of a
Cartan datum by their greatest common divisor; the official ones take the symmetrizers as they are.
For the normalised Cartan datum the two agree.

## Main definitions and results

* `normalised`: the official Cartan datum with the symmetrizers divided by their common divisor.
* `translationMultiple_eq`: the numbers `l′_i`.
* `map_translationLattice`: the translations of the affine Weyl group.
* `isLargeOrder_iff`: the orders that are large enough for the Weyl alcove.
-/

noncomputable section

namespace Published3.Links.RootOfUnity

open QuantumGroup

variable {I : Type*} [Fintype I] (D : Canon.CartanDatum I)

/-- The official Cartan datum with the same Cartan matrix, and with the symmetrizers divided by
their greatest common divisor. -/
def normalised : CartanDatum I where
  cartan := D.a
  d i := D.d i / D.symmetriserGcd
  cartan_diag := D.a_self
  cartan_nonpos _ _ h := D.a_nonpos h
  d_pos := D.div_symmetriserGcd_pos
  symm := D.div_symmetriserGcd_symmetrizable

/-- A Cartan datum whose symmetrizers have no common divisor is its own normalised datum. -/
theorem toOther_normalised (hg : D.symmetriserGcd = 1) : (normalised D).toOther = D := by
  cases D
  simp only [normalised, CartanDatum.toOther, hg, Nat.div_one]

/-- The quotients of `l` by common divisors with `a` and with `b` may be taken in either order. -/
theorem div_gcd_div_gcd (l a b : ℕ) :
    l / l.gcd a / (l / l.gcd a).gcd b = l / l.gcd b / (l / l.gcd b).gcd a := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  have : NeZero l := ⟨hl.ne'⟩
  have h : ∀ a b : ℕ, addOrderOf (b • a • (1 : ZMod l)) =
      l / l.gcd a / (l / l.gcd a).gcd b := fun a b => by
    rw [addOrderOf_nsmul, addOrderOf_nsmul, ZMod.addOrderOf_one]
  rw [← h, ← h, smul_comm]

/-- Half of an even number, and an odd number itself. -/
theorem reducedOrder_eq (l : ℕ) :
    CartanDatum.reducedOrder l = Canon.CartanDatum.reducedOrder l := by
  rw [CartanDatum.reducedOrder, Canon.CartanDatum.reducedOrder]
  split_ifs with h
  · rw [Nat.Coprime.gcd_eq_one h.coprime_two_right, Nat.div_one]
  · rw [Nat.gcd_eq_right (Nat.not_odd_iff_even.1 h).two_dvd]

/-- **The numbers `l′_i`.** -/
theorem translationMultiple_eq (l : ℕ) (i : I) :
    D.translationMultiple l i = RootOfUnity.signOrder (normalised D) l i := by
  rw [RootOfUnity.signOrder, reducedOrder_eq, Canon.CartanDatum.translationMultiple,
    Canon.CartanDatum.reducedOrder, Canon.CartanDatum.reducedOrder, div_gcd_div_gcd]
  rfl

/-- **The translations of the affine Weyl group.**  The lattice of `Canon.CartanDatum` is the image
of the official one, which lies in the root lattice, in the weight lattice. -/
theorem map_translationLattice [DecidableEq I] (l : ℕ) :
    (RootOfUnity.translationLattice (normalised D) l).map
        (AddMonoidHom.mk' (normalised D).toWeight (normalised D).toWeight_add) =
      D.affineTranslations l := by
  rw [RootOfUnity.translationLattice, AddMonoidHom.map_closure,
    Canon.CartanDatum.affineTranslations, ← Set.range_comp]
  congr 2
  funext i
  rw [translationMultiple_eq, Function.comp_apply, AddMonoidHom.mk'_apply, CartanDatum.toWeight,
    Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (by simp),
    Pi.single_eq_same]
  rfl

/-! ### The size of the order -/

/-- The forms agree up to the common divisor of the symmetrizers. -/
theorem form_eq (x y : I →₀ ℤ) :
    D.form x y = D.symmetriserGcd * (normalised D).toOther.form x y := by
  have h : ∀ i j, D.dot i j = D.symmetriserGcd * (normalised D).toOther.dot i j := fun i j => by
    change (D.d i : ℤ) * D.a i j = D.symmetriserGcd * ((D.d i / D.symmetriserGcd : ℕ) * D.a i j)
    rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (D.symmetriserGcd_dvd i)]
  simp [Canon.CartanDatum.form, Finsupp.linearCombination_apply, Finsupp.sum_fintype, h,
    Finset.mul_sum, mul_left_comm]

variable {D}

/-- The normalised datum of a simple datum is that of a simple Lie algebra. -/
theorem isSimple_normalised (h : D.IsSimple) : (normalised D).IsSimple := by
  classical
  have := h.2.1
  have hg := D.symmetriserGcd_pos
  refine ⟨fun β hβ => ?_, ⟨h.2.1, fun S hS h0 => by_contra fun hne => ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x : I →₀ ℤ, ⇑x = β := ⟨Finsupp.equivFunOnFinite.symm β, rfl⟩
    have hx := h.1.2 x fun h0 => hβ (by rw [h0, Finsupp.coe_zero])
    rw [form_eq, CartanDatum.form_toOther_self] at hx
    exact pos_of_mul_pos_right hx (Int.natCast_nonneg _)
  · obtain ⟨i, hi, j, hj, hij⟩ := h.2.2 (S : Set I) (by simpa using hS) (by simpa using hne)
    exact hij (h0 i (by simpa using hi) j (by simpa using hj))
  · by_contra! hne
    have hd : ∀ i, D.d i = D.lacingNumber * D.symmetriserGcd := fun i =>
      (h.d_eq_or_eq i).resolve_left fun e => hne i (by
        change D.d i / D.symmetriserGcd = 1
        rw [e, Nat.div_self hg])
    have hdvd : D.lacingNumber * D.symmetriserGcd ∣ D.symmetriserGcd :=
      Finset.dvd_gcd fun i _ => (hd i).symm.dvd
    obtain ⟨i⟩ := h.2.1
    have hle := Nat.le_of_dvd hg hdvd
    have hge := Nat.le_of_dvd (D.d_pos i) (D.symmetriserGcd_dvd i)
    refine hne i ?_
    change D.d i / D.symmetriserGcd = 1
    rw [show D.d i = D.symmetriserGcd by rw [hd i] at hge ⊢; omega, Nat.div_self hg]

/-- The lacing number is that of the normalised datum. -/
theorem lacingNumber_eq (h : D.IsSimple) : D.lacingNumber = (normalised D).lacingNumber :=
  (show D.lacingNumber = (normalised D).toOther.lacingNumber from rfl).trans
    ((normalised D).lacingNumber_toOther (isSimple_normalised h))

/-- The Coxeter number is that of the normalised datum. -/
theorem coxeterNumber_eq (h : D.IsSimple) : D.coxeterNumber = (normalised D).coxeterNumber :=
  (show D.coxeterNumber = (normalised D).toOther.coxeterNumber from rfl).trans
    (SharedLemmasB.coxeterNumber_toOther (isSimple_normalised h).1 (isSimple_normalised h).2.1)

/-- The values of the Weyl vector on the positive roots of a simple datum are less than `g m`, with
`g` the common divisor of the symmetrizers, when that on the highest root is. -/
theorem forall_weightPairing_lt_iff (h : D.IsSimple) (m : ℕ) :
    (∀ β ∈ D.positiveRoots, D.weightPairing D.weylVector β < D.symmetriserGcd * m) ↔
      ((normalised D).dualCoxeterNumber - 1 : ℤ) * (normalised D).lacingNumber < m := by
  have hC := isSimple_normalised h
  have hC' := (normalised D).isSimple_toOther hC
  have := h.2.1
  have hg : (0 : ℤ) < D.symmetriserGcd := by exact_mod_cast D.symmetriserGcd_pos
  obtain ⟨θ, hθ⟩ := hC'.exists_isHighestRoot
  obtain ⟨φ, hφ⟩ := hC'.exists_isHighestShortRoot
  obtain ⟨i, hi⟩ := hC.2.2
  have hval := hθ.two_mul_weightPairing_weylVector
  rw [hC'.form_highestRoot hθ hφ, hC'.form_highestShortRoot hφ,
    Canon.CartanDatum.symmetriserGcd_eq_one i hi, CartanDatum.dualCoxeterNumber_toOther hC,
    (normalised D).lacingNumber_toOther hC] at hval
  have hpair : ∀ β, D.weightPairing D.weylVector β =
      D.symmetriserGcd * (normalised D).toOther.weightPairing D.weylVector β := fun β => by
    have hd : ∀ i, (D.d i : ℤ) = D.symmetriserGcd * (normalised D).toOther.d i := fun i => by
      change (D.d i : ℤ) = D.symmetriserGcd * (D.d i / D.symmetriserGcd : ℕ)
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (D.symmetriserGcd_dvd i)]
    simp only [Canon.CartanDatum.weightPairing, Finsupp.linearCombination_apply, hd,
      Finsupp.mul_sum, smul_eq_mul, mul_left_comm, mul_assoc]
  have hθval : (normalised D).toOther.weightPairing D.weylVector θ =
      ((normalised D).dualCoxeterNumber - 1 : ℤ) * (normalised D).lacingNumber := by
    have e : (normalised D).toOther.weylVector = D.weylVector := rfl
    rw [e] at hval
    push_cast at hval
    linarith
  rw [← hθval]
  refine ⟨fun H => ?_, fun H β hβ => ?_⟩
  · have := H θ hθ.1
    rw [hpair] at this
    exact lt_of_mul_lt_mul_left this hg.le
  · rw [hpair]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt ?_ H) hg
    exact Canon.CartanDatum.weightPairing_mono (fun i => by simp [Canon.CartanDatum.weylVector])
      (hθ.2 β hβ)

/-- **Large orders.**  The order `l` of a root of unity is large for a simple datum when it is large
for the normalised one. -/
theorem isLargeOrder_iff (l : ℕ) :
    D.IsLargeOrder l ↔ D.IsSimple ∧ RootOfUnity.IsLargeOrder (normalised D) l := by
  refine and_congr_right fun h => ?_
  have hpos : 0 < (normalised D).lacingNumber := lacingNumber_eq h ▸ h.1.lacingNumber_mem.1
  rw [forall_weightPairing_lt_iff h, RootOfUnity.IsLargeOrder, reducedOrder_eq,
    lacingNumber_eq h, coxeterNumber_eq h]
  split_ifs with hdvd
  · simp only [hdvd, true_implies, not_true, false_implies, and_true]
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.cast_mul, mul_comm (_ - 1 : ℤ), mul_lt_mul_iff_right₀ (by exact_mod_cast hpos),
      Nat.mul_le_mul_left_iff hpos]
    omega
  · simp [hdvd]

end Published3.Links.RootOfUnity
