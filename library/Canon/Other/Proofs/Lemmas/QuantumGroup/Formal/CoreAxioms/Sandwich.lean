import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.BraidBeads.Hexagon
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Upsilon
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Beads
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistedRMatrix

/-!
# Merging the two legs of an R-matrix around an element

Merging the legs of a pair with the antipode in its second leg around an element is sandwiching
the element by the pair. The R-matrix, its inverse and their flips are such pairs, up to
conjugation by the balanced element in the second leg.

## Main definitions

* `Canon.FormalQuantumGroup.rootAntipodeSecond`: the antipode in the second leg of a pair.
* `Canon.FormalQuantumGroup.rootBalanced`: the powers of the balanced element of `U_√ℏ`.

## Main statements

* `Canon.FormalQuantumGroup.rootMerge_sandwich`: merging is sandwiching.
* `Canon.FormalQuantumGroup.rootMerge_rMatrix`, `rootMerge_rMatrix_inv`,
  `rootMerge_flip_rMatrix`, `rootMerge_flip_rMatrix_inv`: the four crossings.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {N : ℕ}

variable (D d w) in
/-- The power `g ^ e` of the balanced element `g = K_{-2ρ}` in `U_√ℏ`. -/
def rootBalanced (e : ℤ) : RootPower D.a d 1 :=
  rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (balancedSeries D d w e))

omit [DecidableEq I] in
theorem rootBalanced_mul_neg (e : ℤ) : rootBalanced D d w e * rootBalanced D d w (-e) = 1 := by
  rw [rootBalanced, rootBalanced, ← map_mul, ← map_mul, balancedSeries, balancedSeries,
    show ∑ i, (((-e * ∑ r : Fin w.length, D.wordRoot w r i : ℤ) : k) * half d i) •
        (freeH i : Free I k) =
      -∑ i, (((- -e * ∑ r : Fin w.length, D.wordRoot w r i : ℤ) : k) * half d i) • freeH i by
      simp [neg_smul, Finset.sum_neg_distrib],
    expSeries_neg_mul, map_one, map_one]

/-- The antipode in the second leg of a pair. -/
def rootAntipodeSecond : RootPower D.a d 2 →ₗ[PowerSeries k] RootPower D.a d 2 :=
  (legAction h (σ := id) (side := ![false, true])
    fun _ _ hij ↦ Or.inl hij).toLinearMap.flip 1

theorem rootAntipodeSecond_pair (x y : RootPower D.a d 1) :
    rootAntipodeSecond h
        (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) y) =
      rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) (rootAntipode h y) := by
  rw [rootAntipodeSecond, LinearMap.flip_apply, AlgHom.toLinearMap_apply, map_mul,
    Module.End.mul_apply, legAction_singleLeg_left h _ (i := 0) rfl,
    legAction_singleLeg_right h _ (i := 1) rfl, one_mul]
  rfl

/-- The antipode in the second leg of a series in `ℏ` is the twist of the series. -/
theorem rootAntipodeSecond_rootMk (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    rootAntipodeSecond h (rootMk D.a d 2 (HAdic.squareParameter (k := k) u)) =
      rootMk D.a d 2 (HAdic.squareParameter (k := k) (legTwist d false true u)) := by
  have hC : ∀ b, rootAntipodeSecond h (rootMk D.a d 2 (HAdic.squareParameter (k := k) (C b))) =
      rootMk D.a d 2 (HAdic.squareParameter (k := k) (legTwist d false true (C b))) := fun b ↦ by
    induction b using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul_tprod c f =>
      simp only [C_smul, map_smul, LinearMap.map_smul_of_tower]
      congr 1
      rw [C_tprod_two, legTwist_legs]
      simp only [map_mul, ← rootLeg_mk, strandTwist, if_true, Bool.false_eq_true, if_false,
        LinearMap.id_apply]
      have e : ∀ (i : Fin 2) (x : FormalQuantumGroup D.a d), rootLeg D.a d i x =
          rootPlace D.a d (singleLeg i) (rootLeg D.a d 0 x) := fun i x ↦
        (rootPlace_rootLeg (singleLeg i) 0 x).symm
      simp only [e 0, e 1, rootAntipodeSecond_pair]
      congr 2
      rw [rootAntipode, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
        legAction_rootLeg_right h _ (i := (0 : Fin 1)) rfl, one_mul, antipodeLinear_apply]
      rfl
  refine sub_eq_zero.1 (rootPower_eq_zero _ fun K ↦ ?_)
  obtain ⟨v, hv⟩ := CoreClosure.exists_sub_sum_eq u K
  rw [sub_eq_iff_eq_add] at hv
  have hX : ∀ p z, legTwist d false true (X ^ p * z) = X ^ p * legTwist d false true z :=
    fun p z ↦ by
    induction p with
    | zero => simp
    | succ p ih => rw [pow_succ', mul_assoc, legTwist_X_mul, ih, mul_assoc]
  have hsq : ∀ p z, rootMk D.a d 2 (HAdic.squareParameter (k := k) (X ^ p * z)) =
      (X : PowerSeries k) ^ (2 * p) • rootMk D.a d 2 (HAdic.squareParameter (k := k) z) :=
    fun p z ↦ by rw [map_mul, HAdic.squareParameter_X_pow, X_pow_smul_rootMk]
  refine ⟨(X : PowerSeries k) ^ K • (rootAntipodeSecond h
      (rootMk D.a d 2 (HAdic.squareParameter (k := k) v)) -
    rootMk D.a d 2 (HAdic.squareParameter (k := k) (legTwist d false true v))), ?_⟩
  rw [hv]
  simp only [map_add, map_sum, hX, hsq, map_smul, hC, smul_smul, ← pow_add, ← two_mul, smul_sub]
  abel

/-- Merging the legs of a pair with the antipode in its second leg around an element is
sandwiching. -/
theorem rootMerge_sandwich {p q : Fin N} (hpq : p ≠ q) (W : RootPower D.a d 2)
    (c c' z : RootPower D.a d 1) :
    rootMerge D.a d p q (rootPlace D.a d (singleLeg q) c *
        rootPlace D.a d (pairLeg hpq) (rootAntipodeSecond h W) *
        rootPlace D.a d (singleLeg q) c' * rootPlace D.a d (singleLeg p) z) =
      rootPlace D.a d (singleLeg p) (sandwichLeg h (0 : Fin 1) W (z * c) * c') := by
  let L : RootPower D.a d 2 →ₗ[PowerSeries k] RootPower D.a d N :=
    { toFun := fun V ↦ rootMerge D.a d p q (rootPlace D.a d (singleLeg q) c *
        rootPlace D.a d (pairLeg hpq) (rootAntipodeSecond h V) *
        rootPlace D.a d (singleLeg q) c' * rootPlace D.a d (singleLeg p) z)
      map_add' := fun V V' ↦ by simp only [map_add, mul_add, add_mul]
      map_smul' := fun r V ↦ by
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, rootMerge_smul hpq, RingHom.id_apply] }
  refine LinearMap.congr_fun (linearMap_ext_pair (F := L)
    (G := (rootPlace D.a d (singleLeg p)).toLinearMap ∘ₗ
      LinearMap.mulRight (PowerSeries k) c' ∘ₗ
        (sandwichLeg h (0 : Fin 1)).toLinearMap.flip (z * c)) fun x y ↦ ?_) W
  have hleg : ∀ (i : Fin N) (u : RootPower D.a d 1),
      rootPlace D.a d (singleLeg i) u ∈ legSupp D.a d {i} := fun i u ↦
    legSupp_mono (fun l hl ↦ by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hl
      exact Finset.mem_singleton_self i) (rootPlace_mem_legSupp _ u)
  have hc : ∀ a b, rootPlace D.a d (singleLeg q) a * rootPlace D.a d (singleLeg p) b =
      rootPlace D.a d (singleLeg p) b * rootPlace D.a d (singleLeg q) a := fun a b ↦
    (commute_rootPlace (show singleLeg q 0 ≠ singleLeg p 0 from hpq.symm) a b).eq
  have hpair : rootPlace D.a d (pairLeg hpq) (rootAntipodeSecond h
      (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) y)) =
      rootPlace D.a d (singleLeg p) x * rootPlace D.a d (singleLeg q) (rootAntipode h y) := by
    rw [rootAntipodeSecond_pair, map_mul, rootPlace_rootPlace, rootPlace_rootPlace]
    rfl
  change rootMerge D.a d p q (_ * rootPlace D.a d (pairLeg hpq) (rootAntipodeSecond h _) * _ * _) =
    rootPlace D.a d (singleLeg p) (sandwichLeg h (0 : Fin 1) _ (z * c) * c')
  rw [hpair, sandwichLeg_pair, rootPlace_singleLeg_zero, rootPlace_singleLeg_zero]
  set a := rootAntipode h y
  rw [show rootPlace D.a d (singleLeg q) c *
        (rootPlace D.a d (singleLeg p) x * rootPlace D.a d (singleLeg q) a) *
        rootPlace D.a d (singleLeg q) c' * rootPlace D.a d (singleLeg p) z =
      rootPlace D.a d (singleLeg p) (x * z) * rootPlace D.a d (singleLeg q) (c * a * c') by
    simp only [map_mul, mul_assoc]
    rw [hc c', ← mul_assoc (rootPlace D.a d (singleLeg q) a) (rootPlace D.a d (singleLeg p) z),
      hc a, ← mul_assoc (rootPlace D.a d (singleLeg q) c), hc c]
    simp only [mul_assoc]
    rw [← mul_assoc (rootPlace D.a d (singleLeg q) c) (rootPlace D.a d (singleLeg p) z), hc c]
    simp only [mul_assoc],
    rootMerge_mul_left _ hpq (hleg p _) (by simp [hpq.symm]),
    rootMerge_rootPlace hpq (singleLeg q) (singleLeg p) (fun _ ↦ hpq.symm)
      (fun _ ↦ (if_pos rfl).symm), ← map_mul]
  simp only [mul_assoc]

/-- The flipped R-matrix, as a unit. -/
def flipRMatrix : (RootPower D.a d 2)ˣ :=
  Units.map (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toMonoidHom (rootRMatrix h)

omit [Fintype I] [DecidableEq I] in
/-- Placing in the exchanged legs flips the series. -/
theorem rootPlace_pairLeg_one_zero_rootMk {a : I → I → ℤ}
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    rootPlace a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
        (rootMk a d 2 (HAdic.squareParameter (k := k) u)) =
      rootMk a d 2 (HAdic.squareParameter (k := k) (HAdic.flip (k := k) u)) := by
  rw [rootPlace_rootMk, HAdic.mapAlgHom_squareParameter, HAdic.flip]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Exchanged legs are the flip placed in the legs. -/
theorem rootPlace_pairLeg_flip {p q : Fin N} (hpq : p ≠ q) (x : RootPower D.a d 2) :
    rootPlace D.a d (pairLeg hpq.symm) x = rootPlace D.a d (pairLeg hpq)
      (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) x) := by
  rw [rootPlace_rootPlace]
  congr 1

include h in
/-- If the antipode in the second leg takes one class to another, it takes the second to the
first conjugated by the balanced element there. -/
theorem rootAntipodeSecond_of_legTwist {u v : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (huv : legTwist d false true u - v ∈ relationIdeal d D.a 2) :
    rootAntipodeSecond h (rootMk D.a d 2 (HAdic.squareParameter (k := k) u)) =
        rootMk D.a d 2 (HAdic.squareParameter (k := k) v) ∧
      rootMk D.a d 2 (HAdic.squareParameter (k := k) u) =
        rootPlace D.a d (singleLeg 1) (rootBalanced D d w (-1)) *
          rootAntipodeSecond h (rootMk D.a d 2 (HAdic.squareParameter (k := k) v)) *
          rootPlace D.a d (singleLeg 1) (rootBalanced D d w 1) := by
  have e₁ : rootAntipodeSecond h (rootMk D.a d 2 (HAdic.squareParameter (k := k) u)) =
      rootMk D.a d 2 (HAdic.squareParameter (k := k) v) := by
    rw [rootAntipodeSecond_rootMk, rootMk_squareParameter_eq huv]
  refine ⟨e₁, ?_⟩
  have hv : legTwist d false true v - legTwist d false true (legTwist d false true u) ∈
      relationIdeal d D.a 2 := by
    have := TwoSidedIdeal.neg_mem _ (legTwist_mem h false true huv)
    rwa [map_sub, neg_sub] at this
  have hplace : ∀ e : ℤ, rootMk D.a d 2 (HAdic.squareParameter (k := k)
      (legSeries 1 (balancedSeries D d w e))) =
      rootPlace D.a d (singleLeg 1) (rootBalanced D d w e) := fun e ↦ by
    rw [rootBalanced, rootPlace_rootLeg, ← rootLeg_mk]
    rfl
  have hcancel : rootPlace D.a d (singleLeg (1 : Fin 2)) (rootBalanced D d w (-1)) *
      rootPlace D.a d (singleLeg 1) (rootBalanced D d w 1) = 1 := by
    rw [← map_mul]
    have := rootBalanced_mul_neg (D := D) (d := d) (w := w) (-1)
    rw [neg_neg] at this
    rw [this, map_one]
  rw [rootAntipodeSecond_rootMk, rootMk_squareParameter_eq hv,
    rootMk_squareParameter_eq (legTwist_legTwist_sub_mem h false true false true u)]
  simp only [Bool.and_self, if_true, Bool.false_eq_true, if_false, map_one,
    one_mul, bne_self_eq_false, map_mul, hplace,
    show ∀ z, legTwist d false false z = z from fun _ ↦ rfl]
  simp only [← mul_assoc, hcancel, one_mul]
  rw [mul_assoc, hcancel, mul_one]

/-- The two basic congruences. -/
theorem legTwist_rMatrix_mem :
    legTwist d false true (rMatrixInvSeries D d w h) - rMatrixSeries D d w h ∈
        relationIdeal d D.a 2 ∧
      legTwist d false true (HAdic.flip (k := k) (rMatrixSeries D d w h)) -
        HAdic.flip (k := k) (rMatrixInvSeries D d w h) ∈ relationIdeal d D.a 2 := by
  set R := rMatrixSeries D d w h
  set R' := rMatrixInvSeries D d w h
  set U := relationIdeal d D.a 2
  obtain ⟨-, hRR'⟩ := rMatrixInvSeries_mul_rMatrixSeries D d w h
  have hstd := isStandardRMatrix_rMatrixSeries h
  have hBoth : antipodeBoth d R - R ∈ U := antipodeBoth_sub_mem h.isFiniteType hstd
  have hFirst : antipodeFirst d R - R' ∈ U := by
    have := TwoSidedIdeal.mul_mem_right _ _ R' (antipodeFirst_mul_mem h.isFiniteType hstd)
    rwa [sub_mul, mul_assoc, hRR', mul_one, one_mul] at this
  constructor
  · have h₁ := legTwist_mem h false true hFirst
    have h₂ := legTwist_legTwist_sub_mem h false true true false R
    simp only [map_sub, Bool.false_and, Bool.and_false, Bool.false_eq_true, if_false, map_one,
      one_mul, mul_one] at h₁ h₂
    rw [show (false != true) = true from rfl, show (true != false) = true from rfl,
      legTwist_true_true, legTwist_true_false] at h₂
    have := TwoSidedIdeal.sub_mem _ (TwoSidedIdeal.add_mem _ h₂ hBoth) h₁
    convert this using 1
    abel
  · rw [legTwist_false_true, HAdic.flip_flip, ← map_sub]
    exact mapAlgHom_placeLegs_mem _ hFirst

section Crossings

variable {p q : Fin N} (hpq : p ≠ q) (z : RootPower D.a d 1)

/-- The crossing of the legs `p`, `q` merged around an element. -/
theorem rootMerge_rMatrix :
    rootMerge D.a d p q (rootPlace D.a d (pairLeg hpq) (rootRMatrix h) *
        rootPlace D.a d (singleLeg p) z) =
      rootPlace D.a d (singleLeg p)
        (sandwichLeg h (0 : Fin 1) ↑(rootRMatrix h)⁻¹ z) := by
  have := rootMerge_sandwich h hpq (↑(rootRMatrix h)⁻¹) 1 1 z
  rw [coe_rootRMatrix_inv, (rootAntipodeSecond_of_legTwist h (legTwist_rMatrix_mem h).1).1] at this
  simpa [coe_rootRMatrix_inv, coe_rootRMatrix] using this

/-- The inverse crossing of the legs `p`, `q` merged around an element. -/
theorem rootMerge_rMatrix_inv :
    rootMerge D.a d p q (rootPlace D.a d (pairLeg hpq) ↑(rootRMatrix h)⁻¹ *
        rootPlace D.a d (singleLeg p) z) =
      rootPlace D.a d (singleLeg p) (sandwichLeg h (0 : Fin 1) (rootRMatrix h)
        (z * rootBalanced D d w (-1)) * rootBalanced D d w 1) := by
  rw [← rootMerge_sandwich h hpq]
  have e := congrArg (rootPlace D.a d (pairLeg hpq))
    (rootAntipodeSecond_of_legTwist h (legTwist_rMatrix_mem h).1).2
  rw [← coe_rootRMatrix_inv, ← coe_rootRMatrix, map_mul, map_mul, rootPlace_rootPlace,
    rootPlace_rootPlace, show (singleLeg (1 : Fin 2)).trans (pairLeg hpq) = singleLeg q from
      Function.Embedding.ext fun _ ↦ rfl] at e
  rw [e]

/-- The crossing of the legs `q`, `p` merged around an element. -/
theorem rootMerge_flip_rMatrix :
    rootMerge D.a d p q (rootPlace D.a d (pairLeg hpq.symm) (rootRMatrix h) *
        rootPlace D.a d (singleLeg p) z) =
      rootPlace D.a d (singleLeg p) (sandwichLeg h (0 : Fin 1) ↑(flipRMatrix h)⁻¹
        (z * rootBalanced D d w (-1)) * rootBalanced D d w 1) := by
  rw [← rootMerge_sandwich h hpq, rootPlace_pairLeg_flip hpq]
  have e := congrArg (rootPlace D.a d (pairLeg hpq))
    (rootAntipodeSecond_of_legTwist h (legTwist_rMatrix_mem h).2).2
  rw [← rootPlace_pairLeg_one_zero_rootMk, ← rootPlace_pairLeg_one_zero_rootMk,
    ← coe_rootRMatrix_inv, ← coe_rootRMatrix, map_mul, map_mul, rootPlace_rootPlace (singleLeg 1),
    rootPlace_rootPlace (singleLeg 1), show (singleLeg (1 : Fin 2)).trans (pairLeg hpq) =
      singleLeg q from Function.Embedding.ext fun _ ↦ rfl] at e
  rw [e]
  rfl

/-- The inverse crossing of the legs `q`, `p` merged around an element. -/
theorem rootMerge_flip_rMatrix_inv :
    rootMerge D.a d p q (rootPlace D.a d (pairLeg hpq.symm) ↑(rootRMatrix h)⁻¹ *
        rootPlace D.a d (singleLeg p) z) =
      rootPlace D.a d (singleLeg p) (sandwichLeg h (0 : Fin 1) (flipRMatrix h) z) := by
  have := rootMerge_sandwich h hpq (flipRMatrix h) 1 1 z
  rw [show (flipRMatrix h : RootPower D.a d 2) = rootPlace D.a d
      (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) (rootRMatrix h) from rfl,
    coe_rootRMatrix, rootPlace_pairLeg_one_zero_rootMk,
    (rootAntipodeSecond_of_legTwist h (legTwist_rMatrix_mem h).2).1] at this
  rw [rootPlace_pairLeg_flip hpq, coe_rootRMatrix_inv, rootPlace_pairLeg_one_zero_rootMk]
  simpa [flipRMatrix, coe_rootRMatrix, rootPlace_pairLeg_one_zero_rootMk] using this

end Crossings

end Canon.FormalQuantumGroup

end
