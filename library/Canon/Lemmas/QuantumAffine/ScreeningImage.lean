import Canon.Lemmas.QuantumAffine.QCharacter
import Canon.Lemmas.QuantumAffine.RankOne.Existence
import Canon.Lemmas.QuantumAffine.ScreeningOperator

/-!
# q-characters lie in the kernels of the screening operators

An integral combination of rank-one multiplicities lifts, along a translate of the lattice of root
exponents at a node, to an element killed by the screening operator of that node. By the
decomposition of a module at the node its q-character is a combination of such elements.

## Main statements

* `QuantumGroup.QuantumAffine.exists_lift_of_mem_rankOneSpan`.
* `QuantumGroup.QuantumAffine.screeningOperator_qCharacter`.
-/

open Module AddMonoidAlgebra

namespace QuantumAffine.RankOne

universe u

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {q : kˣ}

/-- The multiplicities of every simple module with a given highest monomial are one and the same
integral combination of those of the rank-one modules. -/
theorem exists_mult_of_isSimple (hq : (q : k) - (q : k)⁻¹ ≠ 0) (hqo : ¬ IsOfFinOrder q)
    {m : Unit × kˣ →₀ ℤ} (hm : ∀ a, 0 ≤ m ((), a)) :
    ∃ g ∈ rankOneSpan q, (∀ p, 0 ≤ g p) ∧ ∀ (W : Type*) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (B : LoopAction slTwoCartan slTwoSymmetriser q W) (w : W), B.IsFull → B.IsSimple → w ≠ 0 →
      (∀ j l, B.xPlus j l w = 0) →
      (∀ x, B.cartan x w = monomialEigen slTwoSymmetriser q m x • w) →
      ∀ p, (finrank k (B.lSpace p) : ℤ) = g p := by
  obtain ⟨n, a, rfl⟩ := exists_subsetExponent_empty_eq (q := q) hm
  obtain ⟨V, _, _, _, S, v, hS, hv0, hvr, hvp⟩ :=
    SlTwoModule.exists_isSimple_highest (hq := hq) hqo a
  refine ⟨S.mult, S.mult_mem_rankOneSpan hqo, fun p => Nat.cast_nonneg _, fun W _ _ _ B w hBf hB hw0 hwr hwp p => ?_⟩
  have hd : ∀ i, (q : k) ^ slTwoSymmetriser i - ((q : k) ^ slTwoSymmetriser i)⁻¹ ≠ 0 := fun _ => by
    simpa [slTwoSymmetriser] using hq
  obtain ⟨e, -, -, he⟩ := LoopAction.exists_equiv_of_highest (m := subsetExponent q a ∅)
    (fun _ => rfl) (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => Nat.one_pos) hd hqo
    (fun i j h => absurd (Subsingleton.elim j i) h) S.action B hS hB S.isFull_action hBf hv0 hw0
    hvp hwp (fun _ l => hvr l) hwr
  have h := LoopAction.comap_lSpace_of_intertwine (A := S.action) (B := B) e.toLinearMap
    e.injective he p
  exact congrArg Nat.cast ((e.ofSubmodule' (B.lSpace p)).finrank_eq.symm.trans
    (congrArg (fun X : Submodule k V => finrank k X) h))

end QuantumAffine.RankOne

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine _root_.QuantumAffine.RankOne

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) {q : ℂˣ}

/-- An integral combination of rank-one multiplicities lifts along a translate of the lattice of
root exponents at a node to an element killed by the screening operator of the node. -/
theorem exists_lift_of_mem_rankOneSpan (hq : ¬ IsOfFinOrder q) (i : I) (m₀ : I × ℂˣ →₀ ℤ)
    {f : (CartanIndex Unit → ℂ) → ℤ} (hf : f ∈ rankOneSpan (qPow C q i)) :
    ∃ P : QCharacterRing I, screeningOperator C q i P = 0 ∧
      (∀ n, P.coeff (m₀ + nodeRoots (fun i j => C.cartan i j) C.d q i n) = f (monomialEigen slTwoSymmetriser
        (qPow C q i) (nodeExponent i (m₀ + nodeRoots (fun i j => C.cartan i j) C.d q i n)))) ∧
      ∀ r, (∀ n, r ≠ m₀ + nodeRoots (fun i j => C.cartan i j) C.d q i n) → P.coeff r = 0 := by
  classical
  have hqi : ¬ IsOfFinOrder (qPow C q i) := fun h => hq (h.of_pow (C.d_pos i).ne')
  induction hf using Submodule.span_induction with
  | zero => exact ⟨0, map_zero _, fun _ => rfl, fun _ _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨P, hP1, hP2, hP3⟩ := hf
    obtain ⟨Q, hQ1, hQ2, hQ3⟩ := hg
    exact ⟨P + Q, by rw [map_add, hP1, hQ1, add_zero], fun n => by simp [hP2, hQ2],
      fun r hr => by simp [hP3 r hr, hQ3 r hr]⟩
  | smul c f _ hf =>
    obtain ⟨P, hP1, hP2, hP3⟩ := hf
    exact ⟨c • P, by rw [map_smul, hP1, smul_zero],
      fun n => by rw [coeff_smul, Finsupp.smul_apply, hP2]; rfl,
      fun r hr => by rw [coeff_smul, Finsupp.smul_apply, hP3 r hr, smul_zero]⟩
  | mem f hf =>
    obtain ⟨⟨N, a⟩, rfl⟩ := hf
    dsimp only
    -- the translation from the empty subset to `S`
    let tr : Finset (Fin N) → (ℂˣ →₀ ℤ) := fun S =>
      -∑ r ∈ S, Finsupp.single (a r * qPow C q i) 1
    have hS : ∀ S : Finset (Fin N), subsetExponent (qPow C q i) a ∅ +
        nodeExponent i (nodeRoots (fun i j => C.cartan i j) C.d q i (tr S)) =
          subsetExponent (qPow C q i) a S := by
      intro S
      have h : ∀ r, nodeExponent i (nodeRoots (fun i j => C.cartan i j) C.d q i
          (Finsupp.single (a r * qPow C q i) 1)) =
          (Finsupp.single ((), a r * qPow C q i ^ 2) 1 + Finsupp.single ((), a r) 1 :
            Unit × ℂˣ →₀ ℤ) := by
        intro r
        simp only [nodeRoots_single, one_smul]
        rw [nodeExponent_rootExponent, rootExponent,
          show (Finset.univ : Finset Unit).erase () = ∅ from rfl, Finset.sum_empty, sub_zero]
        simp [qPow, pow_two, mul_assoc, add_comm]
      simp only [tr, subsetExponent, map_neg, map_sum, h]
      rw [← Finset.univ_inter S, ← Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ S <;> simp [hr]
    by_cases hr₀ : ∃ n₀, nodeExponent i (m₀ + nodeRoots (fun i j => C.cartan i j) C.d q i n₀) =
        subsetExponent (qPow C q i) a ∅
    · obtain ⟨n₀, hn₀⟩ := hr₀
      set r₀ := m₀ + nodeRoots (fun i j => C.cartan i j) C.d q i n₀ with hr₀
      refine ⟨single r₀ 1 * ∏ r, (1 + single (-aExponent C q i (a r * qPow C q i)) 1),
        screeningOperator_binomials C q i _ a r₀ ?_, ?_⟩
      · rw [hn₀, subsetExponent]
        exact Finset.sum_congr rfl fun r _ => if_neg (Finset.notMem_empty r)
      have hexp : single r₀ 1 * ∏ r, (1 + single (-aExponent C q i (a r * qPow C q i)) 1) =
          ∑ S, (single (r₀ + nodeRoots (fun i j => C.cartan i j) C.d q i (tr S)) 1 : QCharacterRing I) := by
        rw [Finset.prod_one_add, Finset.mul_sum, Finset.powerset_univ]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one, single_mul_single, one_mul,
          map_neg, map_sum, Finset.sum_neg_distrib]
        refine congrArg (fun x => single (r₀ + -x) 1) (Finset.sum_congr rfl fun r _ => ?_)
        rw [nodeRoots_single, one_smul]
        rfl
      have hcoeff : ∀ r, (∑ S, (single (r₀ + nodeRoots (fun i j => C.cartan i j) C.d q i (tr S)) 1 :
          QCharacterRing I)).coeff r =
          (Finset.univ.filter fun S => r₀ + nodeRoots (fun i j => C.cartan i j) C.d q i (tr S) = r).card := by
        intro r
        simp [coeff_sum, Finsupp.single_apply]
      refine ⟨fun n => ?_, fun r hr => ?_⟩
      · rw [hexp, hcoeff, subsetMult, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_inj]
        refine congrArg Finset.card (Finset.filter_congr fun S _ => ?_)
        rw [← hS S, ← hn₀, ← map_add]
        refine ⟨fun h => by rw [h], fun h => ?_⟩
        rw [hr₀, add_assoc, ← map_add] at h ⊢
        rw [nodeRoots_eq_of_nodeExponent_eq (C.d_pos i) hq
          (monomialEigen_injective (fun _ => one_pos) hqi h)]
      · rw [hexp, hcoeff, Finset.filter_eq_empty_iff.2 fun S _ h => hr (n₀ + tr S)
          (h.symm.trans (by rw [hr₀, add_assoc, ← map_add])), Finset.card_empty, Nat.cast_zero]
    · refine ⟨0, map_zero _, fun n => ?_, fun _ _ => rfl⟩
      have : IsEmpty {S : Finset (Fin N) //
          monomialEigen slTwoSymmetriser (qPow C q i) (subsetExponent (qPow C q i) a S) =
            monomialEigen slTwoSymmetriser (qPow C q i)
              (nodeExponent i (m₀ + nodeRoots (fun i j => C.cartan i j) C.d q i n))} := by
        refine ⟨fun S => hr₀ ⟨n - tr S.1, ?_⟩⟩
        have hval := monomialEigen_injective (fun _ => one_pos) hqi S.2
        rw [map_sub, ← add_sub_assoc, map_sub]
        exact sub_eq_iff_eq_add.2 (hval.symm.trans (hS S.1).symm)
      rw [subsetMult, Nat.card_of_isEmpty]
      rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]

/-- **q-characters lie in the kernels of the screening operators.** -/
theorem screeningOperator_qCharacter (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h1 : IsTypeOne C q V) (i : I) : screeningOperator C q i (qCharacter C q V) = 0 := by
  classical
  set hq' := qPow_sub_inv_ne_zero (C := C) hq
  set A := loopAction C q V h1.1 hq'
  have hqi : ¬ IsOfFinOrder (qPow C q i) := fun h => hq (h.of_pow (C.d_pos i).ne')
  choose g hg hg0 hgval using fun (m : I × ℂˣ →₀ ℤ) (hm : ∀ a, 0 ≤ m (i, a)) =>
    RankOne.exists_mult_of_isSimple (hq' i) hqi (m := nodeExponent i m) hm
  choose P hP0 hPon hPoff using fun (m : I × ℂˣ →₀ ℤ) (hm : ∀ a, 0 ≤ m (i, a)) =>
    exists_lift_of_mem_rankOneSpan C hq i m (hg m hm)
  let L : (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) → ℕ := fun m r =>
    if hm : ∀ a, 0 ≤ m (i, a) then ((P m hm).coeff r).toNat else 0
  obtain ⟨coeff, hdom, -, hdec⟩ := (A.onlyAt i).exists_node_decomposition C.cartan_diag
    C.cartan_nonpos C.d_pos hq hC.shortStrings (A.onlyNode_onlyAt i)
    (LoopAction.fullAt_onlyAt (isFull_loopAction h1.1 hq' i))
    (dom := fun m => ∀ a, 0 ≤ m (i, a))
    (fun N hN v p hv hplus hp => exists_dominantAt_of_singular hC hC.shortStrings h1 hq i hN hv
      (fun n => by simpa [LoopAction.onlyAt, loopAction] using! hplus i n) hp)
    (L := L)
    (fun m r hm hr => by
      by_contra h
      push Not at h
      simp [L, dif_pos hm, hPoff m hm r h] at hr)
    (fun m hm W _ _ _ B u hB hBs hu hplus hu' n => by
      simp only [L, dif_pos hm, hPon m hm n]
      rw [← hgval m hm W B u hB hBs hu hplus hu', Int.toNat_natCast]
      rfl)
  have hnonneg : ∀ (m : I × ℂˣ →₀ ℤ) (hm : ∀ a, 0 ≤ m (i, a)) r, 0 ≤ (P m hm).coeff r := by
    intro m hm r
    by_cases h : ∃ n, r = m + nodeRoots (fun i j => C.cartan i j) C.d q i n
    · obtain ⟨n, rfl⟩ := h
      exact hPon m hm n ▸ hg0 m hm _
    · push Not at h
      exact (hPoff m hm r h).ge
  have hchi : qCharacter C q V = coeff.support.attach.sum
      fun m => (coeff m : ℤ) • P m (hdom m m.2).1 := by
    ext r
    rw [coeff_qCharacter h1 hq, coeff_sum, Finsupp.finsetSum_apply,
      show finrank ℂ (A.lSpace (monomialEigen C.d q r)) = _ from hdec r, Finsupp.sum,
      Nat.cast_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm := (hdom m m.2).1
    rw [coeff_smul, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul]
    simp only [L, dif_pos hm]
    rw [Int.toNat_of_nonneg (hnonneg m hm r)]
  rw [hchi, map_sum]
  exact Finset.sum_eq_zero fun m _ => by rw [map_smul, hP0, smul_zero]

end QuantumGroup.QuantumAffine
