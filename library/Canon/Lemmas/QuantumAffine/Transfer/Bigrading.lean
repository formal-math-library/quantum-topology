/-
The grading of the quantum loop algebra by weight and degree.
-/
import Canon.Lemmas.QuantumAffine.Borel.Nonvanishing
import Canon.Lemmas.QuantumAffine.LoopExistence.TopVectors
import Canon.Lemmas.QuantumAffine.Transfer.Symmetry
import Canon.QuantumGroup.QuantumAffineTransferMatrix

/-!
# The grading by weight and degree

The quantum loop algebra is graded by the weight for the conjugation by the `k_i` and by the
degree `r` of the modes, read through the twists by spectral parameters.

## Main statements

* `QuantumAffine.Loop.iSupIndep_piece`: the pieces are independent.
* `QuantumAffine.Loop.eZero_proportional`: two paths give proportional `e_0`.
-/

open Module

namespace QuantumGroup.QuantumAffine.Loop

open _root_.QuantumAffine

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The elements of degree `n`: those that every twist by `a` multiplies by `a^n`. -/
noncomputable def degreeSpace (n : ℤ) : Submodule ℂ (QuantumLoop C q) :=
  ⨅ a : ℂˣ, End.eigenspace (scale C q a).toLinearMap ((a ^ n : ℂˣ) : ℂ)

variable {C q} in
/-- Membership of a degree space. -/
theorem mem_degreeSpace {n : ℤ} {y : QuantumLoop C q} :
    y ∈ degreeSpace C q n ↔ ∀ a : ℂˣ, scale C q a y = ((a ^ n : ℂˣ) : ℂ) • y := by
  simp [degreeSpace, Submodule.mem_iInf]

variable [Fintype I]

/-- The elements of weight `μ` and degree `n`. -/
noncomputable def piece (μ : I → ℤ) (n : ℤ) : Submodule ℂ (QuantumLoop C q) :=
  adWeight C (qPow C q) (kgen C q) μ ⊓ degreeSpace C q n

/-- The monomial in the `k_i` with exponents `μ`. -/
noncomputable def kmono (μ : I → ℤ) : (QuantumLoop C q)ˣ :=
  Units.map (toLoop C q : QuantumAffine C q →* QuantumLoop C q)
    (kMonomial C q (Finsupp.equivFunOnFinite.symm μ))

variable {C q}

omit [Fintype I] in
/-- Degrees add. -/
theorem mul_mem_degreeSpace {n m : ℤ} {y z : QuantumLoop C q} (hy : y ∈ degreeSpace C q n)
    (hz : z ∈ degreeSpace C q m) : y * z ∈ degreeSpace C q (n + m) := by
  rw [mem_degreeSpace] at *
  intro a
  rw [map_mul, hy, hz, smul_mul_smul, ← Units.val_mul, ← zpow_add]

/-- Pieces multiply. -/
theorem mul_mem_piece {μ ν : I → ℤ} {n m : ℤ} {y z : QuantumLoop C q} (hy : y ∈ piece C q μ n)
    (hz : z ∈ piece C q ν m) : y * z ∈ piece C q (μ + ν) (n + m) :=
  ⟨mul_mem_adWeight hy.1 hz.1, mul_mem_degreeSpace hy.2 hz.2⟩

/-- The unit is of weight and degree zero. -/
theorem one_mem_piece : (1 : QuantumLoop C q) ∈ piece C q 0 0 := by
  refine ⟨mem_adWeight.2 fun i => ?_, mem_degreeSpace.2 fun a => by simp⟩
  rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, one_mul, mul_one]

/-- A list product lies in the piece of the sums. -/
theorem prod_mem_piece {ι : Type*} (f : ι → QuantumLoop C q) (μ : ι → I → ℤ) (n : ι → ℤ)
    (hf : ∀ o, f o ∈ piece C q (μ o) (n o)) (l : List ι) :
    (l.map f).prod ∈ piece C q (l.map μ).sum (l.map n).sum := by
  induction l with
  | nil => simpa using one_mem_piece
  | cons o l ih => simpa using mul_mem_piece (hf o) ih

variable [DecidableEq I]

/-- The currents. -/
theorem xgen_mem_piece (s : ℤˣ) (i : I) (r : ℤ) :
    xgen C q s i r ∈ piece C q ((s : ℤ) • Pi.single i 1) r :=
  ⟨map_x_mem_adWeight (toLoop C q) s i r, mem_degreeSpace.2 fun a => scale_xgen a s i r⟩

omit [DecidableEq I] in
/-- The Cartan modes. -/
theorem hgen_mem_piece (i : I) (r : ℤ) : hgen C q i r ∈ piece C q 0 r := by
  refine ⟨mem_adWeight.2 fun j => ?_, mem_degreeSpace.2 fun a => scale_hgen a i r⟩
  rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul]
  exact kgen_comm_hgen j i r

omit [DecidableEq I] in
/-- The units `k_i^{±1}`. -/
theorem kgen_mem_piece (i : I) : (kgen C q i : QuantumLoop C q) ∈ piece C q 0 0 ∧
    (((kgen C q i)⁻¹ : (QuantumLoop C q)ˣ) : QuantumLoop C q) ∈ piece C q 0 0 := by
  obtain ⟨h1, h2⟩ := units_mem_adWeight (C := C) (v := qPow C q) kgen_comm i
  refine ⟨⟨h1, mem_degreeSpace.2 fun a => by simp⟩, h2, mem_degreeSpace.2 fun a => ?_⟩
  rw [zpow_zero, Units.val_one, one_smul]
  have := congrArg Units.val (map_inv (Units.map (scale C q a : QuantumLoop C q →* QuantumLoop C q))
    (kgen C q i))
  rwa [show Units.map (scale C q a : QuantumLoop C q →* QuantumLoop C q) (kgen C q i) =
    kgen C q i from Units.ext (scale_kgen a i), Units.coe_map, MonoidHom.coe_coe] at this

omit [DecidableEq I] in
/-- The monomials of zero. -/
@[simp]
theorem kmono_zero : kmono C q 0 = 1 := by
  rw [kmono, show Finsupp.equivFunOnFinite.symm (0 : I → ℤ) = 0 from Finsupp.ext fun _ => rfl,
    kMonomial_zero, map_one]

omit [DecidableEq I] in
/-- The monomials multiply. -/
theorem kmono_add (μ ν : I → ℤ) : kmono C q (μ + ν) = kmono C q μ * kmono C q ν := by
  rw [kmono, kmono, kmono, ← map_mul, ← kMonomial_add,
    show Finsupp.equivFunOnFinite.symm (μ + ν) = Finsupp.equivFunOnFinite.symm μ +
      Finsupp.equivFunOnFinite.symm ν from Finsupp.ext fun _ => rfl]

/-- The monomial of a unit vector. -/
theorem kmono_single (i : I) (n : ℤ) : kmono C q (Pi.single i n) = kgen C q i ^ n := by
  rw [kmono, show Finsupp.equivFunOnFinite.symm (Pi.single i n) = Finsupp.single i n from
    Finsupp.ext fun j => by simp [Finsupp.single_eq_pi_single],
    kMonomial_single, map_zpow]
  rfl

/-- The monomials are of weight and degree zero. -/
theorem kmono_mem_piece (μ : I → ℤ) : (kmono C q μ : QuantumLoop C q) ∈ piece C q 0 0 := by
  suffices h : ∀ ν : I →₀ ℤ, (kmono C q ν : QuantumLoop C q) ∈ piece C q 0 0 by
    simpa using h (Finsupp.equivFunOnFinite.symm μ)
  intro ν
  induction ν using Finsupp.induction_linear with
  | zero => simpa using one_mem_piece
  | add a b ha hb =>
    rw [Finsupp.coe_add, kmono_add, Units.val_mul]
    simpa using mul_mem_piece ha hb
  | single i n =>
    rw [Finsupp.single_eq_pi_single, kmono_single]
    induction n with
    | zero => simpa using one_mem_piece
    | succ n ih =>
      rw [zpow_add_one, Units.val_mul]
      simpa using mul_mem_piece ih (kgen_mem_piece i).1
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul]
      simpa using mul_mem_piece ih (kgen_mem_piece i).2

omit [DecidableEq I] in
/-- A monomial past an element of weight `μ`. -/
theorem kmono_mul_of_mem (ν : I → ℤ) {μ : I → ℤ} {n : ℤ} {y : QuantumLoop C q}
    (hy : y ∈ piece C q μ n) : (kmono C q ν : QuantumLoop C q) * y =
      ((q ^ C.form ν (C.toWeight μ) : ℂˣ) : ℂ) • (y * kmono C q ν) := by
  classical
  suffices h : ∀ ν : I →₀ ℤ, (kmono C q ν : QuantumLoop C q) * y =
      ((q ^ C.form ν (C.toWeight μ) : ℂˣ) : ℂ) • (y * kmono C q ν) by
    simpa using h (Finsupp.equivFunOnFinite.symm ν)
  intro ν
  induction ν using Finsupp.induction_linear with
  | zero => simp [C.form_zero_left]
  | add a b ha hb =>
    rw [Finsupp.coe_add, kmono_add, Units.val_mul, mul_assoc, hb, mul_smul_comm, ← mul_assoc, ha,
      smul_mul_assoc, smul_smul, mul_assoc, C.form_add_left, zpow_add, Units.val_mul,
      mul_comm ((q ^ C.form a (C.toWeight μ) : ℂˣ) : ℂ)]
  | single i m =>
    rw [Finsupp.single_eq_pi_single, kmono_single, units_zpow_mul (mem_adWeight.1 hy.1 i) m]
    congr 2
    rw [show (Pi.single i m : I → ℤ) = m • Pi.single i 1 by simp [← Pi.single_smul],
      C.form_smul_left, C.form_single_left, qPow, ← zpow_natCast q (C.d i), ← zpow_mul, ← zpow_mul]
    congr 1
    ring

omit [DecidableEq I] in
/-- The pieces are independent. -/
theorem iSupIndep_piece (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    iSupIndep fun p : (I → ℤ) × ℤ => piece C q p.1 p.2 := by
  set s : End ℂ (QuantumLoop C q) := (scale C q (Units.mk0 2 two_ne_zero)).toLinearMap with hs
  have hdeg : iSupIndep fun n : ℤ => degreeSpace C q n := by
    refine ((End.eigenspaces_iSupIndep s).comp
      (f := fun n : ℤ => (((Units.mk0 2 two_ne_zero : ℂˣ) ^ n : ℂˣ) : ℂ)) ?_).mono
      fun n => iInf_le _ _
    intro n m h
    refine injective_zpow_iff_not_isOfFinOrder.2 ?_ (Units.ext h)
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨k, hk, h2⟩
    have := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) h2
    simp at this
    linarith [one_lt_pow₀ (one_lt_two (α := ℝ)) hk.ne']
  have hwt := iSupIndep_adWeight (A := QuantumLoop C q) hC (v := qPow C q)
    (fun i h => hq (h.of_pow (C.d_pos i).ne')) kgen_comm
  intro p
  rw [disjoint_iff]
  rw [eq_bot_iff]
  rintro y ⟨hy, hy'⟩
  classical
  obtain ⟨f, hf⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ y).1 hy'
  -- split the complement by weight, then by degree
  have hmem : ∀ p' : (I → ℤ) × ℤ, f p' ∈ piece C q p'.1 p'.2 ∧ (p' = p → f p' = 0) := by
    intro p'
    have := hf.1 p'
    by_cases h : p' = p
    · simp only [h, ne_eq, not_true, iSup_of_empty, Submodule.mem_bot] at this
      exact ⟨by rw [h, this]; exact zero_mem _, fun _ => h ▸ this⟩
    · simp only [ne_eq, h, not_false_iff, iSup_pos] at this
      exact ⟨this, fun h' => absurd h' h⟩
  have hw : y - ∑ p' ∈ f.support.filter (fun p' => p'.1 = p.1), f p' = 0 := by
    refine Submodule.disjoint_def.1 (hwt p.1) _ (sub_mem hy.1 (sum_mem fun p' hp' => ?_)) ?_
    · exact (Finset.mem_filter.1 hp').2 ▸ (hmem p').1.1
    · rw [show y - ∑ p' ∈ f.support.filter (fun p' => p'.1 = p.1), f p' =
        ∑ p' ∈ f.support.filter (fun p' => ¬ p'.1 = p.1), f p' by
          rw [sub_eq_iff_eq_add', Finset.sum_filter_add_sum_filter_not]; exact hf.2.symm]
      refine sum_mem fun p' hp' => ?_
      exact Submodule.mem_iSup_of_mem p'.1 (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hp').2
        (hmem p').1.1)
  refine (Submodule.mem_bot ℂ).2 (Submodule.disjoint_def.1 (hdeg p.2) y hy.2 ?_)
  rw [sub_eq_zero.1 hw]
  refine sum_mem fun p' hp' => ?_
  by_cases h : p' = p
  · rw [(hmem p').2 h]; exact zero_mem _
  · refine Submodule.mem_iSup_of_mem p'.2 (Submodule.mem_iSup_of_mem ?_ (hmem p').1.2)
    exact fun h2 => h (Prod.ext (Finset.mem_filter.1 hp').2 h2)

omit [DecidableEq I] in
/-- Elements of different pieces in a subspace spanned by pieces: only one piece contributes. -/
theorem mem_span_piece (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {ι : Type*}
    (p : ι → (I → ℤ) × ℤ) (s : ι → QuantumLoop C q) (hs : ∀ t, s t ∈ piece C q (p t).1 (p t).2)
    {μ : I → ℤ} {n : ℤ} {y : QuantumLoop C q} (hy : y ∈ piece C q μ n)
    (hspan : y ∈ Submodule.span ℂ (Set.range s)) :
    y ∈ Submodule.span ℂ (s '' {t | p t = (μ, n)}) := by
  classical
  set S := Submodule.span ℂ (s '' {t | p t = (μ, n)})
  set T := Submodule.span ℂ (s '' {t | p t ≠ (μ, n)})
  have hsplit : y ∈ S ⊔ T := by
    rw [← Submodule.span_union, ← Set.image_union]
    refine Submodule.span_mono ?_ hspan
    rintro _ ⟨t, rfl⟩
    exact ⟨t, em _, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hsplit
  have haP : a ∈ piece C q μ n := by
    refine Submodule.span_le.2 ?_ ha
    rintro _ ⟨t, ht, rfl⟩
    have := hs t
    rwa [show p t = (μ, n) from ht] at this
  have hbP : b ∈ piece C q μ n := by simpa using sub_mem hy haP
  have hb' : b ∈ ⨆ (p' : (I → ℤ) × ℤ) (_ : p' ≠ (μ, n)), piece C q p'.1 p'.2 := by
    refine Submodule.span_le.2 ?_ hb
    rintro _ ⟨t, ht, rfl⟩
    exact Submodule.mem_iSup_of_mem (p t) (Submodule.mem_iSup_of_mem ht (hs t))
  rw [Submodule.disjoint_def.1 (iSupIndep_piece hC hq (μ, n)) b hbP hb', add_zero]
  exact ha

/-- The lowering along a path lands in its piece. -/
theorem foldr_adLower_mem_piece (j : I) : ∀ l : List I,
    l.foldr (fun i => ⇑(adLower (xgen C q (-1) i 0) (kgen C q i))) (xgen C q (-1) j 1) ∈
      piece C q (-pathSum l j) 1
  | [] => by
    rw [pathSum_nil]
    simpa using xgen_mem_piece (-1) j 1
  | i :: l => by
    have ih := foldr_adLower_mem_piece j l
    have hw : -pathSum (i :: l) j = ((-1 : ℤˣ) : ℤ) • Pi.single i 1 + -pathSum l j := by
      rw [pathSum_cons, Units.val_neg, Units.val_one, neg_smul, one_smul]
      abel
    rw [List.foldr_cons, adLower_apply, hw]
    refine sub_mem ?_ ?_
    · simpa using mul_mem_piece (xgen_mem_piece (-1) i 0) ih
    · have := mul_mem_piece (mul_mem_piece (mul_mem_piece (kgen_mem_piece i).2 ih)
        (kgen_mem_piece i).1) (xgen_mem_piece (-1) i 0)
      simpa [add_comm, mul_assoc] using this

/-- `e_0 k_θ` is the lowest vector along a path. -/
theorem toLoop_eZero (l : List I) (j : I) :
    toLoop C q (eZero C q l j) =
      l.foldr (fun i => ⇑(adLower (xgen C q (-1) i 0) (kgen C q i))) (xgen C q (-1) j 1) *
        kmono C q (-pathSum l j) := by
  rw [eZero, map_mul, kTheta, map_foldr_lowering]
  congr 1
  rw [kmono]
  simp [Pi.neg_def]

/-- `e_0` is of weight `-θ` and degree one. -/
theorem eZero_mem_piece {l : List I} {j : I} (hpath : IsHighestRootPath C l j) :
    toLoop C q (eZero C q l j) ∈ piece C q (-C.highestRoot) 1 := by
  rw [toLoop_eZero, ← hpath.2]
  simpa using mul_mem_piece (foldr_adLower_mem_piece j l) (kmono_mem_piece _)

/-- **Two paths to the highest root give proportional elements `e_0`.** -/
theorem eZero_proportional (hC : C.IsFiniteType)
    (hq : ¬ IsOfFinOrder q) {l l' : List I} {j j' : I} (hpath : IsHighestRootPath C l j)
    (hpath' : IsHighestRootPath C l' j') :
    ∃ c : ℂ, toLoop C q (eZero C q l' j') = c • toLoop C q (eZero C q l j) := by
  have hq' : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
  have D := degreeOne_lowering (π := toLoop C q) toLoop_cHalf hC hq'
  have hX : ∀ i, toLoop C q (x C q (-1) i 1) ≠ 0 := fun i => by
    simpa using toLoop_x_neg_pow_ne_zero hC hq i 1 1
  obtain ⟨h1, h0, -⟩ := D.foldr_F hC hX j l hpath.1
  obtain ⟨h1', -, -⟩ := D.foldr_F hC hX j' l' hpath'.1
  rw [hpath.2] at h1
  rw [hpath'.2] at h1'
  have hne : DegreeOne.part _ _ _ (-C.highestRoot) ≠ ⊥ := fun h =>
    h0 ((Submodule.eq_bot_iff _).1 h _ h1)
  have hnn : 0 ≤ C.highestRoot := fun i => by
    rw [← hpath.2]
    simp only [pathSum, Pi.zero_apply]
    split_ifs <;> positivity
  have hne0 : C.highestRoot ≠ 0 := fun h => by
    have h0 := congrFun (hpath.2.trans h) j
    simp [pathSum] at h0
    omega
  obtain ⟨-, hone⟩ := D.finrank_part_le_one hC hnn hne0 hne
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • _ = _ :=
    Submodule.mem_span_singleton.1 <| (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
      (hone.trans_eq (finrank_span_singleton h0).symm)).symm ▸ h1'
  refine ⟨c, ?_⟩
  rw [toLoop_eZero, toLoop_eZero, hpath.2, hpath'.2, ← smul_mul_assoc]
  exact congrArg (· * _) hc.symm

end QuantumGroup.QuantumAffine.Loop
