/-
Chari's involution of the quantum loop algebra.
-/
import Canon.Lemmas.QuantumAffine.Transfer.Symmetry

/-!
# Chari's involution and the one-parameter group of spectral twists

* `QuantumAffine.Loop.negate`: the change of sign of every current, fixing the Cartan part.
* `QuantumAffine.Loop.chari`: the automorphism sending `x^±_{i,m}` to `-x^∓_{i,-m}`, an involution.
* `QuantumAffine.Loop.scale_comp_scale`: the twists by spectral parameters compose.
-/

namespace QuantumGroup.QuantumAffine.Loop

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

variable {C q} in
/-- The twists by spectral parameters compose by multiplication of the parameters. -/
theorem scale_comp_scale (a b : ℂˣ) :
    (scale C q a).comp (scale C q b) = scale C q (a * b) := by
  refine algHom_ext (fun s i r => ?_) (fun i r => ?_) fun i => by simp
  · simp [smul_smul, mul_zpow, mul_comm]
  · simp [smul_smul, mul_zpow, mul_comm]

variable {C q} in
/-- The twist by the parameter one is the identity. -/
theorem scale_one : scale C q 1 = AlgHom.id ℂ (QuantumLoop C q) :=
  algHom_ext (fun s i r => by simp) (fun i r => by simp) fun i => by simp

/-- The realisation of the change of sign of the currents. -/
noncomputable def negateRealisation : Realisation C q (QuantumLoop C q) where
  x s i r := -xgen C q s i r
  h := hgen C q
  k := kgen C q
  k_comm := kgen_comm
  k_h i j r _ := kgen_comm_hgen i j r
  h_h i j r t _ _ := hgen_comm i j r t
  k_x s i j r := by rw [mul_neg, kgen_mul_xgen, neg_mul, smul_neg]
  h_x s i j r l _ := by
    rw [mul_neg, neg_mul, ← neg_sub', hgen_commutator_xgen, smul_neg]
  exchange s i j r l := by simpa only [neg_mul_neg] using xgen_exchange s i j r l
  commutator i r l := by
    simpa only [neg_mul_neg, realPhi_gen] using xgen_commutator i r l
  commute_of_ne i j r l hij := (xgen_commute_of_ne hij r l).neg_left.neg_right
  serre s i j r l hij := by
    suffices h : serreExpr C q (fun a b => -xgen C q s a b) i j r l =
        ((-1 : ℂ) ^ (C.serreExp i j + 1)) • serreExpr C q (xgen C q s) i j r l by
      rw [h, serreExpr_xgen s hij r l, smul_zero]
    unfold serreExpr
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun t ht => ?_
    rw [smul_comm]
    refine congrArg _ ?_
    have hprod : ∀ L : List (Fin (C.serreExp i j)),
        (L.map fun p => -xgen C q s i (r (π p))).prod =
          ((-1 : ℂ) ^ L.length) • (L.map fun p => xgen C q s i (r (π p))).prod := by
      intro L
      induction L with
      | nil => simp
      | cons p L ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, List.length_cons,
          pow_succ, mul_smul_comm, mul_neg_one, neg_smul, neg_mul, smul_neg]
    simp only [List.ofFn_eq_map, ← List.map_take, ← List.map_drop, hprod]
    rw [← neg_one_smul ℂ (xgen C q s j l), smul_mul_smul, smul_mul_smul]
    congr 1
    have ht' : t ≤ C.serreExp i j := Finset.mem_range_succ_iff.1 ht
    simp only [List.length_take, List.length_drop, List.length_finRange, min_eq_left ht']
    calc _ = (-1 : ℂ) ^ (t + 1 + (C.serreExp i j - t)) := by ring
      _ = _ := by congr 1; omega

/-- The automorphism that changes the sign of every current and fixes the Cartan part. -/
noncomputable def negate : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q :=
  (negateRealisation C q).hom

/-- Chari's automorphism, the exchange of the two kinds of currents followed by a change of
sign. -/
noncomputable def chari : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q :=
  (negate C q).comp (flip C q)

variable {C q}

/-- The value of `negate` on the Cartan modes. -/
theorem negate_hgen (i : I) (r : ℤ) : negate C q (hgen C q i r) = hgen C q i r := by
  by_cases hr : r = 0
  · simp [hr]
  · exact (negateRealisation C q).hom_hgen i hr

/-- The value of `negate` on the Cartan series. -/
theorem negate_phiGen (s : ℤˣ) (i : I) (n : ℤ) : negate C q (phiGen C q s i n) = phiGen C q s i n :=
  ((negateRealisation C q).hom_phiGen s i n).trans (realPhi_gen s i n)

/-- The value of Chari's automorphism on the currents. -/
theorem chari_xgen (s : ℤˣ) (i : I) (r : ℤ) :
    chari C q (xgen C q s i r) = -xgen C q (-s) i (-r) := by
  rw [chari, AlgHom.comp_apply, flip_xgen]
  exact (negateRealisation C q).hom_xgen _ _ _

/-- The value of Chari's automorphism on the Cartan modes. -/
theorem chari_hgen (i : I) (r : ℤ) : chari C q (hgen C q i r) = -hgen C q i (-r) := by
  rw [chari, AlgHom.comp_apply, flip_hgen, map_neg, negate_hgen]

/-- The value of Chari's automorphism on the Cartan series. -/
theorem chari_phiGen (s : ℤˣ) (i : I) (n : ℤ) :
    chari C q (phiGen C q s i n) = phiGen C q (-s) i (-n) := by
  rw [chari, AlgHom.comp_apply, flip_phiGen, negate_phiGen]

/-- Chari's automorphism inverts the `k_i`. -/
theorem chari_kgen (i : I) :
    chari C q (kgen C q i : QuantumLoop C q) =
      (((kgen C q i)⁻¹ : (QuantumLoop C q)ˣ) : QuantumLoop C q) := by
  have h := chari_phiGen (C := C) (q := q) 1 i 0
  simpa [phiGen_zero] using h

/-- Chari's automorphism is an involution. -/
theorem chari_chari (u : QuantumLoop C q) : chari C q (chari C q u) = u := by
  refine AlgHom.congr_fun (algHom_ext (f := (chari C q).comp (chari C q)) (g := AlgHom.id ℂ _)
    (fun s i r => by simp [chari_xgen]) (fun i r => by simp [chari_hgen]) fun i => ?_) u
  have h := chari_phiGen (C := C) (q := q) (-1) i 0
  simp only [phiGen_zero, Units.val_neg, Units.val_one, zpow_neg_one, neg_neg, zpow_one,
    neg_zero] at h
  rw [AlgHom.comp_apply, chari_kgen, h]
  rfl

end QuantumGroup.QuantumAffine.Loop
