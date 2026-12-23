/-
Automorphisms of the quantum loop algebra.
-/
import Canon.Lemmas.QuantumAffine.Borel.Symmetries
import Canon.Lemmas.QuantumAffine.Transfer.LoopGenerators

/-!
# Automorphisms of the quantum loop algebra

* `QuantumAffine.Loop.shift n`: `x^±_{i,r} ↦ x^±_{i,r ± n i}`, fixing the `h_{i,r}` and `k_i`.
* `QuantumAffine.Loop.scale a`: the twist by the spectral parameter `a`, the multiplication of
  the modes `r` by `a^r`.
* `QuantumAffine.Loop.flip`: `x^±_{i,r} ↦ x^∓_{i,-r}`, `h_{i,r} ↦ -h_{i,-r}`, `k_i ↦ k_i⁻¹`, an
  involution.
-/

namespace QuantumGroup.QuantumAffine.Loop

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

variable {C q} in
/-- Scaling the modes by powers of `a` scales the exponential coefficients. -/
theorem expCoeff_scale {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (f : ℕ → A) (n : ℕ) :
    expCoeff (fun m => c ^ m • f m) n = c ^ n • expCoeff f n := by
  unfold expCoeff
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_comm]
  refine congrArg _ ?_
  clear ‹l ∈ _›
  induction l generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs with h <;> simp [h]
  | succ l ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ih p.1, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Finset.mem_antidiagonal.1 hp]
    split_ifs
    · simp
    · rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add, add_comm]

/-- The map of the quantum loop algebra from a map of the quantum affine algebra at `c = 1`. -/
noncomputable def descend {A : Type*} [Ring A] [Algebra ℂ A] (π : QuantumAffine C q →ₐ[ℂ] A)
    (hπ : π (cHalf C q 1) = 1) : QuantumLoop C q →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ ⟨π, by rintro _ _ ⟨rfl, rfl⟩; rw [hπ, map_one]⟩

variable {C q} in
/-- The descended map on images. -/
theorem descend_toLoop {A : Type*} [Ring A] [Algebra ℂ A] (π : QuantumAffine C q →ₐ[ℂ] A)
    (hπ : π (cHalf C q 1) = 1) (u : QuantumAffine C q) :
    descend C q π hπ (toLoop C q u) = π u :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

variable {C q} in
/-- **The universal property of the quantum loop algebra**: an algebra map from the quantum affine
algebra factors through the quotient map exactly when it takes `c^{1/2}` to `1`, and then in one
way. -/
theorem existsUnique_comp_toLoop_iff {A : Type*} [Ring A] [Algebra ℂ A]
    (f : QuantumAffine C q →ₐ[ℂ] A) :
    (∃! g : QuantumLoop C q →ₐ[ℂ] A, g.comp (toLoop C q) = f) ↔ f (cHalf C q 1) = 1 := by
  refine ⟨fun ⟨g, hg, _⟩ => ?_, fun h => ?_⟩
  · rw [← hg, AlgHom.comp_apply, toLoop_cHalf, map_one]
  · have hd : (descend C q f h).comp (toLoop C q) = f := AlgHom.ext (descend_toLoop f h)
    exact ⟨_, hd, fun g hg => (AlgHom.cancel_right toLoop_surjective).1 (hg.trans hd.symm)⟩

/-- The automorphism `x^±_{i,r} ↦ x^±_{i,r ± n i}`. -/
noncomputable def shift (n : I → ℤ) : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q :=
  descend C q (shiftHom toLoop_cHalf n) (shiftHom_cHalf toLoop_cHalf n 1)

/-- The automorphism that exchanges `x^±_{i,r}` with `x^∓_{i,-r}`. -/
noncomputable def flip : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q :=
  descend C q (swapHom toLoop_cHalf) (swapHom_cHalf toLoop_cHalf 1)

/-- The realisation of the scaling by `a`. -/
noncomputable def scaleRealisation (a : ℂˣ) : Realisation C q (QuantumLoop C q) where
  x s i r := ((a ^ r : ℂˣ) : ℂ) • xgen C q s i r
  h i r := ((a ^ r : ℂˣ) : ℂ) • hgen C q i r
  k := kgen C q
  k_comm := kgen_comm
  k_h i j r _ := (kgen_comm_hgen i j r).smul_right _
  h_h i j r t _ _ := ((hgen_comm i j r t).smul_right _).smul_left _
  k_x s i j r := by
    rw [mul_smul_comm, kgen_mul_xgen, smul_mul_assoc, smul_comm]
  h_x s i j r l _ := by
    rw [smul_mul_smul, smul_mul_smul, mul_comm ((a ^ l : ℂˣ) : ℂ), ← smul_sub,
      hgen_commutator_xgen, smul_smul, smul_smul, ← Units.val_mul, ← zpow_add, mul_comm]
  exchange s i j r l := by
    have h := congrArg (fun z => ((a ^ (r + 1 + l) : ℂˣ) : ℂ) • z)
      (xgen_exchange (C := C) (q := q) s i j r l)
    simp only [smul_sub, smul_smul] at h
    simp only [smul_mul_smul, smul_smul, ← Units.val_mul, ← zpow_add]
    rw [show r + (l + 1) = r + 1 + l by ring, show l + (r + 1) = r + 1 + l by ring,
      show l + 1 + r = r + 1 + l by ring]
    simp only [← Units.val_mul] at h ⊢
    rw [mul_comm (qPow C q i ^ _) (a ^ _)]
    exact h
  commutator i r l := by
    have hphi : ∀ (s : ℤˣ) (m : ℤ),
        realPhi C q (kgen C q) (fun j t => ((a ^ t : ℂˣ) : ℂ) • hgen C q j t) s i m =
          ((a ^ m : ℂˣ) : ℂ) • phiGen C q s i m := by
      intro s m
      rw [← realPhi_gen]
      unfold realPhi
      split_ifs with hm
      · rw [← mul_smul_comm]
        refine congrArg _ ?_
        have key : ((a ^ m : ℂˣ) : ℂ) = ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ ((s : ℤ) * m).toNat := by
          have hms : (s : ℤ) * ((s : ℤ) * m) = m := by
            rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
          rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg hm,
            hms]
        rw [key, ← expCoeff_scale]
        congr 1
        funext t
        rw [smul_comm, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
      · simp
    rw [hphi, hphi, ← smul_sub, smul_comm, smul_mul_smul, smul_mul_smul,
      mul_comm ((a ^ l : ℂˣ) : ℂ), ← smul_sub, ← Units.val_mul, ← zpow_add, xgen_commutator]
  commute_of_ne i j r l hij := ((xgen_commute_of_ne hij _ _).smul_right _).smul_left _
  serre s i j r l hij := by
    rw [show serreExpr C q (fun i' r' => ((a ^ r' : ℂˣ) : ℂ) • xgen C q s i' r')
      i j r l = ((a ^ (l + ∑ p, r p) : ℂˣ) : ℂ) • serreExpr C q (xgen C q s) i j r l from ?_,
      serreExpr_xgen (C := C) (q := q) s hij r l, smul_zero]
    unfold serreExpr
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun t _ => ?_
    rw [smul_comm]
    refine congrArg _ ?_
    have hprod : ∀ L : List (Fin (C.serreExp i j)),
        (L.map fun p => ((a ^ r (π p) : ℂˣ) : ℂ) • xgen C q s i (r (π p))).prod =
        ((a ^ (L.map fun p => r (π p)).sum : ℂˣ) : ℂ) •
          (L.map fun p => xgen C q s i (r (π p))).prod := by
      intro L
      induction L with
      | nil => simp
      | cons p L ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, List.map_cons,
          List.prod_cons, ih, smul_mul_smul, ← Units.val_mul, ← zpow_add]
    simp only [List.ofFn_eq_map, ← List.map_take, ← List.map_drop, hprod, smul_mul_smul,
      ← Units.val_mul, ← zpow_add]
    congr 3
    have hsum : ((List.finRange (C.serreExp i j)).take t).map (fun p => r (π p)) ++
        ((List.finRange (C.serreExp i j)).drop t).map (fun p => r (π p)) =
        (List.finRange (C.serreExp i j)).map (fun p => r (π p)) := by
      rw [← List.map_append, List.take_append_drop]
    have hs := congrArg List.sum hsum
    rw [List.sum_append, ← List.ofFn_eq_map, List.sum_ofFn, Equiv.sum_comp π r] at hs
    linarith

/-- The twist `x^±_{i,r} ↦ a^r x^±_{i,r}`, `h_{i,r} ↦ a^r h_{i,r}` by a spectral parameter. -/
noncomputable def scale (a : ℂˣ) : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q :=
  (scaleRealisation C q a).hom

variable {C q}

/-- The value of `scale` on the currents. -/
@[simp]
theorem scale_xgen (a : ℂˣ) (s : ℤˣ) (i : I) (r : ℤ) :
    scale C q a (xgen C q s i r) = ((a ^ r : ℂˣ) : ℂ) • xgen C q s i r :=
  (scaleRealisation C q a).hom_xgen s i r

/-- The value of `scale` on the Cartan modes. -/
@[simp]
theorem scale_hgen (a : ℂˣ) (i : I) (r : ℤ) :
    scale C q a (hgen C q i r) = ((a ^ r : ℂˣ) : ℂ) • hgen C q i r := by
  by_cases hr : r = 0
  · simp [hr]
  · exact (scaleRealisation C q a).hom_hgen i hr

/-- The value of `scale` on the `k_i`. -/
@[simp]
theorem scale_kgen (a : ℂˣ) (i : I) :
    scale C q a (kgen C q i : QuantumLoop C q) = (kgen C q i : QuantumLoop C q) :=
  (scaleRealisation C q a).hom_kgen i

/-- The value of `shift` on the currents. -/
@[simp]
theorem shift_xgen (n : I → ℤ) (s : ℤˣ) (i : I) (r : ℤ) :
    shift C q n (xgen C q s i r) = xgen C q s i (r + (s : ℤ) * n i) :=
  (descend_toLoop _ _ _).trans (shiftHom_x toLoop_cHalf n s i r)

/-- The value of `shift` on the Cartan modes. -/
@[simp]
theorem shift_hgen (n : I → ℤ) (i : I) (r : ℤ) : shift C q n (hgen C q i r) = hgen C q i r := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [hgen_of_ne i hr, shift, descend_toLoop]
    simp [shiftHom, QuantumAffine.h, freeH, shiftGen]

/-- The value of `shift` on the `k_i`. -/
@[simp]
theorem shift_kgen (n : I → ℤ) (i : I) :
    shift C q n (kgen C q i : QuantumLoop C q) = (kgen C q i : QuantumLoop C q) := by
  rw [kgen, kImage_val, shift, descend_toLoop, shiftHom_k]

/-- The value of `flip` on the currents. -/
@[simp]
theorem flip_xgen (s : ℤˣ) (i : I) (r : ℤ) :
    flip C q (xgen C q s i r) = xgen C q (-s) i (-r) :=
  (descend_toLoop _ _ _).trans (swapHom_x toLoop_cHalf s i r)

/-- The value of `flip` on the Cartan modes. -/
@[simp]
theorem flip_hgen (i : I) (r : ℤ) : flip C q (hgen C q i r) = -hgen C q i (-r) := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [hgen_of_ne i hr, hgen_of_ne i (neg_ne_zero.2 hr), flip, descend_toLoop, swapHom_h]
    rfl

/-- The value of `flip` on the `k_i`. -/
@[simp]
theorem flip_kgen (i : I) :
    flip C q (kgen C q i : QuantumLoop C q) = (((kgen C q i)⁻¹ : (QuantumLoop C q)ˣ) : _) := by
  rw [kgen, kImage_val, flip, descend_toLoop, swapHom_k, kImage_inv_val]

/-- The value of `flip` on the Cartan series. -/
theorem flip_phiGen (s : ℤˣ) (i : I) (n : ℤ) :
    flip C q (phiGen C q s i n) = phiGen C q (-s) i (-n) :=
  (descend_toLoop _ _ _).trans (swapHom_phi toLoop_cHalf s i n)

/-- `flip` is an involution. -/
@[simp]
theorem flip_flip (u : QuantumLoop C q) : flip C q (flip C q u) = u := by
  refine AlgHom.congr_fun (algHom_ext (f := (flip C q).comp (flip C q)) (g := AlgHom.id ℂ _)
    (fun s i r => by simp) (fun i r => by simp) fun i => ?_) u
  rw [AlgHom.comp_apply, flip_kgen, show flip C q (((kgen C q i)⁻¹ : (QuantumLoop C q)ˣ) : _) =
    ((Units.map (flip C q : QuantumLoop C q →* QuantumLoop C q) (kgen C q i))⁻¹ : _) from rfl,
    show Units.map (flip C q : QuantumLoop C q →* QuantumLoop C q) (kgen C q i) =
      (kgen C q i)⁻¹ from Units.ext (flip_kgen i), inv_inv]
  rfl

end QuantumGroup.QuantumAffine.Loop
