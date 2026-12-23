import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.DoubleIntegral
import Canon.Lemmas.Hopf.DoubleInvolutory
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.StatementNotions.DGGPR.HeisenbergIdentities
import Canon.Lemmas.StatementNotions.DGGPR.TruncatedHeisenberg

/-!
# The double of the truncated Heisenberg group

The Drinfeld double of the functions on the first Frobenius kernel of the Heisenberg group in
characteristic `2` is a factorizable ribbon Hopf algebra with the Drinfeld element `u` as ribbon
element.  Its element `w = u² - 1` is not zero and meets the monodromy in the two ways that keep
the torus representation from being isomorphic to its contragredient.

## Main results

* `StatementNotions.DGGPR.heisenbergDouble_facts`.
-/

open TensorProduct Hopf

noncomputable section

namespace StatementNotions.DGGPR

variable (k : Type) [Field k] [CharP k 2]

open HeisenbergFun

/-- The antipode of the functions squares to the identity. -/
theorem antipode_antipode_heisenbergFun (h : HeisenbergFun k) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k h) = h := by
  have e : (antipodeHom k).comp (antipodeHom k) = AlgHom.id k (HeisenbergFun k) := by
    obtain ⟨sa, sb, sc⟩ := antipodeHom_gens k
    refine algHom_ext_gens k ?_ ?_ ?_ <;>
      simp [sa, sb, sc, add_assoc, add_self_eq_zero' (k := k)]
  exact DFunLike.congr_fun e h

/-- The inverse antipode of the functions is the antipode. -/
theorem antipodeInv_heisenbergFun (h : HeisenbergFun k) :
    DrinfeldDouble.antipodeInv k (HeisenbergFun k) h = HopfAlgebra.antipode k h := by
  conv_lhs => rw [← antipode_antipode_heisenbergFun k h]
  exact DrinfeldDouble.antipodeInv_antipode k (HeisenbergFun k) _

/-- The functions seen in the double. -/
abbrev dR (h : HeisenbergFun k) : DrinfeldDouble k (HeisenbergFun k) :=
  DrinfeldDouble.inr k (HeisenbergFun k) h

/-- The forms seen in the double. -/
abbrev dL (f : Hopf.Dual k (HeisenbergFun k)) : DrinfeldDouble k (HeisenbergFun k) :=
  DrinfeldDouble.inl k (HeisenbergFun k) f

/-- An element that commutes with the functions and the forms is central. -/
theorem central_of_commute {p : DrinfeldDouble k (HeisenbergFun k)}
    (hr : ∀ h, p * dR k h = dR k h * p) (hl : ∀ f, p * dL k f = dL k f * p)
    (x : DrinfeldDouble k (HeisenbergFun k)) : p * x = x * p := by
  refine LinearMap.congr_fun (show LinearMap.mulLeft k p = LinearMap.mulRight k p from
    TensorProduct.ext' fun f h => ?_) x
  refine Eq.trans ?_ (congrArg (· * p) (DrinfeldDouble.inl_mul_inr k (HeisenbergFun k) f h))
  refine (congrArg (p * ·) (DrinfeldDouble.inl_mul_inr k (HeisenbergFun k) f h)).symm.trans ?_
  change p * (dL k f * dR k h) = dL k f * dR k h * p
  rw [← mul_assoc, hl, mul_assoc, hr, ← mul_assoc]

/-- The functions commute among themselves in the double. -/
theorem dR_comm (g h : HeisenbergFun k) : dR k g * dR k h = dR k h * dR k g := by
  rw [DrinfeldDouble.inr_mul_inr, DrinfeldDouble.inr_mul_inr, mul_comm]

/-- The translate of a form by a function. -/
theorem translate_one (a : HeisenbergFun k) (f : Hopf.Dual k (HeisenbergFun k)) :
    translate k 1 a f = translate k a 1 f :=
  Hopf.Dual.ext fun y => by simp [mul_comm]

/-- A primitive function commutes with every form in the double. -/
theorem primitive_comm_dL {g : HeisenbergFun k}
    (hg : Coalgebra.comul (R := k) g = g ⊗ₜ 1 + 1 ⊗ₜ g) (f : Hopf.Dual k (HeisenbergFun k)) :
    dR k g * dL k f = dL k f * dR k g := by
  have h := DrinfeldDouble.sum_inr_mul_inl_translate k (HeisenbergFun k) f (h := g)
    (Finset.univ : Finset Bool)
    (fun j => cond j g 1) (fun j => cond j 1 g) (by simp [hg])
  have e : translate k 1 1 f = f := Hopf.Dual.ext fun y => by simp
  simp only [Fintype.sum_bool, cond_true, cond_false, e, DrinfeldDouble.inr_one, one_mul,
    mul_one, translate_one] at h
  exact add_right_cancel (h.trans (add_comm _ _))

/-- The commutation relation of the third coordinate with a form. -/
theorem genC_mul_dL (f : Hopf.Dual k (HeisenbergFun k)) :
    dR k (genC k) * dL k f + dL k f * dR k (genC k) =
      dL k (translate k (genA k) 1 f) * dR k (genB k) +
        dL k (translate k (genB k) 1 f) * dR k (genA k) := by
  obtain ⟨ha, -, hc, -⟩ := comul_gens k
  have h := DrinfeldDouble.sum_inr_mul_inl_translate k (HeisenbergFun k) f (h := genC k)
    (Finset.univ : Finset (Fin 3)) ![genC k, 1, genA k] ![1, genC k, genB k]
    (by simp [Fin.sum_univ_three, hc])
  have e : translate k 1 1 f = f := Hopf.Dual.ext fun y => by simp
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, e, DrinfeldDouble.inr_one, one_mul, mul_one,
    translate_one] at h
  rw [primitive_comm_dL k ha] at h
  have two : ∀ p : DrinfeldDouble k (HeisenbergFun k), p + p = 0 :=
    IsHeisenbergSystem.add_self k
  have h' := congrArg (fun t => t + (dL k f * dR k (genC k) +
    dL k (translate k (genC k) 1 f) + dL k (translate k (genB k) 1 f) * dR k (genA k))) h
  simp only at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · abel_nf
    simp [two_mul, two]
  · abel_nf
    simp [two_mul, two]

/-- Translates of the three forms of degree one by the first two coordinates. -/
theorem translate_coord_facts :
    translate k (genA k) 1 (coord k (1, 0, 0)) = 1 ∧
      translate k (genB k) 1 (coord k (1, 0, 0)) = 0 ∧
    translate k (genA k) 1 (coord k (0, 1, 0)) = 0 ∧
      translate k (genB k) 1 (coord k (0, 1, 0)) = 1 ∧
    translate k (genA k) 1 (coord k (0, 0, 1)) = 0 ∧
      translate k (genB k) 1 (coord k (0, 0, 1)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine dual_ext k fun ⟨a, b, c⟩ => ?_ <;>
    rcases exponent_cases a with rfl | rfl <;> rcases exponent_cases b with rfl | rfl <;>
    rcases exponent_cases c with rfl | rfl <;>
    simp [genA, genB, mon_mul, coord_mon, counit_mon]

/-- A coordinate form on the unit. -/
theorem coord_one (s : HeisenbergIndex) : coord k s 1 = if 0 = s then 1 else 0 := by
  rw [← mon_zero k, coord_mon]

/-- The antipode fixes the forms of degree one. -/
theorem antipode_dL (s : HeisenbergIndex) (hs : s ∈ ({(1, 0, 0), (0, 1, 0), (0, 0, 1)} : Set _)) :
    HopfAlgebra.antipode k (dL k (coord k s)) = dL k (coord k s) := by
  refine (DrinfeldDouble.antipode_inl k (HeisenbergFun k) _).trans (congrArg _ ?_)
  obtain ⟨sa, sb, sc⟩ := antipodeHom_gens k
  refine dual_ext k fun ⟨a, b, c⟩ => ?_
  have e : mon k (a, b, c) = mon k (a, 0, 0) * mon k (0, b, 0) * mon k (0, 0, c) := by
    simp [mon_mul]
  have hv : dualPrecomp k (DrinfeldDouble.antipodeInv k (HeisenbergFun k)) (coord k s)
      (mon k (a, b, c)) = coord k s (antipodeHom k (mon k (a, b, c))) := by
    refine Eq.trans ?_ (congrArg (coord k s) (antipodeInv_heisenbergFun k _))
    simp
  rw [hv, e, map_mul (antipodeHom k), map_mul (antipodeHom k)]
  rcases hs with rfl | rfl | rfl <;> rcases exponent_cases a with rfl | rfl <;>
    rcases exponent_cases b with rfl | rfl <;> rcases exponent_cases c with rfl | rfl <;>
    simp [sa, sb, sc, mon_mul, mul_add, coord_mon, mon_zero_zero_zero, coord_one]

/-- The generators of the double form a Heisenberg system. -/
theorem isHeisenbergSystem_double :
    IsHeisenbergSystem (dR k (genA k)) (dR k (genB k)) (dR k (genC k))
      (dL k (coord k (1, 0, 0))) (dL k (coord k (0, 1, 0))) (dL k (coord k (0, 0, 1))) := by
  obtain ⟨ha, hb, -, -⟩ := comul_gens k
  obtain ⟨xA, xB, yA, yB, zA, zB⟩ := translate_coord_facts k
  have hsq : ∀ s, s ≠ 0 → dR k (mon k s) * dR k (mon k s) = 0 := fun s hs => by
    rw [DrinfeldDouble.inr_mul_inr, mon_mul_self k s hs, map_zero]
  have hsqL : ∀ {f : Hopf.Dual k (HeisenbergFun k)}, f * f = 0 → dL k f * dL k f = 0 := fun hf => by
    rw [DrinfeldDouble.inl_mul_inl, hf, map_zero]
  refine
    { A_comm := central_of_commute k (dR_comm k _) (primitive_comm_dL k ha)
      B_comm := central_of_commute k (dR_comm k _) (primitive_comm_dL k hb)
      Z_comm := central_of_commute k (fun h => ?_) fun f => ?_
      A_sq := hsq _ (by decide)
      B_sq := hsq _ (by decide)
      Z_sq := hsqL (coord_c_mul_self k)
      X_sq := hsqL (coord_a_mul_self k)
      Y_sq := hsqL (coord_b_mul_self k)
      X_Y := ?_
      C_X := ?_
      C_Y := ?_ }
  · let P : HeisenbergFun k → Prop := fun h =>
      dL k (coord k (0, 0, 1)) * dR k h = dR k h * dL k (coord k (0, 0, 1))
    have hA : P (genA k) := (primitive_comm_dL k ha _).symm
    have hB : P (genB k) := (primitive_comm_dL k hb _).symm
    have hC : P (genC k) := by
      have h := genC_mul_dL k (coord k (0, 0, 1))
      simp only [dL, zA, zB, map_zero, zero_mul, add_zero] at h
      exact eq_of_sub_eq_zero (by
        rw [sub_eq_add_neg, ← add_eq_zero_iff_eq_neg.1 (IsHeisenbergSystem.add_self k _), add_comm]
        exact h)
    have hmul : ∀ g g', P g → P g' → P (g * g') := fun g g' h₁ h₂ => by
      change _ * dR k (g * g') = dR k (g * g') * _
      rw [dR, ← DrinfeldDouble.inr_mul_inr, ← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]
    have h1 : P 1 := by
      change _ * dR k 1 = dR k 1 * _
      rw [dR, DrinfeldDouble.inr_one, mul_one, one_mul]
    have hmon : ∀ t, P (mon k t) := by
      intro ⟨a, b, c⟩
      rw [show mon k (a, b, c) = mon k (a, 0, 0) * mon k (0, b, 0) * mon k (0, 0, c) by
        simp [mon_mul]]
      refine hmul _ _ (hmul _ _ ?_ ?_) ?_
      · rcases exponent_cases a with rfl | rfl
        exacts [(mon_zero k).symm ▸ h1, hA]
      · rcases exponent_cases b with rfl | rfl
        exacts [(mon_zero k).symm ▸ h1, hB]
      · rcases exponent_cases c with rfl | rfl
        exacts [(mon_zero k).symm ▸ h1, hC]
    change P h
    rw [← (monBasis k).sum_repr h]
    simp only [P, dR, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, monBasis_apply]
    exact Finset.sum_congr rfl fun t _ => congrArg _ (hmon t)
  · rw [DrinfeldDouble.inl_mul_inl, DrinfeldDouble.inl_mul_inl, coord_c_mul_comm]
  · rw [DrinfeldDouble.inl_mul_inl, DrinfeldDouble.inl_mul_inl, ← map_add, coord_a_mul_b,
      coord_b_mul_a, add_right_comm, IsHeisenbergSystem.add_self k, zero_add]
  · rw [genC_mul_dL, xA, xB]
    simp [DrinfeldDouble.inl_one]
  · rw [genC_mul_dL, yA, yB]
    simp [DrinfeldDouble.inl_one]

/-- The R-matrix of the double as a product of its two factors. -/
theorem rMatrix_eq_mul :
    DrinfeldDouble.rMatrix k (HeisenbergFun k) =
      IsHeisenbergSystem.rFirst k (dR k (genA k)) (dR k (genB k)) (dL k (coord k (1, 0, 0)))
          (dL k (coord k (0, 1, 0))) *
        IsHeisenbergSystem.rSecond k (dR k (genC k)) (dL k (coord k (0, 0, 1))) := by
  rw [DrinfeldDouble.rMatrix_eq_sum k (HeisenbergFun k) (monBasis k)]
  have hs : ∀ F : ZMod 2 →
      DrinfeldDouble k (HeisenbergFun k) ⊗[k] DrinfeldDouble k (HeisenbergFun k),
      ∑ i, F i = F 0 + F 1 := fun F => Fin.sum_univ_two F
  simp only [Fintype.sum_prod_type, hs, monBasis_apply]
  change dR k (mon k 0) ⊗ₜ dL k (coord k 0) + dR k (mon k (0, 0, 1)) ⊗ₜ dL k (coord k (0, 0, 1)) +
    (dR k (mon k (0, 1, 0)) ⊗ₜ dL k (coord k (0, 1, 0)) +
      dR k (mon k (0, 1, 1)) ⊗ₜ dL k (coord k (0, 1, 1))) +
    (dR k (mon k (1, 0, 0)) ⊗ₜ dL k (coord k (1, 0, 0)) +
      dR k (mon k (1, 0, 1)) ⊗ₜ dL k (coord k (1, 0, 1)) +
      (dR k (mon k (1, 1, 0)) ⊗ₜ dL k (coord k (1, 1, 0)) +
        dR k (mon k (1, 1, 1)) ⊗ₜ dL k (coord k (1, 1, 1)))) = _
  rw [← coord_mul_c k 0 1, ← coord_mul_c k 1 0, ← coord_mul_c k 1 1, ← coord_b_mul_a, coord_zero,
    mon_zero]
  have m : ∀ i j : ZMod 2, mon k (i, j, 0) * genC k = mon k (i, j, 1) := fun i j => by
    simp [genC, mon_mul]
  rw [← m 0 1, ← m 1 0, ← m 1 1, show mon k (1, 1, 0) = genA k * genB k by simp [mon_mul]]
  simp only [IsHeisenbergSystem.rFirst, IsHeisenbergSystem.rSecond, mul_add, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, dR, dL, ← DrinfeldDouble.inr_mul_inr,
    ← DrinfeldDouble.inl_mul_inl, DrinfeldDouble.inr_one, DrinfeldDouble.inl_one, one_mul, mul_one]
  abel

/-- **The double of the truncated Heisenberg group.**  The Drinfeld element `u` is a ribbon
element of the factorizable R-matrix, its square is `1 + w` with `w` central, fixed by the antipode,
not zero and of square zero; against traces `(1 ⊗ w) R₂₁ R` is a multiple of `w`, and against a
non-zero right integral `(w ⊗ 1) R₂₁ R` is `w`. -/
theorem heisenbergDouble_facts :
    ∃ (w : DrinfeldDouble k (HeisenbergFun k))
      (μ : (DrinfeldDouble k (HeisenbergFun k) : Type) →ₗ[k] k),
      IsFactorizable k (DrinfeldDouble.rMatrix k (HeisenbergFun k)) ∧
      IsRibbonElement k (DrinfeldDouble.rMatrix k (HeisenbergFun k))
        (drinfeldElement k (DrinfeldDouble.rMatrix k (HeisenbergFun k))) ∧
      (∀ p : DrinfeldDouble k (HeisenbergFun k),
        HopfAlgebra.antipode k (HopfAlgebra.antipode k p) = p) ∧
      drinfeldElement k (DrinfeldDouble.rMatrix k (HeisenbergFun k)) *
          drinfeldElement k (DrinfeldDouble.rMatrix k (HeisenbergFun k)) = 1 + w ∧
      w ≠ 0 ∧ w * w = 0 ∧ HopfAlgebra.antipode k w = w ∧ (∀ p, w * p = p * w) ∧
      μ ≠ 0 ∧ IsRightIntegralOn k μ ∧
      (∀ φ : (DrinfeldDouble k (HeisenbergFun k) : Type) →ₗ[k] k,
        (∀ p q, φ (p * q) = φ (q * p)) →
        TensorProduct.lid k _ (φ.rTensor _ (((1 : DrinfeldDouble k (HeisenbergFun k)) ⊗ₜ[k] w) *
          (TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (HeisenbergFun k)) *
            DrinfeldDouble.rMatrix k (HeisenbergFun k)))) = φ 1 • w) ∧
      TensorProduct.lid k _ (μ.rTensor _ ((w ⊗ₜ[k] (1 : DrinfeldDouble k (HeisenbergFun k))) *
          (TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (HeisenbergFun k)) *
            DrinfeldDouble.rMatrix k (HeisenbergFun k)))) = w := by
  obtain ⟨sa, sb, sc⟩ := antipode_gens k
  have h := isHeisenbergSystem_double k
  have hR := DrinfeldDouble.isUniversalRMatrix_rMatrix k (HeisenbergFun k)
  set A := dR k (genA k)
  set B := dR k (genB k)
  set C := dR k (genC k)
  set X := dL k (coord k (1, 0, 0))
  set Y := dL k (coord k (0, 1, 0))
  set Z := dL k (coord k (0, 0, 1))
  have sR : ∀ g, HopfAlgebra.antipode k (dR k g) = dR k (HopfAlgebra.antipode k g) :=
    DrinfeldDouble.antipode_inr k (HeisenbergFun k)
  have sA : HopfAlgebra.antipode k A = A := (sR _).trans (congrArg _ sa)
  have sB : HopfAlgebra.antipode k B = B := (sR _).trans (congrArg _ sb)
  have sC : HopfAlgebra.antipode k C = C + A * B := by
    refine (sR _).trans ?_
    rw [sc, DrinfeldDouble.inr_mul_inr]
    exact map_add _ _ _
  have sX := antipode_dL k (1, 0, 0) (by simp)
  have sY := antipode_dL k (0, 1, 0) (by simp)
  have sZ := antipode_dL k (0, 0, 1) (by simp)
  have hinv : ∀ p : DrinfeldDouble k (HeisenbergFun k),
      HopfAlgebra.antipode k (HopfAlgebra.antipode k p) = p :=
    DrinfeldDouble.isInvolutory k (HeisenbergFun k) (antipode_antipode_heisenbergFun k)
  have hu : ∀ p, drinfeldElement k (DrinfeldDouble.rMatrix k (HeisenbergFun k)) * p =
      p * drinfeldElement k (DrinfeldDouble.rMatrix k (HeisenbergFun k)) := fun p => by
    have e := hR.antipode_antipode_mul_drinfeldElement p
    rw [hinv] at e
    exact e.symm
  obtain ⟨hS, hsq⟩ := h.drinfeldElement_facts sA sB sC sX sY sZ (rMatrix_eq_mul k) hu
  let μ := DrinfeldDouble.pairingForm k (HeisenbergFun k) ((monBasis k).coord (1, 1, 1))
    (mon k (1, 1, 1))
  have hμ : ∀ f g, μ (dL k f * dR k g) = f (mon k (1, 1, 1)) * (monBasis k).coord (1, 1, 1) g :=
    DrinfeldDouble.pairingForm_inl_mul_inr _ _
  have hAB : A * B = dR k (genA k * genB k) := DrinfeldDouble.inr_mul_inr k _ _ _
  have hw : ∀ f, A * B * Z * dL k f = dL k (coord k (0, 0, 1) * f) * dR k (genA k * genB k) := by
    intro f
    have hc : ∀ p, A * B * p = p * (A * B) := fun p => by
      rw [mul_assoc, h.B_comm, ← mul_assoc, h.A_comm, mul_assoc]
    rw [mul_assoc (A * B), hc, DrinfeldDouble.inl_mul_inl, hAB]
  have hco : ∀ t, (monBasis k).coord (1, 1, 1) (mon k t) = if t = (1, 1, 1) then 1 else 0 :=
    coord_mon k (1, 1, 1)
  have hab : genA k * genB k = mon k (1, 1, 0) := by simp [mon_mul]
  have habc : genA k * genB k * genC k = mon k (1, 1, 1) := by simp [mon_mul]
  have hABC : ∀ f, A * B * Z * dL k f * C =
      dL k (coord k (0, 0, 1) * f) * dR k (mon k (1, 1, 1)) := fun f => by
    rw [hw, mul_assoc, DrinfeldDouble.inr_mul_inr, habc]
  have hone : dL k 1 = 1 := DrinfeldDouble.inl_one k (HeisenbergFun k)
  have hval : ∀ s, μ (A * B * Z * dL k (coord k s) * C) =
      (coord k (0, 0, 1) * coord k s) (mon k (1, 1, 1)) := fun s => by
    rw [hABC, hμ, hco, if_pos rfl, mul_one]
  have hYX : μ (A * B * Z * (Y * X) * C) = 1 := by
    rw [DrinfeldDouble.inl_mul_inl, coord_b_mul_a, hval, coord_c_mul_comm, coord_mul_c, coord_mon,
      if_pos rfl]
  have hX : μ (A * B * Z * X * C) = 0 := by
    rw [hval, coord_c_mul_comm, coord_mul_c, coord_mon, if_neg (by decide)]
  have hY : μ (A * B * Z * Y * C) = 0 := by
    rw [hval, coord_c_mul_comm, coord_mul_c, coord_mon, if_neg (by decide)]
  have h1 : μ (A * B * Z * C) = 0 := by
    have := hval 0
    rw [coord_zero, mul_one, hone, mul_one, coord_mon, if_neg (by decide)] at this
    exact this
  have h0 : ∀ f, μ (A * B * Z * dL k f) = 0 := fun f => by
    rw [hw, hμ, hab, hco, if_neg (by decide), mul_zero]
  refine ⟨A * B * Z, μ, DrinfeldDouble.isFactorizable_rMatrix k (HeisenbergFun k),
    hR.isRibbonElement_drinfeldElement hu hS, hinv, hsq, ?_, ?_, ?_, h.w_comm, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [e, zero_mul, zero_mul, map_zero] at hYX
    exact zero_ne_one hYX
  · obtain ⟨hA, -, -⟩ := h.w_kills
    rw [← mul_assoc, ← mul_assoc, hA, zero_mul, zero_mul]
  · rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, sA, sB, sZ,
      h.Z_comm, h.B_comm]
  · intro e
    rw [e, LinearMap.zero_apply] at hYX
    exact zero_ne_one hYX
  · exact DrinfeldDouble.isRightIntegralOn_pairingForm (isRightIntegralOn_top k)
      (isLeftIntegral_top k)
  · intro φ hφ
    simp only [rMatrix_eq_mul k]
    exact h.lid_rTensor_snd φ hφ
  · simp only [rMatrix_eq_mul k]
    refine h.lid_rTensor_fst μ ?_ h1 hX hY hYX
    rintro P (rfl | rfl | rfl | rfl)
    exacts [hone ▸ h0 1, h0 _, h0 _, by rw [DrinfeldDouble.inl_mul_inl]; exact h0 _]

end StatementNotions.DGGPR
