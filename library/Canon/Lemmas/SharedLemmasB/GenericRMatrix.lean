/-
The braiding of a quantum group at a generic parameter is not that of a universal R-matrix in the
tensor square of the quantum group.
-/
import Canon.Lemmas.Export.Invariant.LegSubalgebra
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.QuantumGroup.VermaLift
import Canon.QuantumGroup.RMatrixBraiding
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# No universal R-matrix at a generic parameter

The library has two braidings made from an R-matrix. `Hopf.FDRep.rMatrixBraiding` starts from a
universal R-matrix of a Hopf algebra `A`, an element of `A ⊗ A`. `QuantumGroup.IsRMatrixBraiding`
describes the braiding of modules over a quantum group whose parameter is not a root of unity, where
the R-matrix is an infinite sum. As soon as there is a simple root the two have no case in common:
such a quantum group has no universal R-matrix in its tensor square.

The reason is the element `u = ∑ S(b) a` of a universal R-matrix `R = ∑ a ⊗ b`. It lies in a
subalgebra of finite dimension, so a polynomial kills it, and `u x = S²(x) u`. On the layers of a
Verma module it acts by the scalars `q ^ (-2 d n) r` for all `n`, with `r` not zero: too many for
the roots of a polynomial.

* `SharedLemmasB.GenericRMatrix.isIntegral_drinfeldElement`: `u` is integral over the field, for every
  Hopf algebra.
* `SharedLemmasB.GenericRMatrix.not_isUniversalRMatrix`: a quantum group whose parameter is not a root
  of unity has no universal R-matrix.
* `SharedLemmasB.GenericRMatrix.not_isUniversalRMatrix_of_isRMatrixBraiding`: where one notion applies
  the other does not.
-/

noncomputable section

open TensorProduct HopfAlgebra QuantumGroup

namespace SharedLemmasB.GenericRMatrix

section General

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}

open Export.HopfLegs in
/-- The element `∑ S(b) a` of a universal R-matrix `∑ a ⊗ b` is integral over the field. -/
theorem isIntegral_drinfeldElement (hR : Hopf.IsUniversalRMatrix k R) :
    IsIntegral k (Hopf.drinfeldElement k R) := by
  obtain ⟨h1, h1'⟩ := one_mem_legs hR
  have hle := sndLegs_mul_fstLegs_le hR
  have hmul : fstLegs R * sndLegs R * (fstLegs R * sndLegs R) ≤ fstLegs R * sndLegs R :=
    calc fstLegs R * sndLegs R * (fstLegs R * sndLegs R)
        = fstLegs R * (sndLegs R * fstLegs R) * sndLegs R := by simp only [mul_assoc]
      _ ≤ fstLegs R * (fstLegs R * sndLegs R) * sndLegs R :=
        mul_le_mul_left (mul_le_mul_right hle _) _
      _ = fstLegs R * fstLegs R * (sndLegs R * sndLegs R) := by simp only [mul_assoc]
      _ ≤ fstLegs R * sndLegs R :=
        mul_le_mul' (Submodule.mul_le.2 fun _ hx _ hy => mul_mem_fstLegs hR hx hy)
          (Submodule.mul_le.2 fun _ hx _ hy => mul_mem_sndLegs hR hx hy)
  have hone : (1 : H) ∈ fstLegs R * sndLegs R := by simpa using Submodule.mul_mem_mul h1 h1'
  refine IsIntegral.of_mem_of_fg ((fstLegs R * sndLegs R).toSubalgebra hone
    fun x y hx hy => hmul (Submodule.mul_mem_mul hx hy)) ?_ _ ?_
  · rw [Submodule.toSubalgebra_toSubmodule]
    exact (fg_fstLegs R).mul (fg_sndLegs R)
  · obtain ⟨m, a, b, ha, hb, hs⟩ := exists_sum_legs R
    have he : Hopf.drinfeldElement k R = ∑ j, antipode k (b j) * a j := by
      rw [hs]
      simp only [Hopf.drinfeldElement, map_sum, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
        LinearMap.mul'_apply]
    rw [Submodule.mem_toSubalgebra, he]
    exact Submodule.sum_mem _ fun j _ => hle (Submodule.mul_mem_mul
      ((map_antipode_legs hR).2.le ⟨b j, hb j, rfl⟩) (ha j))

/-- A linear form on a module that an element scales by `r` is scaled by `p r` by a polynomial `p`
in the element. -/
theorem apply_aeval_smul {M : Type*} [AddCommGroup M] [Module k M] [Module H M]
    [IsScalarTower k H M] {φ : M →ₗ[k] k} {u : H} {r : k} (h : ∀ m, φ (u • m) = r * φ m)
    (p : Polynomial k) (m : M) : φ (Polynomial.aeval u p • m) = p.eval r * φ m := by
  induction p using Polynomial.induction_on generalizing m with
  | C a => simp
  | add p q hp hq => simp only [map_add, add_smul, hp, hq, Polynomial.eval_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, mul_smul, ih, h,
      Polynomial.eval_mul_X, mul_assoc]

end General

section Quantum

variable {I Λ k : Type*} [AddCommGroup Λ] [Field k] {C : CartanDatum I} {q : kˣ}
  {L : LatticeDatum C Λ} {wt : Λ →+ ℤ} {X : Uq k q L ⊗[k] Uq k q L}

/-- The coefficient of the canonical generator vanishes on every vector `F_j m`. -/
theorem vacFun_F_smul (j : I) (m : VermaModuleB q L wt) :
    vacFun q L wt (Uq.F k q L j • m) = 0 := by
  have hm : m ∈ Submodule.span k (Set.range fun w : List I =>
      (w.map (Uq.F k q L)).prod • vermaVac q L wt) := by
    rw [VermaModuleB.span_prod_F_smul_vermaVac]
    trivial
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    have h := VermaModuleB.vacFun_prod_F_smul_vermaVac q L wt j w
    rwa [List.map_cons, List.prod_cons, mul_smul] at h
  | zero => rw [smul_zero, map_zero]
  | add x y _ _ hx hy => rw [smul_add, map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_comm, map_smul, hx, smul_zero]

/-- The element `u = ∑ S(b) a` of a universal R-matrix acts on the line of the canonical generator,
as a quotient of the Verma module, by a scalar. -/
theorem vacFun_drinfeldElement_smul (hX : Hopf.IsUniversalRMatrix k X)
    (m : VermaModuleB q L wt) :
    vacFun q L wt (Hopf.drinfeldElement k X • m) =
      vacFun q L wt (Hopf.drinfeldElement k X • vermaVac q L wt) * vacFun q L wt m := by
  have hm : m ∈ Submodule.span k (Set.range fun w : List I =>
      (w.map (Uq.F k q L)).prod • vermaVac q L wt) := by
    rw [VermaModuleB.span_prod_F_smul_vermaVac]
    trivial
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    cases w with
    | nil => simp [vacFun_vermaVac]
    | cons j w =>
      simp only [List.map_cons, List.prod_cons, mul_smul]
      rw [vacFun_F_smul, mul_zero, ← mul_smul, ← hX.antipode_antipode_mul_drinfeldElement,
        Uq.antipode_antipode_F, smul_mul_assoc, smul_assoc, map_smul, mul_smul, vacFun_F_smul,
        smul_zero]
  | zero => rw [smul_zero, map_zero, mul_zero]
  | add x y _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
  | smul c x _ hx =>
    rw [smul_comm, LinearMap.map_smul, hx, LinearMap.map_smul _ c x, smul_eq_mul, smul_eq_mul,
      mul_left_comm]

/-- The coefficient of the canonical generator in `E_i ^ n u m` is `q ^ (-2 d_i n)` times that in
`u E_i ^ n m`. -/
theorem vacFun_E_pow_smul (hX : Hopf.IsUniversalRMatrix k X) (i : I) (n : ℕ)
    (m : VermaModuleB q L wt) :
    vacFun q L wt (Uq.E k q L i ^ n • Hopf.drinfeldElement k X • m) =
      ((q ^ (-(2 * (C.d i : ℤ))) : kˣ) : k) ^ n *
        vacFun q L wt (Hopf.drinfeldElement k X • vermaVac q L wt) *
          vacFun q L wt (Uq.E k q L i ^ n • m) := by
  have h1 : Uq.E k q L i * Hopf.drinfeldElement k X =
      ((q ^ (-(2 * (C.d i : ℤ))) : kˣ) : k) • (Hopf.drinfeldElement k X * Uq.E k q L i) := by
    rw [← hX.antipode_antipode_mul_drinfeldElement, Uq.antipode_antipode_E, smul_mul_assoc,
      smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have h2 : ∀ m : VermaModuleB q L wt, Uq.E k q L i ^ n • Hopf.drinfeldElement k X • m =
      ((q ^ (-(2 * (C.d i : ℤ))) : kˣ) : k) ^ n •
        Hopf.drinfeldElement k X • Uq.E k q L i ^ n • m := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro m
      rw [pow_succ (Uq.E k q L i), mul_smul, ← mul_smul (Uq.E k q L i), h1, smul_assoc, smul_comm,
        mul_smul (Hopf.drinfeldElement k X), ih, smul_smul, ← pow_succ', mul_smul]
  rw [h2, LinearMap.map_smul, vacFun_drinfeldElement_smul hX, smul_eq_mul, mul_assoc]

/-- In a Verma module with `K_i` of weight `-2` at the canonical generator, `E_i ^ n F_i ^ n` is
a nonzero multiple of the identity on the canonical generator. -/
theorem vacFun_E_pow_F_pow_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hwt : wt (L.root i) = (C.d i : ℤ) * (-2)) (n : ℕ) :
    vacFun q L wt (Uq.E k q L i ^ n • Uq.F k q L i ^ n • vermaVac q L wt) ≠ 0 := by
  induction n with
  | zero => simp [vacFun_vermaVac]
  | succ n ih =>
    rw [pow_succ (Uq.E k q L i), mul_smul, Uq.E_smul_F_pow_succ_smul (K_smul_vermaVac q L wt)
      (E_smul_vermaVac q L wt i) (val_pow_sub_inv_ne_zero hq (C.d_pos i)) hwt, smul_comm,
      LinearMap.map_smul, smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero (qInt_pow_ne_zero hq (C.d_pos i) (by omega))
      (qInt_pow_ne_zero hq (C.d_pos i) (by omega))) ih

/-- A quantum group with a simple root whose parameter is not a root of unity has no universal
R-matrix in its tensor square. -/
theorem not_isUniversalRMatrix [Nonempty I] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (X : Uq k q L ⊗[k] Uq k q L) : ¬ Hopf.IsUniversalRMatrix k X := by
  intro hX
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨p, hp, hpu⟩ := isIntegral_drinfeldElement hX
  set wt : Λ →+ ℤ := -L.pairing i with hwt
  have hi : wt (L.root i) = (C.d i : ℤ) * (-2) := by
    rw [hwt, AddMonoidHom.neg_apply, Uq.pairing_root_self]
    ring
  set r := vacFun q L wt (Hopf.drinfeldElement k X • vermaVac q L wt) with hr
  have hr0 : r ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := hX.isUnit_drinfeldElement
    have h := vacFun_drinfeldElement_smul (wt := wt) hX
      (((u⁻¹ : (Uq k q L)ˣ) : Uq k q L) • vermaVac q L wt)
    rw [← hr, h0, zero_mul, ← hu, ← mul_smul, Units.mul_inv, one_smul, vacFun_vermaVac] at h
    exact one_ne_zero h
  refine hp.ne_zero (Polynomial.eq_zero_of_infinite_isRoot p
    (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((q ^ (-(2 * (C.d i : ℤ))) : kˣ) : k) ^ n * r) (fun m n hmn => ?_)
      fun n => ?_))
  · have h := mul_right_cancel₀ hr0 hmn
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul] at h
    have h2 := val_zpow_injective hq h
    have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
    exact_mod_cast mul_left_cancel₀ (neg_ne_zero.2 (mul_ne_zero two_ne_zero hd)) h2
  · have h := apply_aeval_smul (k := k) (H := Uq k q L)
      (φ := vacFun q L wt ∘ₗ Algebra.lsmul k k (VermaModuleB q L wt) (Uq.E k q L i ^ n))
      (vacFun_E_pow_smul hX i n) p (Uq.F k q L i ^ n • vermaVac q L wt)
    rw [Polynomial.aeval_def, hpu, zero_smul, map_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_right (vacFun_E_pow_F_pow_ne_zero hq i hi n)

/-- Where the braiding of two modules over a quantum group is described by
`QuantumGroup.IsRMatrixBraiding`, the quantum group has no universal R-matrix in its tensor square,
so `Hopf.FDRep.rMatrixBraiding` does not apply to it. -/
theorem not_isUniversalRMatrix_of_isRMatrixBraiding {ι V W : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {C : CartanDatum ι} {s : kˣ} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
    [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
    {c : V ⊗[k] W →ₗ[k] W ⊗[k] V} (hc : IsRMatrixBraiding C s c)
    (X : Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C)) : ¬ Hopf.IsUniversalRMatrix k X := by
  refine not_isUniversalRMatrix (fun n hn h => ?_) X
  rw [← zpow_natCast, ← zpow_mul, ← zpow_zero s] at h
  exact mul_ne_zero hc.1 (Int.natCast_ne_zero.2 hn)
    (val_zpow_injective hc.2.1 (congrArg Units.val h))

end Quantum

end SharedLemmasB.GenericRMatrix

end
