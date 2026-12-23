import Canon.Lemmas.Soergel.TwistedTensor
import Canon.Soergel.HochschildTotal
import Canon.Soergel.TwistedAction

/-!
# The operators of a twisted action on Hochschild cohomology

The left and the right action of a variable agree on Hochschild cohomology, and so a twisted
action gives operators satisfying the relations `Soergel.IsTwistedAction` with the same family
of variables on both sides.

## Main definitions

* `Soergel.TwistedAction.hochschildX`, `hochschildXi`, `hochschildU`: the operators.
* `Soergel.TwistedAction.hochschildClass`: the homotopy `u k` corrected for one cycle.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (S : Finset (Fin n))

theorem koszulSign_sq_eq_one (I : Finset (Fin n)) (i : Fin n) :
    koszulSign I i * koszulSign I i = 1 := by
  rw [koszulSign, ← mul_pow]
  norm_num

/-- The contraction with a variable of `S`. -/
def contractVar (i : Fin n) : Module.End k (M.KoszulCochains S) :=
  LinearMap.pi fun I =>
    if h : i ∈ S ∧ i ∉ I.1 then
      koszulSign (insert i I.1) i •
        LinearMap.proj ⟨insert i I.1, Finset.insert_subset h.1 I.2⟩
    else 0

theorem contractVar_apply (i : Fin n) (φ : M.KoszulCochains S)
    (I : {I : Finset (Fin n) // I ⊆ S}) :
    M.contractVar S i φ I = if h : i ∈ S ∧ i ∉ I.1 then
      koszulSign (insert i I.1) i • φ ⟨insert i I.1, Finset.insert_subset h.1 I.2⟩ else 0 := by
  rw [contractVar, LinearMap.pi_apply]
  split <;> rfl

theorem commute_componentwise_contract (f : Module.End k M.carrier) (i : Fin n) :
    Commute (M.componentwise S f) (M.contractVar S i) := by
  refine LinearMap.ext fun φ => funext fun I => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, componentwise_apply, contractVar_apply,
    contractVar_apply]
  split
  · rw [map_zsmul]
    rfl
  · exact map_zero f

theorem wedge_contract_add {i : Fin n} (hi : i ∈ S) (j : Fin n) :
    M.exteriorMul S j * M.contractVar S i + M.contractVar S i * M.exteriorMul S j = if i = j then 1 else 0 := by
  refine LinearMap.ext fun φ => funext fun I => ?_
  have hext : ∀ {J J' : {I : Finset (Fin n) // I ⊆ S}}, J.1 = J'.1 → φ J = φ J' :=
    fun h => congrArg φ (Subtype.ext h)
  simp only [LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, exteriorMul_apply, contractVar_apply,
    hi, true_and]
  rcases eq_or_ne i j with rfl | hne
  · rw [if_pos rfl]
    by_cases hI : i ∈ I.1
    · rw [if_pos hI, dif_pos (Finset.notMem_erase i _), dif_neg (not_not.mpr hI), add_zero,
        smul_smul, Module.End.one_apply]
      simp only [Finset.insert_erase hI, koszulSign_sq_eq_one, one_smul]
    · rw [if_neg hI, dif_pos hI, zero_add, if_pos (Finset.mem_insert_self i _), smul_smul,
        koszulSign_sq_eq_one, one_smul, Module.End.one_apply]
      exact hext (Finset.erase_insert hI)
  · rw [if_neg hne, LinearMap.zero_apply, Pi.zero_apply]
    by_cases hI : i ∈ I.1
    · simp [hI, hne]
    by_cases hj : j ∈ I.1
    · have hJ : ∀ p q, φ ⟨insert i (I.1.erase j), p⟩ = φ ⟨(insert i I.1).erase j, q⟩ :=
        fun p q => hext (Finset.erase_insert_of_ne hne).symm
      rw [if_pos hj, dif_pos (fun h => hI (Finset.mem_of_mem_erase h)), dif_pos hI,
        if_pos (Finset.mem_insert_of_mem hj), smul_smul, smul_smul,
        hJ _ ((Finset.erase_subset _ _).trans (Finset.insert_subset hi I.2)), ← add_smul]
      refine (congrArg (· • _) ?_).trans (zero_smul _ _)
      have h := koszulSign_mul_erase (Finset.mem_insert_self i I.1)
        (Finset.mem_insert_of_mem hj) hne
      rw [Finset.erase_insert hI, Finset.erase_insert_of_ne hne] at h
      linear_combination koszulSign (insert i I.1) i * koszulSign (insert i (I.1.erase j)) i * h -
        koszulSign I.1 j * koszulSign (insert i (I.1.erase j)) i *
          koszulSign_sq_eq_one (insert i I.1) i -
        koszulSign (insert i I.1) i * koszulSign (insert i I.1) j *
          koszulSign_sq_eq_one (insert i (I.1.erase j)) i
    · simp [hI, hj, hne.symm]

theorem theta_mem_biCentralizer (i : Fin n) : M.theta i ∈ M.biCentralizer :=
  ⟨sub_mem (M.xl_mem_leftCentralizer i) (M.xr_mem_leftCentralizer i),
    sub_mem (M.xl_mem_rightCentralizer i) (M.xr_mem_rightCentralizer i)⟩

theorem componentwise_theta {i : Fin n} (hi : i ∈ S) :
    M.componentwise S (M.theta i) =
      M.koszulOn S * M.contractVar S i + M.contractVar S i * M.koszulOn S := by
  rw [koszulOn, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_eq_single i]
  · rw [← mul_assoc (M.contractVar S i), ← (M.commute_componentwise_contract S _ i).eq, mul_assoc,
      mul_assoc, ← mul_add, M.wedge_contract_add S hi, if_pos rfl, mul_one]
  · intro j _ hj
    rw [← mul_assoc (M.contractVar S i), ← (M.commute_componentwise_contract S _ i).eq, mul_assoc,
      mul_assoc, ← mul_add, M.wedge_contract_add S hi, if_neg (Ne.symm hj), mul_zero]
  · exact fun h => absurd hi h

theorem hochschildEnd_mk (f : M.biCentralizer) (v : ↥(LinearMap.ker (M.koszulOn S))) :
    M.hochschildEnd S f (Submodule.Quotient.mk v) = Submodule.Quotient.mk
      ⟨M.componentwise S (f : Module.End k M.carrier) v.1,
        mem_stabilizer_ker (M.commute_componentwise_koszulOn S f.2).eq.symm v.1 v.2⟩ :=
  rfl

theorem hochschildEnd_theta {i : Fin n} (hi : i ∈ S) :
    M.hochschildEnd S ⟨M.theta i, M.theta_mem_biCentralizer i⟩ = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change M.hochschildEnd S _ (Submodule.Quotient.mk v) = 0
  rw [hochschildEnd_mk]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  refine ⟨M.contractVar S i v.1, ?_⟩
  have hv : M.koszulOn S v.1 = 0 := LinearMap.mem_ker.mp v.2
  simp only [Submodule.subtype_apply]
  rw [M.componentwise_theta S hi, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
    hv, map_zero, add_zero]

theorem commute_hochschildEnd_hochschildWedge (f : M.biCentralizer) (i : Fin n) :
    Commute (M.hochschildEnd S f) (M.hochschildWedge S i) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk (Subtype.ext
    (LinearMap.congr_fun (M.commute_componentwise_wedge S (f : Module.End k M.carrier) i).eq v.1)))

theorem sum_theta_eq_zero
    (h : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) :
    ∑ i, M.theta i = 0 := by
  have h1 := h (∑ i, MvPolynomial.X i) fun e => by
    rw [map_sum]
    simp only [MvPolynomial.rename_X]
    exact Equiv.sum_comp e MvPolynomial.X
  refine LinearMap.ext fun m => ?_
  have h2 : lact M (∑ i, MvPolynomial.X i) m - ract M (∑ i, MvPolynomial.X i) m = 0 :=
    sub_eq_zero.mpr (LinearMap.congr_fun h1 m)
  have hl : ∀ i, lact M (MvPolynomial.X i) m = M.xl i m := fun i => by
    rw [← mul_one (MvPolynomial.X i : MvPolynomial (Fin n) k), lact_X_mul, map_one,
      Module.End.one_apply]
  have hr : ∀ i, ract M (MvPolynomial.X i) m = M.xr i m := fun i => by
    rw [← one_mul (MvPolynomial.X i : MvPolynomial (Fin n) k), ract_mul_X, map_one,
      Module.End.one_apply]
  simp only [map_sum, LinearMap.sum_apply, hl, hr, ← Finset.sum_sub_distrib] at h2
  simpa [theta_apply] using h2

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  {N : ℕ∞} (T : TwistedAction M σ N) (S : Finset (Fin n))

theorem d_mem_biCentralizer (M : BimoduleComplex k n) : M.d ∈ M.biCentralizer :=
  ⟨M.d_mem_leftCentralizer, M.d_mem_rightCentralizer⟩

theorem xl_mem_biCentralizer (M : BimoduleComplex k n) (i : Fin n) : M.xl i ∈ M.biCentralizer :=
  ⟨M.xl_mem_leftCentralizer i, M.xl_mem_rightCentralizer i⟩

theorem xr_mem_biCentralizer (M : BimoduleComplex k n) (i : Fin n) : M.xr i ∈ M.biCentralizer :=
  ⟨M.xr_mem_leftCentralizer i, M.xr_mem_rightCentralizer i⟩

theorem xi_mem_biCentralizer (i : Fin n) : T.ξ i ∈ M.biCentralizer :=
  ⟨xi_mem_leftCentralizer T.isTwistedAction i, xi_mem_rightCentralizer T.isTwistedAction i⟩

theorem u_mem_biCentralizer (l : ℕ) : T.u l ∈ M.biCentralizer :=
  ⟨u_mem_leftCentralizer T.isTwistedAction l, u_mem_rightCentralizer T.isTwistedAction l⟩

/-- The left action of a variable on Hochschild cohomology. -/
def hochschildX (M : BimoduleComplex k n) (S : Finset (Fin n)) (i : Fin n) :
    Module.End k (M.HochschildTotal S) :=
  M.hochschildEnd S ⟨M.xl i, xl_mem_biCentralizer M i⟩

/-- The dot-sliding homotopies on Hochschild cohomology. -/
def hochschildXi (i : Fin n) : Module.End k (M.HochschildTotal S) :=
  M.hochschildEnd S ⟨T.ξ i, T.xi_mem_biCentralizer i⟩

/-- The higher homotopies on Hochschild cohomology. -/
def hochschildU (l : ℕ) : Module.End k (M.HochschildTotal S) :=
  M.hochschildEnd S ⟨T.u l, T.u_mem_biCentralizer l⟩

/-- The higher homotopy `u l` plus the correction `Soergel.cycleCorrection` for the base
point `r`, on Hochschild cohomology. -/
def hochschildClass (r : Fin n) (l : ℕ) : Module.End k (M.HochschildTotal S) :=
  T.hochschildU S l + cycleCorrection σ (hochschildX M S) (T.hochschildXi S) r l

/-- When all variables but possibly one are in `S`, the right action of a variable on Hochschild
cohomology is the left one. -/
theorem hochschildEnd_xr {r : Fin n} (hS : Finset.univ.erase r ⊆ S) (T : TwistedAction M σ N)
    (i : Fin n) : M.hochschildEnd S ⟨M.xr i, xr_mem_biCentralizer M i⟩ = hochschildX M S i := by
  have hθ : M.hochschildEnd S ⟨M.theta i, M.theta_mem_biCentralizer i⟩ = 0 := by
    by_cases hi : i ∈ S
    · exact M.hochschildEnd_theta S hi
    · have hir : i = r := by_contra fun h => hi (hS (by simp [h]))
      have h0 : (⟨M.theta i, M.theta_mem_biCentralizer i⟩ : M.biCentralizer) =
          -∑ j ∈ Finset.univ.erase i, ⟨M.theta j, M.theta_mem_biCentralizer j⟩ := by
        refine Subtype.ext ?_
        rw [NegMemClass.coe_neg, AddSubmonoidClass.coe_finsetSum, eq_neg_iff_add_eq_zero,
          Finset.add_sum_erase _ (fun j => M.theta j) (Finset.mem_univ i),
          M.sum_theta_eq_zero T.lact_eq_ract]
      rw [h0, map_neg, map_sum, Finset.sum_eq_zero, neg_zero]
      intro j hj
      exact M.hochschildEnd_theta S (hS (hir ▸ hj))
  have : (⟨M.xr i, xr_mem_biCentralizer M i⟩ : M.biCentralizer) =
      ⟨M.xl i, xl_mem_biCentralizer M i⟩ - ⟨M.theta i, M.theta_mem_biCentralizer i⟩ :=
    Subtype.ext (sub_sub_cancel (M.xl i) (M.xr i)).symm
  rw [this, map_sub, hθ, sub_zero]
  rfl

/-- The relations on Hochschild cohomology. -/
theorem isTwistedAction_hochschild {r : Fin n} (hS : Finset.univ.erase r ⊆ S) :
    IsTwistedAction σ (hochschildX M S) (hochschildX M S) (M.hochschildDifferential S) (T.hochschildXi S)
      (T.hochschildU S) (fun _ => ⊤) N := by
  have h := (IsTwistedAction.of_map (x := fun i => (⟨M.xl i, xl_mem_biCentralizer M i⟩ :
      M.biCentralizer)) (y := fun i => ⟨M.xr i, xr_mem_biCentralizer M i⟩)
    (d := ⟨M.d, d_mem_biCentralizer M⟩) (ξ := fun i => ⟨T.ξ i, T.xi_mem_biCentralizer i⟩)
    (u := fun l => ⟨T.u l, T.u_mem_biCentralizer l⟩)
    M.biCentralizer.val Subtype.val_injective T.isTwistedAction).map (M.hochschildEnd S).toRingHom
  change IsTwistedAction σ (hochschildX M S)
    (fun i => M.hochschildEnd S ⟨M.xr i, xr_mem_biCentralizer M i⟩) (M.hochschildDifferential S)
    (T.hochschildXi S) (T.hochschildU S) (fun _ => ⊤) N at h
  rwa [funext (hochschildEnd_xr S hS T)] at h

theorem commute_hochschildX_hochschildClass {r : Fin n} (hS : Finset.univ.erase r ⊆ S) (i : Fin n)
    (l : ℕ) : Commute (hochschildX M S i) (T.hochschildClass S r l) :=
  ((T.isTwistedAction_hochschild S hS).x_u i l).add_right
    ((T.isTwistedAction_hochschild S hS).commute_x_cycleCorrection i l)

theorem commute_hochschildXi_hochschildClass {r : Fin n} (hS : Finset.univ.erase r ⊆ S)
    (i : Fin n) (l : ℕ) : Commute (T.hochschildXi S i) (T.hochschildClass S r l) :=
  ((T.isTwistedAction_hochschild S hS).u_ξ l i).symm.add_right
    ((T.isTwistedAction_hochschild S hS).commute_ξ_cycleCorrection i l)

end TwistedAction

end Soergel
