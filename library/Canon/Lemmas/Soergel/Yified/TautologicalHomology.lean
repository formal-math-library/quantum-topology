import Canon.Lemmas.Soergel.Yified.HochschildHom
import Canon.Lemmas.Soergel.Yified.NaturalHomotopy
import Canon.Lemmas.Soergel.Yified.Tautological
import Canon.Soergel.YifiedHomology

/-!
# The tautological operators on y-ified homology

For a twisted action whose permutation is a single cycle through `r`, on the y-ified homology all
`x i` act as `x r` and all `y` as one operator, the operators `F l` commute with `x r` and with
one another, their commutator with `y` is `l x_r ^ (l - 1)`, and they have tridegree
`(2 l, 0, -2)`. For `2 ≤ l` they preserve the range of `x r` plus that of `y`.

## Main results

* `Soergel.TwistedAction.xAct_eq_of_sameCycle`.
* `Soergel.TwistedAction.tautologicalHomology_commutator_yAct`.
* `Soergel.TwistedAction.tautologicalHomology_mem_homologyPiece`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace IsTwistedAction

variable {ι A B : Type*} [Fintype ι] [Ring A] [Ring B]

/-- A ring homomorphism carries the correction of a cycle to that of the images. -/
theorem map_cycleCorrection (f : A →+* B) (σ : Equiv.Perm ι) (x ξ : ι → A) (r : ι) (l : ℕ) :
    f (cycleCorrection σ x ξ r l) = cycleCorrection σ (fun i => f (x i)) (fun i => f (ξ i)) r l := by
  simp [cycleCorrection, map_hThree]

end IsTwistedAction

/-- The commutator of `g ∂/∂y + u` with multiplication by the same `y`. -/
theorem coeffDeriv_mul_scalarEnd_add_mul_coeffMulX {k ι V : Type} [CommRing k] [AddCommGroup V]
    [Module k V] (c : ι) (g u : Module.End k V) :
    (coeffDeriv V c * scalarEnd ι g + scalarEnd ι u) * coeffMulX V c =
      scalarEnd ι g + coeffMulX V c * (coeffDeriv V c * scalarEnd ι g + scalarEnd ι u) := by
  classical
  have hc : ∀ f : Module.End k V, Commute (coeffMulX V c) (scalarEnd ι f) :=
    commute_coeffEnd_scalarEnd _
  rw [add_mul, mul_add, mul_assoc, ← (hc _).eq, ← mul_assoc, ← mul_assoc,
    coeffDeriv_mul_coeffMulX, if_pos rfl, add_mul, one_mul, ← (hc _).eq]
  abel

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  (T : TwistedAction M σ)

theorem homologyEnd_mk (P : Subalgebra.centralizer k {T.yifiedDifferential})
    (v : ↥(LinearMap.ker T.yifiedDifferential)) :
    ∃ hv, T.homologyEnd P (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨(P : Module.End k T.YifiedComplex) v.1, hv⟩ :=
  ⟨_, rfl⟩

/-- An operator that is null-homotopic acts by zero. -/
theorem homologyEnd_eq_zero_of_homotopy (P : Subalgebra.centralizer k {T.yifiedDifferential})
    (H : Module.End k T.YifiedComplex)
    (hH : (P : Module.End k T.YifiedComplex) = T.yifiedDifferential * H + H * T.yifiedDifferential) :
    T.homologyEnd P = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  obtain ⟨hv, h⟩ := T.homologyEnd_mk P v
  refine (h.trans ?_)
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨H v.1, ?_⟩
  have := LinearMap.congr_fun hH v.1
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.mem_ker.mp v.2, map_zero,
    add_zero] at this
  exact this.symm

/-- The variables of two strands linked by the permutation act alike. -/
theorem xAct_apply_perm (i : Fin n) : T.xAct (σ i) = T.xAct i := by
  have h := T.isTwistedAction_hochschild Finset.univ (Finset.erase_subset i Finset.univ)
  refine (sub_eq_zero.mp ?_).symm
  refine (map_sub T.homologyEnd _ _).symm.trans (T.homologyEnd_eq_zero_of_homotopy _
    (scalarEnd _ (T.hochschildXi Finset.univ i)) ?_)
  refine ((map_sub (scalarEnd _) _ _).symm).trans
    (extensionDifferential_add_anticomm _ (h.d_ξ i).symm fun j => ?_)
  rw [h.ξ_ξ j i, neg_add_cancel]

/-- In a cycle of the permutation all the variables act alike. -/
theorem xAct_eq_of_sameCycle {r i : Fin n} (h : σ.SameCycle r i) : T.xAct i = T.xAct r := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, T.xAct_apply_perm, ih]

/-- In a cycle of the permutation all the variables `y` act alike. -/
theorem yAct_eq_of_sameCycle {r i : Fin n} (h : σ.SameCycle r i) :
    T.yAct (Quotient.mk _ i) = T.yAct (Quotient.mk _ r) :=
  congrArg T.yAct (Quotient.sound h.symm)

variable {r : Fin n} (hσ : ∀ i, σ.SameCycle r i)

/-- For a single cycle the tautological operator is that of the base point. -/
theorem tautologicalHomology_eq_homologyEnd (l : ℕ) :
    T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l =
      T.homologyEnd ⟨T.yifiedClass r l,
        T.mem_centralizer_of_commute (T.commute_yifiedClass_yifiedD hσ l)⟩ :=
  congrArg T.homologyEnd (Subtype.ext (T.linkClass_eq_yifiedClass l _))

theorem commute_yifiedClass_scalarEnd {f : Module.End k (M.HochschildTotal Finset.univ)} {l : ℕ}
    (hx : Commute f (hochschildX M Finset.univ r))
    (hc : Commute f (T.hochschildClass Finset.univ r l)) :
    Commute (T.yifiedClass r l) (scalarEnd _ f) := by
  refine ((commute_coeffEnd_scalarEnd _ f).mul_left (Commute.map ?_ _)).add_left
    (hc.symm.map _)
  exact ((Nat.cast_commute l f).mul_left (hx.symm.pow_left _))

theorem tautologicalHomology_comp_xAct (l : ℕ) :
    T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l ∘ₗ T.xAct r = T.xAct r ∘ₗ
        T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l := by
  rw [T.tautologicalHomology_eq_homologyEnd hσ l]
  refine (map_mul T.homologyEnd _ _).symm.trans ((congrArg T.homologyEnd (Subtype.ext ?_)).trans
    (map_mul T.homologyEnd _ _))
  exact (T.commute_yifiedClass_scalarEnd (Commute.refl _)
    (T.commute_hochschildX_hochschildClass Finset.univ (Finset.erase_subset _ _) r l)).eq

theorem tautologicalHomology_commutator_yAct (l : ℕ) :
    T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l ∘ₗ
        T.yAct (Quotient.mk _ r) =
      (l : k) • T.xAct r ^ (l - 1) + T.yAct (Quotient.mk _ r) ∘ₗ
          T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l := by
  rw [T.tautologicalHomology_eq_homologyEnd hσ l]
  classical
  have hx : (scalarEnd _ (hochschildX M Finset.univ r) : Module.End k T.YifiedComplex) ∈
      Subalgebra.centralizer k {T.yifiedDifferential} :=
    T.mem_centralizer_of_commute (commute_scalarEnd_extensionDifferential
      (commute_X_hochschildD M Finset.univ r)
      (fun l => (show Commute (⟨M.xl r, xl_mem_biCentralizer M r⟩ : M.biCentralizer)
        ⟨T.ξ l, T.xi_mem_biCentralizer l⟩ from
          Subtype.ext (T.isTwistedAction.x_ξ r l).eq).map (M.hochschildEnd Finset.univ)) _)
  have hy : (coeffMulX _ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) r) :
      Module.End k T.YifiedComplex) ∈ Subalgebra.centralizer k {T.yifiedDifferential} :=
    T.mem_centralizer_of_commute (commute_coeffMulX_extensionDifferential _ _ _ _)
  have hF := T.mem_centralizer_of_commute (T.commute_yifiedClass_yifiedD hσ l)
  have key : (⟨_, hF⟩ : Subalgebra.centralizer k {T.yifiedDifferential}) * ⟨_, hy⟩ =
      (l : k) • (⟨_, hx⟩ : Subalgebra.centralizer k {T.yifiedDifferential}) ^ (l - 1) +
        ⟨_, hy⟩ * ⟨_, hF⟩ := by
    refine Subtype.ext ?_
    refine (coeffDeriv_mul_scalarEnd_add_mul_coeffMulX _ _ _).trans (congrArg₂ (· + ·) ?_ rfl)
    rw [map_mul, map_natCast, map_pow, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k]
    rfl
  have h := congrArg T.homologyEnd key
  rw [map_mul, map_add, map_smul, map_pow, map_mul] at h
  exact h

theorem tautologicalHomology_comm (l m : ℕ) :
    T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l ∘ₗ
        T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) m =
      T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) m ∘ₗ
          T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l := by
  rw [T.tautologicalHomology_eq_homologyEnd hσ l, T.tautologicalHomology_eq_homologyEnd hσ m]
  refine (map_mul T.homologyEnd _ _).symm.trans ((congrArg T.homologyEnd (Subtype.ext ?_)).trans
    (map_mul T.homologyEnd _ _))
  have h := T.isTwistedAction_hochschild Finset.univ (Finset.erase_subset r Finset.univ)
  have hX := fun p => T.commute_hochschildX_hochschildClass Finset.univ
    (Finset.erase_subset r Finset.univ) r p
  refine Commute.eq (((Commute.mul_right ?_ ?_).add_right ?_).add_left ?_)
  · exact (commute_coeffDeriv _ _).mul_left (commute_coeffEnd_scalarEnd _ _).symm
  · exact (commute_coeffEnd_scalarEnd _ _).mul_left ((((Nat.cast_commute m _).mul_left
      (((Nat.cast_commute l _).mul_left ((Commute.refl _).pow_left _)).symm.pow_left _)).symm).map _)
  · exact (commute_coeffEnd_scalarEnd _ _).mul_left
      (((Nat.cast_commute l _).mul_left ((hX m).pow_left _)).map _)
  · exact ((commute_coeffEnd_scalarEnd _ _).symm.mul_right
      (((Nat.cast_commute m _).mul_left ((hX l).pow_left _)).symm.map _)).add_right
      ((h.commute_add_cycleCorrection l m).map _)

theorem tautologicalHomology_mem_range_xAct (l : ℕ) {z : T.YifiedHomology}
    (hz : z ∈ LinearMap.range (T.xAct r)) :
    T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l z ∈
        LinearMap.range (T.xAct r) := by
  obtain ⟨w, rfl⟩ := hz
  exact ⟨T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l w,
    (LinearMap.congr_fun (T.tautologicalHomology_comp_xAct hσ l) w).symm⟩

theorem tautologicalHomology_yAct_sub_mem {l : ℕ} (hl : 2 ≤ l) (z : T.YifiedHomology) :
    T.tautologicalHomology (fun _ => r)
        (mk_eq_of_forall_sameCycle hσ) l (T.yAct (Quotient.mk _ r) z) -
        T.yAct (Quotient.mk _ r)
            (T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l z) ∈
      LinearMap.range (T.xAct r) := by
  have h := LinearMap.congr_fun (T.tautologicalHomology_commutator_yAct hσ l) z
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply] at h
  rw [h, add_sub_cancel_right]
  refine ⟨(l : k) • (T.xAct r ^ (l - 2)) z, ?_⟩
  rw [map_smul, show l - 1 = l - 2 + 1 by omega, pow_succ']
  rfl

theorem tautologicalHomology_mem_sup {l : ℕ} (hl : 2 ≤ l) {z : T.YifiedHomology}
    (hz : z ∈ LinearMap.range (T.xAct r) ⊔ LinearMap.range (T.yAct (Quotient.mk _ r))) :
    T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l z ∈
      LinearMap.range (T.xAct r) ⊔ LinearMap.range (T.yAct (Quotient.mk _ r)) := by
  obtain ⟨a, ha, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left (T.tautologicalHomology_mem_range_xAct hσ l ha)) ?_
  rw [← sub_add_cancel
      (T.tautologicalHomology (fun _ => r)
          (mk_eq_of_forall_sameCycle hσ) l (T.yAct (Quotient.mk _ r) w))
    (T.yAct (Quotient.mk _ r)
        (T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l w))]
  exact add_mem (Submodule.mem_sup_left (T.tautologicalHomology_yAct_sub_mem hσ hl w))
    (Submodule.mem_sup_right ⟨_, rfl⟩)

theorem hochschildClass_eq_hochschildEnd (S : Finset (Fin n)) (r : Fin n) (l : ℕ) :
    T.hochschildClass S r l = M.hochschildEnd S
      (⟨T.u l, T.u_mem_biCentralizer l⟩ + cycleCorrection σ
        (fun i => (⟨M.xl i, xl_mem_biCentralizer M i⟩ : M.biCentralizer))
        (fun i => ⟨T.ξ i, T.xi_mem_biCentralizer i⟩) r l) := by
  rw [map_add]
  exact congrArg _ (IsTwistedAction.map_cycleCorrection (M.hochschildEnd S).toRingHom σ _ _ r l).symm

/-- The corrected homotopy of the complex has bidegree `(2 l, -2)`. -/
theorem hasBidegree_u_add_cycleCorrection (r : Fin n) (l : ℕ) :
    M.HasBidegree ((⟨T.u l, T.u_mem_biCentralizer l⟩ + cycleCorrection σ
      (fun i => (⟨M.xl i, xl_mem_biCentralizer M i⟩ : M.biCentralizer))
      (fun i => ⟨T.ξ i, T.xi_mem_biCentralizer i⟩) r l : M.biCentralizer) :
        Module.End k M.carrier) (2 * l) (-2) := by
  refine (T.hasBidegree_u l).add ?_
  rw [← Subalgebra.coe_val, ← AlgHom.coe_toRingHom, IsTwistedAction.map_cycleCorrection]
  refine hasBidegree_sum fun m _ => ?_
  refine ((hasBidegree_hThree (hasBidegree_xl _) (hasBidegree_xl _) (hasBidegree_xl _) l).mul
    ((T.hasBidegree_ξ _).mul (hasBidegree_sum fun i _ => T.hasBidegree_ξ _))).of_eq ?_ rfl
  ring

theorem hochschildClass_mem_hochschildPiece (S : Finset (Fin n)) (r : Fin n) (l : ℕ) {a j b : ℤ}
    {z : M.HochschildTotal S} (hz : z ∈ M.hochschildPiece S a j b) :
    T.hochschildClass S r l z ∈ M.hochschildPiece S (a + 2 * l) j (b - 2) := by
  rw [hochschildClass_eq_hochschildEnd, sub_eq_add_neg]
  exact hochschildEnd_mem_hochschildPiece S (T.hasBidegree_u_add_cycleCorrection r l) hz

theorem tautologicalHomology_mem_homologyPiece (l : ℕ) {a j b : ℤ} {z : T.YifiedHomology}
    (hz : z ∈ T.homologyPiece a j b) :
    T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l z ∈
        T.homologyPiece (a + 2 * l) j (b - 2) := by
  rw [T.tautologicalHomology_eq_homologyEnd hσ l]
  obtain ⟨v, hv, rfl⟩ := hz
  obtain ⟨hw, h⟩ := T.homologyEnd_mk ⟨T.yifiedClass r l,
    T.mem_centralizer_of_commute (T.commute_yifiedClass_yifiedD hσ l)⟩ v
  refine ⟨⟨_, hw⟩, ?_, h.symm⟩
  change T.yifiedClass r l v.1 ∈ extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) _ _
  obtain ⟨v, hker⟩ := v
  change MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
    M.HochschildTotal Finset.univ at v
  change v ∈ extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b at hv
  rw [yifiedClass]
  change coeffDeriv (k := k) (M.HochschildTotal Finset.univ)
      (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) r)
        (scalarEnd (Quotient (Equiv.Perm.SameCycle.setoid σ)) ((l : Module.End k (M.HochschildTotal
          Finset.univ)) * hochschildX M Finset.univ r ^ (l - 1)) v) +
    scalarEnd (Quotient (Equiv.Perm.SameCycle.setoid σ)) (T.hochschildClass Finset.univ r l) v ∈ _
  have hX : ∀ (p : ℕ) (c : ℕ) {a b : ℤ} {w : M.HochschildTotal Finset.univ},
      w ∈ M.hochschildPiece Finset.univ a j b →
      ((c : Module.End k (M.HochschildTotal Finset.univ)) * hochschildX M Finset.univ r ^ p) w ∈
        M.hochschildPiece Finset.univ (a + 2 * p) j (b + 0) := by
    intro p c a b w hw
    rw [hochschildX, ← map_pow, Module.End.mul_apply, Module.End.natCast_apply]
    refine nsmul_mem (hochschildEnd_mem_hochschildPiece Finset.univ ?_ hw) _
    rw [SubmonoidClass.coe_pow]
    exact ((hasBidegree_xl r).pow p).of_eq (by ring) (by ring)
  refine add_mem ?_ ?_
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [show ((0 : ℕ) : Module.End k (M.HochschildTotal Finset.univ)) = 0 from Nat.cast_zero,
        zero_mul, map_zero, LinearMap.zero_apply, map_zero]
      exact zero_mem _
    have h := scalarEnd_mem_extensionPiece (P := fun a b => M.hochschildPiece Finset.univ a j b)
      (f := (l : Module.End k (M.HochschildTotal Finset.univ)) *
        hochschildX M Finset.univ r ^ (l - 1))
      (p := 2 * ((l - 1 : ℕ) : ℤ)) (q := 0) (fun a b w hw => hX (l - 1) l hw) hv
    have := coeffDeriv_mem_extensionPiece (P := fun a b => M.hochschildPiece Finset.univ a j b)
      (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) r) h
    rwa [show a + 2 * ((l - 1 : ℕ) : ℤ) + 2 = a + 2 * l by omega,
      show b + 0 - 2 = b - 2 by ring] at this
  · have := scalarEnd_mem_extensionPiece (P := fun a b => M.hochschildPiece Finset.univ a j b)
      (p := 2 * (l : ℤ)) (q := -2) (fun a b w hw => by
        have := T.hochschildClass_mem_hochschildPiece Finset.univ r l hw
        rwa [sub_eq_add_neg] at this) hv
    rwa [← sub_eq_add_neg] at this

end TwistedAction

end Soergel
