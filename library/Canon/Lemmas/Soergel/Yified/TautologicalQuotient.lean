import Canon.Lemmas.Soergel.Yified.BasepointSplit
import Canon.Lemmas.Soergel.Yified.DiagonalTranslation
import Canon.Lemmas.Soergel.Yified.Reduction
import Canon.Lemmas.Soergel.Yified.TautologicalHomology
import Canon.Lemmas.Soergel.Yified.WordVanishing
import Canon.Soergel.ReducedHomology

/-!
# The y-ified homology modulo `x` and `y`

For a twisted action whose permutation is a single cycle through `r`, on a complex bounded in
homological degree with a simultaneous translation of the variables, over a `ℚ`-algebra, the
variable `y` is injective on the y-ified homology and `x r` on Hochschild cohomology and on its
homology. So the quotient of the y-ified homology by `x` and `y` is the homology at the base
point, with the pieces, the exterior generator of the base point and the descended tautological
operators.

## Main results

* `Soergel.TwistedAction.injective_yAct`.
* `Soergel.TwistedAction.exists_quotientEquiv_basepointHomology`.
* `Soergel.exists_quotientEquiv_basepointHomology_rouquier`.
-/

open TensorProduct

noncomputable section

namespace Soergel

section Coefficients

variable {k : Type} [CommRing k] {ι : Type} {V : Type} [AddCommGroup V] [Module k V]

/-- The partial derivatives are locally nilpotent. -/
theorem exists_coeffDeriv_pow_eq_zero (c : ι) (t : MvPolynomial ι k ⊗[k] V) :
    ∃ N : ℕ, (coeffDeriv V c ^ N) t = 0 := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, rfl⟩
  | add x y hx hy => exact exists_pow_apply_add_eq_zero hx hy
  | tmul p v =>
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨1, ?_⟩
      rw [pow_one, coeffDeriv, coeffEnd_tmul, Derivation.coeFn_coe, MvPolynomial.pderiv_C,
        TensorProduct.zero_tmul]
    | add p q hp hq =>
      rw [TensorProduct.add_tmul]
      exact exists_pow_apply_add_eq_zero hp hq
    | mul_X p j hp =>
      obtain ⟨N, hN⟩ := hp
      have hpj : (p * MvPolynomial.X j) ⊗ₜ[k] v = coeffMulX V j (p ⊗ₜ[k] v) := by
        rw [coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, mul_comm]
      by_cases hj : c = j
      · subst hj
        refine ⟨N + 1, ?_⟩
        rw [hpj, ← Module.End.mul_apply, pow_succ_mul_of_commutator
          (a := coeffMulX V c) (Δ := coeffDeriv V c)
          (by rw [coeffDeriv_mul_coeffMulX, if_pos rfl]) N,
          LinearMap.add_apply,
          Module.End.mul_apply, Module.End.mul_apply, pow_apply_eq_zero_of_le N.le_succ hN, hN,
          map_zero, map_zero, add_zero]
      · refine ⟨N, ?_⟩
        have hc : Commute (coeffDeriv (k := k) V c) (coeffMulX V j) := by
          change coeffDeriv V c * coeffMulX V j = coeffMulX V j * coeffDeriv V c
          rw [coeffDeriv_mul_coeffMulX, if_neg hj, add_zero]
        rw [hpj, ← Module.End.mul_apply, (hc.pow_left N).eq, Module.End.mul_apply, hN, map_zero]

/-- Multiplication by a variable is injective. -/
theorem coeffMulX_injective [Algebra ℚ k] (c : ι) :
    Function.Injective (coeffMulX (k := k) V c) := by
  classical
  exact injective_of_commutator (by rw [coeffDeriv_mul_coeffMulX, if_pos rfl])
    (exists_coeffDeriv_pow_eq_zero c)

end Coefficients

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n}

/-- On a bounded complex an operator that changes the homological degree is nilpotent. -/
theorem IsHomBounded.exists_pow_eq_zero (hM : IsHomBounded M) {f : Module.End k M.carrier}
    {p q : ℤ} (hf : M.HasBidegree f p q) (hq : q ≠ 0) : ∃ N : ℕ, f ^ N = 0 := by
  obtain ⟨A, hA⟩ := hM
  refine ⟨2 * A + 1,
    Internal.ext_of_isInternal (fun s : ℤ × ℤ => M.piece s.1 s.2) M.isInternal ?_⟩
  rintro ⟨a, b⟩ m hm
  rw [LinearMap.zero_apply]
  by_cases hb : (A : ℤ) < |b|
  · have hm' : m ∈ (⊥ : Submodule k M.carrier) := hA a b hb ▸ hm
    rw [(Submodule.mem_bot k).mp hm', map_zero]
  · have h1 := hf.pow (2 * A + 1) a b m hm
    have h2 : (A : ℤ) < |b + ((2 * A + 1 : ℕ) : ℤ) * q| := by
      have := abs_le.mp (not_lt.mp hb)
      push_cast
      rcases hq.lt_or_gt with hq | hq
      · refine lt_abs.mpr (Or.inr ?_)
        nlinarith
      · refine lt_abs.mpr (Or.inl ?_)
        nlinarith
    rw [hA _ _ h2] at h1
    exact (Submodule.mem_bot k).mp h1

/-- The homology at a base point is the direct sum of its tridegrees. -/
theorem isInternal_basepointPiece (S : Finset (Fin n)) (r : Fin n) :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => M.basepointPiece S r d.1 d.2.1 d.2.2 :=
  Internal.isInternal_operatorHomology _
    (Internal.isInternal_map_mkQ_range _ (M.isInternal_hochschildPiece S)
      (TwistedAction.hochschildX M S r) (Equiv.prodCongr (Equiv.addRight (2 : ℤ)) (Equiv.refl _))
      fun _ _ hv => M.hochschildX_mem_hochschildPiece S r hv)
    (TwistedAction.basepointD M S r)
    (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))))
    fun _ _ hv => by
      obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨_, M.hochschildDifferential_mem_hochschildPiece S hw, rfl⟩

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] [Algebra ℚ k] {n : ℕ} {M : BimoduleComplex k n}
  {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ) {r : Fin n} (hσ : ∀ i, σ.SameCycle r i)

omit [Algebra ℚ k] in
/-- The operator `F 1` is locally nilpotent on the y-ified complex. -/
theorem exists_yifiedClass_one_pow_eq_zero (hM : IsHomBounded M)
    (v : T.YifiedComplex) : ∃ N : ℕ, ((T.yifiedClass r 1 : Module.End k T.YifiedComplex) ^ N) v =
      0 := by
  obtain ⟨N, hN⟩ := hM.exists_pow_eq_zero (T.hasBidegree_u_add_cycleCorrection r 1) (by decide)
  have hu : T.hochschildClass Finset.univ r 1 ^ N = 0 := by
    rw [hochschildClass_eq_hochschildEnd, ← map_pow]
    refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
    rw [SubmonoidClass.coe_pow, hN]
    rfl
  change MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
    M.HochschildTotal Finset.univ at v
  have h1 : T.yifiedClass r 1 = coeffDeriv _ (Quotient.mk _ r) +
      scalarEnd _ (T.hochschildClass Finset.univ r 1) := by
    simp [yifiedClass]
  change ∃ N : ℕ, (T.yifiedClass r 1 ^ N) v = 0
  rw [h1]
  exact exists_pow_add_apply_eq_zero (commute_coeffEnd_scalarEnd _ _)
    (exists_coeffDeriv_pow_eq_zero _)
    (fun w => ⟨N, by rw [← map_pow, hu, map_zero, LinearMap.zero_apply]⟩) v

include hσ in
/-- On a bounded complex the variable `y` is injective on the y-ified homology. -/
theorem injective_yAct (hM : IsHomBounded M) :
    Function.Injective (T.yAct (Quotient.mk _ r)) := by
  refine injective_of_commutator
      (Δ := T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) 1) ?_ fun z => ?_
  · have h := T.tautologicalHomology_commutator_yAct hσ 1
    rw [Nat.cast_one, one_smul, Nat.sub_self, pow_zero, add_comm] at h
    exact h
  · rw [T.tautologicalHomology_eq_homologyEnd hσ 1]
    exact OperatorHomology.exists_act_pow_apply_eq_zero (D := T.yifiedDifferential)
      (P := T.yifiedClass r 1) (T.commute_yifiedClass_yifiedD hσ 1).symm
      (T.exists_yifiedClass_one_pow_eq_zero hM) z

omit [Algebra ℚ k] in
include hσ in
/-- For a single cycle there is only one variable `y`. -/
theorem iSup_range_coeffMulX :
    (⨆ c, LinearMap.range (coeffMulX (k := k) (M.HochschildTotal Finset.univ) c)) =
      LinearMap.range (coeffMulX (k := k) (M.HochschildTotal Finset.univ)
        (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) r)) := by
  refine le_antisymm (iSup_le fun c => ?_) (le_iSup (fun c => LinearMap.range
    (coeffMulX (k := k) (M.HochschildTotal Finset.univ) c)) _)
  induction c using Quotient.inductionOn with
  | h i => exact le_of_eq (congrArg (fun c => LinearMap.range (coeffMulX _ c))
      (Quotient.sound (hσ i).symm))

omit [Algebra ℚ k] in
/-- For `2 ≤ l` the constant part in `y` carries `F l` to the corrected homotopy modulo `x r`. -/
theorem constantPart_yifiedClass_sub_mem {l : ℕ} (hl : 2 ≤ l)
    (w : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
      M.HochschildTotal Finset.univ) :
    constantPart _ _ (T.yifiedClass r l w) -
        T.hochschildClass Finset.univ r l (constantPart _ _ w) ∈
      LinearMap.range (hochschildX M Finset.univ r) := by
  have hsplit : ((l : Module.End k (M.HochschildTotal Finset.univ)) *
      hochschildX M Finset.univ r ^ (l - 1)) = hochschildX M Finset.univ r *
        ((l : Module.End k (M.HochschildTotal Finset.univ)) *
          hochschildX M Finset.univ r ^ (l - 2)) := by
    rw [← mul_assoc, ← (Nat.cast_commute l (hochschildX M Finset.univ r)).eq, mul_assoc,
      ← pow_succ', show l - 2 + 1 = l - 1 by omega]
  rw [yifiedClass, coeffDeriv, LinearMap.add_apply, map_add, constantPart_scalarEnd,
    add_sub_cancel_right,
    (commute_coeffEnd_scalarEnd _ _).eq, Module.End.mul_apply, constantPart_scalarEnd, hsplit,
    Module.End.mul_apply]
  exact LinearMap.mem_range_self _ _

include hσ in
/-- The quotient of the y-ified homology by `x` and `y` is the homology at the base point with all
the exterior generators, with the pieces and the operators `F l` for `2 ≤ l`. -/
theorem exists_quotientEquiv_basepointHomology (hM : IsHomBounded M)
    (t : DiagonalTranslation M) :
    ∃ e : (T.YifiedHomology ⧸ LinearMap.range (T.xAct r) ⊔
        LinearMap.range (T.yAct (Quotient.mk _ r))) ≃ₗ[k] M.BasepointHomology Finset.univ r,
      (∀ a j b : ℤ, ((T.homologyPiece a j b).map (LinearMap.range (T.xAct r) ⊔
          LinearMap.range (T.yAct (Quotient.mk _ r))).mkQ).map e.toLinearMap =
        M.basepointPiece Finset.univ r a j b) ∧
      (∀ (l : ℕ) (hl : 2 ≤ l) (z : T.YifiedHomology),
        e (Submodule.mkQ _
            (T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l z)) =
          T.basepointClass r (Finset.erase_subset _ _) hσ l hl (e (Submodule.mkQ _ z))) ∧
      ∀ z : T.YifiedHomology, e (Submodule.mkQ _ (T.thetaAct r z)) =
        basepointTheta r (e (Submodule.mkQ _ z)) := by
  classical
  let d := M.hochschildDifferential Finset.univ
  let X := hochschildX M Finset.univ r
  have hS := Finset.erase_subset r Finset.univ
  have hdd : d * d = 0 := (T.isTwistedAction_hochschild Finset.univ hS).d_d
  have hX : Commute d X := (commute_X_hochschildD M Finset.univ r).symm
  have hE₂ : basepointD M Finset.univ r ∘ₗ (LinearMap.range X).mkQ =
      (LinearMap.range X).mkQ ∘ₗ d := rfl
  let π : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
      M.HochschildTotal Finset.univ →ₗ[k] M.HochschildTotal Finset.univ := constantPart _ _
  have hE₁ : d ∘ₗ π = π ∘ₗ T.yifiedD :=
    (constantPart_comp_extensionDifferential _ _ _).symm
  have hy : Commute T.yifiedD (coeffMulX _ (Quotient.mk _ r)) :=
    (commute_coeffMulX_extensionDifferential _ _ _ _).symm
  have hker₁ : LinearMap.ker π = LinearMap.range (coeffMulX _ (Quotient.mk _ r)) :=
    ker_constantPart.trans (iSup_range_coeffMulX hσ)
  let ψ : T.YifiedHomology →ₗ[k] OperatorHomology d := OperatorHomology.map π hE₁
  let χ : OperatorHomology d →ₗ[k] M.BasepointHomology Finset.univ r :=
    OperatorHomology.map (LinearMap.range X).mkQ hE₂
  have hy' : Function.Injective (T.yAct (Quotient.mk _ r)) := T.injective_yAct hσ hM
  have hψs : Function.Surjective ψ :=
    OperatorHomology.map_surjective_of_exact constantPart_surjective hker₁ T.yifiedD_mul_self hE₁
      hy (coeffMulX_injective _) hy'
  have hψk : LinearMap.ker ψ = LinearMap.range (T.yAct (Quotient.mk _ r)) :=
    OperatorHomology.ker_map_of_exact constantPart_surjective hker₁ T.yifiedD_mul_self hE₁ hy
      (coeffMulX_injective _)
  have hχs : Function.Surjective χ :=
    OperatorHomology.map_surjective_of_exact (Submodule.mkQ_surjective _)
      (Submodule.ker_mkQ _) hdd hE₂ hX (t.injective_hochschildX Finset.univ r)
      (t.injective_act_hochschildX Finset.univ r hX)
  have hχk : LinearMap.ker χ = LinearMap.range (OperatorHomology.act X hX) :=
    OperatorHomology.ker_map_of_exact (Submodule.mkQ_surjective _)
      (Submodule.ker_mkQ _) hdd hE₂ hX (t.injective_hochschildX Finset.univ r)
  have hψx : ∀ z, ψ (T.xAct r z) = OperatorHomology.act X hX (ψ z) := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (constantPart_scalarEnd X v.1))
  let φ : T.YifiedHomology →ₗ[k] M.BasepointHomology Finset.univ r := χ ∘ₗ ψ
  have hφs : Function.Surjective φ := hχs.comp hψs
  have hφk : LinearMap.range (T.xAct r) ⊔ LinearMap.range (T.yAct (Quotient.mk _ r)) =
      LinearMap.ker φ := by
    refine le_antisymm (sup_le ?_ ?_) fun z hz => ?_
    · rintro _ ⟨z, rfl⟩
      refine LinearMap.mem_ker.mpr ?_
      rw [LinearMap.comp_apply, hψx]
      exact LinearMap.mem_ker.mp (hχk.symm ▸ LinearMap.mem_range_self _ _)
    · intro z hz
      rw [← hψk] at hz
      exact LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero])
    · have h1 : ψ z ∈ LinearMap.range (OperatorHomology.act X hX) := hχk ▸ LinearMap.mem_ker.mpr hz
      obtain ⟨w, hw⟩ := h1
      obtain ⟨u, rfl⟩ := hψs w
      have h2 : z - T.xAct r u ∈ LinearMap.ker ψ := by
        rw [LinearMap.mem_ker, map_sub, hψx, hw, sub_self]
      rw [hψk] at h2
      rw [← add_sub_cancel (T.xAct r u) z]
      exact add_mem (Submodule.mem_sup_left ⟨u, rfl⟩) (Submodule.mem_sup_right h2)
  refine ⟨(Submodule.quotEquivOfEq _ _ hφk).trans (φ.quotKerEquivOfSurjective hφs),
    fun a j b => ?_, fun l hl z => ?_, fun z => ?_⟩
  · rw [← Submodule.map_comp]
    refine Eq.trans (congrArg (fun f => (T.homologyPiece a j b).map f)
      (show _ = φ from LinearMap.ext fun _ => rfl)) ?_
    refine Internal.map_eq_of_surjective
      (fun d : ℤ × ℤ × ℤ => T.homologyPiece d.1 d.2.1 d.2.2) T.isInternal_homologyPiece
      (fun d : ℤ × ℤ × ℤ => M.basepointPiece Finset.univ r d.1 d.2.1 d.2.2)
      (M.isInternal_basepointPiece Finset.univ r) φ ?_ hφs (a, j, b)
    rintro ⟨a, j, b⟩ _ ⟨v, hv, rfl⟩
    refine ⟨⟨(LinearMap.range X).mkQ (π v.1), ?_⟩, ⟨π v.1, ?_, rfl⟩, rfl⟩
    · have h : d (π v.1) = π (T.yifiedD v.1) := LinearMap.congr_fun hE₁ v.1
      exact LinearMap.mem_ker.mpr ((congrArg (LinearMap.range X).mkQ (h.trans
        ((congrArg π (show T.yifiedD v.1 = 0 from v.2)).trans π.map_zero))).trans (map_zero _))
    · exact
        (map_constantPart_extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b).le
        ⟨v.1, hv, rfl⟩
  · rw [T.tautologicalHomology_eq_homologyEnd hσ l]
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      exact congrArg Submodule.Quotient.mk (Subtype.ext ((Submodule.Quotient.eq _).mpr
        (T.constantPart_yifiedClass_sub_mem hl v.1)))
  · induction z using Submodule.Quotient.induction_on with
    | H v =>
      exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg Submodule.Quotient.mk
        (constantPart_scalarEnd (M.hochschildWedge Finset.univ r) v.1)))

end TwistedAction

/-- The y-ified homology of a braid word closing to a knot, modulo `x` and `y`, is the homology
at the base point. -/
theorem exists_quotientEquiv_basepointHomology_rouquier {k : Type} [CommRing k] [Algebra ℚ k]
    (n : ℕ) (β : List (Fin (n - 1) × Bool)) (r : Fin n)
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk β)))⁻¹.SameCycle r i) :
    let T := rouquierAction k n β
    ∃ e : (T.YifiedHomology ⧸ LinearMap.range (T.xAct r) ⊔
        LinearMap.range (T.yAct (Quotient.mk _ r))) ≃ₗ[k]
          (rouquierEH k n β).BasepointHomology Finset.univ r,
      (∀ a j b : ℤ, ((T.homologyPiece a j b).map (LinearMap.range (T.xAct r) ⊔
          LinearMap.range (T.yAct (Quotient.mk _ r))).mkQ).map e.toLinearMap =
        (rouquierEH k n β).basepointPiece Finset.univ r a j b) ∧
      (∀ (l : ℕ) (hl : 2 ≤ l) (z : T.YifiedHomology),
        e (Submodule.mkQ _ (T.tautologicalHomology (fun _ => r)
            (TwistedAction.mk_eq_of_forall_sameCycle hσ) l z)) =
          T.basepointClass r (Finset.erase_subset _ _) hσ l hl (e (Submodule.mkQ _ z))) ∧
      ∀ z : T.YifiedHomology, e (Submodule.mkQ _ (T.thetaAct r z)) =
        BimoduleComplex.basepointTheta r (e (Submodule.mkQ _ z)) := by
  obtain ⟨t⟩ := nonempty_diagonalTranslation_rouquierEH k n β
  exact (rouquierAction k n β).exists_quotientEquiv_basepointHomology hσ
    (isHomBounded_rouquierEH β) t

end Soergel
