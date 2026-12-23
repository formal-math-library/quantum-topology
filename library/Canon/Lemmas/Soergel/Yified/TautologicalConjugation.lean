import Canon.Lemmas.Soergel.Yified.Conjugation
import Canon.Lemmas.Soergel.Yified.TautologicalBox
import Canon.Lemmas.Soergel.Yified.TautologicalRel
import Canon.Lemmas.Soergel.Yified.XIdentification

/-!
# The tautological operators and the exchange of the two parts of a word

The words `w₁ w₂` and `w₂ w₁` have conjugate permutations. When one of them is a single cycle,
models of the two parts and the trace isomorphism give an isomorphism of y-ified homologies that
carries the tautological operators for the base point `r` to those for the moved base point, and
nothing depends on the choice of a base point in a cycle.

## Main results

* `Soergel.TwistedAction.exists_tautologicalTraceEquiv`.
* `Soergel.tautologicalRel_comm`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A renaming of the variables that identifies two labels intertwines the classes
`∂/∂y a + u`. -/
theorem rename_comp_class {ι κ V : Type} [AddCommGroup V] [Module k V] (g : ι ≃ κ) (c : ι)
    (a u : Module.End k V) :
    LinearMap.rTensor V (MvPolynomial.rename (R := k) g).toLinearMap ∘ₗ
        (coeffDeriv V c * scalarEnd ι a + scalarEnd ι u) =
      (coeffDeriv V (g c) * scalarEnd κ a + scalarEnd κ u) ∘ₗ
        LinearMap.rTensor V (MvPolynomial.rename (R := k) g).toLinearMap :=
  TensorProduct.ext' fun p v => by
    simp [coeffDeriv, coeffEnd_tmul, scalarEnd_tmul,
      MvPolynomial.pderiv_rename g.injective]

namespace TwistedAction

variable {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}

/-- The trace isomorphism of y-ified homology for a single cycle: it carries the tautological
operators for the base point `r` to those for `σ r`. -/
theorem exists_tautologicalTraceEquiv (T : TwistedAction M σ) (T' : TwistedAction N τ)
    (hM : M.RightFree) (hN : N.RightFree) (hΔ : ∀ i, Nonempty (T'.Translation i)) (r : Fin n)
    (hσ : ∀ i, (τ * σ).SameCycle r i) (hσ' : ∀ i, (σ * τ).SameCycle (σ r) i) :
    ∃ e : (T.tensor T').YifiedHomology ≃ₗ[k] (T'.tensor T).YifiedHomology,
      (∀ a j b : ℤ, ((T.tensor T').homologyPiece a j b).map e.toLinearMap =
        (T'.tensor T).homologyPiece a j b) ∧
      e.toLinearMap ∘ₗ (T.tensor T').yAct (Quotient.mk _ r) =
        (T'.tensor T).yAct (Quotient.mk _ (σ r)) ∘ₗ e.toLinearMap ∧
      (∀ i, e.toLinearMap ∘ₗ (T.tensor T').xAct i =
          (T'.tensor T).xAct (τ.symm i) ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ (T.tensor T').thetaAct i =
          (T'.tensor T).thetaAct (τ.symm i) ∘ₗ e.toLinearMap) ∧
      ∀ l : ℕ, e.toLinearMap ∘ₗ
          (T.tensor T').tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l =
        (T'.tensor T).tautologicalHomology (fun _ => σ r) (mk_eq_of_forall_sameCycle hσ') l ∘ₗ
            e.toLinearMap := by
  let qA := Quotient.mk (Equiv.Perm.SameCycle.setoid (τ * σ))
  let qB := Quotient.mk (Equiv.Perm.SameCycle.setoid (σ * τ))
  have hA : ∀ i, qA i = qA r := fun i => Quotient.sound (hσ i).symm
  have hB : ∀ i, qB i = qB (σ r) := fun i => Quotient.sound (hσ' i).symm
  have hAs : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid (τ * σ))) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun i i' => (hA i).trans (hA i').symm⟩
  have hBs : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid (σ * τ))) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun i i' => (hB i).trans (hB i').symm⟩
  let g := equivOfSubsingletonOfSubsingleton (fun _ => qB (σ r))
    (fun _ : Quotient (Equiv.Perm.SameCycle.setoid (σ * τ)) => qA r)
  obtain ⟨e₁, hp₁, he₁, hy₁, hn₁⟩ := (T.tensor T').exists_relabelEquiv qA g
  revert e₁
  rw [show ⇑g ∘ qA = qB from funext fun i => hBs.elim _ _]
  intro e₁ hp₁ ⟨h₁, he₁⟩ hy₁ hn₁
  have hex := exists_tensorCommEquiv T T' hM hN hΔ qB fun i => hBs.elim _ _
  rw [show qB ∘ ⇑σ.symm = qB from funext fun i => hBs.elim _ _] at hex
  obtain ⟨e₂, hp₂, ⟨h₂, he₂⟩, hy₂, hn₂⟩ := hex
  refine ⟨e₁.trans e₂, fun a j b => ?_, intertwine_trans k _ _ (hy₁ (qA r)) (hy₂ _),
    fun i => ⟨intertwine_trans k _ _ (hn₁ i).1 (hn₂ i).1,
      intertwine_trans k _ _ (hn₁ i).2 (hn₂ i).2⟩, fun l => ?_⟩
  · exact (Submodule.map_comp _ _ _).trans
      ((congrArg (Submodule.map e₂.toLinearMap) (hp₁ a j b)).trans (hp₂ a j b))
  rw [(T.tensor T').tautologicalHomology_eq_homologyEnd hσ l,
    (T'.tensor T).tautologicalHomology_eq_homologyEnd hσ' l]
  obtain ⟨K, hK⟩ := exists_trace_homotopy T T' hM hN (lab := qB) hB hσ hσ' l
  let R := LinearMap.rTensor ((M.tensor N).HochschildTotal Finset.univ)
    (MvPolynomial.rename (R := k) g).toLinearMap
  let Φ := LinearMap.lTensor (MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (σ * τ))) k)
    (traceMap hM hN)
  have h : (T'.tensor T).labelledD qB ∘ₗ (Φ ∘ₗ R) = (Φ ∘ₗ R) ∘ₗ (T.tensor T').labelledD qA := by
    rw [← LinearMap.comp_assoc, h₂, LinearMap.comp_assoc, h₁, LinearMap.comp_assoc]
  have he : OperatorHomology.map (Φ ∘ₗ R) h = (e₁.trans e₂).toLinearMap :=
    (OperatorHomology.map_comp R h₁ Φ h₂ h).trans
      (congrArg₂ (fun f f' => f ∘ₗ f') he₂ he₁).symm
  refine Eq.trans (congrArg (· ∘ₗ _) he.symm)
    (Eq.trans ?_ (congrArg (_ ∘ₗ ·) he))
  refine (OperatorHomology.map_comp_act_of_homotopy (Φ ∘ₗ R) h
    ((T.tensor T').commute_yifiedClass_yifiedD hσ l).symm
    ((T'.tensor T).commute_yifiedClass_yifiedD hσ' l).symm (K ∘ₗ R) (K ∘ₗ R) ?_).symm
  refine LinearMap.ext fun t => ?_
  have hR := LinearMap.congr_fun (rename_comp_class g (qA r)
    ((l : Module.End k _) * hochschildX (M.tensor N) Finset.univ r ^ (l - 1))
    ((T.tensor T').hochschildClass Finset.univ r l)) t
  have hD := LinearMap.congr_fun h₁ t
  have hT := LinearMap.congr_fun hK (R t)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at hR hD hT ⊢
  exact (congrArg (fun x => _ - Φ x) hR).trans
    (hT.trans (congrArg (fun x => _ + K x) hD))

end TwistedAction

open TwistedAction

/-- A model of a word has the same y-ified homology with the tautological operators. -/
theorem exists_tautologicalEquiv_word (w : List (Fin (n - 1) × Bool)) {M : BimoduleComplex k n}
    {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ)
    (h : (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ = σ)
    (hMb : IsHomBounded M) (hM : HtpyEquiv (rouquierEH k n w) M) (r : Fin n)
    (hw : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i)
    (hσ : ∀ i, σ.SameCycle r i) :
    ∃ e : (rouquierAction k n w).YifiedHomology ≃ₗ[k] T.YifiedHomology,
      (∀ a j b : ℤ, ((rouquierAction k n w).homologyPiece a j b).map e.toLinearMap =
        T.homologyPiece a j b) ∧
      e.toLinearMap ∘ₗ (rouquierAction k n w).yAct (Quotient.mk _ r) =
        T.yAct (Quotient.mk _ r) ∘ₗ e.toLinearMap ∧
      (∀ i, e.toLinearMap ∘ₗ (rouquierAction k n w).xAct i = T.xAct i ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ (rouquierAction k n w).thetaAct i = T.thetaAct i ∘ₗ e.toLinearMap) ∧
      ∀ l : ℕ, e.toLinearMap ∘ₗ
          (rouquierAction k n w).tautologicalHomology (fun _ => r)
              (mk_eq_of_forall_sameCycle hw) l =
        T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l ∘ₗ e.toLinearMap := by
  subst h
  obtain ⟨e, hp, hy, hn, hl⟩ := (rouquierAction k n w).exists_tautologicalEquiv_of_htpyEquiv T
    (isHomBounded_rouquierEH w) hMb (htpyEquiv_rouquierBraid_mk k n w)
    ((htpyEquiv_rouquierBraid_mk k n w).trans hM) r hσ
  exact ⟨e, hp, hy _, hn, hl⟩

/-- On the y-ified homology of a word closing to a knot, all the exterior generators act
alike. -/
theorem thetaAct_rouquierAction_eq (w : List (Fin (n - 1) × Bool)) {r : Fin n}
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i) (i : Fin n) :
    (rouquierAction k n w).thetaAct i = (rouquierAction k n w).thetaAct r := by
  obtain ⟨M, T, -, hMb, hM, hΔ⟩ := exists_translation (k := k) w
  obtain ⟨e, -, -, hn, -⟩ := exists_tautologicalEquiv_word w T rfl hMb hM r hσ hσ
  have hT : ∀ j, T.thetaAct ((Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ j) = T.thetaAct j := fun j =>
    ((hΔ j).elim fun Δ => (T.labelledTheta_eq_of_translation _ j Δ).symm)
  have hi : T.thetaAct i = T.thetaAct r := by
    obtain ⟨m, rfl⟩ := (hσ i).exists_nat_pow_eq
    clear hn
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hT, ih]
  refine LinearMap.ext fun z => e.injective ?_
  exact (LinearMap.congr_fun (hn i).2 z).trans
    ((LinearMap.congr_fun hi (e z)).trans (LinearMap.congr_fun (hn r).2 z).symm)

/-- The products `w₁ w₂` and `w₂ w₁` are related compatibly with the tautological operators. -/
theorem tautologicalRel_comm (k : Type) [CommRing k] {ι : Type} (n : ℕ)
    (w₁ w₂ : List (Fin (n - 1) × Bool)) (lab lab' : Fin n → ι) :
    TautologicalRel k (⟨n, w₁ ++ w₂, lab⟩ : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι))
      ⟨n, w₂ ++ w₁, lab'⟩ := by
  set σ := (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w₁)))⁻¹
  set τ := (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w₂)))⁻¹
  obtain ⟨M, T, hMf, hMb, hM, -⟩ := exists_translation (k := k) w₁
  obtain ⟨N, T', hNf, hNb, hN, hΔ⟩ := exists_translation (k := k) w₂
  have h₁ : (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk (w₁ ++ w₂))))⁻¹ =
      τ * σ := by
    simp only [σ, τ, ← Braid.strandPerm_eq_toPerm_inv, Braid.strandPerm_append]
  have h₂ : (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk (w₂ ++ w₁))))⁻¹ =
      σ * τ := by
    simp only [σ, τ, ← Braid.strandPerm_eq_toPerm_inv, Braid.strandPerm_append]
  have hc : ∀ a b, (σ * τ).SameCycle (σ a) (σ b) ↔ (τ * σ).SameCycle a b := fun a b => by
    rw [show σ * τ = σ * (τ * σ) * σ⁻¹ by group, Equiv.Perm.sameCycle_conj]
    simp
  dsimp only [TautologicalRel]
  refine ⟨⟨fun ⟨r, h⟩ => ⟨σ r, fun i => ?_⟩, fun ⟨r, h⟩ => ⟨σ.symm r, fun i => ?_⟩⟩,
    fun r hr r' hr' => ?_⟩
  · rw [h₁] at h
    rw [h₂, ← σ.apply_symm_apply i, hc]
    exact h _
  · rw [h₂] at h
    rw [h₁, ← hc, σ.apply_symm_apply]
    exact h _
  have hσ : ∀ i, (τ * σ).SameCycle r i := fun i => h₁ ▸ hr i
  have hσ' : ∀ i, (σ * τ).SameCycle (σ r) i := fun i => by
    rw [← σ.apply_symm_apply i, hc]
    exact hσ _
  have hrσ : ∀ i, (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n
      (FreeGroup.mk (w₂ ++ w₁))))⁻¹.SameCycle (σ r) i := fun i => h₂.symm ▸ hσ' i
  obtain ⟨e₁, hp₁, hy₁, hn₁, hl₁⟩ := exists_tautologicalEquiv_word (w₁ ++ w₂) (T.tensor T') h₁
    (hMb.tensor hNb) ((htpyEquiv_rouquierEH_append w₁ w₂).trans (hM.tensor hN)) r hr hσ
  obtain ⟨e₂, hp₂, hy₂, hn₂, hl₂⟩ :=
    T.exists_tautologicalTraceEquiv T' hMf hNf hΔ r hσ hσ'
  obtain ⟨e₃, hp₃, hy₃, hn₃, hl₃⟩ := exists_tautologicalEquiv_word (w₂ ++ w₁) (T'.tensor T) h₂
    (hNb.tensor hMb) ((htpyEquiv_rouquierEH_append w₂ w₁).trans (hN.tensor hM)) (σ r) hrσ hσ'
  let T₂ := rouquierAction k n (w₂ ++ w₁)
  refine ⟨0, 0, 0, e₁.trans (e₂.trans e₃.symm), isMarkovShift_of_exponentSum_eq lab lab' ?_,
    fun a j b => ?_, ?_, ?_, ?_, fun l => ?_⟩
  · simp only [← FreeGroup.mul_mk, map_mul, mul_comm]
  · rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, Submodule.map_comp, Submodule.map_comp, hp₁,
      hp₂, add_zero, add_zero, add_zero, ← hp₃, ← Submodule.map_comp, ← LinearEquiv.coe_trans,
      LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, Submodule.map_id]
  · rw [T₂.xAct_eq_of_sameCycle (hr' (τ.symm r)) |>.symm]
    exact intertwine_trans k _ _ (hn₁ r).1
      (intertwine_trans k _ _ (hn₂ r).1 (intertwine_symm k e₃ (hn₃ _).1))
  · rw [(Quotient.sound (hr' (σ r)) : Quotient.mk _ r' = Quotient.mk _ (σ r))]
    exact intertwine_trans k _ _ hy₁ (intertwine_trans k _ _ hy₂ (intertwine_symm k e₃ hy₃))
  · rw [← thetaAct_rouquierAction_eq (w₂ ++ w₁) hr' (τ.symm r)]
    exact intertwine_trans k _ _ (hn₁ r).2
      (intertwine_trans k _ _ (hn₂ r).2 (intertwine_symm k e₃ (hn₃ _).2))
  · rw [T₂.tautologicalHomology_eq_of_sameCycle hr' hrσ l]
    exact intertwine_trans k _ _ (hl₁ l)
      (intertwine_trans k _ _ (hl₂ l) (intertwine_symm k e₃ (hl₃ l)))

end Soergel
