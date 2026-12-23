import Canon.Lemmas.YangLeeNet.Spectrum
import Canon.YangLee.StringNet
import Mathlib.Analysis.Matrix.Hermitian

/-!
# The string-net model of a honeycomb torus through the loop matrices

For a parameter `p` the operators of `YangLee.StringNet` at `s = p.s` are the matrices of
`Canon.Lemmas.YangLeeNet.Spectrum`, carried along the identification of the admissible labellings.

* `plaquetteOperator_eq`, `hamiltonian_eq`: the operators.
* `eigenspace_conj`: eigenspaces are carried along.
* `isSymmetric_transport_iff`: so is being Hermitian.
-/

namespace YangLeeNet

open YangLee

variable {L : ℕ}

/-- The vertex rule of the model is the rule of the corner weights. -/
theorem vertexAllowed_eq (a b c : Bool) : StringNet.vertexAllowed a b c = admissible a b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The admissible labellings of the model are the admissible labellings of the torus. -/
theorem isAdmissible_iff (c : TorusEdge L L → Bool) :
    StringNet.IsAdmissible c ↔ IsAdmissible c := by
  simp only [StringNet.IsAdmissible, IsAdmissible, vertexAllowed_eq]

/-- The identification of the admissible labellings. -/
def admissibleEquiv (L : ℕ) :
    {c : TorusEdge L L → Bool // IsAdmissible c} ≃
      {c : StringNet.Edge L → Bool // StringNet.IsAdmissible c} :=
  Equiv.subtypeEquivRight fun c => (isAdmissible_iff c).symm

/-- The identification keeps the labelling. -/
@[simp]
theorem admissibleEquiv_symm_val (L : ℕ)
    (x : {c : StringNet.Edge L → Bool // StringNet.IsAdmissible c}) :
    ((admissibleEquiv L).symm x).1 = x.1 := rfl

/-- The state space of the model as the functions of the admissible labellings. -/
noncomputable def stateEquiv (L : ℕ) :
    EuclideanSpace ℂ (StringNet.Labelling L) ≃ₗ[ℂ]
      ({c : TorusEdge L L → Bool // IsAdmissible c} → ℂ) :=
  (WithLp.linearEquiv 2 ℂ _).trans (LinearEquiv.funCongrLeft ℂ ℂ (admissibleEquiv L))

/-- The F-symbols of the model at `s = p.s` are the corner weights. -/
theorem fSymbol_eq (p : Param ℂ) (c l x y x' y' : Bool) :
    StringNet.fSymbol p.s x' c y l x y' = labelledCorner p c l x y x' y' := by
  have hs : p.s ≠ 0 := left_ne_zero_of_mul (by rw [p.s_mul_sInv]; exact one_ne_zero)
  have h1 : (p.s ^ 2)⁻¹ = p.s ^ 2 - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination p.s_pow_four)
  have h2 : p.s⁻¹ = p.s ^ 3 - p.s :=
    inv_eq_of_mul_eq_one_right (by linear_combination p.s_pow_four)
  cases c <;> cases l <;> cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [StringNet.fSymbol, StringNet.vertexAllowed, labelledCorner, corner, admissible, block,
      Param.d, Param.sInv, div_eq_mul_inv, h1, h2]

variable [NeZero L]

/-- A matrix on the admissible labellings as an operator of the model. -/
noncomputable def transport (L : ℕ) [NeZero L] :
    Matrix {c : TorusEdge L L → Bool // IsAdmissible c}
      {c : TorusEdge L L → Bool // IsAdmissible c} ℂ →ₐ[ℂ]
      Module.End ℂ (EuclideanSpace ℂ (StringNet.Labelling L)) :=
  (LinearEquiv.conjAlgEquiv ℂ (stateEquiv L).symm).toAlgHom.comp Matrix.toLinAlgEquiv'.toAlgHom

theorem transport_apply (M : Matrix {c : TorusEdge L L → Bool // IsAdmissible c}
    {c : TorusEdge L L → Bool // IsAdmissible c} ℂ) :
    transport L M = (stateEquiv L).symm.conj (Matrix.toLin' M) := rfl

/-- A carried matrix is the operator of the matrix with renamed rows and columns. -/
theorem transport_eq_toEuclideanLin (M : Matrix {c : TorusEdge L L → Bool // IsAdmissible c}
    {c : TorusEdge L L → Bool // IsAdmissible c} ℂ) :
    transport L M = Matrix.toEuclideanLin
      (M.submatrix (admissibleEquiv L).symm (admissibleEquiv L).symm) := by
  refine LinearMap.ext fun v => ?_
  apply (WithLp.linearEquiv 2 ℂ _).injective
  funext c
  simp only [transport_apply, LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.symm_symm, Matrix.toLin'_apply, Matrix.toLpLin_apply]
  simp [stateEquiv, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.mulVec,
    dotProduct, Matrix.submatrix_apply]
  refine Fintype.sum_equiv (admissibleEquiv L) _ _ fun d => ?_
  simp

/-- A loop of the model is the operator of the matrix of the loop of that face, or the identity
for the trivial label. -/
theorem loopOperator_eq (p : Param ℂ) (hL : L ≠ 1) (a : Bool) (f : ZMod L × ZMod L) :
    StringNet.loopOperator p.s a f =
      transport L (if a then entryMatrix p hL hL f else 1) := by
  classical
  rw [transport_eq_toEuclideanLin, StringNet.loopOperator]
  congr 1
  ext ⟨c', hc'⟩ ⟨c, hc⟩
  rw [Matrix.of_apply, Matrix.submatrix_apply]
  simp only [fSymbol_eq]
  set h := face (a := L) (b := L) hL hL f with hh
  have hprod : ∀ x : Bool, ∏ k, labelledCorner p x (c (StringNet.plaquetteLeg f k))
      (c (StringNet.plaquetteSide f k)) (c (StringNet.plaquetteSide f (k + 1)))
      (c' (StringNet.plaquetteSide f k)) (c' (StringNet.plaquetteSide f (k + 1))) =
      labelledWeight p x (c ∘ h.leg) (c ∘ h.side) (c' ∘ h.side) := fun _ => rfl
  rw [hprod]
  have hoff : (∀ e, (∀ k, StringNet.plaquetteSide f k ≠ e) → c' e = c e) ↔
      h.relabel c' (c ∘ h.side) = c := by
    constructor
    · intro H
      funext e
      by_cases he : ∃ k, h.side k = e
      · obtain ⟨k, rfl⟩ := he
        simp
      · push Not at he
        rw [h.relabel_of_forall_ne _ _ he]
        exact H e he
    · intro H e he
      conv_rhs => rw [← H]
      exact (h.relabel_of_forall_ne _ _ (fun k => he k)).symm
  have hadm : IsAdmissible c := (isAdmissible_iff c).1 hc
  cases a
  · simp only [Bool.false_eq_true, if_false, Matrix.one_apply]
    have hw := h.admissibleAt_iff c |>.1 (admissibleAt_of_isAdmissible hL hL f hadm)
    by_cases hcc : c' = c
    · subst hcc
      rw [if_pos (fun _ _ => rfl), if_pos rfl]
      simp [labelledWeight, labelledCorner, hw]
    · rw [if_neg (c := (admissibleEquiv L).symm ⟨c', hc'⟩ = (admissibleEquiv L).symm ⟨c, hc⟩)
        fun e => hcc (by simpa using congrArg Subtype.val e)]
      split_ifs with H
      · have : ∃ k, c' (h.side k) ≠ c (h.side k) := by
          by_contra hne
          push Not at hne
          refine hcc (funext fun e => ?_)
          by_cases he : ∃ k, h.side k = e
          · obtain ⟨k, rfl⟩ := he
            exact hne k
          · push Not at he
            exact H e fun k => he k
        obtain ⟨k, hk⟩ := this
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp only [labelledCorner, Bool.false_eq_true, if_false, Function.comp_apply]
        refine if_neg fun hh => hk ?_
        simp only [Bool.and_eq_true, beq_iff_eq] at hh
        exact hh.1.2.symm
      · rfl
  · simp only [if_true, entryMatrix, Matrix.of_apply, entry, Hexagon.loop_indicator,
      admissibleEquiv_symm_val, ← hh, hoff]
    by_cases H : h.relabel c' (c ∘ h.side) = c
    swap
    · rw [if_neg H]
      exact (if_neg H).symm
    rw [if_pos H]
    refine Eq.trans ?_ (if_pos H).symm
    have hlegs : c' ∘ h.leg = c ∘ h.leg := funext fun k => by
      rw [Function.comp_apply, Function.comp_apply]
      conv_rhs => rw [← H]
      rw [h.relabel_leg]
    change _ = weight p (c' ∘ h.leg) (c' ∘ h.side) (c ∘ h.side)
    rw [hlegs, weight_comm, labelledWeight_true]

/-- The plaquette operator of the model is the matrix `(1 + d B) / (1 + d²)` of its face. -/
theorem plaquetteOperator_eq (p : Param ℂ) (hL : L ≠ 1) (f : ZMod L × ZMod L) :
    StringNet.plaquetteOperator p.s f = transport L (plaquetteMatrix p hL hL f) := by
  rw [StringNet.plaquetteOperator, Fintype.sum_bool, loopOperator_eq p hL, loopOperator_eq p hL,
    plaquetteMatrix, map_smul, map_add, map_smul]
  simp only [StringNet.labelDim, if_true, Bool.false_eq_true, if_false, Param.d]
  match_scalars <;> field_simp

/-- At unit coupling the Hamiltonian, less one for each face, is minus the sum of the plaquette
operators. -/
theorem hamiltonian_one_sub (s : ℂ) :
    StringNet.hamiltonian (L := L) 1 s - ((L : ℂ) ^ 2) • 1 =
      -∑ f : ZMod L × ZMod L, StringNet.plaquetteOperator s f := by
  rw [StringNet.hamiltonian, one_smul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  rw [sq]
  abel

/-- The Hamiltonian of the model, less one for each face, is minus the sum of the matrices of all
faces. -/
theorem hamiltonian_eq (p : Param ℂ) (hL : L ≠ 1) :
    StringNet.hamiltonian (L := L) 1 p.s - ((L : ℂ) ^ 2) • 1 =
      transport L (hamiltonianMatrix p hL hL) := by
  simp only [hamiltonian_one_sub, hamiltonianMatrix, map_neg, map_sum, plaquetteOperator_eq p hL]

/-- Eigenspaces are carried along a change of space. -/
theorem eigenspace_conj {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (U : V ≃ₗ[K] W) (T : Module.End K V) (μ : K) :
    Module.End.eigenspace (U.conj T) μ = (Module.End.eigenspace T μ).map U.toLinearMap := by
  ext w
  rw [Submodule.mem_map_equiv, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    LinearEquiv.conj_apply_apply, ← U.eq_symm_apply, map_smul]

/-- Hermitian matrices and symmetric operators correspond. -/
theorem isSymmetric_transport_iff (M : Matrix {c : TorusEdge L L → Bool // IsAdmissible c}
    {c : TorusEdge L L → Bool // IsAdmissible c} ℂ) :
    (transport L M).IsSymmetric ↔ M.IsHermitian := by
  rw [transport_eq_toEuclideanLin, Matrix.isSymmetric_toEuclideanLin_iff]
  exact ⟨fun h => by simpa using h.submatrix (admissibleEquiv L), fun h => h.submatrix _⟩

end YangLeeNet
