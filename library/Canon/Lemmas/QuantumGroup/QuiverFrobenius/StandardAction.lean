/-
The standard actions on quantum differential operators on quivers.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FullVector
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionValues

/-!
# The standard action on `D_q(Mat(Q, d))` and `D_q(Mat(Q, d))°`

At a vertex `w` the coefficients of the representations at all vertices gauge the constant
matrices of generators inside the convolution algebra of maps out of the quantum group at `w`, so
they define a homomorphism into it, that is a module algebra.

* `QuantumGroup.QuiverFrobenius.exists_standardAction`, `exists_standardAction_localized`: the
  standard actions exist.
* `QuantumGroup.QuiverFrobenius.actionHom_gen`: their homomorphisms to the convolution algebras.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver WithConv Coalgebra

namespace QuantumGroup.QuiverFrobenius

open ReductiveDatum

section Full

variable {V : Type*} [DecidableEq V] (d : V → ℕ) (q : ℂˣ) (w r : V)

/-- The representation of Lusztig's quantum group at `w` on the space at `r`. -/
def fullVertexRep : LusztigUq (gl (d w)).latticeDatum q →ₐ[ℂ] Matrix (Fin (d r)) (Fin (d r)) ℂ :=
  extendRep d w r (fullVectorRep (d w) q)

/-- The representation of Lusztig's quantum group at `w` on the dual of the space at `r`. -/
def fullDualVertexRep :
    LusztigUq (gl (d w)).latticeDatum q →ₐ[ℂ] Matrix (Fin (d r)) (Fin (d r)) ℂ :=
  extendRep d w r (fullDualVectorRep (d w) q)

theorem fullVertexRep_ofRestricted (u : VertexUq d q w) :
    fullVertexRep d q w r (LusztigUq.ofRestricted _ q u) = vertexRep d q w r u :=
  extendRep_apply_map d w r _ (fullVectorRep_ofRestricted (d w) q) u

theorem fullDualVertexRep_ofRestricted (u : VertexUq d q w) :
    fullDualVertexRep d q w r (LusztigUq.ofRestricted _ q u) = dualVertexRep d q w r u :=
  extendRep_apply_map d w r _ (fullDualVectorRep_ofRestricted (d w) q) u

end Full

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ}

theorem fullVertexRep_K (w r : Q.I₀) (μ : (Fin (d w) → ℤ) →+ ℤ) :
    fullVertexRep d q w r (LusztigUq.K _ q μ) =
      diagonal fun i => ((q ^ vertexWeight w r μ i : ℂˣ) : ℂ) := by
  rw [← LusztigUq.ofRestricted_K, fullVertexRep_ofRestricted, vertexRep_K]
  refine congrArg diagonal (funext fun i => ?_)
  rw [vertexWeight]
  split_ifs <;> simp

theorem fullDualVertexRep_K_neg (w r : Q.I₀) (μ : (Fin (d w) → ℤ) →+ ℤ) :
    fullDualVertexRep d q w r (LusztigUq.K _ q (-μ)) =
      diagonal fun i => ((q ^ (- -vertexWeight w r μ i) : ℂˣ) : ℂ) := by
  rw [← LusztigUq.ofRestricted_K, fullDualVertexRep_ofRestricted, dualVertexRep_K]
  refine congrArg diagonal (funext fun i => ?_)
  rw [vertexWeight]
  split_ifs <;> simp

theorem fullVertexRep_binom (w r : Q.I₀) (μ : (Fin (d w) → ℤ) →+ ℤ) (t : ℕ) :
    fullVertexRep d q w r (LusztigUq.binom _ q μ t) =
      diagonal fun i => qBinomialInt q (vertexWeight w r μ i) t := by
  by_cases h : r = w
  · subst h
    rw [fullVertexRep, extendRep_self, fullVectorRep_binom]
    simp [vertexWeight]
  · rw [fullVertexRep, extendRep_ne d h, scalarRep_apply, LusztigUq.counit_binom,
      smul_one_eq_diagonal]
    simp only [vertexWeight, dif_neg h, qBinomialInt_zero]

theorem fullDualVertexRep_binom (w r : Q.I₀) (μ : (Fin (d w) → ℤ) →+ ℤ) (t : ℕ) :
    fullDualVertexRep d q w r (LusztigUq.binom _ q μ t) =
      diagonal fun i => qBinomialInt q (-vertexWeight w r μ i) t := by
  by_cases h : r = w
  · subst h
    rw [fullDualVertexRep, extendRep_self, fullDualVectorRep_binom]
    simp [vertexWeight]
  · rw [fullDualVertexRep, extendRep_ne d h, scalarRep_apply, LusztigUq.counit_binom,
      smul_one_eq_diagonal]
    simp only [vertexWeight, dif_neg h, neg_zero, qBinomialInt_zero]

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A matrix from `r` to `c` that a homomorphism `θ` to the convolution algebra at `w` gauges. -/
def IsActionGauged (w : Q.I₀) (θ : A →ₐ[ℂ] WithConv (VertexUq d q w →ₗ[ℂ] A)) {r c : Q.I₀}
    (M : Matrix (Fin (d r)) (Fin (d c)) A) : Prop :=
  IsGaugedBy (vertexRep d q w r) (dualVertexRep d q w c) θ M

theorem IsActionGauged.apply {w : Q.I₀} {θ : A →ₐ[ℂ] WithConv (VertexUq d q w →ₗ[ℂ] A)}
    {r c : Q.I₀} {M : Matrix (Fin (d r)) (Fin (d c)) A} (hM : IsActionGauged w θ M)
    (i : Fin (d r)) (j : Fin (d c)) (h : VertexUq d q w) :
    (θ (M i j)).ofConv h = actSum w M i j h :=
  IsGaugedBy.apply hM i j h

/-- A standard action from homomorphisms to the convolution algebras that gauge the matrices of
generators. -/
theorem exists_standardAction_of_gauge (G : Q.MatrixFamily d A)
    (θ : ∀ w, A →ₐ[ℂ] WithConv (LusztigUq (gl (d w)).latticeDatum q →ₗ[ℂ] A))
    (hs : Algebra.adjoin ℂ (gaugedEntries (fullVertexRep d q) (fullDualVertexRep d q) θ) = ⊤)
    (hG : ∀ w x, IsGaugedBy (fullVertexRep d q w (Q.doubledSource x))
      (fullDualVertexRep d q w (Q.doubledTarget x)) (θ w) (G x)) :
    ∃ ρ : QuantumGlModuleAlgebra q d A, IsStandardAction G ρ := by
  obtain ⟨τ, hτ, hcomm⟩ := exists_moduleAlgebra_of_gauge _ _ θ hs
    (fun u w r huw => commute_extendRep d w r huw) (fun u w r huw => commute_extendRep d w r huw)
  let ρ : QuantumGlModuleAlgebra q d A := ⟨τ, hcomm⟩
  have key : ∀ w x i j (h : VertexUq d q w),
      (ρ.atVertex w).act h (G x i j) = actSum w (G x) i j h := fun w x i j h => by
    refine (hτ w (LusztigUq.ofRestricted _ q h) _).trans (((hG w x).apply i j _).trans ?_)
    rw [kronRep_apply_map _ (fullVertexRep_ofRestricted d q w _)
      (fullDualVertexRep_ofRestricted d q w _)]
    rfl
  refine ⟨ρ, fun w x i j μ => ?_, fun w x i j μ t => ?_, fun w x i j p => ?_, fun w x i j p => ?_,
    fun w x i j p => ?_, fun w x i j p => ?_, fun w x i j p m hm => ?_⟩
  · rw [key, actSum_K]
  · refine (hτ w _ _).trans (((hG w x).apply i j _).trans ?_)
    rw [LusztigUq.kronRep_binom (fullVertexRep_K w _ μ) (fullDualVertexRep_K_neg w _ μ)
      (fullVertexRep_binom w _ μ) (fullDualVertexRep_binom w _ μ),
      Fintype.sum_eq_single (i, j) fun y hy => by rw [diagonal_apply_ne _ hy, zero_smul],
      diagonal_apply_eq, sub_eq_add_neg]
  · rw [key, actSum_E_one]
  · rw [key, actSum_F_one]
  · rw [key, actSum_E_two]
  · rw [key, actSum_F_two]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact ⟨(key _ _ _ _ _).trans (actSum_E_high ..), (key _ _ _ _ _).trans (actSum_F_high ..)⟩

variable [LinearOrder Q.I₁]

/-- The coefficients at `w` gauge a family of constants. -/
theorem IsQuiverFamily.gauge_constHom {G : Q.MatrixFamily d A} (h : IsQuiverFamily q G)
    (w : Q.I₀) :
    IsQuiverFamily q (gaugeFamily (fun v => rowCoeff A (fullVertexRep d q w v))
      (fun v => colCoeff A (fullDualVertexRep d q w v))
      fun x => (G x).map (constHom (k := ℂ) (H := LusztigUq (gl (d w)).latticeDatum q))) :=
  (h.map (constHom (k := ℂ) (H := LusztigUq (gl (d w)).latticeDatum q) (A := A))).gauge
    (isExchangeFamily_extendRep d q w A (isExchangePair_full (d w) q)) fun x v i j a b => by
      rw [Matrix.map_apply]
      exact commute_constHom_rowCoeff _ _ a b

/-- The coefficients at `w` gauge a family of constants with its inverse matrices. -/
theorem IsLocalizedFamily.gauge_constHom {G : Q.MatrixFamily d A}
    {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) A}
    {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) A}
    (h : IsLocalizedFamily q G Gs Gt) (w : Q.I₀) :
    IsLocalizedFamily q (gaugeFamily (fun v => rowCoeff A (fullVertexRep d q w v))
        (fun v => colCoeff A (fullDualVertexRep d q w v))
        fun x => (G x).map (constHom (k := ℂ) (H := LusztigUq (gl (d w)).latticeDatum q)))
      (fun e => rowCoeff A (fullVertexRep d q w (Q.s e)) * (Gs e).map constHom *
        colCoeff A (fullDualVertexRep d q w (Q.s e)))
      fun e => rowCoeff A (fullVertexRep d q w (Q.t e)) * (Gt e).map constHom *
        colCoeff A (fullDualVertexRep d q w (Q.t e)) :=
  (h.map (constHom (k := ℂ) (H := LusztigUq (gl (d w)).latticeDatum q) (A := A))).gauge
    (isExchangeFamily_extendRep d q w A (isExchangePair_full (d w) q)) fun x v i j a b => by
      rw [Matrix.map_apply]
      exact commute_constHom_rowCoeff _ _ a b

variable (Q d q)

/-- The standard action on `D_q(Mat(Q, d))` exists. -/
theorem exists_standardAction :
    ∃ ρ : QuantumGlModuleAlgebra q d (QuantumQuiverAlgebra q Q d),
      IsStandardAction (QuantumQuiverAlgebra.gen q Q d) ρ := by
  let g := QuantumQuiverAlgebra.gen q Q d
  have hfam := (isQuiverFamily_gen (q := q) (Q := Q) (d := d)).gauge_constHom
  let θ := fun w => quiverLift _ (hfam w)
  have hgen : ∀ w x, IsGaugedBy (fullVertexRep d q w _) (fullDualVertexRep d q w _) (θ w) (g x) :=
    fun w x => Matrix.ext fun i j => quiverLift_gen _ (hfam w) x i j
  refine exists_standardAction_of_gauge g θ (eq_top_iff.2 ?_) hgen
  rintro a -
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ a
  induction b using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | grade1 e => exact Algebra.subset_adjoin ⟨_, _, g e.1, e.2.1, e.2.2, fun w => hgen w e.1, rfl⟩
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- The standard action on `D_q(Mat(Q, d))°` exists. -/
theorem exists_standardAction_localized :
    ∃ ρ : QuantumGlModuleAlgebra q d (LocalizedQuantumQuiverAlgebra q Q d),
      IsStandardAction (LocalizedQuantumQuiverAlgebra.gen q Q d) ρ := by
  let g := LocalizedQuantumQuiverAlgebra.gen q Q d
  have hfam := (isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).gauge_constHom
  let θ := fun w => localizedLift _ _ _ (hfam w)
  have hgen : ∀ w x, IsGaugedBy (fullVertexRep d q w _) (fullDualVertexRep d q w _) (θ w) (g x) :=
    fun w x => Matrix.ext fun i j => localizedLift_gen _ (hfam w) x i j
  have hs : ∀ w e, IsGaugedBy (fullVertexRep d q w _) (fullDualVertexRep d q w _) (θ w)
      (genSourceInv q Q d e) := fun w e =>
    Matrix.ext fun i j => localizedLift_genSourceInv _ (hfam w) e i j
  have ht : ∀ w e, IsGaugedBy (fullVertexRep d q w _) (fullDualVertexRep d q w _) (θ w)
      (genTargetInv q Q d e) := fun w e =>
    Matrix.ext fun i j => localizedLift_genTargetInv _ (hfam w) e i j
  refine exists_standardAction_of_gauge g θ (eq_top_iff.2 ?_) hgen
  rintro a -
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ a
  induction b using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | grade1 e =>
    rcases e with ⟨x, i, j⟩ | ⟨e, i, j⟩ | ⟨e, i, j⟩
    · exact Algebra.subset_adjoin ⟨_, _, g x, i, j, fun w => hgen w x, rfl⟩
    · exact Algebra.subset_adjoin ⟨_, _, genSourceInv q Q d e, i, j, fun w => hs w e, rfl⟩
    · exact Algebra.subset_adjoin ⟨_, _, genTargetInv q Q d e, i, j, fun w => ht w e, rfl⟩
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

variable {Q d q}

omit [LinearOrder Q.I₁] in
/-- The homomorphism to the convolution algebra of a standard action gauges the generators. -/
theorem actionHom_gen {G : Q.MatrixFamily d A} {ρ : QuantumGlModuleAlgebra q d A}
    (hρ : IsStandardAction G ρ) (w : Q.I₀) (x : Q.I₁ ⊕ Q.I₁) :
    IsActionGauged w (actionHom (ρ.atVertex w)) (G x) :=
  Matrix.ext fun i j => WithConv.ext (LinearMap.ext fun h => by
    rw [Matrix.map_apply, actionHom_apply, act_gen_eq w hρ, coeff_conj_apply]
    rfl)

omit [LinearOrder Q.I₁] in
/-- A standard action is given by the representations of Lusztig's quantum group at the two ends. -/
theorem fullAct_gen_eq {G : Q.MatrixFamily d A} {ρ : QuantumGlModuleAlgebra q d A}
    (hρ : IsStandardAction G ρ) (w : Q.I₀) (x : Q.I₁ ⊕ Q.I₁)
    (h : LusztigUq (gl (d w)).latticeDatum q) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) :
    (ρ.fullAtVertex w).act h (G x i j) =
      ∑ y, kronRep (fullVertexRep d q w _) (fullDualVertexRep d q w _) h y (i, j) •
        G x y.1 y.2 := by
  have hh : h ∈ Algebra.adjoin ℂ _ :=
    LusztigUq.adjoin_range_ofRestricted_union (gl (d w)).latticeDatum q ▸ Algebra.mem_top
  induction hh using Algebra.adjoin_induction generalizing i j with
  | mem h hh =>
    obtain ⟨u, rfl⟩ | ⟨μ, t, rfl⟩ := hh
    · rw [kronRep_apply_map _ (fullVertexRep_ofRestricted d q w _)
        (fullDualVertexRep_ofRestricted d q w _)]
      exact act_gen_eq w hρ x i j u
    · rw [hρ.act_binom, LusztigUq.kronRep_binom (fullVertexRep_K w _ μ)
        (fullDualVertexRep_K_neg w _ μ) (fullVertexRep_binom w _ μ) (fullDualVertexRep_binom w _ μ),
        Fintype.sum_eq_single (i, j) fun y hy => by rw [diagonal_apply_ne _ hy, zero_smul],
        diagonal_apply_eq, sub_eq_add_neg]
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, Fintype.sum_eq_single (i, j)]
    · simp [Matrix.algebraMap_matrix_apply, Module.algebraMap_end_apply]
    · intro y hy
      simp [Matrix.algebraMap_matrix_apply, hy]
  | add g h _ _ hg hh =>
    simp only [map_add, LinearMap.add_apply, hg, hh, Matrix.add_apply, add_smul,
      Finset.sum_add_distrib]
  | mul g h _ _ hg hh =>
    simp only [map_mul, Module.End.mul_apply, hh, map_sum, map_smul, hg, Matrix.mul_apply,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]

end QuantumGroup.QuiverFrobenius

end
