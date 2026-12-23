import Canon.Lemmas.QuantumAffine.DrinfeldMonomial
import Canon.Lemmas.QuantumAffine.HighestEigenvector
import Canon.Lemmas.QuantumAffine.NodeDecomposition
import Canon.Lemmas.QuantumAffine.OfModule
import Canon.Lemmas.QuantumGroup.QuantumAffine.HighestWeightVector
import Canon.Lemmas.QuantumLoop.HighestVector

/-!
# The eigenvalues of a type 1 module are monomials

In a finite-dimensional type 1 module every eigenvalue of the Cartan series is that of a
monomial, and a common eigenvector that the currents `x⁺` at node `i` kill modulo a stable
subspace has an `i`-dominant monomial.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- `q_i - q_i⁻¹` is nonzero when `q` is not a root of unity. -/
theorem qPow_sub_inv_ne_zero (hq : ¬ IsOfFinOrder q) (i : I) :
    (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0 := by
  simpa [qPow] using sub_inv_pow_ne_zero (K := ℂ) hq (C.d_pos i)

/-- The powers `q_i ^ k`, `k > 0`, are not one. -/
theorem qPow_pow_ne_one (hq : ¬ IsOfFinOrder q) (i : I) (k : ℕ) (hk : k ≠ 0) :
    (qPow C q i : ℂ) ^ k ≠ 1 := fun h => by
  refine hq (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨C.d i * k, Nat.mul_pos (C.d_pos i) (Nat.pos_of_ne_zero hk), Units.ext ?_⟩)
  simpa [qPow, pow_mul] using h

/-- On a type 1 module a zero mode has only integral powers of `q_i` as eigenvalues. -/
theorem exists_zpow_of_maxGenEigenspace_ne_bot (h1 : IsTypeOne C q V) {i : I} {c : ℂ}
    (hc : (phiMode C q V 1 i 0).maxGenEigenspace c ≠ ⊥) :
    ∃ z : ℤ, c = (qPow C q i : ℂ) ^ z := by
  by_contra hne
  push Not at hne
  refine hc (eq_bot_iff.mpr fun u hu => ?_)
  refine Submodule.disjoint_def.mp
    ((End.independent_maxGenEigenspace (phiMode C q V 1 i 0)) c) u hu ?_
  refine (?_ : (⊤ : Submodule ℂ V) ≤ _) Submodule.mem_top
  rw [← h1.2]
  refine iSup_le fun y => le_trans (fun v hv => ?_)
    (le_iSup₂_of_le ((qPow C q i : ℂ) ^ y i) (fun he => hne (y i) he.symm) le_rfl)
  refine End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr ?_)
  simpa [phiMode, phi_zero] using! hv i

variable (C q V) in
/-- The operators of node `i` on a type 1 module as a rank-one module of type one. -/
noncomputable def nodeModule (h1 : IsTypeOne C q V)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) (i : I) :
    RankOne.SlTwoModule (qPow C q i) (hq i) V where
  raise n := Algebra.lsmul ℂ ℂ V (x C q 1 i n)
  lower n := Algebra.lsmul ℂ ℂ V (x C q (-1) i n)
  imag := imagMode C q V i
  plus := phiMode C q V 1 i
  minus := phiMode C q V (-1) i
  relations := slTwoRelations_node h1.1 hq i
  plus_zero_mul_minus_zero := phiMode_zero_mul 1 i
  weight _ hp := exists_zpow_of_maxGenEigenspace_ne_bot h1 fun h => hp
    (eq_bot_iff.mpr fun _ hu => h ▸ (Submodule.mem_iInf _).mp hu (.inl ((), 0)))

variable [FiniteDimensional ℂ V]

/-- A common eigenvector modulo a stable subspace that the currents `x⁺` at node `i` kill has the
series of a product of variables at node `i`. -/
theorem exists_variablesAt_of_singular (h1 : IsTypeOne C q V) (hq : ¬ IsOfFinOrder q) (i : I)
    {N : Submodule ℂ V}
    (hN : (nodeModule C q V h1 (qPow_sub_inv_ne_zero hq) i).action.IsStable N) {v : V}
    {p : CartanIndex I → ℂ} (hv : v ∉ N) (hplus : ∀ n, x C q 1 i n • v ∈ N)
    (hp : ∀ y, (loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).cartan y v - p y • v ∈ N) :
    ∃ μ : Multiset ℂˣ, ∀ n,
      p (.inl (i, n)) = monomialEigen C.d q (variablesAt i μ) (.inl (i, n)) ∧
        p (.inr (i, n)) = monomialEigen C.d q (variablesAt i μ) (.inr (i, n)) := by
  set hq' := qPow_sub_inv_ne_zero (C := C) hq
  set T := (nodeModule C q V h1 hq' i).quotient hN
  have hv' : N.mkQ v ≠ 0 := fun h => hv ((Submodule.Quotient.mk_eq_zero N).mp h)
  have hpl : ∀ s, T.plus s (N.mkQ v) = p (.inl (i, s)) • N.mkQ v := fun s =>
    (Submodule.Quotient.eq N).mpr (hp (.inl (i, s)))
  have hmi : ∀ s, T.minus s (N.mkQ v) = p (.inr (i, s)) • N.mkQ v := fun s =>
    (Submodule.Quotient.eq N).mpr (hp (.inr (i, s)))
  obtain ⟨z, hz⟩ := T.weight (fun y => p (nodeIndex i y)) <|
    LoopAction.lSpace_ne_bot_of_eigenvector hv' fun y => by
      rcases y with ⟨⟨⟩, s⟩ | ⟨⟨⟩, s⟩
      exacts [hpl s, hmi s]
  obtain ⟨R, hR, -, hR0, hR1, hR2, -⟩ := QuantumLoop.exists_monic_drinfeld_of_relations
    (qPow C q i).ne_zero (qPow_pow_ne_one hq i) T.relations.minus_zero_mul_plus_zero
    T.plus_zero_mul_minus_zero T.relations.plus_zero_lowering T.relations.natCast_smul_plus
    T.relations.natCast_smul_minus T.relations.imag_lowering T.relations.lowering_exchange
    T.relations.commutator hv' (fun a => (Submodule.Quotient.mk_eq_zero N).mpr (hplus a)) hpl hmi hz
  obtain ⟨μ, hμ⟩ := exists_variables_of_drinfeld (I := I) (q := qPow C q i) hR hR0 hR1 hR2
  obtain ⟨hμ1, hμ2⟩ := hμ (fun j => q ^ C.d j) i rfl
  exact ⟨μ, fun n => ⟨by simpa [monomialEigen] using congrArg (PowerSeries.coeff n) hμ1,
    by simpa [monomialEigen] using congrArg (PowerSeries.coeff n) hμ2⟩⟩

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- A common eigenvector killed by all `x⁺` modulo a stable subspace has a dominant monomial. -/
theorem exists_dominant_of_singular (h1 : IsTypeOne C q V) (hq : ¬ IsOfFinOrder q)
    {N : Submodule ℂ V}
    (hN : (loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).IsStable N) {v : V}
    {p : CartanIndex I → ℂ} (hv : v ∉ N) (hplus : ∀ j n, x C q 1 j n • v ∈ N)
    (hp : ∀ y, (loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).cartan y v - p y • v ∈ N) :
    ∃ m, 0 ≤ m ∧ p = monomialEigen C.d q m := by
  choose μ hμ using fun i => exists_variablesAt_of_singular h1 hq i (N := N)
    ⟨fun _ n => hN.xPlus i n, fun _ n => hN.xMinus i n, fun y => by
      rcases y with ⟨_, s⟩ | ⟨_, s⟩
      exacts [hN.cartan (.inl (i, s)), hN.cartan (.inr (i, s))]⟩ hv (hplus i) hp
  refine ⟨∑ i, variablesAt i (μ i), Finset.sum_nonneg fun i _ => variablesAt_nonneg i _, ?_⟩
  have hsum : ∀ (r : I → ℂˣ) (j : I), monomialSeries r j (∑ i, variablesAt i (μ i)) =
      monomialSeries r j (variablesAt j (μ j)) := fun r j => by
    rw [map_sum, Finset.sum_eq_single j (fun i _ h => monomialSeries_variablesAt_ne r h _)
      fun h => absurd (Finset.mem_univ j) h]
  funext y
  rcases y with ⟨j, n⟩ | ⟨j, n⟩
  · rw [(hμ j n).1]
    simp only [monomialEigen, Sum.elim_inl, hsum]
  · rw [(hμ j n).2]
    simp only [monomialEigen, Sum.elim_inr, monomialSeriesInfty, AddMonoidHom.comp_apply,
      invertPoints_variablesAt, map_sum]
    rw [Finset.sum_eq_single j (fun i _ h => monomialSeries_variablesAt_ne _ h _)
      fun h => absurd (Finset.mem_univ j) h]

variable (hC : C.IsFiniteType) (hsh : ShortStrings C.cartan C.d)
include hC hsh

/-- **Every eigenvalue of a type 1 module is a monomial.** -/
theorem exists_monomial (h1 : IsTypeOne C q V) (hq : ¬ IsOfFinOrder q) {p : CartanIndex I → ℂ}
    (hp : (loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).lSpace p ≠ ⊥) :
    ∃ m, p = monomialEigen C.d q m := by
  refine LoopAction.exists_monomial_of_lSpace_ne_bot (hC.det_cartan_pos.ne') C.cartan_diag
    C.cartan_nonpos C.d_pos hq (fun i => sub_inv_pow_ne_zero hq (C.d_pos i)) hsh ?_ ?_ hp
  · intro r hr i
    obtain ⟨z, hz⟩ := exists_zpow_of_lSpace_ne_bot h1 (qPow_sub_inv_ne_zero hq) hr i
    exact ⟨z, by rw [hz, zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val]; rfl⟩
  · exact fun N hN v r hv hplus hr =>
      (exists_dominant_of_singular h1 hq hN hv hplus hr).imp fun m hm => hm.2

/-- A common eigenvector killed by the `x⁺` at node `i` modulo a subspace stable for node `i`
has an `i`-dominant monomial. -/
theorem exists_dominantAt_of_singular (h1 : IsTypeOne C q V) (hq : ¬ IsOfFinOrder q) (i : I)
    {N : Submodule ℂ V}
    (hN : ((loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).onlyAt i).IsStable N) {v : V}
    {p : CartanIndex I → ℂ} (hv : v ∉ N) (hplus : ∀ n, x C q 1 i n • v ∈ N)
    (hp : ∀ y, (loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).cartan y v - p y • v ∈ N) :
    ∃ m, (∀ a, 0 ≤ m (i, a)) ∧ p = monomialEigen C.d q m := by
  set hq' := qPow_sub_inv_ne_zero (C := C) hq
  set A := loopAction C q V h1.1 hq'
  have hne : A.lSpace p ≠ ⊥ := by
    intro h0
    refine LoopAction.lSpace_ne_bot_of_eigenvector (A := LoopAction.quotient hN)
      (v := N.mkQ v) (fun h => hv ((Submodule.Quotient.mk_eq_zero N).mp h))
      (fun y => (Submodule.Quotient.eq N).mpr (hp y)) (Submodule.finrank_eq_zero.mp ?_)
    have h := LoopAction.finrank_lSpace_add (A := A.onlyAt i) hN p
    rw [show (A.onlyAt i).lSpace p = ⊥ from h0, finrank_bot] at h
    omega
  obtain ⟨m, rfl⟩ := exists_monomial hC hsh h1 hq hne
  have hX : ∀ n, N ≤ N.comap (A.xPlus i n) := fun n w hw => by
    simpa [LoopAction.onlyAt] using! hN.xPlus i n hw
  have hY : ∀ n, N ≤ N.comap (A.xMinus i n) := fun n w hw => by
    simpa [LoopAction.onlyAt] using! hN.xMinus i n hw
  obtain ⟨μ, hμ⟩ := exists_variablesAt_of_singular h1 hq i (N := N)
    ⟨fun _ n => hX n, fun _ n => hY n, fun y => by
      rcases y with ⟨_, s⟩ | ⟨_, s⟩
      exacts [hN.cartan (.inl (i, s)), hN.cartan (.inr (i, s))]⟩ hv hplus hp
  refine ⟨m, fun a => ?_, rfl⟩
  have hnode : nodeExponent i m = nodeExponent i (variablesAt i μ) := by
    refine monomialEigen_injective (K := ℂ) (d := fun _ : Unit => 1) (q := q ^ C.d i)
      (fun _ => one_pos) (fun h => hq (h.of_pow (C.d_pos i).ne')) ?_
    rw [monomialEigen_nodeExponent, monomialEigen_nodeExponent]
    funext y
    rcases y with ⟨⟨⟩, n⟩ | ⟨⟨⟩, n⟩
    exacts [(hμ n).1, (hμ n).2]
  have h2 := DFunLike.congr_fun hnode ((), a)
  rw [nodeExponent_apply, nodeExponent_apply] at h2
  rw [h2]
  exact variablesAt_nonneg i μ (i, a)

end QuantumGroup.QuantumAffine
