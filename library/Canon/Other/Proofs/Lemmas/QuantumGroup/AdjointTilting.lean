import Canon.Other.Proofs.Lemmas.HopfAlgebra.IndecomposableNegligible
import Canon.Other.Proofs.Lemmas.HopfAlgebra.NegligibleRetract
import Canon.Other.Proofs.Lemmas.QuantumGroup.AdjointWeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumDimensionFormula
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Twist
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Existence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Negligible
import Mathlib.LinearAlgebra.PID

/-!
# The indecomposable tilting module of the highest root

For a simply-laced datum suppose that the quantum dimension of the Weyl module `W` of the highest
root is `-1` and that the vectors of `W` on which the algebra acts by the counit form a line. Then
`T` of the highest root is an extension of a trivial line by `W`: the universal extension of `W` by
trivial modules has no invariant vectors outside `W`, and as it is self-dual it adds as many lines
as it has invariant vectors. So its quantum dimension is zero and it is negligible.

## Main statements

* `Canon.LusztigSpecialisation.smul_eq_counit_of_highest`
* `Canon.LusztigSpecialisation.mem_weightSpace_zero_of_smul_eq_counit`
* `Canon.LusztigSpecialisation.isNegligibleModule_adjointTilting`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finsupp Module

namespace Canon.LusztigSpecialisation

open lusztigForm

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}
  {V : Type u} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- A vector on which the algebra acts by the counit has weight zero. -/
theorem mem_weightSpace_zero_of_smul_eq_counit {x : V}
    (hx : ∀ a : LusztigSpecialisation D ζ, a • x = Coalgebra.counit (R := k) a • x) :
    x ∈ weightSpace D ζ V 0 := by
  let e : WeylModule D ζ (0 : I → ℕ) ≃ₗ[k] k := weylModuleZeroEquiv
  let f : WeylModule D ζ (0 : I → ℕ) →ₗ[LusztigSpecialisation D ζ] V :=
    { toFun := fun w => e w • x
      map_add' := fun v w => by rw [map_add, add_smul]
      map_smul' := fun a w => by
        simp only [RingHom.id_apply]
        rw [weylZero_smul D ζ a w, map_smul, smul_eq_mul, smul_comm a (e w), hx, smul_smul,
          mul_comm] }
  have hv : weylVector D ζ (0 : I → ℕ) ∈ weightSpace D ζ (WeylModule D ζ (0 : I → ℕ)) 0 := by
    have := weylVector_mem_weightSpace (D := D) (ζ := ζ) (n := (0 : I → ℕ))
    rwa [show (fun i => ((0 : I → ℕ) i : ℤ)) = (0 : I → ℤ) from funext fun _ => Nat.cast_zero]
      at this
  have he : e (weylVector D ζ 0) = 1 := by
    rw [← e.eq_symm_apply]
    show weylVector D ζ 0 = LinearMap.toSpanSingleton k _ (weylVector D ζ 0) 1
    rw [LinearMap.toSpanSingleton_apply, one_smul]
  have h1 := map_mem_weightSpace f hv
  rwa [show f (weylVector D ζ 0) = x from by
    show e (weylVector D ζ 0) • x = x
    rw [he, one_smul]] at h1

variable [Fintype I] [FiniteDimensional k V]

omit [Fintype I] in
/-- The algebra acts by the counit on a highest weight vector of weight zero. -/
theorem smul_eq_counit_of_highest {x : V} (hx : x ∈ weightSpace D ζ V 0)
    (hE : ∀ i r, r ≠ 0 → ofForm D ζ (dividedE D i r) • x = 0) (a : LusztigSpecialisation D ζ) :
    a • x = Coalgebra.counit (R := k) a • x := by
  rw [show (0 : I → ℤ) = fun i => ((0 : I → ℕ) i : ℤ) from funext fun _ => Nat.cast_zero.symm]
    at hx
  obtain ⟨f, hf⟩ := exists_weylModuleHom_of_highest hx hE
  rw [← hf, ← map_smul, weylZero_smul D ζ a, LinearMap.map_smul_of_tower]

omit [Fintype I] in
/-- If all weight vectors of nonzero weight lie in a submodule, the algebra acts by the counit on
the quotient. -/
theorem smul_sub_counit_smul_mem (hV : IsTypeOne D ζ V)
    (R : Submodule (LusztigSpecialisation D ζ) V)
    (hwt : ∀ μ : I → ℤ, μ ≠ 0 → ∀ y ∈ weightSpace D ζ V μ, y ∈ R)
    (a : LusztigSpecialisation D ζ) (x : V) : a • x - Coalgebra.counit (R := k) a • x ∈ R := by
  have hQ1 : IsTypeOne D ζ (V ⧸ R) := hV.of_surjective R.mkQ_surjective
  have : FiniteDimensional k (V ⧸ R) :=
    Module.Finite.of_surjective (R.mkQ.restrictScalars k) R.mkQ_surjective
  have hQw : ∀ μ : I → ℤ, μ ≠ 0 → ∀ y ∈ weightSpace D ζ (V ⧸ R) μ, y = 0 := by
    intro μ hμ y hy
    obtain ⟨x, hx, rfl⟩ := hV.exists_preimage R.mkQ R.mkQ_surjective hy
    exact (Submodule.Quotient.mk_eq_zero R).2 (hwt μ hμ x hx)
  suffices e : ∀ y : V ⧸ R, a • y = Coalgebra.counit (R := k) a • y from
    (Submodule.Quotient.eq R).1 (e (R.mkQ x))
  intro y
  induction (show y ∈ ⨆ μ, weightSpace D ζ (V ⧸ R) μ by
      rw [show ⨆ μ, weightSpace D ζ (V ⧸ R) μ = ⊤ from hQ1]; trivial)
    using Submodule.iSup_induction' with
  | zero => simp
  | add y z _ _ hy hz => rw [smul_add, smul_add, hy, hz]
  | mem μ y hy =>
    rcases eq_or_ne μ 0 with rfl | hμ
    · refine smul_eq_counit_of_highest hy (fun i r hr => hQw _ (fun e => hr ?_) _
        (dividedE_smul_mem_weightSpace_add i hy r)) a
      have := congrFun e i
      simpa [D.a_self] using this
    · rw [hQw μ hμ y hy, smul_zero, smul_zero]

omit [Fintype I] in
/-- In an indecomposable module a vector fixed up to the counit lies in every nonzero submodule
modulo which the algebra acts by the counit. -/
theorem mem_of_smul_eq_counit (hV : IsIndecomposableModule (LusztigSpecialisation D ζ) V)
    {R : Submodule (LusztigSpecialisation D ζ) V} (hR : R ≠ ⊥)
    (hmod : ∀ (a : LusztigSpecialisation D ζ) (x : V),
      a • x - Coalgebra.counit (R := k) a • x ∈ R) {x : V}
    (hx : ∀ a : LusztigSpecialisation D ζ, a • x = Coalgebra.counit (R := k) a • x) : x ∈ R := by
  by_contra hxR
  obtain ⟨φ, hφx, hφR⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := R.restrictScalars k) hxR inferInstance
  have hφR' : ∀ y ∈ R, φ y = 0 := fun y hy =>
    (Submodule.mem_bot k).1 (hφR ▸ Submodule.mem_map_of_mem hy)
  let f : V →ₗ[LusztigSpecialisation D ζ] V :=
    { toFun := fun t => ((φ x)⁻¹ * φ t) • x
      map_add' := fun s t => by rw [map_add, mul_add, add_smul]
      map_smul' := fun a t => by
        have e : φ (a • t) = Coalgebra.counit (R := k) a * φ t := by
          rw [← smul_eq_mul, ← map_smul, ← sub_eq_zero, ← map_sub]
          exact hφR' _ (hmod a t)
        simp only [RingHom.id_apply]
        rw [e, smul_comm a, hx, smul_smul]
        ring_nf }
  have hfx : f x = x := by
    show ((φ x)⁻¹ * φ x) • x = x
    rw [inv_mul_cancel₀ hφx, one_smul]
  rcases hV.bijective_or_isNilpotent (k := k) f with hb | ⟨m, hm⟩
  · obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff R).1 hR
    refine hr0 (hb.1 ?_)
    show ((φ x)⁻¹ * φ r) • x = f 0
    rw [hφR' r hr, mul_zero, zero_smul, map_zero]
  · have hp : ∀ j : ℕ, (f ^ j) x = x := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ, Module.End.mul_apply, hfx, ih]
    exact hφx (by rw [← hp m, hm]; exact map_zero φ)

variable {θ : I →₀ ℤ} {n : I → ℕ} [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- The Weyl module of the highest root embeds in a tilting module of that highest weight so that
all weight vectors of nonzero weight lie in it. -/
theorem exists_adjointExtension (hD : D.IsFiniteType) (hθ : D.IsHighestRoot θ)
    (hmin : ∀ η : I →₀ ℤ, η ≤ θ → (∀ i, 0 ≤ D.rootLattice.coroot i η) → η = 0 ∨ η = θ)
    (hn : D.weightLattice.rootHom θ = fun i => (n i : ℤ)) (hn0 : n ≠ 0) :
    ∃ (X : FinDimModule k (LusztigSpecialisation D ζ))
      (ι : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] X),
      Function.Injective ι ∧ IsTypeOne D ζ X ∧ IsHighestWeightTilting D ζ X n ∧
        ∀ μ : I → ℤ, μ ≠ 0 → ∀ y ∈ weightSpace D ζ X μ, y ∈ LinearMap.range ι := by
  classical
  have hfW := finiteDimensional_weylModule (k := k) (ζ := ζ) (n := n) hD
  have hl0 : (fun i => (n i : ℤ)) ≠ 0 := fun e => hn0 (funext fun i => by simpa using congrFun e i)
  obtain ⟨T₀, ι₀, hι₀, hT₀, hT₀W, hwt₀, hsplit⟩ :
      ∃ (T₀ : FinDimModule k (LusztigSpecialisation D ζ))
      (ι₀ : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] T₀),
      Function.Injective ι₀ ∧ IsTypeOne D ζ T₀ ∧ HasWeylFiltration D ζ T₀ ∧
        (∀ μ, ∀ y ∈ weightSpace D ζ T₀ μ, weightSpace D ζ (WeylModule D ζ (0 : I → ℕ)) μ = ⊥ →
          y ∈ LinearMap.range ι₀) ∧ SplitsExtensions D ζ (0 : I → ℕ) T₀ :=
    exists_universalExtension hD (0 : I → ℕ)
      (FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ n))
      (isTypeOne_weylModule D ζ n) (hasWeylFiltration_weylModule n)
  have hbot : ∀ μ : I → ℤ, μ ≠ 0 → weightSpace D ζ (WeylModule D ζ (0 : I → ℕ)) μ = ⊥ :=
    fun μ hμ => (Submodule.eq_bot_iff _).2 fun w hw => by
      have h0 := mem_weightSpace_zero_of_smul_eq_counit (x := w) fun a => weylZero_smul D ζ a w
      exact Submodule.disjoint_def.1 ((iSupIndep_weightSpace (D := D) (ζ := ζ)).pairwiseDisjoint
        hμ) w hw h0
  obtain ⟨-, hWtop, hWle⟩ := isGreatestWeight_weylModule (k := k) (ζ := ζ) (n := n) hD
  have hT₀g : IsGreatestWeight D ζ T₀ fun i => (n i : ℤ) := by
    refine ⟨hD, ?_, fun μ hμ => ?_⟩
    · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hWtop
      exact (Submodule.ne_bot_iff _).2
        ⟨ι₀ v, map_mem_weightSpace ι₀ hv, fun e => hv0 (hι₀ (e.trans (map_zero ι₀).symm))⟩
    · rcases eq_or_ne μ 0 with rfl | hμ0
      · exact ⟨θ, hθ.1.2, by rw [hn, zero_add]⟩
      · obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hμ
        obtain ⟨w, rfl⟩ := hwt₀ μ y hy (hbot μ hμ0)
        exact hWle μ ((Submodule.ne_bot_iff _).2
          ⟨w, mem_weightSpace_of_map_mem hι₀ hy, fun e => hy0 (by rw [e, map_zero])⟩)
  have hT₀T : IsTilting D ζ T₀ := by
    refine ⟨hT₀W, hasDualWeylFiltration_of_splitsExtensions hD hT₀ fun ν => ?_⟩
    rcases eq_or_ne ν 0 with rfl | hν
    · exact hsplit
    intro E _ _ _ _ _ hE q hq he
    obtain ⟨e⟩ := he
    refine exists_section_of_maximal hE hq fun x hx hx0 => (Submodule.eq_bot_iff _).2 fun y hy => ?_
    by_contra hy0
    have hqy : q y = 0 := by
      have := map_mem_weightSpace q hy
      rwa [((isGreatestWeight_weylModule (ζ := ζ) (n := ν) hD).isMaximalWeight).2 x hx hx0,
        Submodule.mem_bot] at this
    obtain ⟨a, ha, ea⟩ := hT₀g.2.2 _ ((Submodule.ne_bot_iff _).2 ⟨e ⟨y, hqy⟩,
      map_mem_weightSpace e.toLinearMap ((mem_weightSpace_submodule (LinearMap.ker q)).2 hy),
      fun h => hy0 (congrArg Subtype.val (e.map_eq_zero_iff.1 h))⟩)
    -- `ν` is a dominant element of the root lattice below `θ`
    set η := θ - x - a with hη
    have hνη : (fun i => (ν i : ℤ)) = D.weightLattice.rootHom η := by
      rw [hη, map_sub, map_sub, hn]
      linear_combination (norm := module) -ea
    have hdom : ∀ i, 0 ≤ D.rootLattice.coroot i η := fun i => by
      have e1 : D.rootLattice.coroot i η = D.weightLattice.rootHom η i := by
        rw [CartanDatum.weightLattice_rootHom_apply]
      rw [e1, ← hνη]
      exact Int.natCast_nonneg _
    rcases hmin η (by rw [hη, sub_sub]; exact sub_le_self _ (add_nonneg hx ha)) hdom with e0 | e0
    · refine hν (funext fun i => ?_)
      have := congrFun hνη i
      rw [e0, map_zero] at this
      exact Nat.cast_eq_zero.1 this
    · refine hx0 ((add_eq_zero_iff_of_nonneg hx ha).1 ?_).1
      rw [hη, sub_sub, sub_eq_self] at e0
      exact e0
  -- its summand of highest weight `n` contains `W`
  obtain ⟨P, Q', hPQ, hP⟩ := exists_isHighestWeightTilting_summand hD hT₀ hT₀T hT₀g
  have hfP : FiniteDimensional k P :=
    Module.Finite.of_injective (P.subtype.restrictScalars k) P.injective_subtype
  have hP1 : IsTypeOne D ζ P := hT₀.submodule P
  have hvP : ι₀ (weylVector D ζ n) ∈ P := by
    obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).1 hP.2.2.2.1
    have hp' : (p : T₀) ∈ weightSpace D ζ T₀ fun i => (n i : ℤ) :=
      (mem_weightSpace_submodule P).1 hp
    obtain ⟨w, hw⟩ := hwt₀ _ _ hp' (hbot _ hl0)
    have hwl : w ∈ weightSpace D ζ (WeylModule D ζ n) fun i => (n i : ℤ) :=
      mem_weightSpace_of_map_mem hι₀ (hw.symm ▸ hp')
    rw [weightSpace_weylModule_top ζ hD] at hwl
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hwl
    have hc : c ≠ 0 := fun e => hp0 (Subtype.ext (by rw [← hw, e, zero_smul, map_zero]; rfl))
    have := P.smul_of_tower_mem c⁻¹ p.2
    rwa [← hw, LinearMap.map_smul_of_tower, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hιP : ∀ w, ι₀ w ∈ P := fun w => by
    obtain ⟨a, rfl⟩ := WeylModule.mk_surjective (D := D) (ζ := ζ) (n := n) w
    rw [WeylModule.mk_eq_smul, map_smul]
    exact P.smul_mem a hvP
  exact ⟨FinDimModule.of k (LusztigSpecialisation D ζ) P, LinearMap.codRestrict P ι₀ hιP,
    fun v w e => hι₀ (congrArg Subtype.val e), hP1, hP, fun μ hμ y hy => by
      obtain ⟨w, hw⟩ := hwt₀ μ _ ((mem_weightSpace_submodule P).1 hy) (hbot μ hμ)
      exact ⟨w, Subtype.ext hw⟩⟩

omit [IsAlgClosed k] in
/-- The weights of the Weyl module of the highest root are symmetric. -/
theorem weightSpace_adjoint_neg_ne_bot (hD : D.IsFiniteType) (hd : ∀ i, D.d i = 1)
    (hθ : D.IsHighestRoot θ)
    (hmin : ∀ η : I →₀ ℤ, η ≤ θ → (∀ i, 0 ≤ D.rootLattice.coroot i η) → η = 0 ∨ η = θ)
    (hn : D.weightLattice.rootHom θ = fun i => (n i : ℤ)) {μ : I → ℤ}
    (hμ : weightSpace D ζ (WeylModule D ζ n) μ ≠ ⊥) :
    weightSpace D ζ (WeylModule D ζ n) (-μ) ≠ ⊥ := by
  have hfW := finiteDimensional_weylModule (k := k) (ζ := ζ) (n := n) hD
  classical
  intro e
  refine hμ (Submodule.finrank_eq_zero.1 ?_)
  have e1 := finrank_weightSpace_adjoint (k := k) (ζ := ζ) hD hd hθ hmin hn (-μ)
  have e2 := finrank_weightSpace_adjoint (k := k) (ζ := ζ) hD hd hθ hmin hn μ
  rw [e, finrank_bot] at e1
  have hc : hD.adjointCharacter.coeff (-μ) = hD.adjointCharacter.coeff μ := by
    simp only [CartanDatum.IsFiniteType.adjointCharacter, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
      single_apply]
    congr 1
    · simp only [eq_comm (a := (0 : I → ℤ)), neg_eq_zero]
    · refine Finset.sum_congr rfl fun β _ => ?_
      rw [add_comm]
      simp only [neg_inj]
      simp only [neg_eq_iff_eq_neg]
  exact_mod_cast (e2.trans (hc.symm.trans e1.symm))

omit [IsAlgClosed k] in
/-- An extension of the Weyl module of the highest root as in `exists_adjointExtension` is
isomorphic to its dual. -/
theorem nonempty_linearEquiv_rightDual_adjoint (hD : D.IsFiniteType) (hd : ∀ i, D.d i = 1)
    (hθ : D.IsHighestRoot θ)
    (hmin : ∀ η : I →₀ ℤ, η ≤ θ → (∀ i, 0 ≤ D.rootLattice.coroot i η) → η = 0 ∨ η = θ)
    (hn : D.weightLattice.rootHom θ = fun i => (n i : ℤ))
    {X : FinDimModule k (LusztigSpecialisation D ζ)} (hP1 : IsTypeOne D ζ X)
    (hP : IsHighestWeightTilting D ζ X n) {ι : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] X}
    (hι : Function.Injective ι)
    (hwt : ∀ μ : I → ℤ, μ ≠ 0 → ∀ y ∈ weightSpace D ζ X μ, y ∈ LinearMap.range ι) :
    Nonempty
      (X ≃ₗ[LusztigSpecialisation D ζ] (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ))) := by
  obtain ⟨-, hWtop, hWle⟩ := isGreatestWeight_weylModule (k := k) (ζ := ζ) (n := n) hD
  have hsymm := fun μ hμ => weightSpace_adjoint_neg_ne_bot (k := k) (ζ := ζ) (μ := μ) hD hd hθ hmin
    hn hμ
  let Y : FinDimModule k (LusztigSpecialisation D ζ) := Xᘁ
  obtain ⟨hY1, hYT⟩ := (tiltingModules_isClosedUnderRightDuals (ζ := ζ) hD).prop_rightDual X
    (show tiltingModules D ζ X from ⟨hP1, hP.1⟩)
  have hYg : IsGreatestWeight D ζ Y fun i => (n i : ℤ) := by
    refine ⟨hD, ?_, fun μ hμ => ?_⟩
    · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (hsymm _ hWtop)
      have := weightSpace_rightDual_ne_bot (X := X) hP1 (μ := -fun i => (n i : ℤ))
        ((Submodule.ne_bot_iff _).2
        ⟨ι v, map_mem_weightSpace ι hv, fun e => hv0 (hι (e.trans (map_zero ι).symm))⟩)
      rwa [neg_neg] at this
    · rcases eq_or_ne μ 0 with rfl | hμ0
      · exact ⟨θ, hθ.1.2, by rw [hn, zero_add]⟩
      · obtain ⟨y, hy, hy0⟩ :=
          (Submodule.ne_bot_iff _).1 (weightSpace_ne_bot_of_rightDual hD hP1 hμ)
        obtain ⟨w, rfl⟩ := hwt (-μ) (neg_ne_zero.2 hμ0) y hy
        have := hsymm (-μ) ((Submodule.ne_bot_iff _).2
          ⟨w, mem_weightSpace_of_map_mem hι hy, fun e => hy0 (by rw [e, map_zero])⟩)
        rw [neg_neg] at this
        exact hWle μ this
  obtain ⟨P', Q'', -, hP'⟩ := exists_isHighestWeightTilting_summand hD hY1 hYT hYg
  have hfP' : FiniteDimensional k P' :=
    Module.Finite.of_injective (P'.subtype.restrictScalars k) P'.injective_subtype
  obtain ⟨e⟩ := hP.nonempty_linearEquiv hD hP1 (hY1.submodule P') hP'
  let F : X →ₗ[LusztigSpecialisation D ζ] Y := P'.subtype ∘ₗ e.toLinearMap
  have hFi : Function.Injective F := P'.injective_subtype.comp e.injective
  have hFs : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := k) (V := X)).symm (f := F.restrictScalars k)).1 hFi
  exact ⟨LinearEquiv.ofBijective F ⟨hFi, hFs⟩⟩

omit [IsAlgClosed k] in
/-- If the invariant vectors of `X ≅ Xᘁ` form a line, so do the functionals on `X` that vanish on
a submodule modulo which the algebra acts by the counit and which is generated by a vector of
nonzero weight. -/
theorem finrank_dualAnnihilator_adjoint (hD : D.IsFiniteType) (hn0 : n ≠ 0)
    {X : FinDimModule k (LusztigSpecialisation D ζ)}
    {ι : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] X} (hι : Function.Injective ι)
    (hmod : ∀ (a : LusztigSpecialisation D ζ) (x : X),
      a • x - Coalgebra.counit (R := k) a • x ∈ LinearMap.range ι)
    (E : X ≃ₗ[LusztigSpecialisation D ζ] (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)))
    {h : WeylModule D ζ n} (hh0 : h ≠ 0) (hhw : h ∈ weightSpace D ζ (WeylModule D ζ n) 0)
    (hhE : ∀ i r, r ≠ 0 → ofForm D ζ (dividedE D i r) • h = 0)
    (hinvX : ∀ x : X, (∀ a : LusztigSpecialisation D ζ,
      a • x = Coalgebra.counit (R := k) a • x) → ∃ c : k, x = c • ι h) :
    finrank k ((LinearMap.range ι).restrictScalars k).dualAnnihilator = 1 := by
  have hfW := finiteDimensional_weylModule (k := k) (ζ := ζ) (n := n) hD
  have hg := isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD
  have hl0 : (fun i => (n i : ℤ)) ≠ 0 := fun e => hn0 (funext fun i => by simpa using congrFun e i)
  let Y : FinDimModule k (LusztigSpecialisation D ζ) := Xᘁ
  let dY : Y ≃ₗ[k] Module.Dual k X := LinearEquiv.refl k _
  have hdY : ∀ (a : LusztigSpecialisation D ζ) (φ : Y) (x : X),
      dY (a • φ) x = dY φ (HopfAlgebra.antipode k a • x) := fun _ _ _ => rfl
  -- the invariant functionals are those vanishing on `W`
  set A := ((LinearMap.range ι).restrictScalars k).dualAnnihilator
  have hA : ∀ φ : Y, dY φ ∈ A ↔
      ∀ a : LusztigSpecialisation D ζ, a • φ = Coalgebra.counit (R := k) a • φ := by
    intro φ
    refine ⟨fun hφ a => dY.injective (LinearMap.ext fun x => ?_), fun hφ => ?_⟩
    · have h0 := (Submodule.mem_dualAnnihilator _).1 hφ _ (hmod (HopfAlgebra.antipode k a) x)
      rw [map_sub, sub_eq_zero, LinearMap.map_smul, HopfAlgebra.counit_antipode] at h0
      rw [hdY, h0, LinearEquiv.map_smul, LinearMap.smul_apply]
    · have hφ' : ∀ (b : LusztigSpecialisation D ζ) (x : X),
          dY φ (b • x) = Coalgebra.counit (R := k) b * dY φ x := fun b x => by
        obtain ⟨a, rfl⟩ := hg.antipode_bijective.surjective b
        rw [← hdY, hφ, map_smul, LinearMap.smul_apply, smul_eq_mul, HopfAlgebra.counit_antipode]
      have h0 : dY φ (ι (weylVector D ζ n)) = 0 :=
        dual_apply_eq_zero (X := X) (mem_weightSpace_zero_of_smul_eq_counit hφ)
          (map_mem_weightSpace ι weylVector_mem_weightSpace) (by rwa [zero_add])
      refine (Submodule.mem_dualAnnihilator _).2 ?_
      rintro _ ⟨w, rfl⟩
      obtain ⟨a, rfl⟩ := WeylModule.mk_surjective (D := D) (ζ := ζ) (n := n) w
      rw [WeylModule.mk_eq_smul, map_smul, hφ', h0, mul_zero]
  have hhinv : ∀ a : LusztigSpecialisation D ζ, a • ι h = Coalgebra.counit (R := k) a • ι h :=
    fun a => by
      rw [← map_smul, smul_eq_counit_of_highest hhw hhE, LinearMap.map_smul_of_tower]
  refine finrank_eq_one (⟨dY (E (ι h)), (hA _).2 fun a => ?_⟩ : A) (fun e0 => ?_) fun φ => ?_
  · rw [← map_smul, hhinv]
    exact LinearMap.map_smul_of_tower E.toLinearMap _ _
  · have e1 : E (ι h) = E (ι 0) := by
      rw [map_zero, map_zero]
      exact dY.injective ((congrArg Subtype.val e0).trans (map_zero dY).symm)
    exact hh0 (hι (E.injective e1))
  · obtain ⟨c, hc⟩ := hinvX (E.symm (dY.symm φ.1)) fun a => by
      rw [← map_smul, (hA _).1 (by simp)]
      exact LinearMap.map_smul_of_tower E.symm.toLinearMap _ _
    refine ⟨c, Subtype.ext ?_⟩
    have := congrArg (fun z => dY (E z)) hc
    simp only [LinearEquiv.apply_symm_apply] at this
    exact (this.trans ((congrArg dY (LinearMap.map_smul_of_tower E.toLinearMap c (ι h))).trans
      (LinearEquiv.map_smul dY c _))).symm

/-- If the Weyl module of the highest root of a simply-laced datum has quantum dimension `-1` and
one line of invariant vectors, the indecomposable tilting module of that highest weight is
negligible. -/
theorem isNegligibleModule_adjointTilting (hD : D.IsFiniteType) (hd : ∀ i, D.d i = 1)
    (hθ : D.IsHighestRoot θ)
    (hmin : ∀ η : I →₀ ℤ, η ≤ θ → (∀ i, 0 ≤ D.rootLattice.coroot i η) → η = 0 ∨ η = θ)
    (hn : D.weightLattice.rootHom θ = fun i => (n i : ℤ)) (hn0 : n ≠ 0)
    (hρ : D.weylProduct ζ D.weylVector ≠ 0)
    (hprod : D.weylProduct ζ ((fun i => (n i : ℤ)) + D.weylVector) =
      -D.weylProduct ζ D.weylVector)
    (hinv : ∃ h : WeylModule D ζ n, h ≠ 0 ∧ h ∈ weightSpace D ζ (WeylModule D ζ n) 0 ∧
      (∀ i r, r ≠ 0 → ofForm D ζ (dividedE D i r) • h = 0) ∧
      ∀ x ∈ weightSpace D ζ (WeylModule D ζ n) 0,
        (∀ i, ofForm D ζ (dividedE D i 1) • x = 0) → ∃ c : k, x = c • h)
    {T : FinDimModule k (LusztigSpecialisation D ζ)} (hT : IsTypeOne D ζ T)
    (hTn : IsHighestWeightTilting D ζ T n) :
    IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) T := by
  obtain ⟨h, hh0, hhw, hhE, hline⟩ := hinv
  have hg := isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD
  have hfW := finiteDimensional_weylModule (k := k) (ζ := ζ) (n := n) hD
  obtain ⟨X, ι, hι, hP1, hP, hwt⟩ := exists_adjointExtension (k := k) (ζ := ζ) hD hθ hmin hn hn0
  set R := LinearMap.range ι
  have hmod := smul_sub_counit_smul_mem hP1 R hwt
  have hR0 : R ≠ ⊥ := (Submodule.ne_bot_iff R).2
    ⟨ι h, ⟨h, rfl⟩, fun e => hh0 (hι (e.trans (map_zero ι).symm))⟩
  have hinvX : ∀ x : X, (∀ a : LusztigSpecialisation D ζ, a • x = Coalgebra.counit (R := k) a • x) →
      ∃ c : k, x = c • ι h := by
    intro x hx
    have hxR : x ∈ R := mem_of_smul_eq_counit hP.2.1 hR0 hmod hx
    obtain ⟨w, rfl⟩ := hxR
    have hw : ∀ a : LusztigSpecialisation D ζ, a • w = Coalgebra.counit (R := k) a • w := fun a =>
      hι (by rw [map_smul, LinearMap.map_smul_of_tower, hx])
    obtain ⟨c, rfl⟩ := hline w (mem_weightSpace_zero_of_smul_eq_counit hw) fun i => by
      have h1 := dividedE_smul_mem_weightSpace_add i (mem_weightSpace_zero_of_smul_eq_counit hw) 1
      rw [hw] at h1 ⊢
      refine Submodule.disjoint_def.1 ((iSupIndep_weightSpace (D := D) (ζ := ζ)).pairwiseDisjoint
        (fun e => ?_)) _ h1 (Submodule.smul_mem _ _ (mem_weightSpace_zero_of_smul_eq_counit hw))
      have := congrFun e i
      simp [D.a_self] at this
    exact ⟨c, LinearMap.map_smul_of_tower ι c h⟩
  obtain ⟨E⟩ := nonempty_linearEquiv_rightDual_adjoint hD hd hθ hmin hn hP1 hP hι hwt
  have hrank := finrank_dualAnnihilator_adjoint hD hn0 hι hmod E hh0 hhw hhE hinvX
  -- the quantum dimension
  let e : WeylModule D ζ n ≃ₗ[k] R.restrictScalars k :=
    LinearEquiv.ofBijective
      ((ι.restrictScalars k).codRestrict (R.restrictScalars k) fun v => ⟨v, rfl⟩)
      ⟨fun v w e => hι (congrArg Subtype.val e), fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩
  have hdim : finrank k X = finrank k (WeylModule D ζ n) + 1 := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq (R.restrictScalars k)
    rw [hrank] at this
    rw [e.finrank_eq]
    exact this.symm
  set GX : Module.End k X := Algebra.lsmul k k X (pivotalElement D ζ)
  set GW : Module.End k (WeylModule D ζ n) :=
    Algebra.lsmul k k (WeylModule D ζ n) (pivotalElement D ζ)
  have hGW : LinearMap.trace k _ GW = -1 := by
    have := trace_pivotalElement_mul_weylProduct ζ hD n
    rw [hprod] at this
    exact mul_right_cancel₀ hρ (this.trans (neg_one_mul _).symm)
  have hGR : ∀ x, (GX - 1) x ∈ R.restrictScalars k := fun x => by
    have := hmod (pivotalElement D ζ) x
    rwa [hg.isGroupLikeElem.counit_eq_one, one_smul] at this
  have htr : LinearMap.trace k X (GX - 1) = LinearMap.trace k _ (GW - 1) := by
    rw [← LinearMap.trace_restrict_eq_of_forall_mem (R.restrictScalars k) (GX - 1) hGR,
      ← LinearMap.trace_conj' _ e]
    congr 1
    refine (LinearMap.ext fun w => Subtype.ext ?_).symm
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    show ι ((GW - 1) v) = (GX - 1) (ι v)
    simp [GW, GX, map_sub]
  rw [map_sub, map_sub, LinearMap.trace_one, LinearMap.trace_one, hdim, hGW, Nat.cast_add,
    Nat.cast_one] at htr
  have hzero : LinearMap.trace k X GX = 0 := by linear_combination htr
  obtain ⟨eT⟩ := hTn.nonempty_linearEquiv hD hT hP1 hP
  refine hTn.2.1.isNegligibleModule_of_quantumDim_eq_zero _ ?_
  rw [quantumDim_congr _ eT, quantumDim, quantumTrace, ← hzero]
  rfl

end Canon.LusztigSpecialisation

end
