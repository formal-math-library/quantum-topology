/-
Characters and multiplicities of restrictions from the quantum affine algebra.
-/
import Canon.Hopf.FDRep.TensorList
import Canon.Lemmas.QuantumGroup.HighestWeight.MultiplicityHom
import Canon.Lemmas.QuantumGroup.HighestWeight.TensorCharacter
import Canon.QuantumGroup.QuantumAffineModule
import Canon.QuantumGroup.QuantumAffineRestriction
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Multiplicities through characters

A finite-dimensional type 1 representation of `U_q(𝔤)` has for character a sum of Weyl characters
of dominant weights, and its multiplicities count the weights in this sum.  A tensor product of
restrictions from the quantum affine algebra is of type 1 with the product of the characters.

## Main statements

* `Uq.exists_weylCharacter_multiplicity`.
* `Uq.isTypeOne_character_tensorList`.
* `QuantumAffine.isTypeOne_character_restrict`.
-/

open TensorProduct

namespace QuantumGroup

variable {I : Type*} [Fintype I] {C : CartanDatum I} {q : ℂˣ}

/-- The action on the module of a representation is the representation. -/
theorem lsmul_repModule {k A V : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup V]
    [Module k V] (ρ : A →ₐ[k] Module.End k V) :
    (Algebra.lsmul k k (RepModule ρ) : A →ₐ[k] Module.End k (RepModule ρ)) = ρ :=
  rfl

namespace Uq

/-- **Multiplicities through characters.** -/
theorem exists_weylCharacter_multiplicity (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (M : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C)))
    (hM : IsTypeOne q (RootDatum.rootLattice C) (RepModule M.ρ)) :
    ∃ (n : ℕ) (z : Fin n → I → ℤ), (∀ j, C.IsDominant (z j)) ∧
      character q (RootDatum.rootLattice C) (RepModule M.ρ) =
        AddMonoidAlgebra.mapDomain C.weight (∑ j, C.weylCharacter (z j)) ∧
      ∀ y, C.IsDominant y → multiplicity q (RootDatum.rootLattice C) M (C.weight y) =
        Nat.card {j // z j = y} := by
  classical
  have hfd : FiniteDimensional ℂ (RepModule M.ρ) := inferInstanceAs (FiniteDimensional ℂ M.V)
  have hss : IsSemisimpleModule (Uq ℂ q (RootDatum.rootLattice C)) (RepModule M.ρ) :=
    Uq.isSemisimpleModule_of_finiteDimensional two_ne_zero hC hq
      (addSubgroup_closure_range_single_one I)
  obtain ⟨n, z, hz, ⟨e⟩⟩ := exists_equiv_pi_simpleModule hC hq hM
  have hfz : ∀ j, FiniteDimensional ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))) := fun j =>
    finiteDimensional_simpleModule hC hq (hz j)
  refine ⟨n, z, hz, ?_, fun y hy => ?_⟩
  · rw [character_congr e, character_pi _ hq]
    let φ := AddMonoidAlgebra.mapDomainNonUnitalRingHom ℤ
      (⟨C.weight, C.weight_add⟩ : AddHom (I → ℤ) ((I →₀ ℤ) →+ ℤ))
    refine Eq.trans ?_ (map_sum φ (fun j => C.weylCharacter (z j)) Finset.univ).symm
    exact Finset.sum_congr rfl fun j _ => character_simpleModule hC hq (hz j)
  set L := SimpleModule q (RootDatum.rootLattice C) (C.weight y)
  have hsep := Uq.serreDatum_wt_ne_one (k := ℂ) hq (LatticeDatum.separates_rootLattice C hC)
  have hLs : IsSimpleModule (Uq ℂ q (RootDatum.rootLattice C)) L := isSimpleModule_simpleModule hsep
  have hes : ∀ (c : ℂ) (x : RepModule M.ρ), e (c • x) = c • e x := fun c x =>
    LinearMap.map_smul_of_tower e.toLinearMap c x
  -- the vectors of the summands of weight `y`
  set w : {j // z j = y} → RepModule M.ρ := fun j =>
    e.symm (Pi.single j.1 (simpleVac q (RootDatum.rootLattice C) (C.weight (z j.1)))) with hw
  have hwli : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg e hc) j.1
    simp only [map_sum, map_zero, Pi.zero_apply, Finset.sum_apply] at h
    rw [Finset.sum_eq_single j] at h
    · rw [hes, Pi.smul_apply] at h
      simp only [hw, LinearEquiv.apply_symm_apply, Pi.single_eq_same] at h
      exact (smul_eq_zero.1 h).resolve_right (simpleVac_ne_zero q (RootDatum.rootLattice C) _)
    · intro i _ hij
      rw [hes, Pi.smul_apply]
      simp [hw, Subtype.val_injective.ne hij]
    · simp
  -- evaluation at the highest vector
  let ev : homFromSimple q (RootDatum.rootLattice C) M (C.weight y) →ₗ[ℂ] RepModule M.ρ :=
    { toFun := fun f => RepModule.of M.ρ (f.1 (simpleVac q (RootDatum.rootLattice C) (C.weight y)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcomm : ∀ (f : homFromSimple q (RootDatum.rootLattice C) M (C.weight y)) (u : Uq ℂ q (RootDatum.rootLattice C)) (m : L),
      f.1 (u • m) = M.ρ u (f.1 m) := fun f u m => LinearMap.congr_fun (f.2 u) m
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    refine Subtype.ext (LinearMap.ext fun m => ?_)
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
      ((span_simpleVac q (RootDatum.rootLattice C) (C.weight y)).symm ▸ Submodule.mem_top (x := m))
    rw [hcomm]
    rw [show f.1 (simpleVac q (RootDatum.rootLattice C) (C.weight y)) = 0 from hf, map_zero]
    rfl
  have hrange : LinearMap.range ev = Submodule.span ℂ (Set.range w) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨f, rfl⟩
      have key : ∀ j, (e (ev f)) j ∈ weightSpace q (RootDatum.rootLattice C) (SimpleModule q (RootDatum.rootLattice C) (C.weight (z j)))
          (C.weight y) ∧ ∀ i, Uq.E ℂ q (RootDatum.rootLattice C) i • (e (ev f)) j = 0 := by
        intro j
        refine ⟨fun μ => ?_, fun i => ?_⟩
        · rw [← Pi.smul_apply, ← map_smul, show Uq.K ℂ q (RootDatum.rootLattice C) μ • ev f =
              ((q ^ C.weight y μ : ℂˣ) : ℂ) • ev f from ?_,
            hes, Pi.smul_apply]
          show M.ρ (Uq.K ℂ q (RootDatum.rootLattice C) μ) (f.1 _) = _
          rw [← hcomm, K_smul_simpleVac, map_smul]
          rfl
        · rw [← Pi.smul_apply, ← map_smul, show Uq.E ℂ q (RootDatum.rootLattice C) i • ev f = 0 from ?_, map_zero,
            Pi.zero_apply]
          show M.ρ (Uq.E ℂ q (RootDatum.rootLattice C) i) (f.1 _) = _
          rw [← hcomm, E_smul_simpleVac, map_zero]
          rfl
      have hcomp : ∀ j, ∃ c : ℂ, (e (ev f)) j = c • simpleVac q (RootDatum.rootLattice C) (C.weight (z j)) ∧
          (z j ≠ y → c = 0) := by
        intro j
        by_cases hj : z j = y
        · have h1 := finrank_weightSpace_simpleModule_self (k := ℂ) hC hq (z j)
          obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
            (⟨simpleVac q (RootDatum.rootLattice C) (C.weight (z j)), K_smul_simpleVac q (RootDatum.rootLattice C) _⟩ :
              weightSpace q (RootDatum.rootLattice C) (SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))) (C.weight (z j)))
            (fun h => simpleVac_ne_zero q (RootDatum.rootLattice C) _ (congrArg Subtype.val h))).1 h1
              ⟨(e (ev f)) j, hj ▸ (key j).1⟩
          exact ⟨c, (congrArg Subtype.val hc).symm, fun h => absurd hj h⟩
        · refine ⟨0, ?_, fun _ => rfl⟩
          rw [zero_smul]
          by_contra hne
          have hjs : IsSimpleModule (Uq ℂ q (RootDatum.rootLattice C)) (SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))) :=
            isSimpleModule_simpleModule hsep
          obtain ⟨g⟩ := nonempty_equiv_simpleModule hsep
            (show IsHighestWeightVector q (RootDatum.rootLattice C) _ (C.weight y) _ from ⟨hne, (key j).1, (key j).2⟩)
          exact hj ((existsUnique_dominant_equiv_simpleModule hC hq
            (isTypeOne_simpleModule (z j))).unique
            ⟨hz j, ⟨LinearEquiv.refl _ _⟩⟩ ⟨hy, ⟨g⟩⟩)
      choose c hc hc0 using hcomp
      rw [show ev f = ∑ j : {j // z j = y}, c j.1 • w j from ?_]
      · exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      refine e.injective (funext fun i => ?_)
      rw [map_sum, Finset.sum_apply, hc]
      have hterm : ∀ j : {j // z j = y},
          e (c j.1 • w j) i = if j.1 = i then c i • simpleVac q (RootDatum.rootLattice C) (C.weight (z i)) else 0 := by
        intro j
        rw [hes]
        simp only [hw, LinearEquiv.apply_symm_apply, Pi.smul_apply]
        split_ifs with h
        · subst h
          rw [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne' h, smul_zero]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      by_cases hi : z i = y
      · rw [Finset.sum_eq_single ⟨i, hi⟩]
        · rw [if_pos rfl]
        · intro j _ hj
          exact if_neg fun h => hj (Subtype.ext h)
        · simp
      · rw [hc0 i hi, zero_smul, Finset.sum_eq_zero]
        intro j _
        exact if_neg fun (h : j.1 = i) => hi (h ▸ j.2)
    · rintro _ ⟨⟨j, hj⟩, rfl⟩
      subst hj
      let g : SimpleModule q (RootDatum.rootLattice C) (C.weight (z j)) →ₗ[Uq ℂ q (RootDatum.rootLattice C)] RepModule M.ρ :=
        e.symm.toLinearMap.comp (LinearMap.single (Uq ℂ q (RootDatum.rootLattice C))
          (fun i => SimpleModule q (RootDatum.rootLattice C) (C.weight (z i))) j)
      refine ⟨⟨(RepModule.of M.ρ).symm.toLinearMap.comp (g.restrictScalars ℂ), fun u => ?_⟩, ?_⟩
      · refine LinearMap.ext fun m => ?_
        show g (u • m) = u • g m
        exact map_smul g u m
      · rfl
  rw [multiplicity_eq_finrank_hom, ← LinearMap.finrank_range_of_inj hev, hrange, finrank_span_eq_card hwli,
    Nat.card_eq_fintype_card]

omit [Fintype I] in
/-- The tensor product of two type 1 representations is of type 1. -/
theorem isTypeOne_tensor (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (M N : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C)))
    (hM : IsTypeOne q (RootDatum.rootLattice C) (RepModule M.ρ))
    (hN : IsTypeOne q (RootDatum.rootLattice C) (RepModule N.ρ)) :
    IsTypeOne q (RootDatum.rootLattice C) (RepModule (Hopf.FDRep.tensor M N).ρ) := by
  have hfM : FiniteDimensional ℂ (RepModule M.ρ) := inferInstanceAs (FiniteDimensional ℂ M.V)
  have hfN : FiniteDimensional ℂ (RepModule N.ρ) := inferInstanceAs (FiniteDimensional ℂ N.V)
  have h := isTypeOne_tensorRep hq hM hN
  rw [lsmul_repModule, lsmul_repModule] at h
  exact h

omit [Fintype I] in
/-- The character of the tensor product of two type 1 representations. -/
theorem character_tensor (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (M N : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C)))
    (hM : IsTypeOne q (RootDatum.rootLattice C) (RepModule M.ρ))
    (hN : IsTypeOne q (RootDatum.rootLattice C) (RepModule N.ρ)) :
    character q (RootDatum.rootLattice C) (RepModule (Hopf.FDRep.tensor M N).ρ) =
      character q (RootDatum.rootLattice C) (RepModule M.ρ) *
        character q (RootDatum.rootLattice C) (RepModule N.ρ) := by
  have hfM : FiniteDimensional ℂ (RepModule M.ρ) := inferInstanceAs (FiniteDimensional ℂ M.V)
  have hfN : FiniteDimensional ℂ (RepModule N.ρ) := inferInstanceAs (FiniteDimensional ℂ N.V)
  have h := character_tensorRep hq hM hN
  rw [lsmul_repModule, lsmul_repModule] at h
  exact h

omit [Fintype I] in
/-- The tensor product of a list of type 1 representations is of type 1, with the product of the
characters. -/
theorem isTypeOne_character_tensorList (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (l : List (Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C))))
    (f : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C)) → AddMonoidAlgebra ℤ (I → ℤ))
    (hl : ∀ M ∈ l, IsTypeOne q (RootDatum.rootLattice C) (RepModule M.ρ) ∧
      character q (RootDatum.rootLattice C) (RepModule M.ρ) =
        AddMonoidAlgebra.mapDomain C.weight (f M)) :
    IsTypeOne q (RootDatum.rootLattice C) (RepModule (Hopf.FDRep.tensorList l).ρ) ∧
      character q (RootDatum.rootLattice C) (RepModule (Hopf.FDRep.tensorList l).ρ) =
        AddMonoidAlgebra.mapDomain C.weight (l.map f).prod := by
  classical
  induction l with
  | nil =>
    set T := Hopf.FDRep.trivial ℂ (Uq ℂ q (RootDatum.rootLattice C))
    have hfd : FiniteDimensional ℂ (RepModule T.ρ) := inferInstanceAs (FiniteDimensional ℂ ℂ)
    have hK : ∀ v : RepModule T.ρ,
        v ∈ weightSpace q (RootDatum.rootLattice C) (RepModule T.ρ) 0 := fun v μ => by
      rw [RepModule.smul_def, AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul]
      show (Bialgebra.counitAlgHom ℂ _ (Uq.K ℂ q (RootDatum.rootLattice C) μ) : ℂ) *
        (show ℂ from v) = v
      rw [show Bialgebra.counitAlgHom ℂ _ (Uq.K ℂ q (RootDatum.rootLattice C) μ) = 1 from
        (Uq.isGroupLikeElem_K μ).counit_eq_one, one_mul]
    refine ⟨?_, ?_⟩
    · rw [Hopf.FDRep.tensorList, List.foldr_nil, isTypeOne_iff_iSup, eq_top_iff]
      exact fun v _ => Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (fun i => by simp)
        (hK v))
    · rw [Hopf.FDRep.tensorList, List.foldr_nil, List.map_nil, List.prod_nil,
        AddMonoidAlgebra.one_def, AddMonoidAlgebra.mapDomain_single, C.weight_zero]
      rw [character_eq_sum_of_basis hq
        ((Module.Basis.singleton (Fin 1) ℂ).map (RepModule.of T.ρ)) (fun _ => 0) fun i => hK _]
      simp
  | cons M l ih =>
    obtain ⟨h1, h2⟩ := ih fun N hN => hl N (List.mem_cons_of_mem _ hN)
    obtain ⟨h3, h4⟩ := hl M (List.mem_cons_self)
    refine ⟨isTypeOne_tensor hq M (Hopf.FDRep.tensorList l) h3 h1,
      (character_tensor hq M (Hopf.FDRep.tensorList l) h3 h1).trans ?_⟩
    rw [h4, h2, List.map_cons, List.prod_cons]
    exact (map_mul (AddMonoidAlgebra.mapDomainNonUnitalRingHom ℤ
      (⟨C.weight, C.weight_add⟩ : AddHom (I → ℤ) ((I →₀ ℤ) →+ ℤ))) _ _).symm

end Uq

namespace QuantumAffine

omit [Fintype I] in
/-- The weight spaces of the restriction are those of the module. -/
theorem mem_weightSpace_restrict_iff {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] [Module.Finite ℂ V]
    (y : I → ℤ) (v : V) :
    RepModule.of (restrict C q V).ρ v ∈ QuantumGroup.weightSpace q (RootDatum.rootLattice C)
        (RepModule (restrict C q V).ρ) (C.weight y) ↔ v ∈ weightSpace C q V y := by
  classical
  have hact : ∀ μ : I →₀ ℤ, (Uq.K ℂ q (RootDatum.rootLattice C) μ •
      RepModule.of (restrict C q V).ρ v = ((q ^ C.weight y μ : ℂˣ) : ℂ) •
        RepModule.of (restrict C q V).ρ v) ↔
      (kMonomial C q μ : QuantumAffine C q) • v = ((q ^ C.weight y μ : ℂˣ) : ℂ) • v := fun μ => by
    show ofFinite C q (Uq.K ℂ q (RootDatum.rootLattice C) μ) • v = _ • v ↔ _
    rw [show ofFinite C q (Uq.K ℂ q (RootDatum.rootLattice C) μ) = kMonomial C q μ from
      Uq.lift_K ..]
    rfl
  have hone : ∀ i, ((q ^ C.weight y (Finsupp.single i 1) : ℂˣ) : ℂ) =
      ((qPow C q i ^ y i : ℂˣ) : ℂ) := fun i => by
    rw [CartanDatum.weight_single, one_mul, zpow_mul, zpow_natCast]
    rfl
  constructor
  · intro h i
    have h2 := (hact _).1 (h (Finsupp.single i 1))
    rwa [kMonomial_single, zpow_one, hone] at h2
  · intro h
    -- the units acting on `v` by their scalar form a subgroup
    suffices hall : ∀ μ : I →₀ ℤ,
        (kMonomial C q μ : QuantumAffine C q) • v = ((q ^ C.weight y μ : ℂˣ) : ℂ) • v from
      fun μ => (hact μ).2 (hall μ)
    intro μ
    induction μ using Finsupp.induction_linear with
    | zero => simp
    | add μ ν hμ hν =>
      rw [kMonomial_add, Units.val_mul, mul_smul, hν, smul_comm, hμ, smul_smul, ← Units.val_mul,
        ← zpow_add, map_add, add_comm]
    | single i n =>
      have hinv : ∀ (w : (QuantumAffine C q)ˣ) (c : ℂˣ), (w : QuantumAffine C q) • v = (c : ℂ) • v →
          ((w⁻¹ : (QuantumAffine C q)ˣ) : QuantumAffine C q) • v = ((c⁻¹ : ℂˣ) : ℂ) • v := by
        intro w c hw
        have e2 := congrArg (fun z => ((c⁻¹ : ℂˣ) : ℂ) •
          ((w⁻¹ : (QuantumAffine C q)ˣ) : QuantumAffine C q) • z) hw
        simp only [← mul_smul, Units.inv_mul, one_smul] at e2
        rw [e2, smul_comm ((w⁻¹ : (QuantumAffine C q)ˣ) : QuantumAffine C q), smul_smul,
          Units.inv_mul, one_smul]
      have hnat : ∀ m : ℕ, ((kUnit C q i ^ m : (QuantumAffine C q)ˣ) : QuantumAffine C q) • v =
          (((qPow C q i ^ y i) ^ m : ℂˣ) : ℂ) • v := fun m => by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, Units.val_mul, mul_smul,
            show ((kUnit C q i : (QuantumAffine C q)ˣ) : QuantumAffine C q) • v =
              ((qPow C q i ^ y i : ℂˣ) : ℂ) • v from h i,
            smul_comm, ihm, smul_smul, ← Units.val_mul, mul_comm, ← pow_succ]
      rw [kMonomial_single, show q ^ C.weight y (Finsupp.single i n) = (qPow C q i ^ y i) ^ n by
        rw [CartanDatum.weight_single, mul_comm, zpow_mul, zpow_mul, zpow_natCast]; rfl]
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · simpa only [zpow_natCast] using hnat m
      · simpa only [zpow_neg, zpow_natCast] using hinv _ _ (hnat m)

/-- **The restriction of a type 1 module** is of type 1 and has the same character. -/
theorem isTypeOne_character_restrict (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {V : Type}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] [Module.Finite ℂ V] (h1 : IsTypeOne C q V) :
    QuantumGroup.IsTypeOne q (RootDatum.rootLattice C) (RepModule (restrict C q V).ρ) ∧
      QuantumGroup.character q (RootDatum.rootLattice C) (RepModule (restrict C q V).ρ) =
        AddMonoidAlgebra.mapDomain C.weight (character C q V) ∧
      ∀ y, (character C q V).coeff y = Module.finrank ℂ (weightSpace C q V y) := by
  classical
  set ρ := (restrict C q V).ρ
  have hfd : FiniteDimensional ℂ (RepModule ρ) := inferInstanceAs (FiniteDimensional ℂ V)
  let e : V ≃ₗ[ℂ] RepModule ρ := RepModule.of ρ
  have hmap : ∀ y, (weightSpace C q V y).map e.toLinearMap =
      QuantumGroup.weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight y) := fun y => by
    ext u
    obtain ⟨v, rfl⟩ := e.surjective u
    refine Iff.trans ?_ (mem_weightSpace_restrict_iff y v).symm
    exact ⟨fun ⟨w, hw, he⟩ => e.injective he ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  have hrank : ∀ y, Module.finrank ℂ (QuantumGroup.weightSpace q (RootDatum.rootLattice C)
      (RepModule ρ) (C.weight y)) = Module.finrank ℂ (weightSpace C q V y) := fun y => by
    rw [← hmap]
    exact LinearEquiv.finrank_map_eq _ _
  have htop : ⨆ y : I → ℤ, QuantumGroup.weightSpace q (RootDatum.rootLattice C) (RepModule ρ)
      (C.weight y) = ⊤ := by
    simp only [← hmap]
    rw [← Submodule.map_iSup, h1.2, Submodule.map_top, LinearEquiv.range]
  have hdvd : ∀ y : I → ℤ, ∀ i, (C.d i : ℤ) ∣ C.weight y ((RootDatum.rootLattice C).root i) :=
    fun y i => ⟨y i, LatticeDatum.weight_rootLattice_root ..⟩
  have hcoeff : ∀ y, (character C q V).coeff y = Module.finrank ℂ (weightSpace C q V y) := by
    intro y
    have hfin : {z : I → ℤ | weightSpace C q V z ≠ ⊥}.Finite := by
      refine Set.Finite.of_finite_image (f := C.weight) ?_ C.weight_injective.injOn
      refine (WellFoundedGT.finite_ne_bot_of_iSupIndep
        (QuantumGroup.iSupIndep_weightSpace (q := q) (R := RootDatum.rootLattice C)
          (V := RepModule ρ) hq)).subset ?_
      rintro _ ⟨z, hz, rfl⟩ hbot
      refine hz ?_
      rw [← hmap, Submodule.map_eq_bot_iff] at hbot
      exact hbot
    rw [character, finsum_eq_sum_of_support_subset _ (s := insert y hfin.toFinset) fun z hz => ?_]
    · rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single y]
      · simp
      · intro z _ hz
        simp [hz]
      · simp
    · refine Finset.mem_insert_of_mem (hfin.mem_toFinset.2 fun hb => hz ?_)
      show AddMonoidAlgebra.single z _ = 0
      rw [hb, finrank_bot, Nat.cast_zero, AddMonoidAlgebra.single_zero]
  refine ⟨?_, ?_, hcoeff⟩
  · rw [isTypeOne_iff_iSup, eq_top_iff, ← htop]
    exact iSup_le fun y => le_iSup₂_of_le (C.weight y) (hdvd y) le_rfl
  · apply AddMonoidAlgebra.coeff_injective
    refine Finsupp.ext fun wt => ?_
    rw [coeff_character hq]
    by_cases hwt : ∃ y, C.weight y = wt
    · obtain ⟨y, rfl⟩ := hwt
      rw [hrank]
      exact ((Finsupp.mapDomain_apply C.weight_injective _ _).trans (hcoeff y)).symm
    · have hbot : QuantumGroup.weightSpace q (RootDatum.rootLattice C) (RepModule ρ) wt = ⊥ := by
        refine weightSpace_eq_bot_of_notMem (S := Set.range C.weight) hq ?_ hwt
        rw [eq_top_iff, ← htop]
        exact iSup_le fun y => le_iSup₂_of_le (C.weight y) ⟨y, rfl⟩ le_rfl
      rw [hbot, finrank_bot, Nat.cast_zero]
      exact (Finsupp.mapDomain_of_notMem_range _ _ hwt).symm

end QuantumAffine

end QuantumGroup
