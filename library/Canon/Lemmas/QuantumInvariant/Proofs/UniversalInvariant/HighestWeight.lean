/-
The highest weight determines a module of finite rank of the h-adic quantum group.
-/
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Links3.Proofs.QuantumGroup.SimpleLattice
import Canon.Lemmas.Links3.QuantumGroup.HadicHighestWeight
import Canon.Published3.QuantumGroup.UhModuleLimit
import Mathlib.Algebra.Lie.Sl2
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# The module of a highest weight

Two modules of finite rank over `k⟦h⟧` of `U_h(𝔤)` that highest weight vectors of one weight
generate are isomorphic.  The pair of the two vectors generates a highest weight module in the
product of the two modules, and its projections to them are injective: modulo `h` the kernel of a
projection is a submodule of a highest weight module of the Lie algebra `𝔤` that does not contain
the highest weight vector, so it is zero.

## Main results

* `nonneg_of_isHighestWeightModule`: the highest weight is dominant.
* `exists_linearEquiv_of_isHighestWeightModule`: the highest weight determines the module.
* `quantumCharacter_eq_of_isHighestWeightModule`: it determines the quantum trace.
-/

noncomputable section

open PowerSeries QuantumGroup QuantumGroup.ReductiveDatum.lieAlgebra
open Published3.DrinfeldJimbo Published3.QuantumGroup

universe u

namespace QuantumInvariant.UniversalInvariant

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} {V V' : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
  [AddCommGroup V'] [Module k⟦X⟧ V'] {ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V}
  {ρ' : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V'} {x : I → ℤ} {v : V} {v' : V'}

/-- **The classical limit.**  A module of finite rank has a quotient `M` by the multiples of `h`, on
which the Lie algebra acts. -/
theorem exists_classicalLimit {V : Type u} [AddCommGroup V] [Module k⟦X⟧ V] [Module.Finite k⟦X⟧ V]
    (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (q : V →ₛₗ[constantCoeff (R := k)] M)
      (π : Matrix.ToLieAlgebra k C.cartan →ₗ⁅k⁆ Module.End k M), FiniteDimensional k M ∧
      (∀ y, q y = 0 → ∃ z, y = (X : k⟦X⟧) • z) ∧ ∀ i y,
        π (serreE k C.cartan i) (q y) = q (ρ (UhB.E k C t i) y) ∧
        π (serreF k C.cartan i) (q y) = q (ρ (UhB.F k C t i) y) ∧
        π (serreH k C.cartan i) (q y) = q (ρ (UhB.H k C t i) y) := by
  let _ : Module k V := Module.compHom V (PowerSeries.C : k →+* k⟦X⟧)
  have : IsScalarTower k k⟦X⟧ V := ⟨fun a b y => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  set J : Submodule k⟦X⟧ V := Ideal.span {(X : k⟦X⟧)} • ⊤ with hJ
  have hmemJ (y : V) : y ∈ J ↔ ∃ z, y = (X : k⟦X⟧) • z := by
    rw [hJ, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp [eq_comm]
  let q : V →ₛₗ[constantCoeff (R := k)] V ⧸ J :=
    { J.mkQ with
      map_smul' := fun a y => by
        have h := congrArg (· • y) a.eq_X_mul_shift_add_const
        simp only [add_smul, mul_smul] at h
        exact (Submodule.Quotient.eq J).2 ((hmemJ _).2 ⟨_, sub_eq_iff_eq_add.2 h⟩) }
  have : RingHomSurjective (constantCoeff (R := k)) := ⟨constantCoeff_surj⟩
  have h (u : UhB k C t) (y : V) : moduleLimit ρ (toEnveloping k C t u) (q y) = q (ρ u y) :=
    congrArg (fun u => modHAction ρ u (q y))
      ((modHEquiv k C t).symm_apply_apply (UhB.toModH k C t u))
  refine ⟨V ⧸ J, inferInstance, inferInstance, q,
    (moduleLimit ρ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₗ⁅k⁆ _).comp
      (UniversalEnvelopingAlgebra.ι k), Module.Finite.of_surjective q J.mkQ_surjective,
    fun y hy => (hmemJ y).1 ((Submodule.Quotient.mk_eq_zero J).1 hy), fun i y => ⟨?_, ?_, ?_⟩⟩
  · exact (congrArg (fun z => moduleLimit ρ z (q y))
      (evalConstantCoeff_C_ι _ _ _ (Sum.inl i))).symm.trans (h (UhB.E k C t i) y)
  · exact (congrArg (fun z => moduleLimit ρ z (q y))
      (evalConstantCoeff_C_ι _ _ _ (Sum.inr (Sum.inl i)))).symm.trans (h (UhB.F k C t i) y)
  · exact (congrArg (fun z => moduleLimit ρ z (q y))
      (evalConstantCoeff_C_ι _ _ _ (Sum.inr (Sum.inr i)))).symm.trans (h (UhB.H k C t i) y)

omit [DecidableEq I] in
/-- A highest weight vector is not a multiple of `h`. -/
theorem ne_X_smul (h : IsHighestWeightModule ρ x v) (y : V) : v ≠ (X : k⟦X⟧) • y := by
  rintro rfl
  obtain ⟨-, _, h0, -, -, hgen⟩ := h
  have htop : (⊤ : Submodule k⟦X⟧ V) = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {(X : k⟦X⟧)}) _
      Module.Finite.fg_top (fun z _ => ?_) ?_
    · obtain ⟨u, rfl⟩ := hgen z
      rw [map_smul]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self X) Submodule.mem_top
    · rw [← PowerSeries.maximalIdeal_eq_span_X, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  exact h0 ((Submodule.mem_bot k⟦X⟧).1 (htop ▸ Submodule.mem_top))

variable [CharZero k]

/-- **The highest weight is dominant.** -/
theorem nonneg_of_isHighestWeightModule (h : IsHighestWeightModule ρ x v) (i : I) : 0 ≤ x i := by
  have hX := ne_X_smul h
  obtain ⟨_, _, -, hE, hH, -⟩ := h
  obtain ⟨M, _, _, q, π, _, h0, hπ⟩ := exists_classicalLimit ρ
  have hv : q v ≠ 0 := fun hq => (h0 v hq).elim hX
  have hh : π (serreH k C.cartan i) (q v) = (x i : k) • q v := by
    rw [(hπ i v).2.2, hH, map_smulₛₗ, map_intCast]
  have he : π (serreE k C.cartan i) (q v) = 0 := by rw [(hπ i v).1, hE, map_zero]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (x i : k) = n := by
    by_cases hi : π (serreH k C.cartan i) = 0
    · refine ⟨0, ?_⟩
      rw [hi, LinearMap.zero_apply, eq_comm, smul_eq_zero_iff_left hv] at hh
      rw [hh, Nat.cast_zero]
    · have t : IsSl2Triple (π (serreH k C.cartan i)) (π (serreE k C.cartan i))
          (π (serreF k C.cartan i)) := by
        refine ⟨hi, ?_, ?_, ?_⟩
        · rw [← π.map_lie, serre_lie_E_F_self]
        · rw [← π.map_lie, serre_lie_H_E, C.cartan_diag, map_smul]
          norm_num [two_smul]
        · rw [← π.map_lie, serre_lie_H_F, C.cartan_diag, map_neg, map_smul]
          norm_num [two_smul]
      exact (⟨hv, hh, he⟩ : t.HasPrimitiveVectorWith (q v) (x i : k)).exists_nat
  rw [Int.cast_injective (α := k) (hn.trans (Int.cast_natCast n).symm)]
  exact n.cast_nonneg

variable [Fintype I]

/-- A homomorphism from a highest weight module of finite rank to a module without torsion is
injective if it does not map the highest weight vector to a multiple of `h`. -/
theorem ker_eq_bot_of_isHadicHighestWeightVector (hC : C.IsFiniteType) [Module.Finite k⟦X⟧ V]
    (hv : IsHadicHighestWeightVector ρ x v) {p : V →ₗ[k⟦X⟧] V'}
    (hp : ∀ u y, p (ρ u y) = ρ' u (p y)) (htf : ∀ y : V', (X : k⟦X⟧) • y = 0 → y = 0)
    (hpv : ∀ y, p v ≠ (X : k⟦X⟧) • y) : LinearMap.ker p = ⊥ := by
  obtain ⟨M, _, _, q, π, _, h0, hπ⟩ := exists_classicalLimit ρ
  have : RingHomSurjective (constantCoeff (R := k)) := ⟨constantCoeff_surj⟩
  have hker (u : UhB k C t) {y : V} (hy : y ∈ LinearMap.ker p) : ρ u y ∈ LinearMap.ker p := by
    rw [LinearMap.mem_ker, hp, LinearMap.mem_ker.1 hy, map_zero]
  have hN : (LinearMap.ker p).map q = ⊥ := by
    refine Canon.SerreAlgebra.eq_bot_of_le_lowered (C.isFiniteType_toOther hC) (v := q v)
      (π := by exact π) (μ := fun i => (x i : k)) (fun i => ?_)
      (Canon.WeightRepresentation.serreAction_mem _ (fun i => ?_) fun i => ?_)
      (fun S hvS hS => ?_) ?_
    · exact (hπ i v).2.2.trans (by rw [hv.mem_weightSpace i, map_smulₛₗ, map_intCast])
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, hker _ hy, ((hπ i y).1).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, hker _ hy, ((hπ i y).2.1).symm⟩
    · have : IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V := by
        rw [← PowerSeries.maximalIdeal_eq_span_X]
        infer_instance
      have hw (w : List I) : q (ρ (w.map (UhB.F k C t)).prod v) ∈ S := by
        induction w with
        | nil => simpa using hvS
        | cons i w ih =>
          rw [List.map_cons, List.prod_cons, map_mul]
          exact (hπ i _).2.1 ▸ hS i _ ih
      have h : HadicHighestWeight.words ρ v ≤ S.comap q :=
        Submodule.span_le.2 (Set.range_subset_iff.2 hw)
      rw [HadicHighestWeight.span_words_eq_top ρ hv] at h
      rintro _ ⟨y, -, rfl⟩
      exact h Submodule.mem_top
    · rintro ⟨y, hy, hyv⟩
      obtain ⟨z, hz⟩ := h0 (v - y) (by rw [map_sub, hyv, sub_self])
      refine hpv (p z) ?_
      rw [← map_smul, ← hz, map_sub, LinearMap.mem_ker.1 hy, sub_zero]
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {(X : k⟦X⟧)}) _
    (IsNoetherian.noetherian _) (fun y hy => ?_) ?_
  · obtain ⟨z, rfl⟩ := h0 y ((Submodule.mem_bot k).1 (hN ▸ ⟨y, hy, rfl⟩))
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self X)
      (htf _ ((map_smul p _ _).symm.trans (LinearMap.mem_ker.1 hy)))
  · rw [← PowerSeries.maximalIdeal_eq_span_X, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]

/-- **The highest weight determines the module**: two highest weight modules of finite rank of one
weight are isomorphic, by an isomorphism that carries the highest weight vectors to each other. -/
theorem exists_linearEquiv_of_isHighestWeightModule (hC : C.IsFiniteType)
    (h : IsHighestWeightModule ρ x v) (h' : IsHighestWeightModule ρ' x v') :
    ∃ e : V ≃ₗ[k⟦X⟧] V', e v = v' ∧ ∀ u y, e (ρ u y) = ρ' u (e y) := by
  have hX := ne_X_smul h
  have hX' := ne_X_smul h'
  obtain ⟨_, _, h0, hE, hH, hgen⟩ := h
  obtain ⟨_, _, h0', hE', hH', hgen'⟩ := h'
  let σ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ (V × V') :=
    (LinearMap.prodMapAlgHom k⟦X⟧ V V').comp (ρ.prod ρ')
  let T : Submodule k⟦X⟧ (V × V') :=
    LinearMap.range (LinearMap.applyₗ (v, v') ∘ₗ σ.toLinearMap)
  have hT (u : UhB k C t) : ∀ y ∈ T, σ u y ∈ T := by
    rintro _ ⟨a, rfl⟩
    exact ⟨u * a, by simp⟩
  let ρT : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ T :=
    { toFun := fun u => (σ u).restrict (hT u)
      map_one' := LinearMap.ext fun y => Subtype.ext (by simp)
      map_mul' := fun a b => LinearMap.ext fun y => Subtype.ext (by simp)
      map_zero' := LinearMap.ext fun y => Subtype.ext (by simp)
      map_add' := fun a b => LinearMap.ext fun y => Subtype.ext (by simp)
      commutes' := fun r => LinearMap.ext fun y => Subtype.ext (by simp) }
  let w : T := ⟨(v, v'), 1, by simp⟩
  have hw : IsHadicHighestWeightVector ρT x w :=
    { ne_zero := fun h => h0 (congrArg (fun y : T => y.1.1) h)
      mem_weightSpace := fun i => Subtype.ext (Prod.ext (hH i) (hH' i))
      map_E := fun i => Subtype.ext (Prod.ext (hE i) (hE' i))
      exists_map_eq := by
        rintro ⟨_, a, rfl⟩
        exact ⟨a, rfl⟩ }
  let p : T →ₗ[k⟦X⟧] V := LinearMap.fst _ _ _ ∘ₗ T.subtype
  let p' : T →ₗ[k⟦X⟧] V' := LinearMap.snd _ _ _ ∘ₗ T.subtype
  have hp : Function.Bijective p :=
    ⟨LinearMap.ker_eq_bot.1 (ker_eq_bot_of_isHadicHighestWeightVector hC hw (ρ' := ρ)
      (fun _ _ => rfl) (fun y hy => (smul_eq_zero_iff_right X_ne_zero).1 hy) hX),
      fun y => let ⟨u, hu⟩ := hgen y; ⟨⟨_, u, rfl⟩, hu⟩⟩
  have hp' : Function.Bijective p' :=
    ⟨LinearMap.ker_eq_bot.1 (ker_eq_bot_of_isHadicHighestWeightVector hC hw (ρ' := ρ')
      (fun _ _ => rfl) (fun y hy => (smul_eq_zero_iff_right X_ne_zero).1 hy) hX'),
      fun y => let ⟨u, hu⟩ := hgen' y; ⟨⟨_, u, rfl⟩, hu⟩⟩
  have he (z : T) : ((LinearEquiv.ofBijective p hp).symm.trans (LinearEquiv.ofBijective p' hp'))
      (p z) = p' z := congrArg p' ((LinearEquiv.ofBijective p hp).symm_apply_apply z)
  refine ⟨_, he w, fun u y => ?_⟩
  obtain ⟨z, rfl⟩ := hp.2 y
  rw [he]
  exact he (ρT u z)

/-- The quantum traces of two highest weight modules of one weight are equal. -/
theorem quantumCharacter_eq_of_isHighestWeightModule [Module.Free k⟦X⟧ V] [Module.Finite k⟦X⟧ V]
    [Module.Free k⟦X⟧ V'] [Module.Finite k⟦X⟧ V'] (hC : C.IsFiniteType)
    (h : IsHighestWeightModule ρ x v) (h' : IsHighestWeightModule ρ' x v') (g : UhB k C t) :
    Hopf.quantumCharacter ρ g = Hopf.quantumCharacter ρ' g := by
  obtain ⟨e, -, he⟩ := exists_linearEquiv_of_isHighestWeightModule hC h h'
  refine LinearMap.ext fun u => ?_
  have : ρ' (g * u) = e.conj (ρ (g * u)) := LinearMap.ext fun y => by
    rw [LinearEquiv.conj_apply_apply, he, LinearEquiv.apply_symm_apply]
  change LinearMap.trace _ _ (ρ (g * u)) = LinearMap.trace _ _ (ρ' (g * u))
  rw [this, LinearMap.trace_conj']

end QuantumInvariant.UniversalInvariant
