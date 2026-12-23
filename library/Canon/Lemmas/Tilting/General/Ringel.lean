/-
Ringel's construction of tilting modules of the restricted quantum group in general rank.
-/
import Canon.Lemmas.RootSystem.DominantBelow
import Canon.Lemmas.Tilting.General.Costandard
import Canon.Lemmas.Tilting.General.Donkin
import Canon.Lemmas.Tilting.General.RelativeProjective
import Canon.Lemmas.Tilting.General.RingelStep
import Canon.Lemmas.Tilting.General.RingelTilting

/-!
# Ringel's construction

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a
field `k` of characteristic zero, `Δ(x)` the Weyl module of a dominant highest weight `x`.
Ringel's construction produces, for every dominant `x`, a finite-dimensional module of type 1
with a Weyl filtration, whose weights lie below `x`, in which `x` has multiplicity one, and by
which all extensions of Weyl modules split: start from `Δ(x)` and, for the finitely many
dominant weights `y` strictly below `x`, highest first, pass to the universal extension by
copies of `Δ(y)`.  The extensions of `Δ(y)` by the module at that stage split by construction,
and those by the later subquotients, and those of the `Δ(z)` with `z` not below `x`, because
these have no weight above `y`, respectively `z`.

By Donkin's criterion, applied to the dual, the module is a tilting module.

* `Tilting.exists_fdRep_extension_weylModule`: the step, the universal extension by copies of
  `Δ(y)`, for the relative projective `Δ(a + y) ⊗ Δ(a)^ω`.
* `Tilting.exists_fdRep_forall_mem_extensionsSplit`: the construction along a finite set of
  dominant weights strictly below `x`.
* `Tilting.exists_hasWeylFiltration_forall_extensionsSplit`: Ringel's module for `x`.
* `Tilting.exists_isTilting_greatest_of_isFiniteType`: a tilting module whose weights lie
  below `x` and in which `x` has multiplicity one.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace Tilting

open QuantumGroup
open scoped TensorProduct

universe u

section Weights

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}

/-- An injective homomorphism of representations whose image contains a weight space preserves
the dimension of this weight space. -/
theorem finrank_weightSpace_eq_of_le_range {j : V →ₗ[k] W} (hj : Hopf.IsRepHom ρ σ j)
    (hinj : Function.Injective j) {x : I → ℤ}
    (hx : RestrictedUq.weightSpace σ x ≤ LinearMap.range j) :
    Module.finrank k (RestrictedUq.weightSpace σ x) =
      Module.finrank k (RestrictedUq.weightSpace ρ x) := by
  have hmap : (RestrictedUq.weightSpace ρ x).map j = RestrictedUq.weightSpace σ x := by
    refine le_antisymm (RestrictedUq.map_weightSpace_le hj x) fun w hw => ?_
    obtain ⟨v, rfl⟩ := hx hw
    exact ⟨v, RestrictedUq.mem_weightSpace_of_injective hj hinj hw, rfl⟩
  rw [← hmap]
  exact (Submodule.equivMapOfInjective j hinj _).finrank_eq.symm

end Weights

section Construction

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- **The step of Ringel's construction.**  A finite-dimensional representation `M` of type 1
embeds, for every dominant weight `y`, in a finite-dimensional representation `N` of type 1
with quotient a finite power of the Weyl module `Δ(y)`, such that every extension of `Δ(y)` by
`N` splits: the universal extension, for the relative projective `Δ(a + y) ⊗ Δ(a)^ω`. -/
theorem exists_fdRep_extension_weylModule (hC : C.IsFiniteType)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
    (hM : RestrictedUq.IsTypeOne M.ρ) {y : I → ℤ} (hy : C.IsDominant y) :
    ∃ N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
        Module.compHom N.V N.ρ.toRingHom
      RestrictedUq.IsTypeOne N.ρ ∧
      ∃ (j : M.V →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] N.V) (n : ℕ)
        (π : N.V →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
          (Fin n → WeylModule C k ζ y)),
        Function.Injective j ∧ Function.Surjective π ∧ Function.Exact j π ∧
        ExtensionsSplit.{u} C ζ (WeylModule C k ζ y) N.V := by
  classical
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have tM : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    ⟨fun c a v => show M.ρ (c • a) v = c • M.ρ a v by rw [map_smul, LinearMap.smul_apply]⟩
  have hfy : Module.Finite k (WeylModule C k ζ y) := finite_weylModule C hC ζ hy
  obtain ⟨a, ha, p, hp, hker, hlift⟩ := exists_relative_projective_of C ζ hC
    (fun a ha => exists_linearEquiv_weylModule_comp_chevalley C ζ hC ha) hy
    ((RestrictedUq.finite_setOf_weightSpace_ne_bot M.ρ).toFinset ∪
      (RestrictedUq.finite_setOf_weightSpace_ne_bot (WeylModule.action C k ζ y)).toFinset)
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (WeylModule C k ζ (a + y) ⊗[k] WeylModule C k ζ a) :=
    Module.compHom _ (Hopf.tensorRep (WeylModule.action C k ζ (a + y))
      ((WeylModule.action C k ζ a).comp
        (RestrictedUq.chevalley (RootDatum.rootLattice C) k ζ))).toRingHom
  have tP := IntegrableModule.isScalarTower_compHom
    (Hopf.tensorRep (WeylModule.action C k ζ (a + y))
      ((WeylModule.action C k ζ a).comp
        (RestrictedUq.chevalley (RootDatum.rootLattice C) k ζ)))
  have hfa : Module.Finite k (WeylModule C k ζ a) := finite_weylModule C hC ζ ha
  have hfb : Module.Finite k (WeylModule C k ζ (a + y)) :=
    finite_weylModule C hC ζ fun i => add_nonneg (ha i) (hy i)
  refine exists_fdRep_universal_extension C ζ (M := M.V) hM ?_ p hp ?_ ?_
  · exact RestrictedUq.isTypeOne_tensorRep (WeylModule.isTypeOne C k ζ (a + y))
      (WeylModule.isTypeOne C k ζ a).comp_chevalley
  · exact HasFiltration.eq_zero_of_forall_eq_zero hker fun y' f =>
      WeylModule.eq_zero_of_sub_notMem_closure C ζ
        (fun hmem => y'.2.2.1 (hC.eq_of_sub_mem_closure y'.2.2.2 hmem)) f
  · intro B _ _ _ _ _ hB hw q hq
    refine hlift B hB (fun z hz => ?_) q hq
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact hw z hz

/-- **Ringel's construction along a finite set of weights.**  For every dominant weight `x`
and every finite set `T` of dominant weights strictly below `x` there is a finite-dimensional
representation of type 1 with a Weyl filtration, whose weights lie below `x`, in which `x` has
multiplicity one, and by which all extensions of the Weyl modules `Δ(y)`, `y ∈ T`, split:
start from `Δ(x)` and pass to the universal extensions by copies of the `Δ(y)`, a lowest `y`
last. -/
theorem exists_fdRep_forall_mem_extensionsSplit (hC : C.IsFiniteType)
    {x : I → ℤ} (hx : C.IsDominant x) (T : Finset (I → ℤ))
    (hT : ∀ y ∈ T, C.IsDominant y ∧ y ≠ x ∧
      x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :
    ∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      RestrictedUq.IsTypeOne M.ρ ∧ HasWeylFiltration C k ζ M.V ∧
      Module.finrank k (RestrictedUq.weightSpace M.ρ x) = 1 ∧
      (∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) ∧
      ∀ y ∈ T, ExtensionsSplit.{u} C ζ (WeylModule C k ζ y) M.V := by
  classical
  induction hn : T.card generalizing T with
  | zero =>
    -- the Weyl module of highest weight `x`
    obtain ⟨M, hM1, ⟨e⟩⟩ := exists_fdRep_linearEquiv C ζ (WeylModule C k ζ x)
      (finite_weylModule C hC ζ hx)
    let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
      Module.compHom M.V M.ρ.toRingHom
    have tM : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
      ⟨fun c a v => show M.ρ (c • a) v = c • M.ρ a v by rw [map_smul, LinearMap.smul_apply]⟩
    have hrep : Hopf.IsRepHom (WeylModule.action C k ζ x) M.ρ
        (e.toLinearMap.restrictScalars k) := fun a => LinearMap.ext fun v => e.map_smul a v
    have hrep' : Hopf.IsRepHom M.ρ (WeylModule.action C k ζ x)
        (e.symm.toLinearMap.restrictScalars k) :=
      fun a => LinearMap.ext fun v => e.symm.map_smul a v
    refine ⟨M, hM1 (WeylModule.isTypeOne C k ζ x), ?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
    · exact (hasFiltration_apply (fun x : {x : I → ℤ // C.IsDominant x} =>
        WeylModule C k ζ x.1) ⟨x, hx⟩).of_linearEquiv e
    · rw [finrank_weightSpace_eq_of_le_range hrep e.injective
        (fun w _ => ⟨e.symm w, e.apply_symm_apply w⟩),
        WeylModule.weightSpace_self_eq_span C ζ hC x]
      exact finrank_span_singleton
        (WeylModule.highestWeightVector_ne_zero_of_isDominant C ζ hC hx)
    · exact WeylModule.sub_mem_closure_of_weightSpace_ne_bot C ζ
        (RestrictedUq.weightSpace_ne_bot_of_injective hrep' e.symm.injective hy)
    · rw [Finset.card_eq_zero.1 hn] at hy
      exact absurd hy (Finset.notMem_empty y)
  | succ n ih =>
    -- a lowest weight `y₀` of `T`, treated last
    obtain ⟨y₀, hy₀T, hmin⟩ := hC.exists_minimal_of_finite T.finite_toSet
      (Finset.coe_nonempty.2 (Finset.card_pos.1 (by omega)))
    rw [Finset.mem_coe] at hy₀T
    obtain ⟨hy₀, hy₀x, hy₀le⟩ := hT y₀ hy₀T
    obtain ⟨M, hM1, hMW, hMx, hMle, hME⟩ := ih (T.erase y₀)
      (fun y hy => hT y (Finset.mem_of_mem_erase hy))
      (by rw [Finset.card_erase_of_mem hy₀T, hn]; rfl)
    obtain ⟨N, hN1, j, m, π, hj, hπ, hex, hsplit⟩ :=
      exists_fdRep_extension_weylModule C ζ hC M hM1 hy₀
    let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
      Module.compHom M.V M.ρ.toRingHom
    let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
      Module.compHom N.V N.ρ.toRingHom
    have tM : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
      ⟨fun c a v => show M.ρ (c • a) v = c • M.ρ a v by rw [map_smul, LinearMap.smul_apply]⟩
    have tN : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
      ⟨fun c a v => show N.ρ (c • a) v = c • N.ρ a v by rw [map_smul, LinearMap.smul_apply]⟩
    have hjrep : Hopf.IsRepHom M.ρ N.ρ (j.restrictScalars k) :=
      fun a => LinearMap.ext fun v => j.map_smul a v
    -- the weights of the quotient lie below `y₀`
    have hquot : ∀ w : I → ℤ, RestrictedUq.weightSpace
        (Algebra.lsmul k k (Fin m → WeylModule C k ζ y₀) :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
            Module.End k (Fin m → WeylModule C k ζ y₀)) w ≠ ⊥ →
        y₀ - w ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := fun w hw =>
      WeylModule.sub_mem_closure_of_weightSpace_ne_bot C ζ (weightSpace_ne_bot_of_pi hw)
    let e₂ : (N.V ⧸ LinearMap.range j) ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
        (Fin m → WeylModule C k ζ y₀) :=
      (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.1 hex).symm).trans
        (π.quotKerEquivOfSurjective hπ)
    -- the weight space of `x` lies in the image of `M`
    have hxr : RestrictedUq.weightSpace N.ρ x ≤ LinearMap.range (j.restrictScalars k) := by
      intro v hv
      have hπv : π v ∈ RestrictedUq.weightSpace
          (Algebra.lsmul k k (Fin m → WeylModule C k ζ y₀) :
            RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
              Module.End k (Fin m → WeylModule C k ζ y₀)) x :=
        RestrictedUq.map_weightSpace_le (isRepHom_restrictScalars π) x ⟨v, hv, rfl⟩
      have h0 : π v = 0 := by
        by_contra hne
        exact hy₀x (hC.eq_of_sub_mem_closure
          (hquot x ((Submodule.ne_bot_iff _).2 ⟨π v, hπv, hne⟩)) hy₀le)
      obtain ⟨v', hv'⟩ := (hex v).1 h0
      exact ⟨v', hv'⟩
    refine ⟨N, hN1, ?_, ?_, fun w hw => ?_, fun y hyT => ?_⟩
    · refine HasFiltration.of_submodule_quotient (LinearMap.range j)
        (HasFiltration.of_linearEquiv (LinearEquiv.ofInjective j hj) hMW) ?_
      exact (hasFiltration_pi (W := fun x : {x : I → ℤ // C.IsDominant x} =>
        WeylModule C k ζ x.1) ⟨y₀, hy₀⟩ m).of_linearEquiv e₂.symm
    · rw [finrank_weightSpace_eq_of_le_range hjrep hj hxr, hMx]
    · rcases weightSpace_ne_bot_of_exact j π hj hex hw with h1 | h1
      · exact hMle w h1
      · have h : x - w = (x - y₀) + (y₀ - w) := by abel
        rw [h]
        exact add_mem hy₀le (hquot w h1)
    · by_cases hyy : y = y₀
      · rw [hyy]
        exact hsplit
      · refine ExtensionsSplit.of_submodule_right (LinearMap.range j)
          ((hME y (Finset.mem_erase.2 ⟨hyy, hyT⟩)).of_linearEquiv_right
            (LinearEquiv.ofInjective j hj)) ?_
        refine (extensionsSplit_weylModule_of_forall_weight C ζ hC (hT y hyT).1
          fun z hz hzy => ?_).of_linearEquiv_right e₂.symm
        have h : y₀ - y = (y₀ - z) + (z - y) := by abel
        exact absurd (hmin y (Finset.mem_coe.2 hyT)
          (by rw [h]; exact add_mem (hquot z hz) hzy)) hyy

/-- **Ringel's module.**  For every dominant weight `x` there is a finite-dimensional
representation of type 1 with a Weyl filtration, whose weights lie below `x`, in which `x` has
multiplicity one, and by which all extensions of Weyl modules of dominant highest weights
split. -/
theorem exists_hasWeylFiltration_forall_extensionsSplit (hC : C.IsFiniteType)
    {x : I → ℤ} (hx : C.IsDominant x) :
    ∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      RestrictedUq.IsTypeOne M.ρ ∧ HasWeylFiltration C k ζ M.V ∧
      Module.finrank k (RestrictedUq.weightSpace M.ρ x) = 1 ∧
      (∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) ∧
      ∀ z : I → ℤ, C.IsDominant z → ExtensionsSplit.{u} C ζ (WeylModule C k ζ z) M.V := by
  classical
  -- the dominant weights strictly below `x`
  have hfin := hC.finite_setOf_isDominant_sub_mem_closure x
  obtain ⟨M, hM1, hMW, hMx, hMle, hME⟩ := exists_fdRep_forall_mem_extensionsSplit C ζ hC
    hx (hfin.toFinset.erase x) fun y hy =>
      ⟨(hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hy)).1, Finset.ne_of_mem_erase hy,
        (hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hy)).2⟩
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have tM : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    ⟨fun c a v => show M.ρ (c • a) v = c • M.ρ a v by rw [map_smul, LinearMap.smul_apply]⟩
  refine ⟨M, hM1, hMW, hMx, hMle, fun z hz => ?_⟩
  by_cases hzT : z ∈ hfin.toFinset.erase x
  · exact hME z hzT
  · -- no weight of the module is strictly above `z`
    refine extensionsSplit_weylModule_of_forall_weight C ζ hC hz fun w hw hwz => ?_
    have hxw : x - w ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := hMle w hw
    have hxz : x - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
      have h : x - z = (x - w) + (w - z) := by abel
      rw [h]
      exact add_mem hxw hwz
    have hzx : z = x := by
      by_contra hne
      exact hzT (Finset.mem_erase.2 ⟨hne, hfin.mem_toFinset.2 ⟨hz, hxz⟩⟩)
    rw [hzx] at hwz ⊢
    exact hC.eq_of_sub_mem_closure hwz hxw

/-- For every dominant weight `x` there is a tilting module whose weights lie below `x` and
in which `x` has multiplicity one: Ringel's module, whose dual has a Weyl filtration by
Donkin's criterion. -/
theorem exists_isTilting_greatest_of_isFiniteType (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) :
    ∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ), isTilting C ζ M ∧
      Module.finrank k (RestrictedUq.weightSpace M.ρ x) = 1 ∧
      ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) :=
  exists_isTilting_greatest_of C ζ hC
    (fun _ _ _ _ _ _ hM h => hasWeylFiltration_of_forall_extensionsSplit C ζ hC hM h)
    (exists_hasWeylFiltration_forall_extensionsSplit C ζ hC hx)

end Construction

end Tilting
