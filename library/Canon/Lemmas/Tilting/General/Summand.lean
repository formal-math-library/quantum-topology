/-
Direct summands of modules with a Weyl filtration and of tilting modules, in finite type.
-/
import Canon.Lemmas.QuantumGroup.RestrictedDual
import Canon.Lemmas.Tilting.DualProd
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.General.MaximalWeight
import Canon.Lemmas.Tilting.TypeOneSum
import Canon.Tilting.Category

/-!
# Direct summands of modules with a Weyl filtration, in finite type

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a
field of characteristic zero.  For finite-dimensional modules of type 1:

* `Tilting.hasWeylFiltration_prodRep_iff_of_isFiniteType`: a direct sum has a Weyl filtration
  if and only if both summands have one.  By induction on the dimension: at a maximal weight of
  the sum a Weyl module is split off one of the summands
  (`Tilting.exists_submodule_hasWeylFiltration_of_prod_of_isFiniteType`).
* `Tilting.hasDualWeylFiltration_prodRep_iff_of_isFiniteType`: the same for dual Weyl
  filtrations, through the dual.
* `Tilting.isTilting_prod_iff_of_isFiniteType`, `Tilting.isTilting_of_prod`: a direct sum is a
  tilting module if and only if both summands are; a direct summand of a tilting module is a
  tilting module.
-/

namespace Tilting

open QuantumGroup Module

section Summand

universe u

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

variable {V V' : Type u} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [AddCommGroup V'] [Module k V'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V']

/-- In finite type, let `V × V'` be a finite-dimensional module of type 1 with a Weyl
filtration and let `a` be a nonzero vector of `V` of a weight `x` such that no weight of
`V × V'` is strictly above `x`.  Then `V` has a nonzero submodule `D` with a Weyl filtration
such that `(V / D) × V'` has a Weyl filtration. -/
theorem exists_submodule_hasWeylFiltration_of_prod_of_isFiniteType (hC : C.IsFiniteType)
    [Module.Finite k V] [Module.Finite k V']
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V'))
    {x : I → ℤ} {a : V}
    (ha : a ∈ RestrictedUq.weightSpace (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) x) (ha0 : a ≠ 0)
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k (V × V') :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V × V')) z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x)
    (h : HasWeylFiltration C k ζ (V × V')) :
    ∃ D : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V, D ≠ ⊥ ∧
      HasWeylFiltration C k ζ D ∧ HasWeylFiltration C k ζ ((V ⧸ D) × V') := by
  have hX := isTypeOne_prod C ζ hV hV'
  have hv : ((a, 0) : V × V') ∈ RestrictedUq.weightSpace (Algebra.lsmul k k (V × V') :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V × V')) x :=
    RestrictedUq.map_weightSpace_le (f := LinearMap.inl k V V')
      (fun u => LinearMap.ext fun w => Prod.ext rfl (smul_zero u).symm) x ⟨a, ha, rfl⟩
  have hv0 : ((a, 0) : V × V') ≠ 0 := fun h0 => ha0 (congrArg Prod.fst h0)
  obtain ⟨hdom, f, hf⟩ :=
    exists_linearMap_weylModule_of_maximal_of_isFiniteType C ζ hC hv hmax hv0
  have hfne : f ≠ 0 := by
    rintro rfl
    exact hv0 hf.symm
  obtain ⟨hinj, hQ⟩ := hasWeylFiltration_quotient_range_of_isFiniteType C ζ hC hX hmax f hfne h
  have hsnd : ∀ u, (f u).2 = 0 := by
    have h0 : LinearMap.snd (RestrictedUq (RootDatum.rootLattice C) k ζ) V V' ∘ₗ f = 0 := by
      refine LinearMap.ext_on (WeylModule.span_highestWeightVector C k ζ x) ?_
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      rw [hw, LinearMap.comp_apply, hf]
      rfl
    exact fun u => LinearMap.congr_fun h0 u
  let f₁ : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] V :=
    LinearMap.fst (RestrictedUq (RootDatum.rootLattice C) k ζ) V V' ∘ₗ f
  have hinj₁ : Function.Injective f₁ := by
    refine (injective_iff_map_eq_zero f₁).2 fun u hu => hinj ?_
    rw [map_zero]
    exact Prod.ext hu (hsnd u)
  refine ⟨LinearMap.range f₁, ?_, ?_, ?_⟩
  · intro hbot
    have : a ∈ LinearMap.range f₁ := ⟨_, congrArg Prod.fst hf⟩
    rw [hbot] at this
    exact ha0 ((Submodule.mem_bot _).1 this)
  · exact hasFiltration_of_linearEquiv_apply
      (fun y : {y : I → ℤ // C.IsDominant y} => WeylModule C k ζ y.1) (i := ⟨x, hdom⟩)
      (LinearEquiv.ofInjective f₁ hinj₁).symm
  · let q : V × V' →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
        (V ⧸ LinearMap.range f₁) × V' :=
      LinearMap.prodMap (LinearMap.range f₁).mkQ LinearMap.id
    have hq : Function.Surjective q := by
      rintro ⟨y, b⟩
      obtain ⟨a', rfl⟩ := Submodule.mkQ_surjective _ y
      exact ⟨(a', b), rfl⟩
    have hker : LinearMap.ker q = LinearMap.range f := by
      ext p
      rw [LinearMap.mem_ker]
      constructor
      · intro hp
        have h1 : p.1 ∈ LinearMap.range f₁ :=
          (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hp)
        have h2 : p.2 = 0 := congrArg Prod.snd hp
        obtain ⟨u, hu⟩ := h1
        exact ⟨u, Prod.ext hu ((hsnd u).trans h2.symm)⟩
      · rintro ⟨u, rfl⟩
        exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨u, rfl⟩) (hsnd u)
    exact HasFiltration.of_linearEquiv
      ((Submodule.quotEquivOfEq _ _ hker.symm).trans (q.quotKerEquivOfSurjective hq)) hQ

omit [AddCommGroup V] [Module k V] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [AddCommGroup V']
  [Module k V'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V'] in
/-- In finite type, if the direct sum of two finite-dimensional modules of type 1 has a Weyl
filtration, then both summands have Weyl filtrations; by induction on the dimension of the
sum. -/
theorem hasWeylFiltration_of_prod_aux_of_isFiniteType (hC : C.IsFiniteType) (d : ℕ) :
    ∀ (V V' : Type u) [AddCommGroup V] [Module k V]
      [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
      [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V]
      [AddCommGroup V'] [Module k V'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
      [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V'] [Module.Finite k V'],
      RestrictedUq.IsTypeOne (Algebra.lsmul k k V :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) →
      RestrictedUq.IsTypeOne (Algebra.lsmul k k V' :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V') →
      finrank k V + finrank k V' = d → HasWeylFiltration C k ζ (V × V') →
      HasWeylFiltration C k ζ V ∧ HasWeylFiltration C k ζ V' := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V V' _ _ _ _ _ _ _ _ _ _ hV hV' hd h
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · have hV0 : finrank k V = 0 := by omega
      have hV'0 : finrank k V' = 0 := by omega
      have : Subsingleton V := (Module.finrank_zero_iff (R := k)).1 hV0
      have : Subsingleton V' := (Module.finrank_zero_iff (R := k)).1 hV'0
      exact ⟨hasFiltration_of_subsingleton _, hasFiltration_of_subsingleton _⟩
    · have hX := isTypeOne_prod C ζ hV hV'
      have : Nontrivial (V × V') :=
        Module.nontrivial_of_finrank_pos (R := k) (by rw [Module.finrank_prod, hd]; exact hpos)
      obtain ⟨x, hx, hmax⟩ := exists_maximal_weight_of_isFiniteType C ζ hC hX
      obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).1 hx
      have hp1 : p.1 ∈ RestrictedUq.weightSpace (Algebra.lsmul k k V :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) x :=
        RestrictedUq.map_weightSpace_le (f := LinearMap.fst k V V')
          (fun a => LinearMap.ext fun u => rfl) x ⟨p, hp, rfl⟩
      have hp2 : p.2 ∈ RestrictedUq.weightSpace (Algebra.lsmul k k V' :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V') x :=
        RestrictedUq.map_weightSpace_le (f := LinearMap.snd k V V')
          (fun a => LinearMap.ext fun u => rfl) x ⟨p, hp, rfl⟩
      by_cases ha : p.1 = 0
      · have hb : p.2 ≠ 0 := fun hb => hp0 (Prod.ext ha hb)
        have hmax' : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k (V' × V) :
            RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V' × V)) z ≠ ⊥ →
            z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x := by
          intro z hz
          refine hmax z ?_
          obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hz
          refine (Submodule.ne_bot_iff _).2 ⟨(w.2, w.1), ?_, fun h0 => hw0 ?_⟩
          · exact RestrictedUq.map_weightSpace_le
              (f := (LinearEquiv.prodComm k V' V).toLinearMap)
              (fun a => LinearMap.ext fun u => rfl) z ⟨w, hw, rfl⟩
          · exact Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)
        obtain ⟨D, hD, hDW, hQ⟩ := exists_submodule_hasWeylFiltration_of_prod_of_isFiniteType
          C ζ hC hV' hV hp2 hb hmax'
          (HasFiltration.of_linearEquiv
            (LinearEquiv.prodComm (RestrictedUq (RootDatum.rootLattice C) k ζ) V V') h)
        have : Module.Finite k (V' ⧸ D) :=
          Module.Finite.of_surjective (D.mkQ.restrictScalars k) (Submodule.mkQ_surjective D)
        have hT : RestrictedUq.IsTypeOne (Algebra.lsmul k k (V' ⧸ D) :
            RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V' ⧸ D)) :=
          RestrictedUq.IsTypeOne.of_surjective (f := D.mkQ.restrictScalars k)
            (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective D) hV'
        have hlt := finrank_quotient_lt_of_ne_bot (k := k) hD
        obtain ⟨h1, h2⟩ := ih (finrank k (V' ⧸ D) + finrank k V) (by omega) (V' ⧸ D) V hT hV
          rfl hQ
        exact ⟨h2, HasFiltration.of_submodule_quotient D hDW h1⟩
      · obtain ⟨D, hD, hDW, hQ⟩ := exists_submodule_hasWeylFiltration_of_prod_of_isFiniteType
          C ζ hC hV hV' hp1 ha hmax h
        have : Module.Finite k (V ⧸ D) :=
          Module.Finite.of_surjective (D.mkQ.restrictScalars k) (Submodule.mkQ_surjective D)
        have hT : RestrictedUq.IsTypeOne (Algebra.lsmul k k (V ⧸ D) :
            RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V ⧸ D)) :=
          RestrictedUq.IsTypeOne.of_surjective (f := D.mkQ.restrictScalars k)
            (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective D) hV
        have hlt := finrank_quotient_lt_of_ne_bot (k := k) hD
        obtain ⟨h1, h2⟩ := ih (finrank k (V ⧸ D) + finrank k V') (by omega) (V ⧸ D) V' hT hV'
          rfl hQ
        exact ⟨HasFiltration.of_submodule_quotient D hDW h1, h2⟩

/-- In finite type, over a field of characteristic zero, at every value of the parameter: the
direct sum of two finite-dimensional modules of type 1 has a Weyl filtration if and only if both
summands have Weyl filtrations. -/
theorem hasWeylFiltration_prod_iff_of_isFiniteType (hC : C.IsFiniteType) [Module.Finite k V]
    [Module.Finite k V']
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')) :
    HasWeylFiltration C k ζ (V × V') ↔ HasWeylFiltration C k ζ V ∧ HasWeylFiltration C k ζ V' :=
  ⟨hasWeylFiltration_of_prod_aux_of_isFiniteType C ζ hC _ V V' hV hV' rfl,
    fun h => HasFiltration.prod h.1 h.2⟩

end Summand

section Rep

universe u

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k]
  (ζ : kˣ)
variable {V V' : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V']
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')

/-- In finite type, over a field of characteristic zero, at every value of the parameter: the
direct sum of two finite-dimensional representations of type 1 has a Weyl filtration if and
only if both summands have Weyl filtrations. -/
theorem hasWeylFiltration_prodRep_iff_of_isFiniteType (hC : C.IsFiniteType)
    (hρ : RestrictedUq.IsTypeOne ρ) (hσ : RestrictedUq.IsTypeOne σ) :
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (V × V') :=
        Module.compHom _ (Hopf.prodRep ρ σ).toRingHom;
      HasWeylFiltration C k ζ (V × V')) ↔
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom;
      HasWeylFiltration C k ζ V) ∧
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V' :=
        Module.compHom V' σ.toRingHom;
      HasWeylFiltration C k ζ V') := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V := Module.compHom V ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
    ⟨fun c a v => by
      change ρ (c • a) v = c • ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V' :=
    Module.compHom V' σ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V' :=
    ⟨fun c a v => by
      change σ (c • a) v = c • σ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  exact hasWeylFiltration_prod_iff_of_isFiniteType C ζ hC (V := V) (V' := V') hρ hσ

end Rep

section Dual

universe u

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k]
  (ζ : kˣ)
variable {V V' : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V']
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')

/-- In finite type, over a field of characteristic zero, at every value of the parameter: the
direct sum of two finite-dimensional representations of type 1 has a dual Weyl filtration if
and only if both summands have dual Weyl filtrations. -/
theorem hasDualWeylFiltration_prodRep_iff_of_isFiniteType (hC : C.IsFiniteType)
    (hρ : RestrictedUq.IsTypeOne ρ) (hσ : RestrictedUq.IsTypeOne σ) :
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (V × V') :=
        Module.compHom _ (Hopf.prodRep ρ σ).toRingHom;
      HasDualWeylFiltration C k ζ (V × V')) ↔
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom;
      HasDualWeylFiltration C k ζ V) ∧
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V' :=
        Module.compHom V' σ.toRingHom;
      HasDualWeylFiltration C k ζ V') := by
  refine (hasDualWeylFiltration_iff_hasWeylFiltration_dualRep C ζ (Hopf.prodRep ρ σ) hC).trans ?_
  refine Iff.trans ?_ (and_congr
    (hasDualWeylFiltration_iff_hasWeylFiltration_dualRep C ζ ρ hC).symm
    (hasDualWeylFiltration_iff_hasWeylFiltration_dualRep C ζ σ hC).symm)
  refine Iff.trans ?_ (hasWeylFiltration_prodRep_iff_of_isFiniteType C ζ (Hopf.dualRep ρ)
    (Hopf.dualRep σ) hC (RestrictedUq.IsTypeOne.dualRep hρ) (RestrictedUq.IsTypeOne.dualRep hσ))
  have he := isRepHom_dualProdDualEquivDual ρ σ
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k (V × V')) :=
    Module.compHom _ (Hopf.dualRep (Hopf.prodRep ρ σ)).toRingHom
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (Module.Dual k V × Module.Dual k V') :=
    Module.compHom _ (Hopf.prodRep (Hopf.dualRep ρ) (Hopf.dualRep σ)).toRingHom
  exact ⟨fun h => HasFiltration.of_linearEquiv
      (Hopf.IsRepHom.toLinearEquiv (Module.dualProdDualEquivDual k V V').symm he.symm) h,
    fun h => HasFiltration.of_linearEquiv
      (Hopf.IsRepHom.toLinearEquiv (Module.dualProdDualEquivDual k V V') he) h⟩

/-- In finite type, over a field of characteristic zero, at every value of the parameter: the
direct sum of two finite-dimensional representations of type 1 is a tilting module if and only
if both summands are tilting modules. -/
theorem isTilting_prodRep_iff_of_isFiniteType (hC : C.IsFiniteType)
    (hρ : RestrictedUq.IsTypeOne ρ) (hσ : RestrictedUq.IsTypeOne σ) :
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (V × V') :=
        Module.compHom _ (Hopf.prodRep ρ σ).toRingHom;
      IsTilting C k ζ (V × V')) ↔
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom;
      IsTilting C k ζ V) ∧
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V' :=
        Module.compHom V' σ.toRingHom;
      IsTilting C k ζ V') := by
  have h1 := hasWeylFiltration_prodRep_iff_of_isFiniteType C ζ ρ σ hC hρ hσ
  have h2 := hasDualWeylFiltration_prodRep_iff_of_isFiniteType C ζ ρ σ hC hρ hσ
  constructor
  · rintro ⟨hW, hD⟩
    exact ⟨⟨(h1.1 hW).1, (h2.1 hD).1⟩, (h1.1 hW).2, (h2.1 hD).2⟩
  · rintro ⟨⟨hW, hD⟩, hW', hD'⟩
    exact ⟨h1.2 ⟨hW, hW'⟩, h2.2 ⟨hD, hD'⟩⟩

end Dual

section FDRep

universe u

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- In finite type, over a field of characteristic zero, at every value of the parameter: the
direct sum of two finite-dimensional representations is a tilting module if and only if both
summands are tilting modules. -/
theorem isTilting_prod_iff_of_isFiniteType (hC : C.IsFiniteType)
    (M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    isTilting C ζ (Hopf.FDRep.prod M N) ↔ isTilting C ζ M ∧ isTilting C ζ N := by
  constructor
  · rintro ⟨hT, h⟩
    have hM : RestrictedUq.IsTypeOne M.ρ :=
      RestrictedUq.IsTypeOne.of_injective (Hopf.isRepHom_inl M.ρ N.ρ) LinearMap.inl_injective hT
    have hN : RestrictedUq.IsTypeOne N.ρ :=
      RestrictedUq.IsTypeOne.of_injective (Hopf.isRepHom_inr M.ρ N.ρ) LinearMap.inr_injective hT
    have h' := (isTilting_prodRep_iff_of_isFiniteType C ζ M.ρ N.ρ hC hM hN).1 h
    exact ⟨⟨hM, h'.1⟩, hN, h'.2⟩
  · rintro ⟨⟨hM, h⟩, hN, h'⟩
    exact ⟨RestrictedUq.IsTypeOne.prod hM hN,
      (isTilting_prodRep_iff_of_isFiniteType C ζ M.ρ N.ρ hC hM hN).2 ⟨h, h'⟩⟩

/-- In finite type, a direct summand of a tilting module is a tilting module. -/
theorem isTilting_of_prod (hC : C.IsFiniteType)
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (h : isTilting C ζ (Hopf.FDRep.prod M N)) : isTilting C ζ M ∧ isTilting C ζ N :=
  (isTilting_prod_iff_of_isFiniteType C ζ hC M N).1 h

end FDRep

end Tilting
