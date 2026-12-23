/-
Duals of tilting modules of the restricted quantum group.
-/
import Canon.Tilting.Basic
import Canon.Lemmas.Tilting.DualFiltration
import Canon.Lemmas.Tilting.Representation
import Canon.Lemmas.Tilting.PivotalElement

/-!
# Duals of tilting modules

Over a field, the dual of a module with a Weyl filtration has a dual Weyl filtration.  For a
Cartan datum of finite type the element `K_{2ρ}` is pivotal, so a finite-dimensional Weyl module
is isomorphic to its double dual, and the dual of a finite-dimensional module with a dual Weyl
filtration has a Weyl filtration.  So the dual of a finite-dimensional tilting module is a
tilting module.

* `Tilting.HasFiltration.of_forall_exists_linearEquiv`: change of the family of subquotients of
  a filtration.
* `Tilting.doubleDualEquiv`, `Tilting.isRepHom_doubleDualEquiv`: for a pivotal element `g`, a
  finite-dimensional representation is isomorphic to its double dual by `v ↦ (φ ↦ φ (g • v))`.
* `Tilting.hasDualWeylFiltration_dualRep`, `Tilting.hasWeylFiltration_dualRep`,
  `Tilting.isTilting_dualRep`: duals of modules with Weyl filtrations, with dual Weyl
  filtrations, and of tilting modules.
-/

namespace Tilting

open QuantumGroup Hopf

section Family

variable {A : Type*} [Ring A] {ι ι' : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module A (W i)] {W' : ι' → Type*} [∀ i, AddCommGroup (W' i)] [∀ i, Module A (W' i)]
  {V : Type*} [AddCommGroup V] [Module A V]

/-- A filtration with subquotients in a family `W` is a filtration with subquotients in a family
`W'` as soon as every member of `W` that is a subquotient of the module is isomorphic to a member
of `W'`. -/
theorem HasFiltration.of_forall_exists_linearEquiv (h : HasFiltration A W V)
    (hW : ∀ i, (∃ N N' : Submodule A V, Nonempty ((N' ⧸ N.submoduleOf N') ≃ₗ[A] W i)) →
      ∃ j, Nonempty (W i ≃ₗ[A] W' j)) :
    HasFiltration A W' V := by
  rw [hasFiltration_iff_reflTransGen] at h ⊢
  refine Relation.ReflTransGen.mono (fun N N' hstep => ?_) _ _ h
  obtain ⟨hle, i, ⟨e⟩⟩ := hstep
  obtain ⟨j, ⟨e'⟩⟩ := hW i ⟨N, N', ⟨e⟩⟩
  exact ⟨hle, j, ⟨e.trans e'⟩⟩

end Family

section DoubleDual

variable {k : Type*} [Field k]

/-- For a pivotal element `g` of a Hopf algebra over a field, a finite-dimensional
representation is isomorphic to its double dual, by `v ↦ (φ ↦ φ (g • v))`. -/
noncomputable def doubleDualEquiv {A : Type*} [Ring A] [HopfAlgebra k A] {g : A}
    (hg : IsPivotalElem k g) {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]
    (σ : A →ₐ[k] Module.End k W) : W ≃ₗ[k] Module.Dual k (Module.Dual k W) :=
  have h1 : (σ g : W →ₗ[k] W) ∘ₗ (σ (HopfAlgebra.antipode k g) : W →ₗ[k] W) = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, hg.isGroupLikeElem.mul_antipode_cancel, map_one]
    rfl
  have h2 : (σ (HopfAlgebra.antipode k g) : W →ₗ[k] W) ∘ₗ (σ g : W →ₗ[k] W) = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, hg.isGroupLikeElem.antipode_mul_cancel, map_one]
    rfl
  (LinearEquiv.ofLinearMap (σ g : W →ₗ[k] W) (σ (HopfAlgebra.antipode k g) : W →ₗ[k] W) h1 h2 :
    W ≃ₗ[k] W).trans (Module.evalEquiv k W)

/-- The isomorphism with the double dual intertwines the representations. -/
theorem isRepHom_doubleDualEquiv {A : Type*} [Ring A] [HopfAlgebra k A] {g : A}
    (hg : IsPivotalElem k g) {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]
    (σ : A →ₐ[k] Module.End k W) :
    IsRepHom σ (dualRep (dualRep σ)) (doubleDualEquiv hg σ).toLinearMap :=
  hg.isRepHom_dualEval σ

end DoubleDual

section Finite

variable {k : Type*} [Field k] {A : Type*} [Ring A] [SMul k A]
  {V : Type*} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  {X : Type*} [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]

/-- A subquotient of a finite-dimensional module is finite-dimensional. -/
theorem finite_of_subquotient_linearEquiv [Module.Finite k V] {N N' : Submodule A V}
    (e : (N' ⧸ N.submoduleOf N') ≃ₗ[A] X) : Module.Finite k X := by
  let f : N' →ₗ[k] V :=
    { toFun := fun y => (y : V)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : Module.Finite k N' := Module.Finite.of_injective f Subtype.val_injective
  let g : N' →ₗ[k] X :=
    { toFun := fun y => e ((N.submoduleOf N').mkQ y)
      map_add' := fun y z => by rw [map_add, map_add]
      map_smul' := fun c y => by
        rw [← smul_one_smul A c y, map_smul, map_smul, smul_one_smul, RingHom.id_apply] }
  exact Module.Finite.of_surjective g (e.surjective.comp (Submodule.mkQ_surjective _))

end Finite

section DualTower

variable (k : Type*) [Field k] (A : Type*) [Ring A] [HopfAlgebra k A]
  (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- The scalars of the ground field act compatibly on the dual module. -/
theorem isScalarTower_dualModule :
    letI := dualModule k A V
    IsScalarTower k A (Module.Dual k V) := by
  let _ := dualModule k A V
  exact ⟨fun c a φ => by
    refine LinearMap.ext fun v => ?_
    rw [dualModule_smul_apply k A, LinearMap.smul_apply, dualModule_smul_apply k A,
      (HopfAlgebra.antipode k).map_smul c a, smul_assoc, φ.map_smul]⟩

end DualTower

section Dual

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)
  {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

/-- Over a field, the dual of a module with a Weyl filtration has a dual Weyl filtration. -/
theorem hasDualWeylFiltration_dualRep
    (h : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      HasWeylFiltration C k ζ V) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k V) :=
      Module.compHom _ (Hopf.dualRep ρ).toRingHom
    HasDualWeylFiltration C k ζ (Module.Dual k V) := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V := Module.compHom V ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
    ⟨fun c a v => by
      change ρ (c • a) v = c • ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  exact HasFiltration.dual (k := k) h

/-- Over a field, for a Cartan datum of finite type, the dual of a finite-dimensional module
with a dual Weyl filtration has a Weyl filtration: the double dual of a finite-dimensional Weyl
module is isomorphic to the Weyl module, through the pivotal element `K_{2ρ}`. -/
theorem hasWeylFiltration_dualRep [Fintype I] (hC : C.IsFiniteType) [Module.Finite k V]
    (h : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      HasDualWeylFiltration C k ζ V) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k V) :=
      Module.compHom _ (Hopf.dualRep ρ).toRingHom
    HasWeylFiltration C k ζ (Module.Dual k V) := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V := Module.compHom V ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
    ⟨fun c a v => by
      change ρ (c • a) v = c • ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  let _ := dualModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) V
  let _ : ∀ x : {x : I → ℤ // C.IsDominant x},
      Module (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (Module.Dual k (DualWeylModule C k ζ x.1)) :=
    fun x => dualModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (DualWeylModule C k ζ x.1)
  have h1 : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (fun x : {x : I → ℤ // C.IsDominant x} => Module.Dual k (DualWeylModule C k ζ x.1))
      (Module.Dual k V) := HasFiltration.dual (k := k) h
  refine h1.of_forall_exists_linearEquiv ?_
  rintro x ⟨N, N', ⟨e⟩⟩
  have t1 := isScalarTower_dualModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) V
  have t2 := isScalarTower_dualModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
    (DualWeylModule C k ζ x.1)
  have hfin : Module.Finite k (Module.Dual k (DualWeylModule C k ζ x.1)) :=
    finite_of_subquotient_linearEquiv e
  have hfin2 : Module.Finite k (DualWeylModule C k ζ x.1) := (Module.finite_dual_iff k).1 hfin
  have hfin3 : Module.Finite k (WeylModule C k ζ x.1) := (Module.finite_dual_iff k).1 hfin2
  exact ⟨x, ⟨((isRepHom_doubleDualEquiv (RestrictedUq.isPivotalElem_K_twoRho C ζ hC)
    (WeylModule.action C k ζ x.1)).toLinearEquiv (doubleDualEquiv _ _)).symm⟩⟩

/-- Over a field, for a Cartan datum of finite type, a finite-dimensional module has a dual Weyl
filtration if and only if its dual has a Weyl filtration. -/
theorem hasDualWeylFiltration_iff_hasWeylFiltration_dualRep [Fintype I] (hC : C.IsFiniteType)
    [Module.Finite k V] :
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom;
      HasDualWeylFiltration C k ζ V) ↔
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k V) :=
        Module.compHom _ (Hopf.dualRep ρ).toRingHom;
      HasWeylFiltration C k ζ (Module.Dual k V)) := by
  refine ⟨hasWeylFiltration_dualRep C ζ ρ hC, fun h => ?_⟩
  have h2 := hasDualWeylFiltration_dualRep C ζ (Hopf.dualRep ρ) h
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V := Module.compHom V ρ.toRingHom
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (Module.Dual k (Module.Dual k V)) :=
    Module.compHom _ (Hopf.dualRep (Hopf.dualRep ρ)).toRingHom
  exact HasFiltration.of_linearEquiv
    ((isRepHom_doubleDualEquiv (RestrictedUq.isPivotalElem_K_twoRho C ζ hC) ρ).toLinearEquiv
      (doubleDualEquiv _ _)).symm h2

/-- Over a field, for a Cartan datum of finite type, a finite-dimensional module has a Weyl
filtration if and only if its dual has a dual Weyl filtration. -/
theorem hasWeylFiltration_iff_hasDualWeylFiltration_dualRep [Fintype I] (hC : C.IsFiniteType)
    [Module.Finite k V] :
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom;
      HasWeylFiltration C k ζ V) ↔
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k V) :=
        Module.compHom _ (Hopf.dualRep ρ).toRingHom;
      HasDualWeylFiltration C k ζ (Module.Dual k V)) := by
  refine ⟨hasDualWeylFiltration_dualRep C ζ ρ, fun h => ?_⟩
  have h2 := hasWeylFiltration_dualRep C ζ (Hopf.dualRep ρ) hC h
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V := Module.compHom V ρ.toRingHom
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (Module.Dual k (Module.Dual k V)) :=
    Module.compHom _ (Hopf.dualRep (Hopf.dualRep ρ)).toRingHom
  exact HasFiltration.of_linearEquiv
    ((isRepHom_doubleDualEquiv (RestrictedUq.isPivotalElem_K_twoRho C ζ hC) ρ).toLinearEquiv
      (doubleDualEquiv _ _)).symm h2

/-- Over a field, for a Cartan datum of finite type, the dual of a finite-dimensional tilting
module is a tilting module. -/
theorem isTilting_dualRep [Fintype I] (hC : C.IsFiniteType) [Module.Finite k V]
    (h : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      IsTilting C k ζ V) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k V) :=
      Module.compHom _ (Hopf.dualRep ρ).toRingHom
    IsTilting C k ζ (Module.Dual k V) :=
  ⟨hasWeylFiltration_dualRep C ζ ρ hC h.2, hasDualWeylFiltration_dualRep C ζ ρ h.1⟩

end Dual

end Tilting
