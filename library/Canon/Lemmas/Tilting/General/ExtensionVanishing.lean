/-
Vanishing of extensions of Weyl modules by duals of Weyl modules, in general rank.
-/
import Canon.Lemmas.Hopf.RepCoevaluation
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.ExtensionSplitting
import Canon.Lemmas.Tilting.HighestWeightBound
import Canon.Lemmas.Tilting.Ribbon.WeylTensorFiltration
import Canon.Lemmas.Tilting.Ribbon.WeylUniversal
import Canon.Lemmas.Tilting.WeightLift
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Vanishing of extensions of Weyl modules by dual Weyl modules

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a
field `k` of characteristic zero, and write `Δ(x)` for the Weyl module of highest weight `x`.

* `Tilting.extensionsSplit_weylModule_of_forall_weight`: an extension of `Δ(x)`, `x` dominant,
  by a module none of whose weights is strictly above `x` splits: a weight vector over the
  highest weight vector is killed by the divided powers `E_i^(r)`, whose values would have
  weights above `x`, and the universal property of the Weyl module gives the section.
* `Tilting.ExtensionsSplit.exists_comp_eq_of_surjective`: if the extensions of `Q` by `S'`
  split, a surjection from the sub term of an extension of `Q` onto `S'` extends to the middle
  term.
* `Hopf.IsRepHom.curry`: the adjunction between the tensor product and the dual of a
  finite-dimensional representation of a Hopf algebra.
* `Tilting.ExtensionsSplit.dual_of_tensorModule`: for a finite-dimensional module `V` of
  type 1, the extensions of `Q` by the dual of `V` split as soon as those of `Q ⊗ V` by the
  trivial module do.
* `Tilting.extensionsSplit_weylModule_dualWeylModule_of_hasWeylFiltration`: an extension of
  `Δ(x)` by the dual of `Δ(y)` splits as soon as `Δ(x) ⊗ Δ(y)` has a Weyl filtration.
* `Tilting.extensionsSplit_weylModule_dualWeylModule_of_isFiniteType`: hence every extension
  of `Δ(x)` by the dual of `Δ(y)`, `x` and `y` dominant, splits.  This is the vanishing of the
  first extension group of a Weyl module by a dual Weyl module.
* `Tilting.exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration_of_isFiniteType`:
  every short exact sequence `0 → S → B → Q → 0` in which `Q` has a Weyl filtration, `S` a dual
  Weyl filtration and `B` is finite-dimensional of type 1 splits.
-/

open scoped TensorProduct

namespace Hopf

variable {k A V W : Type*} [Field k] [Ring A] [HopfAlgebra k A] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- **Adjunction between the tensor product and the dual.**  A homomorphism `β` from the tensor
product of a representation `ρ` with a finite-dimensional representation `σ` to the trivial
representation gives, by `v ↦ (w ↦ β (v ⊗ w))`, a homomorphism from `ρ` to the dual of `σ`. -/
theorem IsRepHom.curry {ρ : A →ₐ[k] Module.End k V} {σ : A →ₐ[k] Module.End k W}
    {β : V ⊗[k] W →ₗ[k] k} (hβ : IsRepHom (tensorRep ρ σ) (trivialRep k A) β) :
    IsRepHom ρ (dualRep σ) (TensorProduct.curry β) := by
  have key : TensorProduct.curry β =
      (TensorProduct.lid k (Module.Dual k W)).toLinearMap ∘ₗ
        TensorProduct.map β (LinearMap.id : Module.Dual k W →ₗ[k] Module.Dual k W) ∘ₗ
          (TensorProduct.assoc k V W (Module.Dual k W)).symm.toLinearMap ∘ₗ
            TensorProduct.map (LinearMap.id : V →ₗ[k] V) (coevaluation k W) ∘ₗ
              (TensorProduct.rid k V).symm.toLinearMap := by
    ext v w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, coevaluation_apply_one, TensorProduct.tmul_sum,
      map_sum, TensorProduct.assoc_symm_tmul, TensorProduct.lid_tmul, LinearMap.sum_apply,
      LinearMap.smul_apply, TensorProduct.curry_apply]
    conv_lhs => rw [← (Module.Basis.ofVectorSpace k W).sum_repr w]
    simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.tmul_smul, map_smul,
      Module.Basis.coord_apply, smul_eq_mul, mul_comm]
  rw [key]
  exact (isRepHom_lid (dualRep σ)).comp
    ((IsRepHom.tensor hβ (IsRepHom.id (dualRep σ))).comp
      ((isRepHom_assoc ρ σ (dualRep σ)).symm.comp
        ((IsRepHom.tensor (IsRepHom.id ρ) (isRepHom_coevaluation σ)).comp
          (isRepHom_rid ρ).symm)))

end Hopf

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- For a Cartan datum of finite type, a dominant weight whose negative is a sum of simple roots
is zero. -/
theorem eq_zero_of_isDominant_of_neg_mem_closure (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) (h : -x ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) : x = 0 := by
  obtain ⟨β, hβ, hxβ⟩ := C.mem_closure_range_simpleRoot_iff.1 h
  have hβ0 : β = 0 := by
    by_contra hne
    have h1 := hC β hne
    rw [rootNorm, ← hxβ, form] at h1
    have h2 : ∑ i, β i * ((C.d i : ℤ) * (-x) i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => by
        have h3 := hβ i
        have h4 := hx i
        have h5 : (0 : ℤ) ≤ C.d i := Int.natCast_nonneg _
        rw [Pi.neg_apply, mul_neg, mul_neg]
        exact neg_nonpos.2 (mul_nonneg h3 (mul_nonneg h5 h4))
    omega
  rw [hβ0, C.toWeight_zero] at hxβ
  exact neg_eq_zero.1 hxβ

end QuantumGroup.CartanDatum

universe u v w

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

section Lift

variable {X : Type*} [AddCommGroup X] [Module k X] [Module.Finite k X]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X}

/-- A vector `v` of dominant weight `x` of a finite-dimensional module, killed by the divided
powers `E_i^(r)`, `r ≠ 0`, is the image of the highest weight vector under a homomorphism from
the Weyl module of highest weight `x`: on a finite-dimensional module the `F_i^(r)` with `r`
large kill `v`, hence so do those with `r > x i`. -/
theorem exists_isRepHom_weylModule_of_isDominant (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) {v : X} (hv : v ∈ RestrictedUq.weightSpace ρ x)
    (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) v = 0) :
    ∃ f : WeylModule C k ζ x →ₗ[k] X, Hopf.IsRepHom (WeylModule.action C k ζ x) ρ f ∧
      f (WeylModule.highestWeightVector C k ζ x) = v := by
  classical
  refine exists_isRepHom_weylModule C hC ζ hx ρ hv hE fun i r hr => ?_
  refine F_apply_eq_zero_of_highestWeight hv i (hE i) ?_ hr
  have hfin := RestrictedUq.finite_setOf_weightSpace_ne_bot ρ
  have hinj : Function.Injective (fun (s : ℕ) (l : I) => x l - C.cartan l i * (s : ℤ)) := by
    intro s s' h
    have h1 := congrFun h i
    simp only [C.cartan_diag] at h1
    omega
  obtain ⟨S, hS⟩ := (hfin.preimage hinj.injOn).bddAbove
  refine ⟨S + 1, fun s hs => ?_⟩
  have h := RestrictedUq.F_apply_mem_weightSpace_sub hv i s
  by_contra hcon
  have hmem : s ∈ (fun (s : ℕ) (l : I) => x l - C.cartan l i * (s : ℤ)) ⁻¹'
      {z | RestrictedUq.weightSpace ρ z ≠ ⊥} := (Submodule.ne_bot_iff _).2 ⟨_, h, hcon⟩
  have := hS hmem
  omega

end Lift

section Maximal

variable {S : Type*} [AddCommGroup S]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]

/-- Extensions of a Weyl module `Δ(x)` by a module none of whose weights is above `x`
split. -/
theorem extensionsSplit_weylModule_of_forall_weight [Module k S]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) S] (hC : C.IsFiniteType)
    {x : I → ℤ} (hx : C.IsDominant x)
    (hS : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k S :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k S) z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x) :
    ExtensionsSplit.{w} C ζ (WeylModule C k ζ x) S := by
  intro B _ _ _ _ _ hB i p hi hp hip
  have hrep : Hopf.IsRepHom (Algebra.lsmul k k B :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B)
      (WeylModule.action C k ζ x) (p.restrictScalars k) :=
    fun a => LinearMap.ext fun w => p.map_smul a w
  have hirep : Hopf.IsRepHom (Algebra.lsmul k k S :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k S)
      (Algebra.lsmul k k B :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B)
      (i.restrictScalars k) :=
    fun a => LinearMap.ext fun w => i.map_smul a w
  obtain ⟨v, hv, hpv⟩ := exists_mem_weightSpace_of_mem_range hrep hB
    (WeylModule.highestWeightVector_mem_weightSpace C k ζ x)
    (hp (WeylModule.highestWeightVector C k ζ x))
  have hpv' : p v = WeylModule.highestWeightVector C k ζ x := hpv
  have hE : ∀ j (r : ℕ), r ≠ 0 → (Algebra.lsmul k k B :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B)
      (RestrictedUq.E (RootDatum.rootLattice C) k ζ j r) v = 0 := by
    intro j r hr
    by_contra hne
    have h1 : p (RestrictedUq.E (RootDatum.rootLattice C) k ζ j r • v) = 0 := by
      rw [p.map_smul, hpv', WeylModule.E_smul_highestWeightVector C k ζ x j hr]
    obtain ⟨c, hc⟩ := (hip _).1 h1
    have hcw : c ∈ RestrictedUq.weightSpace (Algebra.lsmul k k S :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k S)
        (fun l => x l + C.cartan l j * (r : ℤ)) :=
      RestrictedUq.mem_weightSpace_of_injective hirep hi (by
        change i c ∈ _
        rw [hc]
        exact RestrictedUq.E_apply_mem_weightSpace_add hv j r)
    have hc0 : c ≠ 0 := fun h0 => hne (by
      change RestrictedUq.E (RootDatum.rootLattice C) k ζ j r • v = 0
      rw [← hc, h0, map_zero])
    have hz := hS _ ((Submodule.ne_bot_iff _).2 ⟨c, hcw, hc0⟩) (by
      have e : (fun l => x l + C.cartan l j * (r : ℤ)) - x = r • C.simpleRoot j := by
        funext l
        simp only [Pi.sub_apply, Pi.smul_apply, CartanDatum.simpleRoot, nsmul_eq_mul]
        ring
      rw [e]
      exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self j)) r)
    have h2 := congrFun hz j
    simp only [C.cartan_diag] at h2
    exact hr (by omega)
  obtain ⟨f, hf, hfv⟩ := exists_isRepHom_weylModule_of_isDominant C ζ hC hx hv hE
  refine ⟨{ f with map_smul' := fun a w => LinearMap.congr_fun (hf a) w },
    LinearMap.ext_on (WeylModule.span_highestWeightVector C k ζ x) ?_⟩
  intro w hw
  rw [Set.mem_singleton_iff] at hw
  rw [hw, LinearMap.comp_apply, LinearMap.id_apply]
  change p (f (WeylModule.highestWeightVector C k ζ x)) = _
  rw [hfv, hpv']

omit [Fintype I] in
/-- Over a field, `0` is the only weight of the Weyl module of highest weight `0`. -/
theorem eq_zero_of_weightSpace_weylModule_zero_ne_bot {z : I → ℤ}
    (h : RestrictedUq.weightSpace (WeylModule.action C k ζ 0) z ≠ ⊥) : z = 0 := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
  exact eq_zero_of_weightSpace_trivialRep_ne_bot C ζ ((Submodule.ne_bot_iff _).2
    ⟨weylZeroEquiv C k ζ v,
      RestrictedUq.map_weightSpace_le (isRepHom_weylZeroEquiv C k ζ) z ⟨v, hv, rfl⟩,
      fun h0 => hv0 ((weylZeroEquiv C k ζ).map_eq_zero_iff.1 h0)⟩)

/-- Extensions of a Weyl module of dominant highest weight by the Weyl module of highest weight
`0`, the trivial module, split. -/
theorem extensionsSplit_weylModule_weylModule_zero (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) :
    ExtensionsSplit.{w} C ζ (WeylModule C k ζ x) (WeylModule C k ζ 0) :=
  extensionsSplit_weylModule_of_forall_weight C ζ hC hx fun z hz hzx => by
    have hz0 : z = 0 := eq_zero_of_weightSpace_weylModule_zero_ne_bot C ζ hz
    rw [hz0, zero_sub] at hzx
    rw [hz0, C.eq_zero_of_isDominant_of_neg_mem_closure hC hx hzx]

end Maximal

section Extend

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
variable {Q S S' : Type*} [AddCommGroup Q]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q] [AddCommGroup S]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S] [AddCommGroup S']
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S']

/-- If the extensions of `Q` by `S'` split, a surjective homomorphism from the sub term `S` of
a short exact sequence `0 → S → B → Q → 0` onto `S'` extends to the middle term `B`: the
quotient of the sequence by the kernel of the homomorphism is an extension of `Q` by `S'`, and
a retraction of it, composed with the quotient map of `B`, extends the homomorphism. -/
theorem ExtensionsSplit.exists_comp_eq_of_surjective (h : ExtensionsSplit.{w} C ζ Q S')
    {B : Type w} [AddCommGroup B] [Module k B]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) B]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) B] [Module.Finite k B]
    (hB : RestrictedUq.IsTypeOne (Algebra.lsmul k k B :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B))
    (i : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B)
    (p : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hip : Function.Exact i p)
    (g : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S') (hg : Function.Surjective g) :
    ∃ β : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S', β ∘ₗ i = g := by
  let N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) S := LinearMap.ker g
  let D : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) B := N.map i
  have hfin₂ : Module.Finite k (B ⧸ D) :=
    Module.Finite.of_surjective (D.mkQ.restrictScalars k) (Submodule.mkQ_surjective D)
  have hB₂ : RestrictedUq.IsTypeOne (Algebra.lsmul k k (B ⧸ D) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (B ⧸ D)) :=
    RestrictedUq.IsTypeOne.of_surjective (f := D.mkQ.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective D) hB
  let i₂ : S ⧸ N →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B ⧸ D :=
    N.mapQ D i (Submodule.le_comap_map i N)
  let p₂ : B ⧸ D →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q :=
    D.liftQ p (by
      rintro _ ⟨c, -, rfl⟩
      exact LinearMap.mem_ker.2 (hip.apply_apply_eq_zero c))
  have hi₂ : Function.Injective i₂ := by
    refine (injective_iff_map_eq_zero i₂).2 fun y hy => ?_
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective N y
    obtain ⟨c', hc', hcc⟩ : i c ∈ D := (Submodule.Quotient.mk_eq_zero D).1 hy
    rw [hi hcc] at hc'
    exact (Submodule.Quotient.mk_eq_zero N).2 hc'
  have hp₂ : Function.Surjective p₂ := fun q => by
    obtain ⟨b, rfl⟩ := hp q
    exact ⟨D.mkQ b, rfl⟩
  have hip₂ : Function.Exact i₂ p₂ := by
    intro y
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective D y
    constructor
    · intro hb
      have h1 : p b = 0 := hb
      obtain ⟨c, rfl⟩ := (hip b).1 h1
      exact ⟨N.mkQ c, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective N y
      rw [← hy]
      change p (i c) = 0
      exact hip.apply_apply_eq_zero c
  obtain ⟨s₂, hs₂⟩ := (h.of_linearEquiv_right (g.quotKerEquivOfSurjective hg).symm)
    (B ⧸ D) hB₂ i₂ p₂ hi₂ hp₂ hip₂
  obtain ⟨r₂, hr₂⟩ : ∃ r₂ : B ⧸ D →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S ⧸ N,
      r₂ ∘ₗ i₂ = LinearMap.id :=
    ((hip₂.split_tfae hi₂ hp₂).out 0 1 rfl rfl).1 ⟨s₂, hs₂⟩
  refine ⟨(g.quotKerEquivOfSurjective hg).toLinearMap ∘ₗ r₂ ∘ₗ D.mkQ,
    LinearMap.ext fun c => ?_⟩
  have h1 : r₂ (i₂ (N.mkQ c)) = N.mkQ c := LinearMap.congr_fun hr₂ (N.mkQ c)
  change g.quotKerEquivOfSurjective hg (r₂ (i₂ (N.mkQ c))) = g c
  rw [h1]
  rfl

end Extend

section Adjunction

variable {Q : Type*} [AddCommGroup Q] [Module k Q]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
  {V : Type v} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V]

omit [Fintype I] in
/-- **Adjunction for extensions.**  Let `V` be a finite-dimensional module of type 1.  If the
extensions of `Q ⊗ V` by the trivial module, the Weyl module of highest weight `0`, split, then
so do the extensions of `Q` by the dual of `V`.  Tensored with `V`, an extension of `Q` by `V*`
becomes an extension of `Q ⊗ V` by `V* ⊗ V`; the evaluation `V* ⊗ V → k` extends to its middle
term, and the adjoint of this extension is a retraction of the given extension. -/
theorem ExtensionsSplit.dual_of_tensorModule
    (hV : RestrictedUq.IsTypeOne (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (h : ExtensionsSplit.{max w v} C ζ
      (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) Q V) (WeylModule C k ζ 0)) :
    letI := dualModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) V
    ExtensionsSplit.{w} C ζ Q (Module.Dual k V) := by
  let _ := dualModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) V
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact extensionsSplit_of_subsingleton_right
  have htower : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (Module.Dual k V) :=
    isScalarTower_dualModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) V
  intro B _ _ _ _ _ hB i p hi hp hip
  -- the extension tensored with `V`
  let j : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k V) V
      →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) B V :=
    rTensorHom k (RestrictedUq (RootDatum.rootLattice C) k ζ) i
  let q : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) B V
      →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) Q V :=
    rTensorHom k (RestrictedUq (RootDatum.rootLattice C) k ζ) p
  have hj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap (i.restrictScalars k) hi
  have hq : Function.Surjective q :=
    LinearMap.rTensor_surjective V (g := p.restrictScalars k) hp
  have hjq : Function.Exact j q :=
    rTensor_exact V (f := i.restrictScalars k) (g := p.restrictScalars k) hip hp
  have hTfin : Module.Finite k
      (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) B V) :=
    Module.Finite.equiv (TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ) B V)
  have hT : RestrictedUq.IsTypeOne (Algebra.lsmul k k
      (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) B V) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) :=
    RestrictedUq.isTypeOne_tensorRep hB hV
  -- the evaluation `V* ⊗ V → Δ(0)`
  let ev : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k V) V
      →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] WeylModule C k ζ 0 :=
    { toFun := fun t => (weylZeroEquiv C k ζ).symm (contractLeft k V t)
      map_add' := fun t t' =>
        map_add ((weylZeroEquiv C k ζ).symm.toLinearMap ∘ₗ contractLeft k V) t t'
      map_smul' := fun a t =>
        ((isRepHom_weylZeroEquiv C k ζ).symm.comp
          (Hopf.isRepHom_contractLeft (Algebra.lsmul k k V :
            RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))).apply a t }
  have hev : Function.Surjective ev := by
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k V, φ w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hw ((Module.forall_dual_apply_eq_zero_iff k w).1 hcon)
    intro z
    refine ⟨(weylZeroEquiv C k ζ z * (φ w)⁻¹) • (φ ⊗ₜ[k] w), ?_⟩
    change (weylZeroEquiv C k ζ).symm (contractLeft k V
      ((weylZeroEquiv C k ζ z * (φ w)⁻¹) • (φ ⊗ₜ[k] w))) = z
    rw [map_smul, contractLeft_apply, smul_eq_mul, inv_mul_cancel_right₀ hφ,
      LinearEquiv.symm_apply_apply]
  -- the evaluation extends to `B ⊗ V`
  obtain ⟨β', hβ'⟩ := h.exists_comp_eq_of_surjective hT j q hj hq hjq ev hev
  -- the adjoint of the extension is a retraction of `i`
  let β : B ⊗[k] V →ₗ[k] k := (weylZeroEquiv C k ζ).toLinearMap ∘ₗ β'.restrictScalars k
  have hβ : Hopf.IsRepHom (Hopf.tensorRep (Algebra.lsmul k k B :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B)
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
      (Hopf.trivialRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) β :=
    (isRepHom_weylZeroEquiv C k ζ).comp (fun a => LinearMap.ext fun t => β'.map_smul a t)
  have hr := Hopf.IsRepHom.curry hβ
  let r : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Module.Dual k V :=
    { toFun := fun b => TensorProduct.curry β b
      map_add' := fun b b' => map_add (TensorProduct.curry β) b b'
      map_smul' := fun a b => hr.apply a b }
  refine ((hip.split_tfae hi hp).out 1 0 rfl rfl).1 ⟨r, LinearMap.ext fun φ => ?_⟩
  refine LinearMap.ext fun w => ?_
  have h1 : β' (j (φ ⊗ₜ[k] w)) = ev (φ ⊗ₜ[k] w) := LinearMap.congr_fun hβ' (φ ⊗ₜ[k] w)
  change weylZeroEquiv C k ζ (β' (j (φ ⊗ₜ[k] w))) = φ w
  rw [h1]
  change weylZeroEquiv C k ζ ((weylZeroEquiv C k ζ).symm (contractLeft k V (φ ⊗ₜ[k] w))) = φ w
  rw [LinearEquiv.apply_symm_apply, contractLeft_apply]

end Adjunction

section Dual

/-- An extension of the Weyl module `Δ(x)` by the dual of the Weyl module `Δ(y)` splits as soon
as the tensor product `Δ(x) ⊗ Δ(y)` has a Weyl filtration: by the adjunction it is enough that
the extensions of `Δ(x) ⊗ Δ(y)` by the trivial module split, and those of its Weyl factors
do. -/
theorem extensionsSplit_weylModule_dualWeylModule_of_hasWeylFiltration (hC : C.IsFiniteType)
    {x y : I → ℤ} (hy : C.IsDominant y)
    (hxy : HasWeylFiltration C k ζ
      (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ y))) :
    ExtensionsSplit.{w} C ζ (WeylModule C k ζ x) (DualWeylModule C k ζ y) := by
  have hfin : Module.Finite k (WeylModule C k ζ y) := finite_weylModule C hC ζ hy
  exact ExtensionsSplit.dual_of_tensorModule C ζ (WeylModule.isTypeOne C k ζ y)
    (ExtensionsSplit.of_hasFiltration_left
      (W := fun z : {z : I → ℤ // C.IsDominant z} => WeylModule C k ζ z.1) hxy
      fun z => extensionsSplit_weylModule_weylModule_zero C ζ hC z.2)

/-- For a Cartan datum of finite type, every extension of a Weyl module of dominant highest
weight by the dual of a Weyl module of dominant highest weight, with finite-dimensional middle
term of type 1, splits: the tensor product of the two Weyl modules has a Weyl filtration. -/
theorem extensionsSplit_weylModule_dualWeylModule_of_isFiniteType (hC : C.IsFiniteType)
    {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y) :
    ExtensionsSplit.{w} C ζ (WeylModule C k ζ x) (DualWeylModule C k ζ y) :=
  extensionsSplit_weylModule_dualWeylModule_of_hasWeylFiltration C ζ hC hy
    (hasWeylFiltration_tensorModule_weylModule_of_isFiniteType C ζ hC hx hy)

variable {S Q : Type*} {B : Type w} [AddCommGroup S]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
  [AddCommGroup Q] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
  [AddCommGroup B] [Module k B] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) B]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) B] [Module.Finite k B]

/-- For a Cartan datum of finite type, an extension of a module with a Weyl filtration by a
module with a dual Weyl filtration, with finite-dimensional middle term of type 1, splits.  The
base case is `Tilting.extensionsSplit_weylModule_dualWeylModule_of_isFiniteType`; the
filtrations are then treated one after the other. -/
theorem exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration_of_isFiniteType
    (hC : C.IsFiniteType)
    (hB : RestrictedUq.IsTypeOne (Algebra.lsmul k k B :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B))
    (hQ : HasWeylFiltration C k ζ Q) (hS : HasDualWeylFiltration C k ζ S)
    (i : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B)
    (p : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hip : Function.Exact i p) :
    ∃ s : Q →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B, p ∘ₗ s = LinearMap.id :=
  (ExtensionsSplit.of_hasFiltration_left
    (W := fun x : {x : I → ℤ // C.IsDominant x} => WeylModule C k ζ x.1) hQ
    fun x => ExtensionsSplit.of_hasFiltration_right
      (W := fun y : {y : I → ℤ // C.IsDominant y} => DualWeylModule C k ζ y.1) hS
      fun y => extensionsSplit_weylModule_dualWeylModule_of_isFiniteType C ζ hC x.2 y.2)
    B hB i p hi hp hip

end Dual

end Tilting
