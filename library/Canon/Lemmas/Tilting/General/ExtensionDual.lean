/-
Transposition of extensions of modules of type 1 of the restricted quantum group.
-/
import Canon.Lemmas.Tilting.ExtensionSplitting
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.QuantumGroup.RestrictedDual

/-!
# Transposition of extensions

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a
field `k` of characteristic zero.  The dual of a short exact sequence `0 → Q* → B → S* → 0` of
finite-dimensional modules of type 1 is a short exact sequence `0 → S → B* → Q → 0`, once `S`
and `Q` are identified with their double duals through the pivotal element `K_{2ρ}`; a section
of the second sequence is transposed to a retraction of the first.  So the splitting of all
extensions of `Q` by `S` gives the splitting of all extensions of `S*` by `Q*`.

* `Tilting.ExtensionsSplit.dual`: if all extensions of `Q` by `S` split, then so do all
  extensions of the dual of `S` by the dual of `Q`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace Tilting

open QuantumGroup

universe u w

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type u} [Field k] [Algebra ℚ k]
  {ζ : kˣ}

/-- Transposition of extensions: if every extension of `Q` by `S` with finite-dimensional
middle term of type 1 splits, then so does every such extension of the dual of `S` by the dual
of `Q`.  The dual of an extension `0 → Q* → B → S* → 0` is an extension `0 → S → B* → Q → 0`,
through the isomorphisms of `S` and `Q` with their double duals given by the pivotal element
`K_{2ρ}`, and a section of `B* → Q` is transposed to a retraction of `Q* → B`. -/
theorem ExtensionsSplit.dual (hC : C.IsFiniteType) {Q S : Type*} [AddCommGroup Q] [Module k Q]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) Q] [AddCommGroup S]
    [Module k S] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
    (h : ExtensionsSplit.{max w u} C ζ Q S) :
    letI := dualModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) S
    letI := dualModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) Q
    ExtensionsSplit.{w} C ζ (Module.Dual k S) (Module.Dual k Q) := by
  let mS := dualModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) S
  let mQ := dualModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) Q
  have tS : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k S) :=
    isScalarTower_dualModule k _ S
  have tQ : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k Q) :=
    isScalarTower_dualModule k _ Q
  intro B _ _ _ _ _ hB i p hi hp hip
  have hpiv := RestrictedUq.isPivotalElem_K_twoRho C ζ hC
  -- `Q` and `S` are finite-dimensional, as their duals are
  have hfQ' : Module.Finite k (Module.Dual k Q) :=
    Module.Finite.of_injective (i.restrictScalars k) hi
  have hfQ : Module.Finite k Q := (Module.finite_dual_iff k).1 hfQ'
  have hfS' : Module.Finite k (Module.Dual k S) :=
    Module.Finite.of_surjective (p.restrictScalars k) hp
  have hfS : Module.Finite k S := (Module.finite_dual_iff k).1 hfS'
  -- the dual of the middle term
  let mB : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k B) :=
    dualModule k _ B
  have tB : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k B) :=
    isScalarTower_dualModule k _ B
  have hB' : RestrictedUq.IsTypeOne (Algebra.lsmul k k (Module.Dual k B) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (Module.Dual k B)) :=
    RestrictedUq.IsTypeOne.dualRep hB
  -- the isomorphisms with the double duals
  let eQ := doubleDualEquiv hpiv (Algebra.lsmul k k Q :
    RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Q)
  let eS := doubleDualEquiv hpiv (Algebra.lsmul k k S :
    RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k S)
  have heQ : ∀ (q : Q) (ψ : Module.Dual k Q),
      eQ q ψ = ψ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • q) := fun _ _ => rfl
  have heS : ∀ (s : S) (ψ : Module.Dual k S),
      eS s ψ = ψ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • s) := fun _ _ => rfl
  -- the transposed maps
  let i' : Module.Dual k B →ₗ[k] Module.Dual k (Module.Dual k Q) :=
    (i.restrictScalars k).dualMap
  have hi' : Function.Surjective i' := LinearMap.dualMap_surjective_of_injective hi
  let i₂ : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Module.Dual k B :=
    { toFun := fun s => eS s ∘ₗ p.restrictScalars k
      map_add' := fun s s' => by rw [map_add, LinearMap.add_comp]
      map_smul' := fun a s => by
        refine LinearMap.ext fun b => ?_
        change p b (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • a • s) =
          p (HopfAlgebra.antipode k a • b)
            (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • s)
        rw [p.map_smul]
        change _ = p b (HopfAlgebra.antipode k (HopfAlgebra.antipode k a) •
          RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • s)
        rw [smul_smul, smul_smul, hpiv.antipode_antipode_mul] }
  have hi₂ : ∀ (s : S) (b : B),
      i₂ s b = p b (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • s) :=
    fun _ _ => rfl
  let p₂ : Module.Dual k B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q :=
    { toFun := fun φ => eQ.symm (i' φ)
      map_add' := fun φ ψ => by rw [map_add, map_add]
      map_smul' := fun a φ => by
        have he := (isRepHom_doubleDualEquiv hpiv (Algebra.lsmul k k Q :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Q)).symm.apply a (i' φ)
        have h1 : i' (a • φ) = Hopf.dualRep (Hopf.dualRep (Algebra.lsmul k k Q :
            RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Q)) a (i' φ) := by
          have key : ∀ c : Module.Dual k Q,
              φ (HopfAlgebra.antipode k a • i c) = φ (i (HopfAlgebra.antipode k a • c)) :=
            fun c => by rw [i.map_smul]
          exact LinearMap.ext fun c => key c
        change eQ.symm (i' (a • φ)) = a • eQ.symm (i' φ)
        rw [h1]
        exact he }
  have hp₂ : ∀ φ : Module.Dual k B, eQ (p₂ φ) = i' φ := fun φ => eQ.apply_symm_apply _
  have hinj : Function.Injective i₂ := by
    refine (injective_iff_map_eq_zero i₂).2 fun s hs => ?_
    refine eS.injective ?_
    rw [map_zero]
    refine LinearMap.ext fun ψ => ?_
    obtain ⟨b, rfl⟩ := hp ψ
    rw [heS, ← hi₂, hs]
    rfl
  have hsurj : Function.Surjective p₂ := fun q => by
    obtain ⟨φ, hφ⟩ := hi' (eQ q)
    exact ⟨φ, (LinearEquiv.symm_apply_eq eQ).2 hφ⟩
  have hexact : Function.Exact i₂ p₂ := by
    intro φ
    constructor
    · intro hφ
      have h0 : i' φ = 0 := by rw [← hp₂, hφ, map_zero]
      have h0' : ∀ c : Module.Dual k Q, φ (i c) = 0 := fun c => LinearMap.congr_fun h0 c
      obtain ⟨τ, hτ⟩ := (p.restrictScalars k).exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.2 hp)
      have hτ' : ∀ ψ, p (τ ψ) = ψ := fun ψ => LinearMap.congr_fun hτ ψ
      refine ⟨eS.symm (φ ∘ₗ τ), LinearMap.ext fun b => ?_⟩
      rw [hi₂, ← heS, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
      have h1 : p (b - τ (p b)) = 0 := by rw [map_sub, hτ', sub_self]
      obtain ⟨c, hc⟩ := (hip _).1 h1
      have h2 := h0' c
      rw [hc, map_sub, sub_eq_zero] at h2
      exact h2.symm
    · rintro ⟨s, rfl⟩
      refine eQ.injective ?_
      rw [hp₂, map_zero]
      refine LinearMap.ext fun c => ?_
      change i₂ s (i c) = 0
      rw [hi₂, hip.apply_apply_eq_zero]
      rfl
  obtain ⟨s, hs⟩ := h (Module.Dual k B) hB' i₂ p₂ hinj hsurj hexact
  have hs' : ∀ q, i' (s q) = eQ q := fun q => by
    rw [← hp₂]
    exact congrArg eQ (LinearMap.congr_fun hs q)
  -- the transposed retraction
  let r : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Module.Dual k Q :=
    { toFun := fun b => (s.restrictScalars k).flip
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • b)
      map_add' := fun b b' => by
        rw [smul_add, map_add]
      map_smul' := fun a b => by
        refine LinearMap.ext fun q => ?_
        change s q (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • a • b) =
          s (HopfAlgebra.antipode k a • q)
            (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • b)
        rw [s.map_smul]
        change _ = s q (HopfAlgebra.antipode k (HopfAlgebra.antipode k a) •
          RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • b)
        rw [smul_smul, smul_smul, hpiv.antipode_antipode_mul] }
  have hr : ∀ (c : Module.Dual k Q) (q : Q),
      s q (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • i c) = c q := by
    intro c q
    rw [← i.map_smul]
    change i' (s q) (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • c) = _
    rw [hs', heQ]
    change c (HopfAlgebra.antipode k (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) •
      RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • q) = _
    rw [smul_smul, hpiv.isGroupLikeElem.antipode_mul_cancel, one_smul]
  refine ((hip.split_tfae hi hp).out 1 0 rfl rfl).1 ⟨r, LinearMap.ext fun c => ?_⟩
  change r (i c) = c
  exact LinearMap.ext fun q => hr c q

end Tilting
