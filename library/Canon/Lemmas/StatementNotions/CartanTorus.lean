/-
Cartan subalgebras of the Lie algebra of a connected reductive group and maximal tori.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Coefficient
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.Hopf.PointTranslation
import Canon.Lemmas.StatementNotions.HopfHomomorphism
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Weights.Killing

/-!
# Cartan subalgebras and maximal tori

Let `G` be a connected reductive group over an algebraically closed field of characteristic zero.
The Cartan subalgebras of its Lie algebra are the Lie algebras of its maximal tori.  In a Cartan
subalgebra the semisimple part of an element acts on the Lie algebra as the element does, because
the derived algebra has a nondegenerate Killing form; so the nilpotent part is central and vanishes,
and the subalgebra is toral.

An endomorphism of a group inverts every element of a torus exactly when its differential is `-1`
on the Lie algebra of the torus.

## Main results

* `StatementNotions.eq_of_map_eq`: homomorphisms out of a connected group with one differential.
* `StatementNotions.isCartanSubalgebra_range_map`: the Lie algebra of a maximal torus.
* `StatementNotions.exists_maximalTorus_range_map_eq`: the maximal torus of a Cartan subalgebra.
* `StatementNotions.forall_comp_eq_pointInv_iff`, `forall_comp_eq_pointInv_iff_comp`: inverting a
  torus.
-/

noncomputable section

open HopfAlgebra

universe u v

namespace StatementNotions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- Homomorphisms out of a connected group with the same differential are equal. -/
theorem eq_of_map_eq [ConnectedSpace (PrimeSpectrum H)] {H' : Type v} [CommRing H']
    [HopfAlgebra k H'] {φ ψ : H' →ₐc[k] H}
    (h : ∀ ξ, PointDerivation.map φ ξ = PointDerivation.map ψ ξ) : φ = ψ :=
  eq_of_forall_toForm_eq (v := fun ξ : PointDerivation k H ↦ ξ)
    (v' := fun ξ ↦ PointDerivation.map φ ξ)
    (eq_top_iff.2 fun ξ _ ↦ LieSubalgebra.subset_lieSpan ⟨ξ, rfl⟩) (fun _ _ ↦ rfl)
    fun ξ f ↦ by rw [h]; rfl

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X}

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- A tangent vector that normalises the Lie algebra of a torus commutes with it. -/
theorem lie_map_eq_zero_of_mem_range {x : PointDerivation k (AddMonoidAlgebra k X)}
    {ξ : PointDerivation k H}
    (h : ⁅PointDerivation.map φ x, ξ⁆ ∈ (PointDerivation.map φ).range) :
    ⁅PointDerivation.map φ x, ξ⁆ = 0 := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  obtain ⟨y, hy⟩ := h
  replace hy : PointDerivation.map φ y = ⁅PointDerivation.map φ x, ξ⁆ := hy
  refine FDComod.lieAction_injective hM ?_
  have hss := (LieAlgebra.ad_isSemisimple_of_isSemisimple
    (M.isSemisimple_lieAction_map φ x)).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace
      (0 : k)
  have h2 : M.lieAction ξ ∈ Module.End.maxGenEigenspace
      (LieAlgebra.ad k (Module.End k M) (M.lieAction (PointDerivation.map φ x))) 0 := by
    refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨2, ?_⟩
    rw [zero_smul, sub_zero, pow_two, Module.End.mul_apply, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, ← LieHom.map_lie, ← LieHom.map_lie, ← hy]
    exact (congrArg _ (lie_map_map φ x y)).trans (map_zero _)
  rw [hss, Module.End.mem_eigenspace_iff, zero_smul] at h2
  rw [LieHom.map_lie, map_zero]
  exact h2

variable [ConnectedSpace (PrimeSpectrum H)]

/-- The Lie algebra of a maximal torus of a connected reductive group is a Cartan subalgebra. -/
theorem isCartanSubalgebra_range_map (hH : IsReductive k H) (hφ : Function.Surjective φ)
    (hmax : Minimal (IsOppositeBorelPair.IsTorus k)
      (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X))) :
    (PointDerivation.map φ).range.IsCartanSubalgebra := by
  have hab : IsLieAbelian (PointDerivation.map φ).range :=
    ⟨by rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩; exact Subtype.ext (lie_map_map φ x y)⟩
  refine ⟨inferInstance, le_antisymm (fun ξ hξ ↦ ?_) (LieSubalgebra.le_normalizer _)⟩
  have hc : ∀ x, ⁅PointDerivation.map φ x, ξ⁆ = 0 := fun x ↦
    lie_map_eq_zero_of_mem_range ((LieSubalgebra.mem_normalizer_iff' _ ξ).1 hξ _ ⟨x, rfl⟩)
  have h := hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax (ξ := ξ) fun l ↦ by
    obtain ⟨x, hx⟩ : torusLieHom φ l ∈ LinearMap.range (PointDerivation.map φ).toLinearMap :=
      range_torusLieHom (φ := φ) ▸ ⟨l, rfl⟩
    rw [← torusLieHom_apply, ← hx]
    exact hc x
  rw [range_torusLieHom] at h
  exact h

/-- An element of a Cartan subalgebra of the Lie algebra of a connected reductive group is its own
semisimple part. -/
theorem semisimplePart_eq_self_of_mem_cartan (hH : IsReductive k H)
    (C : LieSubalgebra k (PointDerivation k H)) [hC : C.IsCartanSubalgebra]
    {ξ : PointDerivation k H} (hξ : ξ ∈ C) : ξ.semisimplePart = ξ := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  let d := LieAlgebra.derivedSeries k (PointDerivation k H) 1
  have : LieAlgebra.HasTrivialRadical k d :=
    LieAlgebra.hasTrivialRadical_derivedSeries_of_radical_eq_center hH.radical_eq_center
  have hcompl := LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center hH.radical_eq_center
  have hcC : ∀ c ∈ LieAlgebra.center k (PointDerivation k H), c ∈ C := fun c hc ↦ by
    rw [← hC.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro x _
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k _ _ c).1 hc x, neg_zero]
    exact C.zero_mem
  let C' : LieSubalgebra k d := C.comap (LieIdeal.incl d)
  have hC' : C'.IsCartanSubalgebra := by
    refine ⟨?_, le_antisymm (fun y hy ↦ ?_) (LieSubalgebra.le_normalizer _)⟩
    · let f : C' →ₗ⁅k⁆ C :=
        { toFun := fun y ↦ ⟨(y : d), y.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          map_lie' := rfl }
      have hf : Function.Injective f := fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : C ↦ (z : PointDerivation k H)) h))
      exact hf.lieAlgebra_isNilpotent
    · refine (hC.self_normalizing ▸ (LieSubalgebra.mem_normalizer_iff _ _).2 fun x hx ↦ ?_ :
        (y : PointDerivation k H) ∈ C)
      obtain ⟨c, hc, w, hw, rfl⟩ := (LieSubmodule.mem_sup _ _ x).1
        (hcompl.sup_eq_top ▸ LieSubmodule.mem_top x)
      have hwC : w ∈ C := by simpa using C.sub_mem hx (hcC c hc)
      rw [lie_add, (LieModule.mem_maxTrivSubmodule k _ _ c).1 hc, zero_add]
      exact (LieSubalgebra.mem_normalizer_iff _ _).1 hy ⟨w, hw⟩ hwC
  obtain ⟨c, hc, y, hy, hcy⟩ := (LieSubmodule.mem_sup _ _ ξ).1
    (hcompl.sup_eq_top ▸ LieSubmodule.mem_top ξ)
  have hyC : (⟨y, hy⟩ : d) ∈ C' := by
    show y ∈ C
    simpa [← hcy] using C.sub_mem hξ (hcC c hc)
  have hξη : ∀ η : PointDerivation k H, ⁅ξ, η⁆ = ⁅y, η⁆ := fun η ↦ by
    rw [← hcy, add_lie, ← lie_skew c η, (LieModule.mem_maxTrivSubmodule k _ _ c).1 hc η, neg_zero,
      zero_add]
  have hss := (LieAlgebra.IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra hyC
    ).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace
  -- the semisimple part acts on the Lie algebra as the element itself
  have hs : ∀ η : PointDerivation k H, ⁅ξ.semisimplePart, η⁆ = ⁅ξ, η⁆ := by
    have hd : ∀ w : d, ⁅ξ.semisimplePart, (w : PointDerivation k H)⁆ =
        ⁅ξ, (w : PointDerivation k H)⁆ := fun w ↦ by
      have hw : w ∈ ⨆ a, (LieAlgebra.ad k d ⟨y, hy⟩).maxGenEigenspace a := by
        rw [Module.End.iSup_maxGenEigenspace_eq_top]
        trivial
      induction hw using Submodule.iSup_induction' with
      | mem a w hw =>
        rw [hss, Module.End.mem_eigenspace_iff] at hw
        have hw' : ⁅ξ, (w : PointDerivation k H)⁆ = a • (w : PointDerivation k H) :=
          (hξη _).trans (congrArg (fun z : d ↦ (z : PointDerivation k H)) hw)
        have h := FDComod.lieAction_semisimplePart_apply (adjointComodule k H) ξ
          (a := a) (v := (w : PointDerivation k H))
          ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by
            rw [pow_one]
            exact sub_eq_zero.2 ((lieAction_adjointComodule _ _).trans hw')⟩)
        exact ((lieAction_adjointComodule _ _).symm.trans h).trans hw'.symm
      | zero => simp
      | add u v _ _ hu hv => simp only [LieSubmodule.coe_add, lie_add, hu, hv]
    intro η
    obtain ⟨c, hc, w, hw, rfl⟩ := (LieSubmodule.mem_sup _ _ η).1
      (hcompl.sup_eq_top ▸ LieSubmodule.mem_top η)
    rw [lie_add, lie_add, (LieModule.mem_maxTrivSubmodule k _ _ c).1 hc,
      (LieModule.mem_maxTrivSubmodule k _ _ c).1 hc, hd ⟨w, hw⟩]
  -- so the nilpotent part is central, hence zero
  have hn : ξ - ξ.semisimplePart ∈ LieAlgebra.center k (PointDerivation k H) :=
    (LieModule.mem_maxTrivSubmodule k _ _ _).2 fun η ↦ by
      rw [← lie_skew, sub_lie, hs, sub_self, neg_zero]
  have hnil : IsNilpotent (M.lieAction (ξ - ξ.semisimplePart)) := by
    rw [map_sub, FDComod.lieAction, RightComodule.lieAction_semisimplePart]
    exact Module.End.isNilpotent_sub_semisimplePart_of_finite _ _
  refine (sub_eq_zero.1 (FDComod.lieAction_injective hM ?_)).symm
  refine Module.End.ext_maxGenEigenspace (f := M.lieAction (ξ - ξ.semisimplePart))
    (Module.End.iSup_maxGenEigenspace_eq_top _) fun a v hv ↦ ?_
  rw [map_zero, LinearMap.zero_apply]
  have h := FDComod.lieAction_semisimplePart_apply M (ξ - ξ.semisimplePart) hv
  rw [hH.semisimplePart_eq_self hn] at h
  by_cases hv0 : v = 0
  · rw [hv0, map_zero]
  · have hev := Module.End.hasEigenvalue_of_hasEigenvector
      (⟨Module.End.mem_eigenspace_iff.2 h, hv0⟩ :
        (M.lieAction (ξ - ξ.semisimplePart)).HasEigenvector a v)
    rw [h, (hev.isNilpotent_of_isNilpotent hnil).eq_zero, zero_smul]

/-- A Cartan subalgebra of the Lie algebra of a connected reductive group is toral. -/
theorem isToral_of_isCartanSubalgebra (hH : IsReductive k H)
    (C : LieSubalgebra k (PointDerivation k H)) [hC : C.IsCartanSubalgebra] :
    PointDerivation.IsToral C.toSubmodule where
  lie_eq_zero ξ hξ η hη := by
    obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
    have hss : (M.lieAction ξ).IsSemisimple := by
      refine Module.End.isSemisimple_of_top_le_iSup_eigenspace <|
        (Module.End.iSup_maxGenEigenspace_eq_top (M.lieAction ξ)).ge.trans (iSup_mono fun a v hv ↦
          Module.End.mem_eigenspace_iff.2 ?_)
      have h := FDComod.lieAction_semisimplePart_apply M ξ hv
      rwa [semisimplePart_eq_self_of_mem_cartan hH C hξ] at h
    have : FiniteDimensional k (PointDerivation k H) :=
      FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
    obtain ⟨n, hn⟩ := (LieAlgebra.isNilpotent_iff_forall (R := k) (L := C)).1 hC.nilpotent ⟨ξ, hξ⟩
    have key : ∀ m, (LieAlgebra.ad k (Module.End k M) (M.lieAction ξ) ^ m) (M.lieAction η) =
        M.lieAction (((LieAlgebra.ad k C ⟨ξ, hξ⟩ ^ m) ⟨η, hη⟩ : C) : PointDerivation k H) :=
      fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
            LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← LieHom.map_lie]
          rfl
    have h := (LieAlgebra.ad_isSemisimple_of_isSemisimple hss
      ).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace (0 : k) ▸
        ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, by
          rw [zero_smul, sub_zero, key, hn]
          exact map_zero _⟩ : M.lieAction η ∈ Module.End.maxGenEigenspace
            (LieAlgebra.ad k (Module.End k M) (M.lieAction ξ)) 0)
    rw [Module.End.mem_eigenspace_iff, zero_smul] at h
    refine FDComod.lieAction_injective hM ?_
    rw [LieHom.map_lie, map_zero]
    exact h
  semisimplePart_eq _ hξ := semisimplePart_eq_self_of_mem_cartan hH C hξ

/-- Every Cartan subalgebra of the Lie algebra of a connected reductive group is the Lie algebra of
a maximal torus. -/
theorem exists_maximalTorus_range_map_eq (hH : IsReductive k H)
    (C : LieSubalgebra k (PointDerivation k H)) [hC : C.IsCartanSubalgebra] :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
      (φ : H →ₐc[k] AddMonoidAlgebra k X), Function.Surjective φ ∧
      Minimal (IsOppositeBorelPair.IsTorus k)
        (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)) ∧
      (PointDerivation.map φ).range = C := by
  have ht := isToral_of_isCartanSubalgebra hH C
  have hmax : ∀ s : Submodule k (PointDerivation k H), PointDerivation.IsToral s →
      C.toSubmodule ≤ s → s = C.toSubmodule := fun s hs hle ↦ le_antisymm (fun ξ hξ ↦ by
    show ξ ∈ C
    rw [← hC.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro η hη
    rw [hs.lie_eq_zero ξ hξ η (hle hη)]
    exact C.zero_mem) hle
  obtain ⟨hfree, hfin⟩ := free_finite_toralCharacters ht
  have hφ := toralTorusMap_surjective ht
  have hdom : IsDomain (AddMonoidAlgebra k (toralCharacters ht)) := by
    have : UniqueSums (toralCharacters ht) :=
      (Module.Free.chooseBasis ℤ _).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
    exact NoZeroDivisors.to_isDomain _
  refine ⟨toralCharacters ht, inferInstance, hfree, hfin, toralTorusMap ht, hφ,
    ⟨SatakeCategory.isTorus_ker _ hφ, fun J hJ hle ↦ ?_⟩, ?_⟩
  · have : J.IsHopfIdeal k := hJ.1.1
    have htJ : C.toSubmodule ≤ (idealLie k J).toSubmodule := fun ξ hξ a ha ↦
      toForm_eq_zero_of_mem_generatedIdeal _ (ker_le_generatedIdeal _ ht.le_range_map (hle ha)) hξ
    have : ConnectedSpace (PrimeSpectrum (H ⧸ J)) := hJ.1.2.2
    exact (ker_le_generatedIdeal _ ht.le_range_map).trans
      ((hmax _ (isToral_idealLie hJ) htJ) ▸ (eq_generatedIdeal_idealLie (k := k) J).ge)
  · exact LieSubalgebra.toSubmodule_injective (hmax _ (isToral_range_map _) ht.le_range_map)

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- A function vanishing at every point is zero. -/
theorem eq_zero_of_forall_point {f : H} (hf : ∀ g : H →ₐ[k] k, g f = 0) : f = 0 := by
  have : IsReduced H := isReduced_of_charZero (k := k)
  have : IsJacobsonRing H := isJacobsonRing_of_finiteType (A := k)
  have h : f ∈ (⊥ : Ideal H).jacobson := (Submodule.mem_sInf).2 fun M hM ↦ by
    have := hM.2
    obtain ⟨g, rfl⟩ := exists_point_ker_eq (k := k) M
    exact hf g
  rwa [IsJacobsonRing.out inferInstance Ideal.isRadical_bot, Ideal.mem_bot] at h

omit [CharZero k] [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The antipode of the functions on a torus inverts the characters. -/
theorem antipode_addMonoidAlgebra (p : AddMonoidAlgebra k X) :
    HopfAlgebra.antipode k p = AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X) p :=
  DFunLike.congr_fun (AddMonoidAlgebra.algHom_ext
    (φ₁ := HopfAlgebra.antipodeAlgHom k (AddMonoidAlgebra k X))
    (φ₂ := (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X) :
      AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k X))
    (fun x ↦ (AddMonoidAlgebra.antipode_single x (1 : k)).trans (by simp))
    (Subsingleton.elim _ _)) p

variable (k X) in
omit [CharZero k] [IsAlgClosed k] in
/-- The functions on a torus are of finite type and have a connected spectrum. -/
theorem finiteType_connectedSpace_addMonoidAlgebra :
    Algebra.FiniteType k (AddMonoidAlgebra k X) ∧
      ConnectedSpace (PrimeSpectrum (AddMonoidAlgebra k X)) := by
  have : IsDomain (AddMonoidAlgebra k X) := by
    have : UniqueSums X :=
      (Module.Free.chooseBasis ℤ _).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
    exact NoZeroDivisors.to_isDomain _
  exact ⟨AddMonoidAlgebra.finiteType_iff_group_fg.2
    (Module.Finite.iff_addGroup_fg.1 inferInstance), inferInstance⟩

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- An endomorphism of a group inverts every element of a torus exactly when it inverts the
characters of the torus. -/
theorem forall_comp_eq_pointInv_iff_comp {θ : H →ₐc[k] H} :
    (∀ t : AddMonoidAlgebra k X →ₐ[k] k,
      (t.comp (φ : H →ₐ[k] AddMonoidAlgebra k X)).comp (θ : H →ₐ[k] H) =
        pointInv (t.comp (φ : H →ₐ[k] AddMonoidAlgebra k X))) ↔
      φ.comp θ = (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X)).comp φ := by
  have := (finiteType_connectedSpace_addMonoidAlgebra k X).1
  have hσ : ∀ (t : AddMonoidAlgebra k X →ₐ[k] k) (f : H),
      pointInv (t.comp (φ : H →ₐ[k] AddMonoidAlgebra k X)) f =
        t (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X) (φ f)) := fun t f ↦ by
    rw [pointInv_comp]
    exact congrArg t (antipode_addMonoidAlgebra (φ f))
  refine ⟨fun h ↦ BialgHom.ext fun f ↦ sub_eq_zero.1 (eq_zero_of_forall_point (k := k) fun t ↦ ?_),
    fun h t ↦ AlgHom.ext fun f ↦ (congrArg t (DFunLike.congr_fun h f)).trans (hσ t f).symm⟩
  rw [map_sub, sub_eq_zero]
  exact (DFunLike.congr_fun (h t) f).trans (hσ t f)

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- An endomorphism of a group inverts every element of a torus exactly when its differential is
`-1` on the Lie algebra of the torus. -/
theorem forall_comp_eq_pointInv_iff {θ : H →ₐc[k] H} :
    (∀ t : AddMonoidAlgebra k X →ₐ[k] k,
      (t.comp (φ : H →ₐ[k] AddMonoidAlgebra k X)).comp (θ : H →ₐ[k] H) =
        pointInv (t.comp (φ : H →ₐ[k] AddMonoidAlgebra k X))) ↔
      ∀ ξ ∈ (PointDerivation.map φ).range, PointDerivation.map θ ξ = -ξ := by
  obtain ⟨hft, hconn⟩ := finiteType_connectedSpace_addMonoidAlgebra k X
  have hσ : ∀ (x : PointDerivation k (AddMonoidAlgebra k X)) (p : AddMonoidAlgebra k X),
      PointDerivation.toForm k _ x (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X) p) =
        -PointDerivation.toForm k _ x p := fun x p ↦ by
    rw [← PointDerivation.toForm_antipode, antipode_addMonoidAlgebra]
  rw [forall_comp_eq_pointInv_iff_comp]
  constructor
  · rintro h _ ⟨x, rfl⟩
    refine PointDerivation.ext fun f ↦ ?_
    rw [map_neg]
    exact (congrArg (PointDerivation.toForm k _ x) (DFunLike.congr_fun h f)).trans (hσ x _)
  · intro h
    refine eq_of_map_eq fun x ↦ PointDerivation.ext fun f ↦ ?_
    refine Eq.trans ?_ (hσ x (φ f)).symm
    have := congrArg (fun ξ ↦ PointDerivation.toForm k H ξ f) (h _ ⟨x, rfl⟩)
    rw [map_neg] at this
    exact this

end StatementNotions
