import Canon.Lemmas.CategoryTheory.FibreFunctor.Recognition
import Canon.Lemmas.Comodule.ActSemisimple
import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.SatakeTheory.Package.Comodule.Tannaka.CorestrictionEquivalence

/-!
# Semisimplicity and weights on the coend of a fibre functor

If every monomorphism of the source of an exact faithful functor `F` splits, the comodules over
its coend are semisimple, and this passes to an isomorphic coalgebra. A grading of `F` by weights
through a torus of the coend gives exactly the weight spaces.

## Main results

* `CategoryTheory.FibreFunctor.isActSemisimple_of_splitMono`: semisimplicity.
* `FDComod.isActSemisimple_corestrictObj`: its transfer.
* `FDComod.simple_corestrictObj`: simple comodules.
* `FDComod.weightSpace_eq_of_isInternal`: a decomposition into weight vectors is the weight one.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory Limits

universe u v w t

namespace SatakePackage.FDComod

open _root_.FDComod

variable {k : Type u} [Field k]

section Coalgebra

variable {A : Type v} [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- Semisimplicity passes along a surjective map of comodules. -/
theorem IsActSemisimple.of_surjective {M N : FDComod k A} (h : IsActSemisimple M) (g : M ⟶ N)
    (hg : Function.Bijective (Hom.toLinearMap g)) : IsActSemisimple N := by
  intro W hW
  let e := LinearEquiv.ofBijective (Hom.toLinearMap g) hg
  have hcomm : ∀ ψ x, e (act ψ M x) = act ψ N (e x) := fun ψ x =>
    LinearMap.congr_fun (act_comm ψ g) x
  obtain ⟨W', hW', hst⟩ := h (W.comap e.toLinearMap) fun ψ w hw => by
    change e (act ψ M w) ∈ W
    rw [hcomm]
    exact hW ψ _ hw
  refine ⟨W'.map e.toLinearMap, ?_, ?_⟩
  · have h' := hW'.map (Submodule.orderIsoMapComap e)
    rwa [Submodule.orderIsoMapComap_apply, Submodule.orderIsoMapComap_apply,
      Submodule.map_comap_eq_of_surjective e.surjective] at h'
  · rintro ψ _ ⟨w, hw, rfl⟩
    exact ⟨act ψ M w, hst ψ w hw, hcomm ψ w⟩

variable {B : Type w} [AddCommGroup B] [Module k B] [Coalgebra k B]

/-- Semisimplicity passes to an isomorphic coalgebra. -/
theorem isActSemisimple_corestrictObj (f : A →ₗc[k] B) (hf : Function.Bijective f)
    {M : FDComod k A} (h : IsActSemisimple M) : IsActSemisimple (corestrictObj f M) := by
  intro W hW
  let e := LinearEquiv.ofBijective f.toLinearMap hf
  have hact : ∀ φ : A →ₗ[k] k, act (φ ∘ₗ e.symm.toLinearMap) (corestrictObj f M) = act φ M :=
    fun φ => by
      rw [act_corestrictObj]
      exact congrArg (act · M) (LinearMap.ext fun a => congrArg φ (e.symm_apply_apply a))
  obtain ⟨W', hW', hst⟩ := h W fun φ w hw => by
    rw [← hact]
    exact hW _ w hw
  exact ⟨W', hW', fun ψ w hw => by
    rw [act_corestrictObj]
    exact hst _ w hw⟩

/-- A simple comodule stays simple over an isomorphic coalgebra. -/
theorem simple_corestrictObj (f : A →ₗc[k] B) (hf : Function.Bijective f) (M : FDComod k A)
    [Simple M] : Simple (corestrictObj f M) := by
  have := isEquivalence_corestrict f hf
  exact CategoryTheory.simple_obj (corestrict f) M

end Coalgebra

section Weights

variable {A : Type v} [CommRing A] [Bialgebra k A] {X : Type w} [AddCommMonoid X]

/-- If a comodule is the sum of subspaces of weight vectors, one for each weight, these are its
weight spaces. -/
theorem weightSpace_eq_of_isInternal [DecidableEq X] (φ : A →ₐc[k] AddMonoidAlgebra k X)
    (M : FDComod k A) (W : X → Submodule k M) (hW : DirectSum.IsInternal W)
    (h : ∀ a, W a ≤ weightSpace φ M a) (a : X) : weightSpace φ M a = W a := by
  refine le_antisymm (fun v hv => ?_) (h a)
  have hle : (⊤ : Submodule k M) ≤ (W a).comap (act (weightFunctional φ a) M) := by
    rw [← hW.submodule_iSup_eq_top]
    refine iSup_le fun b w hw => ?_
    rw [Submodule.mem_comap, act_weightFunctional_eq φ M (h b hw)]
    by_cases hb : b = a
    · subst hb
      rwa [if_pos rfl]
    · rw [if_neg hb]
      exact zero_mem _
  have h1 := act_weightFunctional_eq φ M hv a
  rw [if_pos rfl] at h1
  exact h1 ▸ hle Submodule.mem_top

end Weights

end SatakePackage.FDComod

namespace SatakePackage.CategoryTheory.FibreFunctor

open _root_.CategoryTheory.FibreFunctor

variable {k : Type u} [Field k] {C : Type t} [Category.{v} C] [Abelian C] [Linear k C]
  {F : C ⥤ ModuleCat.{u} k} [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [F.Faithful] [∀ X, Module.Finite k (F.obj X)]

/-- If every monomorphism splits, the comodules over the coend are semisimple. -/
theorem isActSemisimple_of_splitMono (hsplit : ∀ {X Y : C} (i : X ⟶ Y) [Mono i], IsSplitMono i)
    (M : FDComod k (CoendCoalgebra F)) : FDComod.IsActSemisimple M := by
  have := toComodule_isEquivalence F
  let e := (toComodule F).objObjPreimageIso M
  refine FDComod.IsActSemisimple.of_surjective ?_ e.hom
    ((FDComod.isIso_iff_bijective_toLinearMap e.hom).1 inferInstance)
  suffices h : FDComod.IsActSemisimple (comoduleObj F ((toComodule F).objPreimage M)) from h
  intro W hW
  obtain ⟨Z, i, hi, hrange⟩ := exists_range_eq_of_act_stable W hW
  have := hsplit i
  let r := retraction i
  have hri : ∀ z, (F.map r).hom ((F.map i).hom z) = z := fun z => by
    have h := congrArg (fun q => (F.map q).hom z) (IsSplitMono.id i)
    simp only [F.map_comp, F.map_id] at h
    exact h
  have hcompl : IsCompl (LinearMap.range (F.map i).hom) (LinearMap.ker (F.map r).hom) := by
    refine ⟨Submodule.disjoint_def.2 fun x hx hx' => ?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
    · obtain ⟨z, rfl⟩ := hx
      rw [show z = 0 from (hri z).symm.trans hx', map_zero]
    · intro x _
      refine Submodule.mem_sup.2 ⟨(F.map i).hom ((F.map r).hom x), ⟨_, rfl⟩,
        x - (F.map i).hom ((F.map r).hom x), ?_, add_sub_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, hri, sub_self]
  refine ⟨LinearMap.ker (F.map r).hom, hrange ▸ hcompl, fun ψ x hx => ?_⟩
  exact (LinearMap.congr_fun (FDComod.act_comm ψ ((toComodule F).map r)) x).trans
    ((congrArg (FDComod.act ψ (comoduleObj F Z)) hx).trans (map_zero _))

end SatakePackage.CategoryTheory.FibreFunctor
