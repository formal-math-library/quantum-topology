import Canon.ClassicalLanglands.Representation.Weight
import Canon.Lemmas.CategoryTheory.FibreFunctor.Lifting
import Canon.Lemmas.CategoryTheory.FibreFunctor.MonoidalComparison
import Canon.Lemmas.CategoryTheory.FibreFunctor.TorusMap
import Canon.Lemmas.SatakeTheory.Package.Comodule.Tannaka.CorestrictionEquivalence

/-!
# Functors from representations that lie over a fibre functor

Let `F` be a fibre functor on `C` and `B` a commutative bialgebra. A monoidal functor
`S : FDComod k B ⥤ C` with a monoidal isomorphism `β : S ⋙ F ≅ forget` is given by a map of
bialgebras `B → A` to the coend `A` of `F`, and two such pairs with the same map are related by
exactly one monoidal isomorphism compatible with the `β`s. The map is bijective if `S` is an
equivalence, and it respects a torus and an element of the Lie algebra that `β` respects.

* `CategoryTheory.FibreFunctor.exists_bialgHom_act_eq`: the map.
* `CategoryTheory.FibreFunctor.bijective_of_act_eq`: bijectivity.
* `CategoryTheory.FibreFunctor.comp_eq_of_weight`, `CategoryTheory.FibreFunctor.comp_eq_of_act`.
* `CategoryTheory.FibreFunctor.existsUnique_iso_of_act_eq`: the comparison.
* `CategoryTheory.FibreFunctor.existsUnique_iso_of_weight_of_act`: uniqueness of a pair that
  respects a torus and an element when only the identity automorphism fixes these.
-/

universe w v u t s

open CategoryTheory MonoidalCategory Limits TensorProduct

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakePackage.CategoryTheory.FibreFunctor

open _root_.CategoryTheory.FibreFunctor

noncomputable section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  (F : C ⥤ ModuleCat.{w} k) [∀ X, Module.Finite k (F.obj X)]
  {B : Type t} [CommRing B] [Bialgebra k B]

section Basic

variable {S : FDComod k B ⥤ C} (β : S ⋙ F ≅ FDComod.forgetModule)

/-- The linear isomorphism of one component of `β`. -/
def overEquiv (V : FDComod k B) : F.obj (S.obj V) ≃ₗ[k] V :=
  (β.app V).toLinearEquiv

omit [∀ X, Module.Finite k (F.obj X)] in
/-- `β` is natural, on elements. -/
theorem overEquiv_naturality {V V' : FDComod k B} (g : V ⟶ V') (x : F.obj (S.obj V)) :
    overEquiv F β V' ((F.map (S.map g)).hom x) = FDComod.Hom.toLinearMap g (overEquiv F β V x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (β.hom.naturality g)) x

end Basic

section Monoidal

variable [MonoidalCategory C] [F.Monoidal] {S : FDComod k B ⥤ C} [S.Monoidal]
  (β : S ⋙ F ≅ FDComod.forgetModule) [β.hom.IsMonoidal]

omit [∀ X, Module.Finite k (F.obj X)] in
/-- `β` respects tensor products, on elements. -/
theorem overEquiv_tensorImage (V V' : FDComod k B) (a : F.obj (S.obj V))
    (b : F.obj (S.obj V')) :
    overEquiv F β (V ⊗ V') ((F.map (μ S V V')).hom (tensorImage F _ _ a b)) =
      overEquiv F β V a ⊗ₜ[k] overEquiv F β V' b :=
  LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (NatTrans.IsMonoidal.tensor (τ := β.hom) V V')) (a ⊗ₜ b)

omit [∀ X, Module.Finite k (F.obj X)] in
/-- `β` respects the units, on elements. -/
theorem overEquiv_unitVector :
    overEquiv F β (𝟙_ (FDComod k B)) ((F.map (ε S)).hom (unitVector F)) = (1 : k) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.IsMonoidal.unit (τ := β.hom))) (1 : k)

/-- A pair `(S, β)` over a fibre functor comes from a map of bialgebras to its coend. -/
theorem exists_bialgHom_act_eq : ∃ f : B →ₐc[k] CoendCoalgebra F,
    ∀ (V : FDComod k B) (ψ : CoendCoalgebra F →ₗ[k] k) (x : F.obj (S.obj V)),
      overEquiv F β V (FDComod.act ψ (comoduleObj F (S.obj V)) x) =
        FDComod.act (ψ ∘ₗ f.toCoalgHom.toLinearMap) V (overEquiv F β V x) := by
  obtain ⟨f, hf⟩ := FDComod.exists_bialgHom_of_monoidal_functor (S ⋙ toComodule F)
    (fun V => overEquiv F β V)
    (fun g => LinearMap.ext fun x => (overEquiv_naturality F β g x).symm)
    (fun V V' => TensorProduct.ext' fun a b => overEquiv_tensorImage F β V V' a b)
    (LinearMap.ext_ring (by
      change overEquiv F β (𝟙_ (FDComod k B)) ((F.map (ε S)).hom ((1 : k) • unitVector F)) = 1
      rw [one_smul]
      exact overEquiv_unitVector F β))
  refine ⟨f, fun V ψ x => ?_⟩
  rw [← FDComod.act_corestrictObj]
  exact LinearMap.congr_fun (FDComod.act_comm ψ (FDComod.ofHom (M := comoduleObj F (S.obj V))
    (N := FDComod.corestrictObj f.toCoalgHom V) _ (hf V))) x

omit [β.hom.IsMonoidal] [S.Monoidal] in
/-- If `β` takes the weight spaces of a torus of the coend into those of a torus `τ` of `B`, the
map of the pair `(S, β)` carries the one torus to the other. -/
theorem comp_eq_of_weight (f : B →ₗc[k] CoendCoalgebra F)
    (hf : ∀ (V : FDComod k B) (ψ : CoendCoalgebra F →ₗ[k] k) (x : F.obj (S.obj V)),
      overEquiv F β V (FDComod.act ψ (comoduleObj F (S.obj V)) x) =
        FDComod.act (ψ ∘ₗ f.toLinearMap) V (overEquiv F β V x))
    {Λ : Type s} [AddCommMonoid Λ] [DecidableEq Λ]
    (W : ∀ X : C, Λ → Submodule k (F.obj X)) (hW : ∀ X, DirectSum.IsInternal (W X))
    (φ : CoendCoalgebra F →ₐc[k] AddMonoidAlgebra k Λ)
    (hφ : ∀ (X : C) (a : Λ), ∀ v ∈ W X a,
      (φ : CoendCoalgebra F →ₗ[k] AddMonoidAlgebra k Λ).lTensor (F.obj X) (coendCoact F X v) =
        v ⊗ₜ AddMonoidAlgebra.single a 1)
    (τ : B →ₐc[k] AddMonoidAlgebra k Λ)
    (h : ∀ (V : FDComod k B) (a : Λ), ∀ x ∈ W (S.obj V) a,
      overEquiv F β V x ∈ FDComod.weightSpace τ V a) :
    φ.toCoalgHom.toLinearMap ∘ₗ f.toLinearMap = τ.toCoalgHom.toLinearMap := by
  refine LinearMap.ext fun b => sub_eq_zero.1 <|
    (Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_
  rw [map_sub, sub_eq_zero]
  refine LinearMap.congr_fun (f := (ψ ∘ₗ φ.toCoalgHom.toLinearMap) ∘ₗ f.toLinearMap)
    (g := ψ ∘ₗ τ.toCoalgHom.toLinearMap) (FDComod.act_injective fun V => ?_) b
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (overEquiv F β V).surjective y
  rw [← hf]
  refine LinearMap.congr_fun (f := (overEquiv F β V).toLinearMap ∘ₗ
    FDComod.act (ψ ∘ₗ φ.toCoalgHom.toLinearMap) (comoduleObj F (S.obj V)))
    (g := FDComod.act (ψ ∘ₗ τ.toCoalgHom.toLinearMap) V ∘ₗ (overEquiv F β V).toLinearMap) ?_ x
  refine linearMap_ext_homogeneous (hW _) fun a v hv => ?_
  have h1 := congrArg (fun z => TensorProduct.rid k (F.obj (S.obj V))
    (ψ.lTensor (F.obj (S.obj V)) z)) (hφ (S.obj V) a v hv)
  have h2 := congrArg (fun z => TensorProduct.rid k V (ψ.lTensor V z))
      (FDComod.mem_weightSpace.1 (h V a v hv))
  simp only [← LinearMap.lTensor_comp_apply, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul] at h1 h2
  change overEquiv F β V (TensorProduct.rid k (F.obj (S.obj V))
      ((ψ ∘ₗ φ.toCoalgHom.toLinearMap).lTensor (F.obj (S.obj V)) (coendCoact F (S.obj V) v))) =
    TensorProduct.rid k V ((ψ ∘ₗ τ.toCoalgHom.toLinearMap).lTensor V
      (V.coact (overEquiv F β V v)))
  exact (congrArg (overEquiv F β V) h1).trans (((overEquiv F β V).map_smul _ v).trans h2.symm)

end Monoidal

section Compare

variable {S : FDComod k B ⥤ C} (β : S ⋙ F ≅ FDComod.forgetModule)
  (f : B →ₗc[k] CoendCoalgebra F)
  (hf : ∀ (V : FDComod k B) (ψ : CoendCoalgebra F →ₗ[k] k) (x : F.obj (S.obj V)),
    overEquiv F β V (FDComod.act ψ (comoduleObj F (S.obj V)) x) =
      FDComod.act (ψ ∘ₗ f.toLinearMap) V (overEquiv F β V x))

include hf in
/-- An element of the coend that acts on the values of `F` as `ξ` on representations is `ξ`
composed with the map of a pair `(S, β)`. -/
theorem comp_eq_of_act (l : CoendCoalgebra F →ₗ[k] k) (ξ : B →ₗ[k] k)
    (h : ∀ (V : FDComod k B) (x : F.obj (S.obj V)),
      overEquiv F β V (FDComod.act l (comoduleObj F (S.obj V)) x) =
        FDComod.act ξ V (overEquiv F β V x)) :
    l ∘ₗ f.toLinearMap = ξ := by
  refine FDComod.act_injective fun V => LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (overEquiv F β V).surjective y
  rw [← hf, h]

variable [Abelian C] [Linear k C] [F.Additive] [F.Linear k] [F.Faithful]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

include hf in
/-- The map of a pair `(S, β)` with `S` an equivalence is bijective. -/
theorem bijective_of_act_eq [S.IsEquivalence] : Function.Bijective f := by
  have := toComodule_isEquivalence F
  have hmem : ∀ V, (overEquiv F β V).toLinearMap ∈ FDComod.homSubmodule
      (comoduleObj F (S.obj V)) (FDComod.corestrictObj f V) := fun V =>
    FDComod.mem_homSubmodule_of_forall_act_comm _ fun ψ => LinearMap.ext fun x => by
      rw [FDComod.act_corestrictObj]
      exact hf V ψ x
  let e : S ⋙ toComodule F ≅ FDComod.corestrict f :=
    NatIso.ofComponents (fun V => FDComod.isoOfBijective
      (FDComod.ofHom (N := FDComod.corestrictObj f V) _ (hmem V)) (overEquiv F β V).bijective)
      fun g => FDComod.hom_ext (LinearMap.ext fun x => overEquiv_naturality F β g x)
  have := Functor.isEquivalence_of_iso e
  exact FDComod.bijective_of_isEquivalence_corestrict f

end Compare

section Unique

variable [MonoidalCategory C] [F.Monoidal] [Abelian C] [Linear k C] [F.Additive] [F.Linear k]
  [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {S S' : FDComod k B ⥤ C} [S.Monoidal] [S'.Monoidal]
  (β : S ⋙ F ≅ FDComod.forgetModule) [β.hom.IsMonoidal]
  (β' : S' ⋙ F ≅ FDComod.forgetModule) [β'.hom.IsMonoidal]

/-- Two pairs with the same map of bialgebras are related by exactly one monoidal isomorphism
compatible with the isomorphisms to the forgetful functor. -/
theorem existsUnique_iso_of_act_eq (f : B →ₗc[k] CoendCoalgebra F)
    (hf : ∀ (V : FDComod k B) (ψ : CoendCoalgebra F →ₗ[k] k) (x : F.obj (S.obj V)),
      overEquiv F β V (FDComod.act ψ (comoduleObj F (S.obj V)) x) =
        FDComod.act (ψ ∘ₗ f.toLinearMap) V (overEquiv F β V x))
    (hf' : ∀ (V : FDComod k B) (ψ : CoendCoalgebra F →ₗ[k] k) (x : F.obj (S'.obj V)),
      overEquiv F β' V (FDComod.act ψ (comoduleObj F (S'.obj V)) x) =
        FDComod.act (ψ ∘ₗ f.toLinearMap) V (overEquiv F β' V x)) :
    ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧ Functor.whiskerRight θ.hom F ≫ β'.hom = β.hom := by
  let e := fun V => (overEquiv F β V).trans (overEquiv F β' V).symm
  have he : ∀ V x, overEquiv F β' V (e V x) = overEquiv F β V x := fun V x =>
    (overEquiv F β' V).apply_symm_apply _
  obtain ⟨θ, ⟨hmon, hθ⟩, huniq⟩ := existsUnique_monoidal_iso F S S' e
    (fun V => exists_map_eq_of_act_comm F _ fun ψ x => (overEquiv F β' V).injective
      (((he V _).trans (hf V ψ x)).trans
        ((congrArg (FDComod.act _ V) (he V x).symm).trans (hf' V ψ (e V x)).symm)))
    (fun V V' g x => (overEquiv F β' V').injective (by
      rw [he, overEquiv_naturality, overEquiv_naturality, he]))
    (fun V V' a b => (overEquiv F β' _).injective (by
      rw [he, overEquiv_tensorImage, overEquiv_tensorImage, he, he]))
    ((overEquiv F β' _).injective (by rw [he, overEquiv_unitVector, overEquiv_unitVector]))
  refine ⟨θ, ⟨hmon, NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))⟩,
    fun θ' hθ' => huniq θ' ⟨hθ'.1, fun V => LinearMap.ext fun x =>
      (overEquiv F β' V).injective ?_⟩⟩
  · change overEquiv F β' V ((F.map (θ.hom.app V)).hom x) = overEquiv F β V x
    rw [hθ, LinearEquiv.coe_coe, he]
  · rw [LinearEquiv.coe_coe, he]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app hθ'.2 V)) x

/-- **Uniqueness of the pair `(S, β)`.** If an automorphism of `B` that fixes a torus `τ` and
the functional `ξ` is the identity, then two pairs whose functors are equivalences and whose
isomorphisms `β` take a grading of `F` to the weight spaces of `τ` and an element `l` to `ξ` are
related by exactly one monoidal isomorphism compatible with them. -/
theorem existsUnique_iso_of_weight_of_act [S.IsEquivalence] [S'.IsEquivalence] {Λ : Type s}
    [AddCommMonoid Λ] [DecidableEq Λ] (W : ∀ X : C, Λ → Submodule k (F.obj X))
    (hW : ∀ X, DirectSum.IsInternal (W X))
    (φ : CoendCoalgebra F →ₐc[k] AddMonoidAlgebra k Λ)
    (hφ : ∀ (X : C) (a : Λ), ∀ v ∈ W X a,
      (φ : CoendCoalgebra F →ₗ[k] AddMonoidAlgebra k Λ).lTensor (F.obj X) (coendCoact F X v) =
        v ⊗ₜ AddMonoidAlgebra.single a 1)
    (τ : B →ₐc[k] AddMonoidAlgebra k Λ)
    (hτ : ∀ (V : FDComod k B) (a : Λ), ∀ x ∈ W (S.obj V) a,
      overEquiv F β V x ∈ FDComod.weightSpace τ V a)
    (hτ' : ∀ (V : FDComod k B) (a : Λ), ∀ x ∈ W (S'.obj V) a,
      overEquiv F β' V x ∈ FDComod.weightSpace τ V a)
    (l : CoendCoalgebra F →ₗ[k] k) (ξ : B →ₗ[k] k)
    (hξ : ∀ (V : FDComod k B) (x : F.obj (S.obj V)),
      overEquiv F β V (FDComod.act l (comoduleObj F (S.obj V)) x) =
        FDComod.act ξ V (overEquiv F β V x))
    (hξ' : ∀ (V : FDComod k B) (x : F.obj (S'.obj V)),
      overEquiv F β' V (FDComod.act l (comoduleObj F (S'.obj V)) x) =
        FDComod.act ξ V (overEquiv F β' V x))
    (hB : ∀ g : B ≃ₐc[k] B, (∀ b, τ (g b) = τ b) → (∀ b, ξ (g b) = ξ b) → ∀ b, g b = b) :
    ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧ Functor.whiskerRight θ.hom F ≫ β'.hom = β.hom := by
  obtain ⟨f, hf⟩ := exists_bialgHom_act_eq F β
  obtain ⟨f', hf'⟩ := exists_bialgHom_act_eq F β'
  refine existsUnique_iso_of_act_eq F β β' f'.toCoalgHom (fun V ψ x => ?_) hf'
  let u := BialgEquiv.ofBijective f (bijective_of_act_eq F β _ hf)
  let g := (BialgEquiv.ofBijective f' (bijective_of_act_eq F β' _ hf')).trans u.symm
  have hg : ∀ b, f (g b) = f' b := fun b => u.apply_symm_apply (f' b)
  have h1 := LinearMap.congr_fun (comp_eq_of_weight F β f.toCoalgHom hf W hW φ hφ τ hτ)
  have h1' := LinearMap.congr_fun (comp_eq_of_weight F β' f'.toCoalgHom hf' W hW φ hφ τ hτ')
  have h2 := LinearMap.congr_fun (comp_eq_of_act F β f.toCoalgHom hf l ξ hξ)
  have h2' := LinearMap.congr_fun (comp_eq_of_act F β' f'.toCoalgHom hf' l ξ hξ')
  have hid : ∀ b, g b = b := hB g
    (fun b => ((h1 (g b)).symm.trans (congrArg φ (hg b))).trans (h1' b))
    (fun b => ((h2 (g b)).symm.trans (congrArg l (hg b))).trans (h2' b))
  have hff : f' = f := DFunLike.ext _ _ fun b => by rw [← hg b, hid b]
  rw [hff]
  exact hf V ψ x

end Unique

end

end SatakePackage.CategoryTheory.FibreFunctor
