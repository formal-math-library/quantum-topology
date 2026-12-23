import Canon.Lemmas.SatakeTheory.Package.CategoryTheory.FibreFunctor.Representations

/-!
# A category with a fibre functor as a category of representations

An isomorphism of bialgebras from `B` to the coend of a fibre functor `F` on `C` gives an
equivalence `S : FDComod k B ⥤ C`, monoidal and `k`-linear, with a monoidal isomorphism
`β : S ⋙ F ≅ forget`; it takes the exchange of tensor factors to the braiding when `F` is braided.

* `CategoryTheory.FibreFunctor.exists_isEquivalence_act_eq`: the equivalence.
* `CategoryTheory.FibreFunctor.μ_map_flip`: it is symmetric.
* `CategoryTheory.FibreFunctor.linear_of_iso`: a functor over a faithful linear functor is linear.
-/

universe w v u t

open CategoryTheory MonoidalCategory Limits TensorProduct

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakePackage.CategoryTheory.FibreFunctor

open _root_.CategoryTheory.FibreFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The counit of an equivalence is monoidal for the induced structure on the inverse. -/
theorem isMonoidal_counit {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type t}
    [Category.{w} D] [MonoidalCategory D] (e : C ≌ D) [e.functor.Monoidal] :
    letI := e.inverseMonoidal
    NatTrans.IsMonoidal e.counit := by
  let := e.inverseMonoidal
  have : e.IsMonoidal := inferInstance
  infer_instance

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  {F : C ⥤ ModuleCat.{w} k} {B : Type t} [CommRing B] [Bialgebra k B]

/-- A functor over a faithful linear functor is linear. -/
theorem linear_of_iso [Preadditive C] [Linear k C] [F.Additive] [F.Linear k] [F.Faithful]
    {S : FDComod k B ⥤ C} (β : S ⋙ F ≅ FDComod.forgetModule) :
    ∃ _ : S.Additive, S.Linear k := by
  have := Functor.additive_of_iso β.symm
  have := Functor.linear_of_iso k β.symm
  refine ⟨⟨fun {X Y f g} => F.map_injective ?_⟩, ⟨fun f c => F.map_injective ?_⟩⟩
  · rw [F.map_add]
    exact (S ⋙ F).map_add
  · rw [F.map_smul]
    exact (S ⋙ F).map_smul c f

variable [∀ X, Module.Finite k (F.obj X)] [MonoidalCategory C]

omit [∀ X, Module.Finite k (F.obj X)] in
/-- A monoidal functor over a braided fibre functor takes the exchange of the factors to the
braiding. -/
theorem μ_map_flip [BraidedCategory C] [F.Braided] [F.Faithful] {S : FDComod k B ⥤ C} [S.Monoidal]
    (β : S ⋙ F ≅ FDComod.forgetModule) [β.hom.IsMonoidal] (V V' : FDComod k B) :
    μ S V V' ≫ S.map (FDComod.flip V V') = (β_ (S.obj V) (S.obj V')).hom ≫ μ S V' V := by
  refine hom_ext_tensorImage F fun a b => (overEquiv F β _).injective ?_
  rw [F.map_comp, F.map_comp]
  change overEquiv F β _ ((F.map (S.map (FDComod.flip V V'))).hom
      ((F.map (μ S V V')).hom (tensorImage F _ _ a b))) =
    overEquiv F β _ ((F.map (μ S V' V)).hom
      ((F.map (β_ (S.obj V) (S.obj V')).hom).hom (tensorImage F _ _ a b)))
  rw [map_braiding_tensorImage, overEquiv_naturality, overEquiv_tensorImage,
    overEquiv_tensorImage]
  rfl

variable [F.Monoidal] [Abelian C] [Linear k C] [F.Additive] [F.Linear k] [F.Faithful]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

variable (F) in
/-- An isomorphism of bialgebras to the coend of a fibre functor gives an equivalence with the
category of representations, compatible with the forgetful functors. -/
theorem exists_isEquivalence_act_eq (f : B →ₐc[k] CoendCoalgebra F) (hf : Function.Bijective f) :
    ∃ (S : FDComod k B ⥤ C) (_ : S.Monoidal) (β : S ⋙ F ≅ FDComod.forgetModule),
      S.IsEquivalence ∧ β.hom.IsMonoidal ∧
        ∀ (V : FDComod k B) (ψ : CoendCoalgebra F →ₗ[k] k) (x : F.obj (S.obj V)),
          overEquiv F β V (FDComod.act ψ (comoduleObj F (S.obj V)) x) =
            FDComod.act (ψ ∘ₗ f.toCoalgHom.toLinearMap) V (overEquiv F β V x) := by
  have := toComodule_isEquivalence F
  have : (FDComod.corestrict f.toCoalgHom).IsEquivalence :=
    FDComod.isEquivalence_corestrict f.toCoalgHom hf
  let E := (toComodule F).asEquivalence
  let : E.functor.Monoidal := (toComoduleCoreMonoidal F).toMonoidal
  let : E.inverse.Monoidal := E.inverseMonoidal
  have hcounit : NatTrans.IsMonoidal E.counit := isMonoidal_counit E
  let K := FDComod.corestrict f.toCoalgHom
  let c : ∀ V, (toComodule F).obj (E.inverse.obj (K.obj V)) ≅ K.obj V := fun V =>
    E.counitIso.app (K.obj V)
  let e : ∀ V : FDComod k B, F.obj (E.inverse.obj (K.obj V)) ≃ₗ[k] V := fun V =>
    ((FDComod.forgetModule (k := k) (A := CoendCoalgebra F)).mapIso (c V)).toLinearEquiv
  let β : (K ⋙ E.inverse) ⋙ F ≅ FDComod.forgetModule :=
    NatIso.ofComponents (fun V => (e V).toModuleIso) fun g => ModuleCat.hom_ext
      (congrArg (FDComod.Hom.toLinearMap (A := CoendCoalgebra F))
        (E.counitIso.hom.naturality (K.map g)))
  refine ⟨K ⋙ E.inverse, inferInstance, β, inferInstance, ?_, fun V ψ x => ?_⟩
  · constructor
    · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      have h1 := congrArg (FDComod.Hom.toLinearMap (A := CoendCoalgebra F))
        (NatTrans.IsMonoidal.unit (τ := E.counit))
      have h2 := congrArg (FDComod.Hom.toLinearMap (A := CoendCoalgebra F))
        (E.counitIso.hom.naturality (ε K))
      change e (𝟙_ _) ((F.map (ε (K ⋙ E.inverse))).hom (unitVector F)) = (1 : k)
      rw [Functor.LaxMonoidal.comp_ε, F.map_comp]
      refine (LinearMap.congr_fun h2 _).trans ?_
      have h3 := LinearMap.congr_fun h1 (1 : k)
      refine Eq.trans ?_ (congrArg (FDComod.Hom.toLinearMap (A := CoendCoalgebra F) (ε K)) h3)
      change _ = FDComod.Hom.toLinearMap (ε K) (FDComod.Hom.toLinearMap (E.counit.app _)
        ((F.map (ε E.inverse)).hom ((1 : k) • unitVector F)))
      rw [one_smul]
      rfl
    · intro V V'
      refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
      have h1 := congrArg (FDComod.Hom.toLinearMap (A := CoendCoalgebra F))
        (NatTrans.IsMonoidal.tensor (τ := E.counit) (K.obj V) (K.obj V'))
      have h2 := congrArg (FDComod.Hom.toLinearMap (A := CoendCoalgebra F))
        (E.counitIso.hom.naturality (μ K V V'))
      change e (V ⊗ V') ((F.map (μ (K ⋙ E.inverse) V V')).hom (tensorImage F _ _ a b)) =
        e V a ⊗ₜ[k] e V' b
      rw [Functor.LaxMonoidal.comp_μ, F.map_comp]
      refine (LinearMap.congr_fun h2 _).trans ?_
      exact (congrArg (FDComod.Hom.toLinearMap (A := CoendCoalgebra F) (μ K V V'))
        (LinearMap.congr_fun h1 (a ⊗ₜ b))).trans rfl
  · rw [← FDComod.act_corestrictObj]
    exact LinearMap.congr_fun (FDComod.act_comm ψ (c V).hom) x

end

end SatakePackage.CategoryTheory.FibreFunctor
