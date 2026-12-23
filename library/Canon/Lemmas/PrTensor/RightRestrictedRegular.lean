/-
A braided tensor category as a central algebra over the pair of a source of a braided functor
and itself.
-/
import Canon.Lemmas.PrTensor.InflatedFunctor
import Canon.PrTensor.Central

/-!
# The target of a braided functor as a central algebra

* `PrTensorLemmas.targetCentralAlg S B J hJ`: for a braided cocontinuous linear functor
  `J : S ⥤ B`, the tensor category `B` with the central functor
  `(s, b) ↦ (J s, β_{J s,-}) ⊗ (b, β_{-,b}⁻¹)`, an `S`–`B`-central algebra.
* `PrTensorLemmas.sectRForgetIso J K`, `PrTensorLemmas.sectLForgetIso J K`: the two
  restrictions of the regular central functor along a pair of monoidal functors `J`, `K`, without
  the half-braidings, are `K` and `J`.
* `PrTensorLemmas.unitCentralAlg k G`: the representations of a monoid `G` as a central algebra
  over the pair of the representations of the trivial group and themselves.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

universe u

section Sect

variable {C C' D : Type*} [Category* C] [MonoidalCategory C] [Category* C'] [MonoidalCategory C']
  [Category* D] [MonoidalCategory D] [BraidedCategory D] (J : C ⥤ D) (K : C' ⥤ D)

/-- The second restriction of the regular central functor along `J` and `K` is `K`. -/
noncomputable def sectRForgetIso [J.Monoidal] :
    (Prod.sectR (𝟙_ C) C' ⋙ J.prod K ⋙ regularFunctor D) ⋙ Center.forget D ≅ K :=
  NatIso.ofComponents
    (fun b => whiskerRightIso (Functor.Monoidal.εIso J).symm (K.obj b) ≪≫ λ_ (K.obj b)) (by
      intro X Y f
      change (J.map (𝟙 (𝟙_ C)) ⊗ₘ K.map f) ≫ (Functor.Monoidal.εIso J).inv ▷ K.obj Y ≫
          (λ_ (K.obj Y)).hom =
        ((Functor.Monoidal.εIso J).inv ▷ K.obj X ≫ (λ_ (K.obj X)).hom) ≫ K.map f
      rw [CategoryTheory.Functor.map_id, id_tensorHom, Category.assoc, ← leftUnitor_naturality,
        reassoc_of% whisker_exchange])

/-- The first restriction of the regular central functor along `J` and `K` is `J`. -/
noncomputable def sectLForgetIso [K.Monoidal] :
    (Prod.sectL C (𝟙_ C') ⋙ J.prod K ⋙ regularFunctor D) ⋙ Center.forget D ≅ J :=
  NatIso.ofComponents
    (fun a => whiskerLeftIso (J.obj a) (Functor.Monoidal.εIso K).symm ≪≫ ρ_ (J.obj a)) (by
      intro X Y f
      change (J.map f ⊗ₘ K.map (𝟙 (𝟙_ C'))) ≫ J.obj Y ◁ (Functor.Monoidal.εIso K).inv ≫
          (ρ_ (J.obj Y)).hom =
        (J.obj X ◁ (Functor.Monoidal.εIso K).inv ≫ (ρ_ (J.obj X)).hom) ≫ J.map f
      rw [CategoryTheory.Functor.map_id, tensorHom_id, Category.assoc, ← rightUnitor_naturality,
        reassoc_of% whisker_exchange])

end Sect

variable {k : Type u} [Field k] (S B : BrTensCat k) (J : S.carrier ⥤ B.carrier) [J.Braided]

/-- For a braided cocontinuous linear functor `J` from `S` to `B`, the tensor category `B` with
the central functor `(s, b) ↦ (J s, β_{J s,-}) ⊗ (b, β_{-,b}⁻¹)`. -/
noncomputable def targetCentralAlg (hJ : IsCocontinuousLinear k J) : CentralAlg S B where
  toTensCat := B.toTensCat
  functor := J.prod (𝟭 B.carrier) ⋙ regularFunctor B.carrier
  monoidal :=
    letI := regularFunctorMonoidal B.carrier
    inferInstanceAs ((J.prod (𝟭 B.carrier) ⋙ regularFunctor B.carrier).Monoidal)
  isProdBraided :=
    @TensorCat.prod_braided_comp_braiding B.carrier _ _ B.carrier _ _ (Center B.carrier) _ _ _
      (reverseBraiding B.carrier) _ S.carrier _ _ _ B.carrier _ _ (reverseBraiding B.carrier)
      J (𝟭 B.carrier) _ (braidedReverse (𝟭 B.carrier)) (regularFunctor B.carrier)
      (regularFunctorMonoidal B.carrier) (isProdBraided_regularFunctor B.carrier)
  isCocontinuousBilinear := by
    obtain ⟨hl, hr⟩ := B.isPrTensor.isCocontinuousBilinear_curriedTensor
    refine ⟨fun a => isCocontinuousLinear_of_iso k ?_ (hl (J.obj a)),
      fun b => isCocontinuousLinear_of_iso k ?_ (hJ.comp k (hr b))⟩
    · exact NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro X Y f
        change (J.obj a ◁ f) ≫ 𝟙 _ = 𝟙 _ ≫ (J.map (𝟙 a) ⊗ₘ f)
        rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, id_tensorHom])
    · exact NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro X Y f
        change (J.map f ▷ b) ≫ 𝟙 _ = 𝟙 _ ≫ (J.map f ⊗ₘ 𝟙 b)
        rw [Category.comp_id, Category.id_comp, tensorHom_id])

attribute [local instance] TensorCat.FunctorExamples.resMonoidal
  TensorCat.FunctorExamples.resBraided

variable (k) in
/-- The representations of a monoid `G` as a central algebra over the pair of the
representations of the trivial group, the vector spaces, and themselves. -/
noncomputable def unitCentralAlg (G : Type) [Monoid G] :
    CentralAlg (repBrTensCat k Unit) (repBrTensCat k G) :=
  @targetCentralAlg k _ (repBrTensCat k Unit) (repBrTensCat k G)
    (Action.res (ModuleCat.{u} k) (1 : G →* Unit))
    (TensorCat.FunctorExamples.resBraided (ModuleCat.{u} k) (1 : G →* Unit))
    (isCocontinuousLinear_res k _)

end PrTensorLemmas
