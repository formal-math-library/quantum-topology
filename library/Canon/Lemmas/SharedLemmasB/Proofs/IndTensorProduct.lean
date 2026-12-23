/-
Products of finite tensor categories and of tensor categories in the presentable setting.
-/
import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.BraidedDualizability.Base.Proofs.TripleProduct
import Canon.Lemmas.SharedLemmasB.IndCompletions.Products
import Canon.TensorCat.TC.Product

/-!
# Products of tensor categories and ind-completions

`TensorCat.FinTensorCat.Product` presents a finite tensor category as a Deligne tensor product,
`PrTensor.TensCat.Product` presents a locally presentable tensor category as a Deligne–Kelly
product. Ind-completion carries the first to the second: when `C`, `D` and `E` are ind-completions
of finite tensor categories `C₀`, `D₀` and `E₀` by monoidal functors, every presentation of `E₀` as
a product of `C₀` and `D₀` extends to a presentation of `E` as a product of `C` and `D`
(`exists_tensCat_product`).
-/

universe u

open CategoryTheory CategoryTheory.Limits PrTensor TensorCat BraidedDualizability
open BraidedDualizability.TensDual

namespace SharedLemmasB.IndCompletions

variable {k : Type u} [Field k]

section Abelian

variable (M₀ : Type (u + 1)) [Category.{u} M₀] [Preadditive M₀] [Linear k M₀]

variable (k) in
/-- A finite linear abelian category has finite colimits. -/
theorem hasFiniteColimits_of_isFiniteAbelian [IsFiniteAbelian k M₀] : HasFiniteColimits M₀ := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M₀)
  infer_instance

variable {M₀} {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]

/-- A linear functor that exhibits an ind-completion of a finite linear abelian category is right
exact. -/
theorem isRightExactLinear_of_isIndCompletion [IsFiniteAbelian k M₀] [HasFiniteColimits M]
    {I : M₀ ⥤ M} [I.Additive] [I.Linear k] (hI : IsIndCompletion I) : IsRightExactLinear k I := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M₀)
  exact ⟨inferInstance, inferInstance, preservesFiniteColimits_of_isIndCompletion hI⟩

end Abelian

variable {C D E : TensCat k} {C₀ D₀ E₀ : FinTensorCat.{u, u, u + 1} k}
  {I : C₀.carrier ⥤ C.carrier} [I.Monoidal] [I.Additive] [I.Linear k]
  {J : D₀.carrier ⥤ D.carrier} [J.Monoidal] [J.Additive] [J.Linear k]
  {K : E₀.carrier ⥤ E.carrier} [K.Monoidal] [K.Additive] [K.Linear k]

/-- A product of finite tensor categories extends to a product of their ind-completions: the
functor of pairs restricts to the given one, by a monoidal isomorphism. -/
theorem exists_tensCat_product (hI : IsIndCompletion I) (hJ : IsIndCompletion J)
    (hK : IsIndCompletion K) (T : FinTensorCat.Product C₀ D₀ E₀) :
    ∃ (U : TensCat.Product C D E) (e : I.prod J ⋙ U.functor ≅ T.functor ⋙ K),
      NatTrans.IsMonoidal e.hom := by
  have := C.isPrTensor.locallyPresentable
  have := D.isPrTensor.locallyPresentable
  have := E.isPrTensor.locallyPresentable
  have := hasColimitsOfSize_of_isLocallyPresentable C.carrier
  have := hasColimitsOfSize_of_isLocallyPresentable D.carrier
  have := hasColimitsOfSize_of_isLocallyPresentable E.carrier
  have := hasFiniteColimits_of_isFiniteAbelian k C₀.carrier
  have := hasFiniteColimits_of_isFiniteAbelian k D₀.carrier
  have hI' := isRightExactLinear_of_isIndCompletion (k := k) hI
  have hJ' := isRightExactLinear_of_isIndCompletion (k := k) hJ
  have hK' := isRightExactLinear_of_isIndCompletion (k := k) hK
  -- a product `S` of `C` and `D`, through which the extension `V` of `T` factors by `Φ`
  obtain ⟨Q, ⟨S⟩⟩ := exists_tensProduct C D
  have hS := S.isDeligneKellyProduct
  have := hS.isEquivalence E.carrier
  obtain ⟨V, hV, ⟨v⟩⟩ := exists_isCocontinuousBilinear hI hI' hJ hJ'
    (T.isDeligneTensorProduct.isRightExactBilinear.postcomp hK')
  obtain ⟨⟨Φ, hΦ⟩, ⟨φ⟩⟩ := Functor.EssSurj.mem_essImage
    (F := PrTensor.postcompBilinear k E.carrier _ hS.isCocontinuousBilinear) ⟨V, hV⟩
  let w : I ⋙ Functor.curry.obj (S.functor ⋙ Φ) ⋙ (Functor.whiskeringLeft _ _ _).obj J ≅
      Functor.curry.obj T.functor ⋙ (Functor.whiskeringRight _ _ _).obj K :=
    Functor.isoWhiskerLeft I (Functor.isoWhiskerRight ((cocontinuousBilinear k _ _ _).ι.mapIso φ)
      ((Functor.whiskeringLeft _ _ _).obj J)) ≪≫ v
  let ι : (I.prod J ⋙ S.functor) ⋙ Φ ≅ T.functor ⋙ K :=
    Functor.curry.preimageIso (Functor.curryObjProdComp I J (S.functor ⋙ Φ) ≪≫ w)
  -- the pairs of completed objects are dense, so `Φ` is monoidal
  have hd : IsCocontDense k (I.prod J ⋙ S.functor) := by
    have := (isCocontDense_of_isIndCompletion (k := k) hI).product
      (isCocontDense_of_isIndCompletion hJ) hS
    rwa [Functor.uncurry_obj_curry_obj] at this
  obtain ⟨_, hμ, hε⟩ := (extendsAlong_of_isCocontDense (P := Q) (E := E) hd).exists_monoidal hΦ ι
    (fun _ _ _ _ h => h.elim) fun _ _ _ _ h => h.elim
  have : NatTrans.IsMonoidal ι.hom :=
    ⟨(Category.assoc _ _ _).trans hε, fun x y => (Category.assoc _ _ _).trans (hμ x y)⟩
  exact ⟨{ functor := S.functor ⋙ Φ
           isDeligneKellyProduct := isDeligneKellyProduct_of_restriction hI hI' hJ hJ' hK hK'
             (isDeligneKellyProduct_iff.2 T.isDeligneTensorProduct)
             (isCocontinuousBilinear_comp hS.isCocontinuousBilinear hΦ) w },
    (Functor.associator _ _ _).symm ≪≫ ι,
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫ ι.hom))⟩

end SharedLemmasB.IndCompletions
