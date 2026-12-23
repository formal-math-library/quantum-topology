/-
Surface defects between Drinfeld centres and the bimodule endofunctors of bimodule categories.
-/
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Injective
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Surjective
import Canon.Lemmas.TensorCat.KongZheng.Invariance.Equivalent
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.SurfaceDefects.CarriedAlong
import Canon.Lemmas.TensorCat.SurfaceDefects.FusionIndecomposable
import Canon.Lemmas.TensorCat.SurfaceDefects.IndecomposableUnit
import Canon.TensorCat.BimoduleEquivalent

/-!
# Dual defects of bimodule categories

For fusion categories `A` and `B` over an algebraically closed field of characteristic zero:

* `TensorCat.FinBimodCat.IsIndecomposable.exists_isDualOf`: an indecomposable semisimple
  bimodule category has a dual defect.
* `TensorCat.SurfaceDefect.IsDualOf.isEquivalent_iff`: dual defects are equivalent exactly when
  the bimodule categories are.
* `TensorCat.SurfaceDefect.exists_isDualOf`: every defect is dual to such a bimodule category.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {A B : FinTensorCat.{w, v, v} k}
  [IsFusion k A.carrier] [IsFusion k B.carrier]

/-- An indecomposable semisimple bimodule category has a dual defect. -/
theorem FinBimodCat.IsIndecomposable.exists_isDualOf {M : FinBimodCat k A B}
    [IsSemisimple M.carrier] (hM : M.IsIndecomposable) :
    ∃ S : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier),
      S.IsDualOf M := by
  have hF := hM.isFusion_oppositeEndCat
  let W : FinTensorCat.{w, v, v} k :=
    { carrier := M.oppositeEndCat.carrier
      isFiniteAbelian := IsMultifusion.toIsFiniteAbelian
      tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid k M.oppositeEndCat.carrier
        hF.rigid
      rigid := hF.rigid }
  let S : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier) :=
    { wall := W
      isFusion := hF
      functor := M.oppositeEndCentreFunctor
      monoidal := M.oppositeEndCentreFunctorMonoidal
      isDeligneProduct := ⟨DrinfeldCenter.instPreadditive, DrinfeldCenter.instLinear k,
        DrinfeldCenter.isInherited k _, M.isDeligneProduct_oppositeEndCentreFunctor
          (IsFusion.isIndecomposable k A.carrier) (IsFusion.isIndecomposable k B.carrier) hM.1⟩
      isProdBraided := M.isProdBraided_oppositeEndCentreFunctor }
  exact ⟨S, 𝟭 M.oppositeEndCat.carrier, inferInstance, inferInstance, inferInstance,
    inferInstance, IsCarriedAlong.refl M.oppositeEndCentreFunctor⟩

/-- Dual defects of two indecomposable semisimple bimodule categories are equivalent exactly when
the bimodule categories are. -/
theorem SurfaceDefect.IsDualOf.isEquivalent_iff {M N : FinBimodCat k A B} (hM : IsSemisimple M.carrier)
    (hMi : M.IsIndecomposable) (hN : IsSemisimple N.carrier)
    {S T : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier)}
    (hS : S.IsDualOf M) (hT : T.IsDualOf N) : S.IsEquivalent T ↔ M.IsEquivalent N := by
  obtain ⟨E, _, _, hE, hEl, hc⟩ := hS
  obtain ⟨E', _, _, hE', hEl', hc'⟩ := hT
  let ε := E.asEquivalence
  let _ : ε.functor.Monoidal := ‹E.Monoidal›
  let _ := ε.inverseMonoidal
  have := isMonoidal_inverseMonoidal ε
  have : ε.functor.Additive := ‹E.Additive›
  have : ε.functor.Linear k := hEl
  have : ε.inverse.Additive := ε.inverse_additive
  have : ε.inverse.Linear k := ε.inverseLinear k
  let ε' := E'.asEquivalence
  let _ : ε'.functor.Monoidal := ‹E'.Monoidal›
  let _ := ε'.inverseMonoidal
  have := isMonoidal_inverseMonoidal ε'
  have : ε'.functor.Additive := ‹E'.Additive›
  have : ε'.functor.Linear k := hEl'
  have : ε'.inverse.Additive := ε'.inverse_additive
  have : ε'.inverse.Linear k := ε'.inverseLinear k
  constructor
  · rintro ⟨G, _, _, hG, hGl, hcG⟩
    have := Functor.isEquivalence_trans G E'
    have := Functor.isEquivalence_trans ε.inverse (G ⋙ E')
    obtain ⟨e, he, hec⟩ := (hc.inverse ε).trans (hcG.trans hc')
    let i : (ε.inverse ⋙ G ⋙ E').Monoidal := inferInstance
    have hT := IsTensorFunctor.of_isEquivalence (k := k) (ε.inverse ⋙ G ⋙ E')
    exact FinBimodCat.isEquivalent_of_oppositeEndBimodule (IsFusion.isIndecomposable k A.carrier)
      (IsFusion.isIndecomposable k B.carrier) hM hMi.1 hN
      ⟨ε.inverse ⋙ G ⋙ E', i, hT, this, e, he, hec⟩
  · intro h
    obtain ⟨G₀, hGm, ⟨hGa, hGl, -⟩, hGe, e, he, hec⟩ := h.oppositeEndBimodule
    let G : M.oppositeEndCat.carrier ⥤ N.oppositeEndCat.carrier := G₀
    let _ : G.Monoidal := hGm
    have : G.Additive := hGa
    have : G.Linear k := hGl
    have : G.IsEquivalence := hGe
    have hcG : IsCarriedAlong M.oppositeEndCentreFunctor G N.oppositeEndCentreFunctor :=
      ⟨e, he, hec⟩
    have : ε'.inverse.IsEquivalence := ε'.isEquivalence_inverse
    have := Functor.isEquivalence_trans G ε'.inverse
    have := Functor.isEquivalence_trans E (G ⋙ ε'.inverse)
    exact ⟨E ⋙ G ⋙ ε'.inverse, inferInstance, inferInstance, this, inferInstance,
      hc.trans (hcG.trans (hc'.inverse ε'))⟩

/-- Every surface defect between the two centres is dual to an indecomposable semisimple
bimodule category. -/
theorem SurfaceDefect.exists_isDualOf
    (S : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier)) :
    ∃ M : FinBimodCat k A B, IsSemisimple M.carrier ∧ M.IsIndecomposable ∧ S.IsDualOf M := by
  obtain ⟨P₀, L₀, hI, hφ⟩ := S.isDeligneProduct
  obtain rfl := hI.preadditive_eq
  obtain rfl := hI.linear_eq
  have := S.isFusion
  have hC := IsFusion.isIndecomposable k A.carrier
  have hD := IsFusion.isIndecomposable k B.carrier
  have : IsSemisimple A.ulift.carrier := IsSemisimple.of_isEquivalence A.uliftUp
  have : IsSemisimple B.ulift.carrier := IsSemisimple.of_isEquivalence B.uliftUp
  have := B.ulift.isSemisimple_mop
  obtain ⟨D, ⟨P⟩⟩ := FinTensorCat.exists_product_of_isSemisimple A.ulift B.ulift.mop
  obtain ⟨M, hM, hm, Θ, _, hΘa, hΘl, hΘe, τ, hτ, hc⟩ :=
    P.exists_compatible_equivalence hC hD S.isProdBraided hφ
  refine ⟨M, hM, ?_, Θ, inferInstance, hΘa, hΘe, hΘl, τ, hτ, hc⟩
  have hF : IsFusion k M.oppositeEndCat :=
    IsTensorEquivalent.isFusion ⟨Θ, inferInstance, IsTensorFunctor.of_isEquivalence Θ, hΘe⟩
  refine FinBimodCat.isIndecomposable_of_idem hm fun η hη => ?_
  let t : 𝟙_ M.oppositeEndCat ⟶ 𝟙_ M.oppositeEndCat := η
  have htt : t ≫ t = t := BimoduleFunctor.hom_ext (NatTrans.ext (funext hη))
  obtain ⟨c, hc'⟩ := hF.unit_end.2 t
  have hcc : IsIdempotentElem c := hF.unit_end.1 (by
    rw [map_mul, hc']
    exact htt)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with rfl | rfl
  · rw [map_zero] at hc'
    exact Or.inl fun m => congrArg (fun θ : 𝟙 M ⟶ 𝟙 M => θ.1.app m) hc'.symm
  · rw [map_one] at hc'
    exact Or.inr fun m => congrArg (fun θ : 𝟙 M ⟶ 𝟙 M => θ.1.app m) hc'.symm

end TensorCat
