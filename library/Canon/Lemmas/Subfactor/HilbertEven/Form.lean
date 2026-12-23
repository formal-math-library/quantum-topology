import Canon.Lemmas.Subfactor.HilbertEven.Functor
import Canon.Lemmas.Subfactor.InnerProductBimodule
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The inner products on the bounded vectors

Let `X` be an `N`-`N` bimodule of Hilbert spaces whose identity is a finite sum `∑ ξ ∘ η⋆` of
bounded vectors. The operators `ξ⋆ η` are an inner product with values in `N` on the algebraic
bimodule of its bounded vectors. Adjoint operators correspond to adjoint maps, and the inner product
of a relative tensor product is that of the algebraic tensor product.

## Main definitions and results

* `VonNeumannAlgebra.Bimodule.vecForm e he X`: the inner product.
* `VonNeumannAlgebra.Bimodule.vecForm_map_adjoint`, `VonNeumannAlgebra.Bimodule.vecForm_vecTensor`:
  adjoints and tensor products.
* `VonNeumannAlgebra.Bimodule.exists_iso_vecForm`: every inner product on the bounded vectors is
  isometric to this one.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct MulOpposite
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule

open StandardForm Subfactor BimoduleBicategory

section Frame

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {S : StandardForm N} {Y : Bimodule M N}

/-- **A self-dual frame.** If the identity of `Y` is a finite sum `∑ ξ ∘ η⋆` of bounded vectors, it
is also a finite sum `∑ ζ ∘ ζ⋆`. -/
theorem HasFrame.exists_self_dual (h : HasFrame S Y) :
    ∃ (κ : Type) (_ : Fintype κ) (ζ : κ → S.boundedVectors Y),
      ∑ k, (ζ k).1 ∘L ContinuousLinearMap.adjoint (ζ k).1 = 1 := by
  obtain ⟨κ, _, ξ, η, h1⟩ := h
  have h2 : ∑ k, (η k).1 ∘L ContinuousLinearMap.adjoint (ξ k).1 = 1 := by
    have h := congrArg ContinuousLinearMap.adjoint h1
    rw [map_sum] at h
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_one] using h
  let ζ : κ ⊕ κ → S.boundedVectors Y := Sum.elim ξ η
  obtain ⟨hR0, hRc⟩ := sum_comp_adjoint_nonneg S Y ζ
  have hR1 : 1 ≤ ∑ k, (ζ k).1 ∘L ContinuousLinearMap.adjoint (ζ k).1 := by
    have h := (sum_comp_adjoint_nonneg S Y (ξ - η)).1
    have he : ∑ k, ((ξ - η) k).1 ∘L ContinuousLinearMap.adjoint ((ξ - η) k).1 =
        ∑ k, (ζ k).1 ∘L ContinuousLinearMap.adjoint (ζ k).1 -
          (∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1 +
            ∑ k, (η k).1 ∘L ContinuousLinearMap.adjoint (ξ k).1) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      show ((ξ k).1 - (η k).1) ∘L ContinuousLinearMap.adjoint ((ξ k).1 - (η k).1) =
        (ξ k).1 ∘L ContinuousLinearMap.adjoint (ξ k).1 +
          (η k).1 ∘L ContinuousLinearMap.adjoint (η k).1 - _
      rw [map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.sub_comp]
      abel
    rw [he, h1, h2, sub_nonneg] at h
    exact (le_add_of_nonneg_left zero_le_one).trans h
  obtain ⟨u, hu⟩ : IsUnit (CFC.sqrt (∑ k, (ζ k).1 ∘L ContinuousLinearMap.adjoint (ζ k).1)) :=
    (CFC.isUnit_sqrt_iff _ hR0).2 (CStarAlgebra.isUnit_of_le 1 hR1)
  have hus : star (u : Y.space →L[ℂ] Y.space) = u := by
    rw [hu]
    exact (CFC.sqrt_nonneg _).isSelfAdjoint
  have huu : (u : Y.space →L[ℂ] Y.space) * u =
      ∑ k, (ζ k).1 ∘L ContinuousLinearMap.adjoint (ζ k).1 := by
    rw [hu]
    exact CFC.sqrt_mul_sqrt_self _ hR0
  obtain ⟨v, hv⟩ : ∃ v : Y.space →L[ℂ] Y.space, v = ↑u⁻¹ := ⟨_, rfl⟩
  have hvu : v * u = 1 := by rw [hv, Units.inv_mul]
  have huv : u * star v = 1 := by
    have h := congrArg star hvu
    rwa [star_mul, hus, star_one] at h
  have hvc : ∀ y, v ∘L (Y.right y).unop = (Y.right y).unop ∘L v := fun y => by
    have h : Commute (u : Y.space →L[ℂ] Y.space) (Y.right y).unop := by
      rw [hu]
      exact Commute.cfcₙ_nnreal (hRc y) _
    rw [hv]
    exact h.units_inv_left
  refine ⟨κ ⊕ κ, inferInstance, fun k => S.boundedVectorsComp v hvc (ζ k), ?_⟩
  have hk : ∀ k, (v ∘L (ζ k).1) ∘L ContinuousLinearMap.adjoint (v ∘L (ζ k).1) =
      v * ((ζ k).1 ∘L ContinuousLinearMap.adjoint (ζ k).1) * star v := fun k => by
    rw [ContinuousLinearMap.adjoint_comp]
    rfl
  refine (Finset.sum_congr rfl fun k _ => hk k).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← huu, ← mul_assoc, hvu, one_mul, huv]

/-- The left action of `x` passes to the other side of the inner product as that of `x⋆`. -/
theorem innerN_left_comm {x : M.toStarSubalgebra} {ξ ξ' η η' : S.boundedVectors Y}
    (h : ξ'.1 = Y.left x ∘L ξ.1) (h' : η'.1 = Y.left (star x) ∘L η.1) :
    innerN ξ' η = innerN ξ η' :=
  S.rep_injective <| by
    rw [rep_innerN, rep_innerN, h, h', ContinuousLinearMap.adjoint_comp, adjoint_left,
      ContinuousLinearMap.comp_assoc]

/-- The right action on the second vector. -/
theorem innerN_right_comm {x : N.toStarSubalgebra} {ξ η η' : S.boundedVectors Y}
    (h : η'.1 = η.1 ∘L S.rep x) : innerN ξ η' = innerN ξ η * x :=
  S.rep_injective <| by
    rw [map_mul, rep_innerN, rep_innerN, h]
    exact (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- The inner products of the bounded vectors `ξ ⊠ η` of a fusion. -/
theorem adjoint_pairVector_comp {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {P : VonNeumannAlgebra L} {T : StandardForm P} {Z : Bimodule N P}
    (F : RelativeTensorProduct S Y Z) (ξ ξ' : S.boundedVectors Y) (η η' : T.boundedVectors Z) :
    ContinuousLinearMap.adjoint (FieldTheoryResults.ConnesFusion.pairVector F ξ η).1 ∘L
        (FieldTheoryResults.ConnesFusion.pairVector F ξ' η').1 =
      ContinuousLinearMap.adjoint η.1 ∘L (Z.left (innerN ξ ξ') ∘L η'.1) := by
  show ContinuousLinearMap.adjoint (F.creation ξ ∘L η.1) ∘L (F.creation ξ' ∘L η'.1) = _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc _ _ η'.1, F.adjoint_creation_comp]

end Frame

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : VonNeumannAlgebra K} {S : StandardForm N} {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
  (e : A ≃ₐ[ℂ] N.toStarSubalgebra) (he : ∀ a, e (star a) = star (e a))
  (X : (IsFramed S).FullSubcategory)

/-- **The inner product of bounded vectors** `⟨ξ, η⟩ = ξ⋆ η`, with values in `N`. -/
def vecForm : BimodPairing ((vecFunctor S e).obj X).toModuleCat :=
  .mk (fun x y => e.symm (innerN (toVec e X x) (toVec e X y)))
    (fun x y z => by rw [map_add, innerN_add_right, map_add])
    (fun x y a => by
      rw [innerN_right_comm (toVec_rsmul e X a y), map_mul, e.symm_apply_apply])
    (fun x y => by
      refine e.injective ?_
      rw [he, e.apply_symm_apply, e.apply_symm_apply, star_innerN])
    (fun a x y => congrArg e.symm (innerN_left_comm (toVec_lsmul e X a x)
      ((toVec_lsmul e X (star a) y).trans (by rw [he]))))
    (by
      obtain ⟨κ, _, ζ, h1⟩ := X.property.exists_self_dual
      refine ⟨κ, inferInstance, fun k => (toVec e X).symm (ζ k), fun x => ?_⟩
      simp only [AddEquiv.apply_symm_apply]
      exact ((vecModel e X).eq_sum_smul h1 fun k =>
        e.apply_symm_apply (innerN (ζ k) (toVec e X x))).symm)

/-- The value of the inner product. -/
theorem vecForm_apply (x y : (vecFunctor S e).obj X) :
    vecForm e he X x y = e.symm (innerN (toVec e X x) (toVec e X y)) := rfl

variable {X} in
/-- **The adjoint operator is the adjoint map** of the bounded vectors. -/
theorem vecForm_map_adjoint {Y : (IsFramed S).FullSubcategory} (F : X ⟶ Y)
    (y : (vecFunctor S e).obj Y) (x : (vecFunctor S e).obj X) :
    vecForm e he X (((vecFunctor S e).map (ObjectProperty.homMk F.hom.adjoint)).hom y) x =
      vecForm e he Y y (((vecFunctor S e).map F).hom x) := by
  refine congrArg e.symm (S.rep_injective ?_)
  rw [rep_innerN, rep_innerN, toVec_map, toVec_map]
  refine (congrArg (fun t => t ∘L (toVec e X x).1) ((ContinuousLinearMap.adjoint_comp _ _).trans
    (congrArg (ContinuousLinearMap.adjoint (toVec e Y y).1 ∘L ·)
      (ContinuousLinearMap.adjoint_adjoint F.hom.toCLM)))).trans ?_
  exact ContinuousLinearMap.comp_assoc _ _ _

variable {X} in
/-- **The tensor isomorphism is isometric.** -/
theorem vecForm_vecTensor {Y : (IsFramed S).FullSubcategory} (x x' : (vecFunctor S e).obj X)
    (y y' : (vecFunctor S e).obj Y) :
    vecForm e he (X ⊗ Y) ((vecTensor S e X Y).hom.hom (bimodTensor.tmul x y))
        ((vecTensor S e X Y).hom.hom (bimodTensor.tmul x' y')) =
      vecForm e he Y y ((vecForm e he X x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y') := by
  refine congrArg e.symm (S.rep_injective ?_)
  rw [rep_innerN, rep_innerN, toVec_vecTensor, toVec_vecTensor, toVec_lsmul, vecForm_apply,
    e.apply_symm_apply]
  exact adjoint_pairVector_comp (fusion X.obj Y.obj) _ _ _ _

/-- **The unit isomorphism is isometric.** -/
theorem vecForm_vecUnit (a b : A) :
    vecForm e he (𝟙_ (IsFramed S).FullSubcategory)
        ((vecUnit S e).hom.hom (regularBimod.equiv ℂ A a))
        ((vecUnit S e).hom.hom (regularBimod.equiv ℂ A b)) = star a * b := by
  refine (congrArg e.symm (S.rep_injective ?_)).trans (e.symm_apply_apply _)
  rw [rep_innerN, toVec_vecUnit, toVec_vecUnit, map_mul, map_mul, he, map_star]
  rfl

/-- **All inner products on the bounded vectors are isometric**, by an automorphism. -/
theorem exists_iso_vecForm (ψ : BimodPairing ((vecFunctor S e).obj X).toModuleCat) :
    ∃ s : X ≅ X, ∀ x y, ψ (((vecFunctor S e).map s.hom).hom x)
      (((vecFunctor S e).map s.hom).hom y) = vecForm e he X x y := by
  obtain ⟨ι, _, u, hu⟩ := ψ.exists_frame
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ i, (toVec e X (u i)).1 ∘L
    ContinuousLinearMap.adjoint (toVec e X (u i)).1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ := (vecFunctor S e).map_surjective (BimodPairing.adjoint ψ (vecForm e he X) (𝟙 _))
  obtain ⟨T, hT⟩ := (vecFunctor S e).map_surjective (BimodPairing.adjoint (vecForm e he X) ψ (𝟙 _))
  have hGψ : ∀ x y : ((vecFunctor S e).obj X).toModuleCat,
      ψ (((vecFunctor S e).map G).hom x) y = vecForm e he X x y := fun x y => by
    rw [hG]
    exact BimodPairing.adjoint_apply_left _ _ (𝟙 _) x y
  have hTψ : ∀ x y : ((vecFunctor S e).obj X).toModuleCat,
      vecForm e he X (((vecFunctor S e).map T).hom x) y = ψ x y := fun x y => by
    rw [hT]
    exact BimodPairing.adjoint_apply_left _ _ (𝟙 _) x y
  have hGR : G.hom.toCLM = R := (vecModel e X).ext_vec fun v => by
    refine (toVec_map G v).symm.trans ?_
    rw [← hu (((vecFunctor S e).map G).hom v), map_sum, AddSubmonoidClass.coe_finsetSum, hR,
      ContinuousLinearMap.finsetSum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ψ (u i) (((vecFunctor S e).map G).hom v) = vecForm e he X (u i) v :=
      (ψ.star_apply _ _).symm.trans ((congrArg star (hGψ v (u i))).trans
        ((vecForm e he X).star_apply v (u i)))
    rw [toVec_rsmul, h]
    refine (congrArg (fun t => (toVec e X (u i)).1 ∘L S.rep t) (e.apply_symm_apply _)).trans ?_
    rw [rep_innerN]
    rfl
  have hGT : G ≫ T = 𝟙 X := (vecFunctor S e).map_injective <| ModuleCat.hom_ext
    (M := ((vecFunctor S e).obj X).toModuleCat) (N := ((vecFunctor S e).obj X).toModuleCat) <|
    LinearMap.ext fun x => (vecForm e he X).ext_left fun y => by
      rw [(vecFunctor S e).map_comp, (vecFunctor S e).map_id]
      exact (hTψ _ y).trans (hGψ x y)
  have hTG : T ≫ G = 𝟙 X := (vecFunctor S e).map_injective <| ModuleCat.hom_ext
    (M := ((vecFunctor S e).obj X).toModuleCat) (N := ((vecFunctor S e).obj X).toModuleCat) <|
    LinearMap.ext fun x => ψ.ext_left fun y => by
      rw [(vecFunctor S e).map_comp, (vecFunctor S e).map_id]
      exact (hGψ _ y).trans (hTψ x y)
  have hR0 : 0 ≤ R := hR ▸ (sum_comp_adjoint_nonneg S X.obj fun i => toVec e X (u i)).1
  have hRu : IsUnit R := ⟨⟨R, T.hom.toCLM, by
    rw [← hGR]
    exact congrArg (fun F => F.hom.toCLM) hTG, by
    rw [← hGR]
    exact congrArg (fun F => F.hom.toCLM) hGT⟩, rfl⟩
  obtain ⟨w, hw⟩ := (CFC.isUnit_sqrt_iff R hR0).2 hRu
  have hww : (w : X.obj.space →L[ℂ] X.obj.space) * w = R := by
    rw [hw]
    exact CFC.sqrt_mul_sqrt_self R hR0
  have hws : ContinuousLinearMap.adjoint (w : X.obj.space →L[ℂ] X.obj.space) = w := by
    rw [hw]
    exact (CFC.sqrt_nonneg R).isSelfAdjoint
  have hcomm : ∀ z : X.obj.space →L[ℂ] X.obj.space, Commute R z →
      Commute (w : X.obj.space →L[ℂ] X.obj.space) z := fun z hz => by
    rw [hw]
    exact Commute.cfcₙ_nnreal hz _
  have hinv : ∀ z : X.obj.space →L[ℂ] X.obj.space, Commute R z →
      Commute (↑w⁻¹ : X.obj.space →L[ℂ] X.obj.space) z := fun z hz => (hcomm z hz).units_inv_left
  have hl : ∀ x, Commute R (X.obj.left x) := fun x => hGR ▸ G.hom.comp_left x
  have hr : ∀ y, Commute R (X.obj.right y).unop := fun y => hGR ▸ G.hom.comp_right y
  let s : X ≅ X :=
    { hom := ObjectProperty.homMk ⟨w, fun x => hcomm _ (hl x), fun y => hcomm _ (hr y)⟩
      inv := ObjectProperty.homMk ⟨↑w⁻¹, fun x => hinv _ (hl x), fun y => hinv _ (hr y)⟩
      hom_inv_id := ObjectProperty.hom_ext _ (Hom.ext w.inv_mul)
      inv_hom_id := ObjectProperty.hom_ext _ (Hom.ext w.mul_inv) }
  have hs : s.inv ≫ G = s.hom := ObjectProperty.hom_ext _ <| Hom.ext <| by
    show G.hom.toCLM * ↑w⁻¹ = w
    rw [hGR, ← hww, mul_assoc, w.mul_inv, mul_one]
  have hsa : ObjectProperty.homMk s.inv.hom.adjoint = s.inv := by
    refine ObjectProperty.hom_ext _ (Hom.ext (left_inv_eq_right_inv
      (a := (w : X.obj.space →L[ℂ] X.obj.space)) ?_ w.mul_inv))
    have h := congrArg star w.mul_inv
    rwa [star_mul, star_one, show star (w : X.obj.space →L[ℂ] X.obj.space) = w from hws] at h
  refine ⟨s, fun x y => ?_⟩
  have h1 : ((vecFunctor S e).map s.hom).hom x =
      ((vecFunctor S e).map G).hom (((vecFunctor S e).map s.inv).hom x) := by
    conv_lhs => rw [← hs, (vecFunctor S e).map_comp]
    rfl
  have h2 : ((vecFunctor S e).map s.inv).hom (((vecFunctor S e).map s.hom).hom y) = y :=
    congrArg (fun t => t.hom y) ((vecFunctor S e).mapIso s).hom_inv_id
  have h3 := vecForm_map_adjoint e he s.inv x (((vecFunctor S e).map s.hom).hom y)
  rw [hsa, h2] at h3
  exact (congrArg (fun t => ψ t _) h1).trans ((hGψ _ _).trans h3)

end VonNeumannAlgebra.Bimodule
