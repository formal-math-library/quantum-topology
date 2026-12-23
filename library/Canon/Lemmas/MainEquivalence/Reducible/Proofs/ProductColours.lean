import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.KernelRigidity
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.GeneratedProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AddedLabel
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TupleIntegrals

/-!
# Colours of products of sheaves

Let `σ` be a family over `T` of local systems with values in `B` on a proper curve.  The product of
two colours is a colour with the labels of both, and the colours of products `v i * w i` are colours
with two labels for each `i`, for a crystal on a diagonal.  Since exterior products generate the
crystals on tuples, a localizing subcategory contains the colours of the products if it contains the
products of the colours.

## Main results

* `SatakeTheory.MainEquivalence.localizingClosure_exteriorProducts_tuplesDeRham`: exterior products
  generate the crystals on tuples of points.
* `SatakeTheory.MainEquivalence.IsColour.tensor`: products of colours.
* `SatakeTheory.MainEquivalence.IsColour.exists_elim`: colours of products.
* `SatakeTheory.MainEquivalence.IsColour.prop_of_products`: the theorem.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
  SatakeTheory.Tori Simplicial _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {T B : Prestack k} {ι κ τ : Type u} [Fintype ι] [Fintype κ] [Fintype τ] {φ : ι → τ} {ψ : κ → τ}
  (hB : Function.Bijective (Sum.elim φ ψ)) {σ : prod T (schemeDeRham X) ⟶ B}

include hB

/-- **Exterior products generate the crystals on tuples of points**, for a decomposition of the
labels. -/
theorem localizingClosure_exteriorProducts_tuplesDeRham [Smooth X.hom] [Nonempty ι] [Nonempty κ]
    (M : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X τ))) :
    (exteriorProducts (tuplesDiagonal X φ) (tuplesDiagonal X ψ) ⊤ ⊤).localizingClosure.{u} M := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := isIso_prodLift_of_isPullback (isPullback_tuplesDiagonal_of_bijective X hB)
  let e := prod.lift (tuplesDiagonal X φ) (tuplesDiagonal X ψ)
  have := quasicategory_qcoh (tuplesDeRham X τ)
  have := quasicategory_qcoh (prod (tuplesDeRham X ι) (tuplesDeRham X κ))
  have : IsIso (underlyingPullback e) := ⟨underlyingPullback (inv e),
    by rw [← Prestack.underlyingPullback_comp, IsIso.inv_hom_id, Prestack.underlyingPullback_id],
    by rw [← Prestack.underlyingPullback_comp, IsIso.hom_inv_id, Prestack.underlyingPullback_id]⟩
  have he : InfinityCat.IsEquivalence (underlyingPullback e) := isEquivalence_of_isIso _
  refine localizingClosure_exteriorProducts_of_prod he (fun N P _ hP => ?_) M
  obtain ⟨m, hm'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (prod (tuplesDeRham X ι) (tuplesDeRham X κ)))
  obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X κ
  obtain ⟨_, hp⟩ := exists_isPresentable_qcoh_tuplesDeRham X τ
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X τ))) :=
    locallySmall_hoFunctor hp.2.1
  let F := StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
    (underlyingPullback e)
  have : F.IsEquivalence := StableHomotopy.isEquivalence_map he
  have := locallySmall_of_faithful.{u} F
  refine (isExteriorProduct_sheaves hm').localizingClosure_products
    (fun F hF => isZero_of_exteriorSheaves hm' hq hF) (S := ⊤) (fun M P _ h => h M trivial) hq
    (hasCompactGenerators_tuplesDeRham hm κ) (hasCompactGenerators_tuplesDeRham hm ι).of_colours
      N P ‹_› ?_
  rintro _ ⟨N, K, -, rfl⟩
  exact hP _ ⟨K, N, trivial, trivial, ((Prestack.sheafClass_tensorProduct hm hm' _ _).trans
    (mul_comm _ _)).trans (congrArg₂ _ (pullbackClass_sheafClass _ _)
      (pullbackClass_sheafClass _ _)).symm⟩

/-- **Products of colours** are colours with the labels of both. -/
theorem IsColour.tensor {v : τ → SheafClasses B} {N₁ N₂ E₁ E₂ M}
    (h₁ : IsColour σ (v ∘ φ) (hoObj N₁) (hoObj E₁)) (h₂ : IsColour σ (v ∘ ψ) (hoObj N₂) (hoObj E₂))
    (hM : sheafClass M = pullbackClass (tuplesDiagonal X φ) (sheafClass N₁) *
      pullbackClass (tuplesDiagonal X ψ) (sheafClass N₂)) :
    IsColour σ v (hoObj M) ((tensorClass (sheafClass E₁)).obj (hoObj E₂)) := by
  obtain ⟨b, hb⟩ := exists_sheafClass_eq (sheafClass E₂ * sheafClass E₁)
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso hb
  have hp {κ : Type u} [Fintype κ] := isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := T) X κ
  have h₃ := (isColour_hoObj_iff.1 h₁).mul_pullback hp (leftFibrations_points_prodFst T _)
    (isPullback_prodMap_tuplesDiagonal T hB)
      (valuesClass σ (v ∘ ψ) * pullbackClass (prod.snd _ _) (sheafClass N₂))
  have h₄ := (isColour_hoObj_iff.1 h₂).mul_pullback hp (leftFibrations_points_prodFst T _)
    (q := 𝟙 _) (r := 𝟙 _) (IsPullback.id_horiz _) (sheafClass E₁)
  rw [RankOne.DerivedPoint.pullbackClass_id_apply, RankOne.DerivedPoint.pullbackClass_id_apply,
    mul_comm] at h₄
  have h₅ := h₃.comp_iff.2 h₄
  rw [Prestack.prod.map_fst, Category.comp_id, map_mul, map_mul, pullbackClass_pullbackClass,
    pullbackClass_pullbackClass, Prestack.prod.map_snd, Prestack.prod.map_snd] at h₅
  refine (exists_isUniversalArrowTo_iff (Iso.refl _) i).2 (isColour_hoObj_iff.2 ?_)
  rw [hM, hb, valuesClass_eq_mul hB, map_mul, pullbackClass_pullbackClass,
    pullbackClass_pullbackClass, mul_mul_mul_comm]
  exact h₅

omit hB

/-- **Colours of products** are colours with two labels for each one. -/
theorem IsColour.exists_elim [Nonempty ι] {v w : ι → SheafClasses B} {N E}
    (h : IsColour σ (v * w) N E) : ∃ D, IsColour σ (Sum.elim v w) D E := by
  have hs : Function.Surjective (Sum.elim id id : ι ⊕ ι → ι) := fun i => ⟨Sum.inl i, rfl⟩
  have hl : IsUniversallyLeftAdjointable (tuplesDiagonal X (Sum.elim id id : ι ⊕ ι → ι)) :=
    isUniversallyLeftAdjointable_tuplesDiagonal X
      (AsSmall.up.map (⟨_, hs⟩ : (⟨ι ⊕ ι⟩ : FiniteSurjections.{u}) ⟶ ⟨ι⟩))
  obtain ⟨n, rfl⟩ : ∃ n, hoObj n = N := ⟨N.as.as, rfl⟩
  obtain ⟨a, rfl⟩ : ∃ a, hoObj a = E := ⟨E.as.as, rfl⟩
  obtain ⟨D, hD⟩ := exists_isPushedClass hl (sheafClass n)
  obtain ⟨d, rfl⟩ := exists_sheafClass_eq D
  have key (i : ι ⊕ ι) (c) : pullbackClass (prod.map (𝟙 T) (tuplesDiagonal X (Sum.elim id id)))
      (pullbackClass (prod.map (𝟙 T) (entryPoint X i) ≫ σ) c) =
        pullbackClass (prod.map (𝟙 T) (entryPoint X (Sum.elim id id i)) ≫ σ) c := by
    rw [pullbackClass_pullbackClass, ← Category.assoc, Prestack.prod.map_map, Category.id_comp,
      tuplesDiagonal_comp_entryPoint]
  have e : pullbackClass (prod.map (𝟙 T) (tuplesDiagonal X (Sum.elim id id)))
      (valuesClass σ (Sum.elim v w)) = valuesClass σ (v * w) := by
    simp [valuesClass, Fintype.prod_sum_type, Finset.prod_mul_distrib, key]
  have h₁ := hD.mul_pullback hl (isDiscreteLeftFibration_tuplesDiagonal X _).leftFibrations
    (isPullback_prodMap_id T _).flip (valuesClass σ (Sum.elim v w))
  have h₂ := isColour_hoObj_iff.1 h
  rw [← e, mul_comm] at h₂
  refine ⟨hoObj d, isColour_hoObj_iff.2 ?_⟩
  rw [mul_comm]
  refine h₁.comp_iff.1 ?_
  rw [Prestack.prod.map_fst, Category.comp_id]
  exact h₂

omit [IsProper X.hom] in
/-- **Colours at independent points generate**: a localizing subcategory contains the colours of
products `v i * w i` if it contains the products of the colours of `v` with those of `w`. -/
theorem IsColour.prop_of_products [IsSmoothProjectiveCurve X.hom] [Nonempty ι]
    {v w : ι → SheafClasses B} {N : qcohHo.obj (op (tuplesDeRham X ι))}
    {E : StableHomotopy (isStableCategory_qcoh T)} (h : IsColour σ (v * w) N E)
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))) [𝒢.IsLocalizing.{u}]
    (h𝒢 : ∀ N₁ N₂ E₁ E₂, IsColour σ v N₁ (hoObj E₁) → IsColour σ w N₂ E₂ →
      𝒢 ((tensorClass (sheafClass E₁)).obj E₂)) : 𝒢 E := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨D, ξ, hξ⟩ := h.exists_elim
  obtain ⟨F, hF, hF'⟩ := exists_colourFunctor σ (Sum.elim v w)
  have := hF' 𝒢
  have hB : Function.Bijective (Sum.elim Sum.inl Sum.inr : ι ⊕ ι → ι ⊕ ι) :=
    Sum.elim_inl_inr (α := ι) (β := ι) ▸ Function.bijective_id
  have key : 𝒢 (F.obj D) := localizingClosure_exteriorProducts_tuplesDeRham hB D
    (𝒢.inverseImage F) ‹_› fun M ⟨N₁, N₂, _, _, hM⟩ => by
      obtain ⟨E₁, h₁⟩ := exists_isColour σ v N₁
      obtain ⟨E₂, h₂⟩ := exists_isColour σ w N₂
      obtain ⟨_, h₃⟩ := IsColour.tensor hB (v := Sum.elim v w) (E₁ := E₁.as.as) (E₂ := E₂.as.as)
        h₁ h₂ hM
      obtain ⟨_, h₄⟩ := hF M
      obtain ⟨i⟩ := nonempty_iso_of_isUniversalArrowTo (Iso.refl _) h₃ h₄
      exact 𝒢.prop_of_iso i (h𝒢 N₁ N₂ _ _ h₁ h₂)
  obtain ⟨_, h₄⟩ := hF D
  obtain ⟨i⟩ := nonempty_iso_of_isUniversalArrowTo (Iso.refl _) h₄ hξ
  exact 𝒢.prop_of_iso i key

end SatakeTheory.MainEquivalence

end
