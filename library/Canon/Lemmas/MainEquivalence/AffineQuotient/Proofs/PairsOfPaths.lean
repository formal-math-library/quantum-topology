import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralTranslates

/-!
# Pairs of points with a path between their images

The pairs of points of `X` and `U` with a path between their images in `V` are the base change of
the paths of `V` along the map of pairs.

## Main results

* `MainEquivalence.exists_isPullback_fibreProduct`: the base change.
* `MainEquivalence.isInducedClassifyingMap_prodMap`: the map of pairs of classifying stacks of a
  homomorphism.
-/

noncomputable section

universe u

open CategoryTheory Limits SSet DerivedGeometry FDComod SatakeTheory SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack
open scoped TensorProduct

namespace MainEquivalence

/-- **Pairs of points with a path between their images** are the base change of paths. -/
theorem exists_isPullback_fibreProduct {k : Type u} [CommRing k] {X U V : Prestack k} (f : X ⟶ V)
    (g : U ⟶ V) : ∃ p : fibreProduct f g ⟶ fibreProduct (𝟙 V) (𝟙 V), IsPullback (Hom.points p)
      (Hom.points (prod.lift (fibreProduct.fst f g) (fibreProduct.snd f g)))
      (Hom.points (prod.lift (fibreProduct.fst (𝟙 V) (𝟙 V)) (fibreProduct.snd (𝟙 V) (𝟙 V))))
      (Hom.points (prod.map f g)) := by
  let E := VerticalPath.ends V.obj.hom
  let I := InfinityCat.imagesOfPair f.hom g.hom
  let I₁ := InfinityCat.imagesOfPair (𝟙 V : V ⟶ V).hom (𝟙 V : V ⟶ V).hom
  have h₁ : I₁ = 𝟙 _ := pullback.hom_ext (by simp [I₁, InfinityCat.imagesOfPair])
    (by simp [I₁, InfinityCat.imagesOfPair])
  let q : pullback I E ⟶ pullback I₁ E := pullback.lift (pullback.fst I E ≫ I) (pullback.snd I E)
    (by rw [h₁, Category.comp_id, pullback.condition])
  have hq : IsPullback q (pullback.fst I E) (pullback.fst I₁ E) I := by
    have h₂ : I ≫ I₁ = I := by rw [h₁, Category.comp_id]
    have h₃ : q ≫ pullback.snd I₁ E = pullback.snd I E := pullback.lift_snd _ _ _
    exact .of_right ((congrArg₂ (fun a b => IsPullback a (pullback.fst I E) E b) h₃ h₂).mpr
      (IsPullback.of_hasPullback I E).flip) (pullback.lift_fst _ _ _)
        (IsPullback.of_hasPullback I₁ E).flip
  have h {X U : Prestack k} (f : X ⟶ V) (g : U ⟶ V) :
      Hom.points (prod.lift (fibreProduct.fst f g) (fibreProduct.snd f g)) =
        pullback.fst (InfinityCat.imagesOfPair f.hom g.hom) E :=
    pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have h' : Hom.points (prod.map f g) = I :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
      ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
  refine ⟨ObjectProperty.homMk (Over.homMk q ?_), ?_⟩
  · refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (pullback.fst I E ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans ?_)))
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w f.hom))
  · rw [h, h, h']
    exact hq

variable {k H C : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing C] [HopfAlgebra k C]
  {φ : C →ₐc[k] H} {BG L : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηL : classifyingPoints k C ⟶ L.obj} {V : BG ⟶ L}

/-- The first inclusion is natural. -/
theorem map_includeLeft (φ : C →ₐc[k] H) (x : C) :
    Bialgebra.TensorProduct.map φ φ (includeLeftBialgHom k C C x) =
      includeLeftBialgHom k H H (φ x) :=
  congrArg (φ x ⊗ₜ[k] ·) (map_one φ)

/-- The second inclusion is natural. -/
theorem map_includeRight (φ : C →ₐc[k] H) (x : C) :
    Bialgebra.TensorProduct.map φ φ (includeRightBialgHom k C C x) =
      includeRightBialgHom k H H (φ x) :=
  congrArg (· ⊗ₜ[k] φ x) (map_one φ)

/-- **The map of pairs of classifying stacks** of a homomorphism is induced by its square. -/
theorem isInducedClassifyingMap_prodMap (hV : IsInducedClassifyingMap φ η ηL V) :
    IsInducedClassifyingMap (Bialgebra.TensorProduct.map φ φ) (productClassifyingMap η η)
      (productClassifyingMap ηL ηL) (prod.map V V) := by
  have e₁ : (Bialgebra.TensorProduct.map φ φ).comp (includeLeftBialgHom k C C) =
      (includeLeftBialgHom k H H).comp φ := BialgHom.ext (map_includeLeft φ)
  have e₂ : (Bialgebra.TensorProduct.map φ φ).comp (includeRightBialgHom k C C) =
      (includeRightBialgHom k H H).comp φ := BialgHom.ext (map_includeRight φ)
  have key {f : prod BG BG ⟶ BG} {i : H →ₐc[k] H ⊗[k] H}
      (e : (productClassifyingMap η η).left ≫ Hom.points f =
        (classifyingPointsMap i).left ≫ η.left) :
      IsInducedClassifyingMap i (productClassifyingMap η η) η f := by
    have := SSet.leftFibrations.innerFibration BG.property
    exact (congrArg (InfinityCat.AreNaturallyEquivalentOver BG.proj · _) e).mpr
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _)
  exact isInducedClassifyingMap_lift
    (e₁ ▸ Tori.isInducedClassifyingMap_comp (key (pullback.lift_fst _ _ _)) hV)
    (e₂ ▸ Tori.isInducedClassifyingMap_comp (key (pullback.lift_snd _ _ _)) hV)

end MainEquivalence

end
