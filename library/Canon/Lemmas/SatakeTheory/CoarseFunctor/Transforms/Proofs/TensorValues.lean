import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SlicePush
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs

/-!
# Universal transformations of crystals on homotopy categories

Let `η` be a transformation of functors to an `∞`-category of crystals that is universal to pullback
at every object, out of the tensor product of a crystal with the pullback of a functor `M`.  On
homotopy categories its target is the direct image of this tensor product, with the action of an
algebra that acts on a value of `M` by maps of the source.

## Main results

* `SatakeTheory.Transforms.Crystals.isPushed_of_isUniversalArrow`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh underlyingPullback)
open InfinityCat.Operators

noncomputable section

namespace SatakeTheory.Transforms.Crystals

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {K : SSet.{u + 1}}
  (hK : IsStableCategory K)

/-- Pointwise tensor products with a constant crystal, on homotopy categories. -/
theorem nonempty_tensorLeft_iso {A : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    {M P : K ⟶ (QCoh W.deRham : SSet.{u + 1})} {x pr t}
    (h : IsPointwiseTensorOf (Prestack.qcohProj W.deRham) ![SSet.const A, M] x pr P t) :
    Nonempty ((StableHomotopy.map hK (isStableCategory_qcoh _) M ⋙ ofStable W) ⋙
        tensorLeft ((ofStable W).obj (hoObj A)) ≅
      StableHomotopy.map hK (isStableCategory_qcoh _) P ⋙ ofStable W) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨T, hT⟩ := exists_tensorProduct (sheafTensor W.deRham)
  have : IsSymmetricMonoidal (Prestack.qcohProj W.deRham) :=
    (sheafTensor W.deRham).isSymmetricMonoidal
  obtain ⟨x', r', t', h'⟩ := exists_isPointwiseTensorOf_pair hT
    (areNaturallyEquivalent_refl (lift (SSet.const A : K ⟶ _) M ≫ T))
  have e : AreNaturallyEquivalent (M ≫ lift (𝟙 _) (SSet.const A) ≫ T) P := by
    refine AreNaturallyEquivalent.trans ?_ (h'.areNaturallyEquivalent h fun i =>
      areNaturallyEquivalent_refl _)
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
    exact areNaturallyEquivalent_tensor_comm hT _ _
  obtain ⟨i⟩ := nonempty_tensorRight_iso (C := sheafTensor W.deRham) hT A
  obtain ⟨j⟩ := StableHomotopy.nonempty_iso (hC := hK) (hD := isStableCategory_qcoh W.deRham) e
  exact ⟨Functor.isoWhiskerLeft _ (BraidedCategory.tensorLeftIsoTensorRight _) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ j) _⟩

variable {V U : ClassicalPrestack k}

/-- **Universal transformations**, on homotopy categories. -/
theorem exists_natTrans_pull {f : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {P : K ⟶ (QCoh W.deRham : SSet.{u + 1})} {Q : K ⟶ (QCoh V.deRham : SSet.{u + 1})}
    {η : K ⊗ Δ[1] ⟶ (QCoh W.deRham : SSet.{u + 1})} (η₀ : ι₀ ≫ η = P)
    (η₁ : ι₁ ≫ η = Q ≫ underlyingPullback (deRhamMap f))
    (hη : ∀ v : K _⦋0⦌, IsUniversalArrow (underlyingPullback (deRhamMap f)) (d := Q.app _ v)
      (MapEdge.component η η₀ η₁ v)) :
    ∃ θ : StableHomotopy.map hK (isStableCategory_qcoh W.deRham) P ⋙ ofStable W ⟶
        (StableHomotopy.map hK (isStableCategory_qcoh V.deRham) Q ⋙ ofStable V) ⋙ pull f,
      ∀ F, (pull f).IsUniversalArrowTo (θ.app F) := by
  have := fun W : Prestack k => (isStableCategory_qcoh W).quasicategory
  let τ : StableHomotopy.map hK (isStableCategory_qcoh W.deRham) P ⟶
      StableHomotopy.map hK (isStableCategory_qcoh V.deRham) Q ⋙
        Prestack.sheafPullback (deRhamMap f) :=
    HomotopyAction.homotopyNatTrans η η₀ η₁ ≫ eqToHom (StableHomotopy.map_comp _ _)
  have hτ (F) : (Prestack.sheafPullback (deRhamMap f)).IsUniversalArrowTo (τ.app F) := by
    have h : τ.app F = SSet.Truncated.HomotopyCategory.homMk
        (MapEdge.component η η₀ η₁ F.as.as).toTruncated :=
      (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (Category.comp_id _)
    rw [h]
    exact fun V => (hη F.as.as).bijective_homMk V.as.as
  exact ⟨Functor.whiskerRight τ (ofStable W) ≫
    Functor.whiskerLeft (StableHomotopy.map hK (isStableCategory_qcoh V.deRham) Q) (pullIso f).inv,
    fun F => (isUniversalArrowTo_colourPullback_iff _ _).2 (hτ F)⟩

variable {A : Type u} [CommRing A] [Algebra k A]

/-- **Values of universal transformations out of tensor products** are direct images, with the
action of an algebra. -/
theorem isPushed_of_isUniversalArrow {f : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {s : W.toBasedCategory ⥤ᵇ U.toBasedCategory} {B : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    {M : K ⟶ (QCoh U.deRham : SSet.{u + 1})} {P : K ⟶ (QCoh W.deRham : SSet.{u + 1})} {x pr t}
    (h : IsPointwiseTensorOf (Prestack.qcohProj W.deRham)
      ![SSet.const B, M ≫ underlyingPullback (deRhamMap s)] x pr P t)
    {D : SSet.{u + 1}} (hD : IsStableCategory D) {N : K ⟶ D}
    {j : D ⟶ (QCoh V.deRham : SSet.{u + 1})}
    {η : K ⊗ Δ[1] ⟶ (QCoh W.deRham : SSet.{u + 1})} (η₀ : ι₀ ≫ η = P)
    (η₁ : ι₁ ≫ η = (N ≫ j) ≫ underlyingPullback (deRhamMap f))
    (hη : ∀ v : K _⦋0⦌, IsUniversalArrow (underlyingPullback (deRhamMap f)) (d := (N ≫ j).app _ v)
      (MapEdge.component η η₀ η₁ v)) {F : StableHomotopy hK}
    (α : A →ₐ[k] End ((StableHomotopy.map hK (isStableCategory_qcoh U.deRham) M).obj F))
    (β : A →ₐ[k] End ((StableHomotopy.map hD (isStableCategory_qcoh V.deRham) j).obj
      ((StableHomotopy.map hK hD N).obj F)))
    (hαβ : ∀ a, ∃ g : F ⟶ F, (StableHomotopy.map _ _ M).map g = α a ∧
      (StableHomotopy.map _ _ j).map ((StableHomotopy.map _ _ N).map g) = β a) :
    IsPushed f (tensorAction ((ofStable W).obj (hoObj B))
        (mapAction (pull s) (mapAction (ofStable _) α))) (mapAction (ofStable _) β) := by
  obtain ⟨i⟩ := nonempty_tensorLeft_iso hK h
  obtain ⟨θ, hθ⟩ := exists_natTrans_pull hK η₀ η₁ hη
  let e : ((StableHomotopy.map hK (isStableCategory_qcoh U.deRham) M ⋙ ofStable U) ⋙ pull s) ⋙
      tensorLeft ((ofStable W).obj (hoObj B)) ≅
        StableHomotopy.map hK (isStableCategory_qcoh W.deRham) P ⋙ ofStable W :=
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pullIso s) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        (eqToIso (StableHomotopy.map_comp _ _).symm) _) _ ≪≫ i
  refine ⟨e.hom.app F ≫ θ.app F, (Functor.IsUniversalArrowTo.precomp_iff _ _).2 (hθ F),
    fun a => ?_⟩
  obtain ⟨g, hg, hg'⟩ := hαβ a
  have h := (e.hom ≫ θ).naturality g
  have hN : (StableHomotopy.map hK (isStableCategory_qcoh _) (N ≫ j)).map g = β a :=
    ((Functor.congr_hom (StableHomotopy.map_comp (hD := hD) N j) g).trans
      ((Category.id_comp _).trans (Category.comp_id _))).trans hg'
  change (tensorLeft _).map ((pull s).map ((ofStable U).map (α a))) ≫ _ =
    _ ≫ (pull f).map ((ofStable V).map (β a))
  rw [← hg, ← hN]
  exact h

end SatakeTheory.Transforms.Crystals

end
