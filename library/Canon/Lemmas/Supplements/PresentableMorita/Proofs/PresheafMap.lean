import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Lemmas.InfinityCat.BarExistence.ElementsMap
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.Supplements.PresentableMorita.Presentable
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.OppositeFunctor
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafMembers
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal

/-!
# Presheaves on the members of a family

The objects of the infinity-categories in a family map to the objects of their infinity-categories
of presheaves, over the family, also with opposite arrows.

## Main results

* `InfinityCat.IsFullyFaithful.op`, `InfinityCat.IsFullyFaithful.of_op`: a functor is fully faithful
  if and only if its opposite is.
* `Supplements.IsOpposite.exists_map_of_transformation`: the map between the elements of families
  of opposite infinity-categories.
* `Supplements.exists_presheafMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat

namespace InfinityCat

variable {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]

/-- The opposite of a fully faithful functor is fully faithful. -/
theorem IsFullyFaithful.op {f : A ⟶ B} (hf : IsFullyFaithful f) :
    IsFullyFaithful (SSet.opFunctor.map f) := by
  obtain ⟨g, hg, hge⟩ := exists_isEquivalence_lift hf
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  have := hge.op.2.1
  rw [← hg, Functor.map_comp]
  exact isFullyFaithful_comp_of_quasicategory hge.op.isFullyFaithful_mapSpace
    (LanglandsSpectral.isFullyFaithful_of_isFullInclusion
      (isFullInclusion_infinityCat_fullSubcomplex _).op)

/-- A functor is fully faithful if its opposite corresponds to a fully faithful functor. -/
theorem IsFullyFaithful.of_op {X Y : SSet.{u}} {f : X ⟶ Y} (hf : IsFullyFaithful f) {p : A.op ⟶ X}
    (hp : IsEquivalence p) {q : Y ⟶ B.op} (hq : IsEquivalence q) {θ : A ⟶ B}
    (h : AreNaturallyEquivalent (p ≫ f ≫ q) (SSet.opFunctor.map θ)) : IsFullyFaithful θ := by
  have hop (X : SSet.{u}) [Quasicategory X] : Quasicategory X.op := JoyalHorn.quasicategory_op
  have (X : SSet.{u}) [Quasicategory X] :
      Quasicategory ((SSet.opFunctor ⋙ SSet.opFunctor).obj X) := hop X.op
  have := hp.2.1
  have := hq.1
  have hθ := ((isFullyFaithful_comp_of_quasicategory hp.isFullyFaithful_mapSpace
    (isFullyFaithful_comp_of_quasicategory hf
      hq.isFullyFaithful_mapSpace)).of_areNaturallyEquivalent h).op
  let ε := SSet.opFunctorCompOpFunctorIso.{u}
  have hε : ε.inv.app A ≫ (SSet.opFunctor ⋙ SSet.opFunctor).map θ ≫ ε.hom.app B = θ :=
    (Iso.inv_comp_eq (ε.app A)).2 (ε.hom.naturality θ)
  rw [← hε]
  exact isFullyFaithful_comp_of_quasicategory (isEquivalence_of_isIso _).isFullyFaithful_mapSpace
    (isFullyFaithful_comp_of_quasicategory hθ (isEquivalence_of_isIso _).isFullyFaithful_mapSpace)

end InfinityCat

namespace Supplements

/-- If a functor `θ` corresponds to the opposite of `f` along equivalences, then its opposite
corresponds to `f`. -/
theorem exists_areNaturallyEquivalent_op {A B C D X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] {f : X ⟶ Y} {g : A ⟶ B} {a : A ⟶ X.op} {b : B ⟶ Y.op}
    (ha : InfinityCat.IsEquivalence a) (hb : InfinityCat.IsEquivalence b)
    (h : AreNaturallyEquivalent (g ≫ b) (a ≫ SSet.opFunctor.map f)) {i : A ⟶ C} {i' : B ⟶ D}
    (hi : InfinityCat.IsEquivalence i) (hi' : InfinityCat.IsEquivalence i') {θ : C ⟶ D}
    (h' : AreNaturallyEquivalent (i ≫ θ) (g ≫ i')) :
    ∃ (p : C.op ⟶ X) (q : Y ⟶ D.op), InfinityCat.IsEquivalence p ∧ InfinityCat.IsEquivalence q ∧
      AreNaturallyEquivalent (p ≫ f ≫ q) (SSet.opFunctor.map θ) := by
  obtain ⟨_, _, j, hij, hji⟩ := id hi
  obtain ⟨_, _, b', hbb', hb'b⟩ := id hb
  have hj : InfinityCat.IsEquivalence j := ⟨‹_›, ‹_›, i, hji.symm, hij.symm⟩
  have hb' : InfinityCat.IsEquivalence b' := ⟨‹_›, ‹_›, b, hb'b.symm, hbb'.symm⟩
  have := hi'.2.1
  have h₁ := (hji.symm.comp_right θ).trans (h'.comp_left j)
  have h₂ := (hbb'.comp_left g).trans (h.comp_right b')
  have h₃ := (h₁.trans ((h₂.comp_right i').comp_left j)).op
  have (X : SSet.{u}) [Quasicategory X] : Quasicategory X.op.op :=
    @JoyalHorn.quasicategory_op _ JoyalHorn.quasicategory_op
  let ε := SSet.opFunctorCompOpFunctorIso.{u}
  refine ⟨SSet.opFunctor.map (j ≫ a) ≫ ε.hom.app X, ε.inv.app Y ≫ SSet.opFunctor.map (b' ≫ i'),
    (hj.comp ha).op.comp (isEquivalence_of_isIso _), (isEquivalence_of_isIso _).comp
      (hb'.comp hi').op, ?_⟩
  refine (congrArg (AreNaturallyEquivalent · _) ?_).mp h₃
  have hε : SSet.opFunctor.map (SSet.opFunctor.map f) = ε.hom.app X ≫ f ≫ ε.inv.app Y :=
    (Iso.eq_comp_inv (ε.app Y)).2 (ε.hom.naturality f)
  simp only [Functor.map_comp, hε, Category.assoc]

/-- **The elements of opposite infinity-categories.** Let `H` be a transformation of families of
infinity-categories.  The elements of the opposites of the first family map to those of the second
one, and on fibres the map is the opposite of the component of `H`. -/
theorem IsOpposite.exists_map_of_transformation {T : CatInfty.{u} ⟶ CatInfty.{u}}
    (hT : IsOpposite T) {K : SSet.{u}} [Quasicategory K]
    {φ ψ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    (H : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ CatInfty.{u}) (h₀ : ι₀ ≫ H = φ)
    (h₁ : ι₁ ≫ H = ψ) :
    ∃ (θ : catElements (φ ≫ T) ⟶ catElements (ψ ≫ T))
      (hθ : θ ≫ catElements.proj _ = catElements.proj _),
      (∀ e, IsCoCartesianEdge (catElements.proj _) e →
        IsCoCartesianEdge (catElements.proj _) (θ.app _ e)) ∧
      ∀ k : K _⦋0⦌, ∃ (p : (fibre (catElements.proj (φ ≫ T)) k : SSet.{u}).op ⟶ _)
        (q : _ ⟶ (fibre (catElements.proj (ψ ≫ T)) k : SSet.{u}).op),
        InfinityCat.IsEquivalence p ∧ InfinityCat.IsEquivalence q ∧
          AreNaturallyEquivalent (p ≫ (CatInfty.functor (MapEdge.component H h₀ h₁ ⟨k⟩)).hom ≫ q)
            (SSet.opFunctor.map (fibreMap θ hθ k)) := by
  obtain ⟨θ, hθ, hc, h⟩ := InfinityCat.exists_map_of_transformation (H ≫ T)
    (congrArg (· ≫ T) h₀) (congrArg (· ≫ T) h₁)
  obtain ⟨ε, hε, hεT⟩ := hT.exists_functor
  refine ⟨θ, hθ, hc, fun k => ?_⟩
  have := (CatInfty.obj (φ.app _ ⟨k⟩)).property
  have := (CatInfty.obj (ψ.app _ ⟨k⟩)).property
  exact exists_areNaturallyEquivalent_op (hε _) (hε _) (hεT (MapEdge.component H h₀ h₁ ⟨k⟩))
    (isEquivalence_fibreInclusion _ k) (isEquivalence_fibreInclusion _ k) (h k)

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL) {T : CatInfty.{1} ⟶ CatInfty.{1}}

/-- **Presheaves on the members of a family.** The objects of the infinity-categories in a family
`a` map to those of their infinity-categories of presheaves. -/
theorem exists_presheafMap (hT : IsOpposite T) {K : SSet.{1}} [SSet.Quasicategory K]
    (a : K ⟶ CatInftyTimes.{0}) :
    ∃ (θ : catElements (SSet.uliftFunctor.{2, 1}.map a ≫
          CatInftyTimes.raise ≫ CatInftyTimes.product ≫ T) ⟶
        catElements (SSet.uliftFunctor.{2, 1}.map (a ≫ F.functor) ≫ S.categories ≫ T))
      (hθ : θ ≫ catElements.proj _ = catElements.proj _),
      (∀ e, IsCoCartesianEdge (catElements.proj _) e →
        IsCoCartesianEdge (catElements.proj _) (θ.app _ e)) ∧
      (∀ k, InfinityCat.IsFullyFaithful (fibreMap θ hθ k)) ∧
      ∀ k, CatInftyTimes.proj.app _ (a.app _ k) = NFin.pt 1 →
        IsFreeCocompletion.{0} (SSet.opFunctor.map (fibreMap θ hθ k)) := by
  let H := SSet.uliftFunctor.{2, 1}.map a ▷ Δ[1] ≫ F.yoneda ≫ CatInftyTimes.product
  have h₀ : ι₀ ≫ H =
      SSet.uliftFunctor.{2, 1}.map a ≫ CatInftyTimes.raise ≫ CatInftyTimes.product := by
    rw [ι₀_comp_assoc, reassoc_of% F.ι₀_yoneda]
  have h₁ : ι₁ ≫ H = SSet.uliftFunctor.{2, 1}.map (a ≫ F.functor) ≫ S.categories := by
    rw [ι₁_comp_assoc, reassoc_of% F.ι₁_yoneda]
    rfl
  obtain ⟨θ, hθ, hc, h⟩ := hT.exists_map_of_transformation H h₀ h₁
  have e (k : K _⦋0⦌) : Arrow.mk (CatInfty.functor (MapEdge.component H h₀ h₁ ⟨k⟩)).hom =
      Arrow.mk (F.yonedaMember (a.app _ k)).hom :=
    (CatInfty.mk_functor_hom _).trans ((congrArg (fun s => Arrow.mk (CatInfty.mapOf s).hom)
      (MapEdge.component_precomp_edge _ rfl rfl _ h₀ h₁ _)).trans (CatInfty.mk_functor_hom _).symm)
  have hK (φ : SSet.uliftFunctor.{2, 1}.obj K ⟶ CatInfty.{1}) (k : K _⦋0⦌) :
      Quasicategory (fibre (catElements.proj φ) k) := (isEquivalence_fibreInclusion φ k).2.1
  refine ⟨θ, hθ, hc, fun k => ?_, fun k hk => ?_⟩
  · obtain ⟨p, q, hp, hq, hpq⟩ := h k
    exact ((congrArg (fun a : Arrow SSet => InfinityCat.IsFullyFaithful a.hom) (e k)).mpr
      (F.isFullyFaithful_yonedaMember (a.app _ k))).of_op hp hq hpq
  · obtain ⟨p, q, hp, hq, hpq⟩ := h k
    exact ((congrArg (fun a : Arrow SSet => IsFreeCocompletion.{0} a.hom) (e k)).mpr
      (F.isFreeCocompletion_yonedaMember (a.app _ k) hk)).of_areNaturallyEquivalent hp hq hpq

end Supplements
