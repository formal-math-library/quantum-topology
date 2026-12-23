import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath
import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.Proofs.ClassicalInjections

/-!
# The classical points of a base change to an affine

Let the points over ordinary algebras of a map of prestacks be those of a morphism `Φ` of prestacks
in groupoids.  Those of its base change to the affine of a point `a` are the points `b` with a map
`a ⟶ Φ b`.  So the base change has cartesian injections as soon as these pairs have.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, Section 2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_dictionary_pullback`
* `SatakeTheory.CoarseFunctor.hasCartesianInjections_strictPullback_of_dictionary`
* `SatakeTheory.CoarseFunctor.exists_isStronglyInitial_imagePoint`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : Over (animatedAlgebras k : SSet.{u + 1})}
  {V S : Over (animatedAlgebras k : SSet.{u + 1})} {𝒳 𝒱 : ClassicalPrestack k}

/-- **The dictionary of a base change to an affine.**  Let the points of `π : V ⟶ B` over ordinary
algebras be those of a morphism `Φ` of prestacks in groupoids, and let `σ : S ⟶ B` be a left
fibration with an initial point over the image of `a`.  Then the points of the base change over
ordinary algebras are the points `b` with a map `a ⟶ Φ b`. -/
theorem exists_dictionary_pullback (Φ : 𝒱.toBasedCategory ⥤ᵇ 𝒳.toBasedCategory)
    (fB : 𝒳.animatedPoints ⟶ B) (fV : 𝒱.animatedPoints ⟶ V) (π : V ⟶ B) (σ : S ⟶ B)
    (hB : leftFibrations B.hom) (hV : leftFibrations V.hom) (hσ : leftFibrations σ.left)
    (hfB : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map 𝒳.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) B.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fB.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fB).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hfV : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map 𝒱.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) V.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fV.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fV).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (sq : fV.left ≫ π.left = ClassicalPrestack.pointsMap Φ ≫ fB.left)
    (a : 𝒳.obj) {s₀ : S.left _⦋0⦌} (hs₀ : IsStronglyInitial s₀)
    (hs : σ.left.app _ s₀ = imagePoint fB a) :
    ∃ G : (ClassicalPrestack.elementsPrestack 𝒱 (Φ.toFunctor ⋙
        coyoneda.obj (op a))).animatedPoints ⟶ Over.mk (pullback.fst π.left σ.left ≫ V.hom),
      ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
        (pullback.map (ClassicalPrestack.elementsPrestack 𝒱 (Φ.toFunctor ⋙
            coyoneda.obj (op a))).pointsProjection
          (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) (pullback.fst π.left σ.left ≫ V.hom)
          (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
          G.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w G).symm
          ((SSet.const_comp _ _).trans (Category.id_comp _).symm)) := by
  have := animatedAlgebras.quasicategory k
  have hσB : leftFibrations (σ.left ≫ B.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hB
  let F₀ : 𝒳.obj ⥤ Type u := coyoneda.obj (op a)
  let U := ClassicalPrestack.elementsPrestack 𝒳 F₀
  let W := ClassicalPrestack.elementsPrestack 𝒱 (Φ.toFunctor ⋙ F₀)
  let a₀ : U.obj := ⟨a, 𝟙 a⟩
  have ha₀ : IsInitial a₀ := IsInitial.ofUniqueHom
    (fun t => CategoryOfElements.homMk _ t t.2 (Category.id_comp _))
    fun _ m => CategoryOfElements.ext _ _ _ ((Category.id_comp _).symm.trans m.2)
  have hnerve : IsStronglyInitial (X := (nerve U.obj : SSet.{u + 1})) (ComposableArrows.mk₀ a₀) :=
    isStronglyInitial_of_isHomInitial ((isHomInitial_nerve_iff_isInitial _).2 ⟨ha₀⟩)
  -- the points under `a` are those of the affine
  obtain ⟨s, hs', hs₁⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial (b :=
      (ComposableArrows.mk₀ a₀ : (U.points : SSet.{u + 1}) _⦋0⦌)) hσ
    (ClassicalPrestack.pointsMap (ClassicalPrestack.elementsProj 𝒳 F₀) ≫ fB.left) hnerve s₀
    (hs.trans (congrArg (fB.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
  let sO : U.animatedPoints ⟶ S := Over.homMk s (by
    refine (congrArg (s ≫ ·) (Over.w σ).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ B.hom) hs').trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w fB)))
  -- the map from the points of `Φ` under `a`
  have hsq := (InfinityCat.isPullback_nerve_elementsBaseMap Φ.toFunctor F₀).flip
  have hG : (nerveMap (CategoryOfElements.π (Φ.toFunctor ⋙ F₀)) ≫ fV.left) ≫ π.left =
      (nerveMap (elementsBaseMap Φ.toFunctor F₀) ≫ s) ≫ σ.left := by
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs').trans ?_)).symm
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) sq.symm).trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fB.left) hsq.w).trans (Category.assoc _ _ _))
  let G : W.animatedPoints ⟶ Over.mk (pullback.fst π.left σ.left ≫ V.hom) :=
    Over.homMk (pullback.lift _ _ hG) (by
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w fV)))
  let pW : Over.mk W.pointsProjection ⟶ Over.mk 𝒱.pointsProjection :=
    Over.homMk (nerveMap (CategoryOfElements.π (Φ.toFunctor ⋙ F₀))) rfl
  let pU : Over.mk U.pointsProjection ⟶ Over.mk 𝒳.pointsProjection :=
    Over.homMk (nerveMap (CategoryOfElements.π F₀)) rfl
  let bW : Over.mk W.pointsProjection ⟶ Over.mk U.pointsProjection :=
    Over.homMk (nerveMap (elementsBaseMap Φ.toFunctor F₀)) (congrArg nerveMap
      (congrArg (CategoryOfElements.π (Φ.toFunctor ⋙ F₀) ⋙ ·) Φ.w))
  let bV : Over.mk 𝒱.pointsProjection ⟶ Over.mk 𝒳.pointsProjection :=
    Over.homMk (ClassicalPrestack.pointsMap Φ) (congrArg nerveMap Φ.w)
  let F : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (pullback.fst π.left σ.left ≫ V.hom)
  let pF : F ⟶ S := Over.homMk (pullback.snd π.left σ.left) (by
    refine (congrArg (_ ≫ ·) (Over.w σ).symm).trans ?_
    exact (pullback.condition_assoc _).symm.trans (congrArg (_ ≫ ·) (Over.w π)))
  let qF : F ⟶ V := Over.homMk (pullback.fst π.left σ.left) rfl
  exact ⟨G, fun R => isWeakEquivalence_fibre_of_isPullback (a := bW) (b := pW) (f := pU) (g := bV)
    (a' := pF) (b' := qF) (f' := σ) (g' := π)
    hsq (IsPullback.of_hasPullback π.left σ.left).flip U.leftFibrations_pointsProjection
    𝒱.leftFibrations_pointsProjection 𝒳.leftFibrations_pointsProjection (Over.w σ ▸ hσB) hV hB
    (ClassicalPrestack.leftFibrations_pointsMap_elementsProj 𝒳 F₀) hσ (Over.w G) (Over.w sO)
    (Over.w fV) (Over.w fB) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) hs'.symm sq.symm
    (nerveEquiv.symm R)
    (U.isWeakEquivalence_fibre_of_isInitial (Over.w σ ▸ hσB) sO ha₀ (hs₁ ▸ hs₀) R)
    (hfV R) (hfB R)⟩


end

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {V₀ V B S : Prestack k} {𝒳 𝒱 : ClassicalPrestack k}

/-- **Cartesian injections of a base change, from dictionaries.** -/
theorem hasCartesianInjections_strictPullback_of_dictionary {i : V₀ ⟶ V}
    (hi : InfinityCat.IsFullyFaithful (Hom.points i)) (v : V ⟶ B)
    (Φ : 𝒱.toBasedCategory ⥤ᵇ 𝒳.toBasedCategory)
    (fB : 𝒳.animatedPoints ⟶ B.obj) (fV : 𝒱.animatedPoints ⟶ V.obj)
    (hfB : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map 𝒳.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) B.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fB.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fB).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hfV : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map 𝒱.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) V.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fV.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fV).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hv : AreNaturallyEquivalentOver B.obj.hom (fV ≫ v.hom).left
      (ClassicalPrestack.pointsMap Φ ≫ fB.left))
    {σ : S ⟶ B} (hσ : leftFibrations (Hom.points σ)) (a : 𝒳.obj) {s₀ : S.points _⦋0⦌}
    (hs₀ : IsStronglyInitial s₀) (hs : (Hom.points σ).app _ s₀ = imagePoint fB a)
    (h : ∀ {b b' c : 𝒱.obj} (t : a ⟶ Φ.obj b) (t' : a ⟶ Φ.obj b') (m : b ⟶ c) (m' : b' ⟶ c)
      (β : 𝒱.p.obj b ⟶ 𝒱.p.obj b'), t ≫ Φ.map m = t' ≫ Φ.map m' → β ≫ 𝒱.p.map m' = 𝒱.p.map m →
        Function.Injective (𝒱.p.map m').hom →
          ∃ θ : b ⟶ b', 𝒱.p.map θ = β ∧ θ ≫ m' = m ∧ t ≫ Φ.map θ = t') :
    HasCartesianInjections (strictPullback (i ≫ v) σ hσ) := by
  have := animatedAlgebras.quasicategory k
  let π : pathReplacement v ⟶ B := pathReplacement.proj v
  obtain ⟨-, H, hH₀, hH₁, hH, -⟩ := CatTransfer.areNaturallyEquivalentOver_symm
    (leftFibrations.isCoCartesianFibration B.property) hv
  let x₁ : 𝒱.animatedPoints ⟶ B.obj := Over.homMk (ClassicalPrestack.pointsMap Φ ≫ fB.left) (by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w fB)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) (congrArg nerveMap Φ.w)))
  have hH' : H ≫ B.obj.hom = fst _ _ ≫ 𝒱.animatedPoints.hom := hH.trans
    (congrArg (fst _ _ ≫ ·) (Over.w x₁))
  let fZ : 𝒱.animatedPoints ⟶ (pathReplacement v).obj :=
    pathFibreProduct.ofPath x₁ fV H hH' (hH₀.trans (Category.comp_id _).symm) hH₁
  have sq : fZ.left ≫ π.hom.left = ClassicalPrestack.pointsMap Φ ≫ fB.left :=
    congrArg CommaMorphism.left (pathFibreProduct.ofPath_fst (f := 𝟙 B.obj) (g := v.hom) x₁ fV H
      hH' (hH₀.trans (Category.comp_id _).symm) hH₁)
  let t : (pathReplacement v).obj ⟶ V.obj := pathFibreProduct.snd (𝟙 B.obj) v.hom
  have ht : trivialFibrations t.left :=
    InfinityCat.pathFibreProduct.trivialFibrations_snd_id v.hom B.property
  have hZt : fZ ≫ t = fV := pathFibreProduct.ofPath_snd ..
  obtain ⟨G, hG⟩ := exists_dictionary_pullback Φ fB fZ π.hom σ.hom B.property
    (pathReplacement v).property hσ hfB (fun R => by
      let s := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R)
      have hts : HigherCat.IsWeakEquivalence (overFibreMap t s) := by
        refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
          (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
          (IsPullback.flip ?_ : IsPullback
            (pullback.fst (pathReplacement v).obj.hom (SSet.const (X := Δ[0]) s))
            (overFibreMap t s) t.left (pullback.fst V.obj.hom (SSet.const (X := Δ[0]) s))) ht)
        refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
          (IsPullback.of_hasPullback V.obj.hom _).flip
        rw [show overFibreMap t s ≫ pullback.snd _ _ = pullback.snd _ _ from
          (pullback.lift_snd _ _ _).trans (Category.comp_id _), Over.w t]
        exact (IsPullback.of_hasPullback (pathReplacement v).obj.hom _).flip
      refine HigherCat.IsWeakEquivalence.of_comp_right hts ?_
      refine (congrArg HigherCat.IsWeakEquivalence ?_).mp (hfV R)
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      refine (pullback.lift_fst _ _ _).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
      refine Eq.trans ?_ (congrArg (· ≫ t.left) (pullback.lift_fst _ _ _)).symm
      exact (congrArg (_ ≫ ·) (congrArg CommaMorphism.left hZt).symm).trans
        (Category.assoc _ _ _).symm) sq a hs₀ hs
  have hW : HasCartesianInjections (strictPullback π σ hσ) := by
    refine @hasCartesianInjections_of_dictionary _ _ (strictPullback π σ hσ) _ G hG ?_
    intro b b' c m m' β hβ hm'
    obtain ⟨θ, h₁, h₂, h₃⟩ := h b.2 b'.2 m.1 m'.1 β (m.2.trans m'.2.symm) hβ hm'
    exact ⟨CategoryOfElements.homMk _ _ θ h₃, h₁, CategoryOfElements.ext _ _ _ h₂⟩
  have := quasicategory_of_leftFibrations V₀.property
  have := quasicategory_of_leftFibrations V.property
  have := quasicategory_of_leftFibrations (pathReplacement v).property
  have hiv : InfinityCat.IsFullyFaithful (Hom.points (i ≫ pathReplacement.incl v)) :=
    isFullyFaithful_comp_of_quasicategory hi (InfinityCat.IsEquivalence.isFullyFaithful_mapSpace
      (isEquivalence_section_of_rlp ht (congrArg Hom.points (pathReplacement.incl_snd v))))
  have e : (i ≫ pathReplacement.incl v) ≫ π = i ≫ v := by
    rw [Category.assoc, pathReplacement.incl_proj]
  rw [← e]
  exact @HasCartesianInjections.strictPullback _ _ _ _ _ _ _ hiv _ _ _ hW

end

section

variable {k : Type u} [CommRing k] {Y : Prestack k} {P : ClassicalPrestack k}

/-- **The affine of a point over an ordinary algebra** has an initial point over the image of a
point of the prestack in groupoids. -/
theorem exists_isStronglyInitial_imagePoint (η : P.animatedPoints ⟶ Y.obj)
    (hη : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map P.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) Y.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        η.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w η).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (b : DiscretePoint Y.proj) :
    ∃ (A : P.obj) (s : (pointSlice Y b.pt).points _⦋0⦌), IsStronglyInitial s ∧
      (Hom.points (pointSlice.toBase Y b.pt)).app _ s = imagePoint η A ∧
        Nonempty (P.p.obj A ≅ b.R) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨A, e, he⟩ := exists_edge_discreteImage η hη b
  let Q := discreteImage η A
  obtain ⟨w, hw, -⟩ := DiscretePoint.exists_factor Y.property (x := Q) (y := b) (z := Q) e
    (Edge.id _) (φ := inv (DiscretePoint.hom (x := Q) (y := b) e))
    ((IsIso.hom_inv_id _).trans (DiscretePoint.hom_id Q).symm)
  obtain ⟨s, hs, hse⟩ := exists_slicePointEdge_eq w
  let σ := altSlice.forget (SSet.const b.pt : Δ[0] ⟶ Y.points)
  let S : DiscretePoint (σ ≫ Y.proj) :=
    ⟨s, P.p.obj A, (congrArg (Y.proj.app _) hs).trans (hom_app_imagePoint η A)⟩
  obtain ⟨ω⟩ := (HomInitial.isStronglyInitial_identity b.pt).nonempty_edge s
  have hω : IsIso (DiscretePoint.hom (x := DiscretePoint.identity b) (y := S) ω) := by
    rw [← DiscretePoint.hom_slicePointEdge b S ω, DiscretePoint.hom_eq_of_edge (x := b)
      (y := S.map σ rfl) ((congrArg (Y.proj.app _) hse).trans hw)]
    exact @IsIso.inv_isIso _ _ _ _ _ he
  refine ⟨A, s, DiscretePoint.isStronglyInitial (MorphismProperty.comp_mem
    leftHornInclusions.{u + 1}.rlp _ _ (altSlice.leftFibrations_forget _) Y.property)
    (x := DiscretePoint.identity b) (y := S) (HomInitial.isStronglyInitial_identity b.pt) ω, hs,
    ⟨asIso (DiscretePoint.hom (x := Q) (y := b) e)⟩⟩

end

end SatakeTheory.CoarseFunctor

end
