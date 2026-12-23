import Canon.Lemmas.MainEquivalence.Centre.Proofs.AffineUnions
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedElements

/-!
# Crystals do not see torsors under affine spaces

Let a map of prestacks be surjective on points, and let its product with itself be the product of
its source with a prestack that sheaves do not see. Then pullback of sheaves along the map is fully
faithful, as full faithfulness may be checked at the affine points of the target, which lift to the
source. For instance this holds for crystals on the elements of a functor of sets that is a torsor
under an affine space.

## Main results

* `SatakeTheory.MainEquivalence.full_and_faithful_sheafPullback_of_selfProduct`: the criterion.
* `SatakeTheory.MainEquivalence.full_and_faithful_sheafPullback_elementsProj`: torsors.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry DerivedGeometry SSet Simplicial
open DerivedGeometry.Prestack hiding deRham deRhamMap
open LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Affine points lift along a left fibration that is surjective on points. -/
theorem exists_lift_pathReplacement {k : Type u} [CommRing k] {X Y : Prestack k} {p : X ⟶ Y}
    (hp : SSet.leftFibrations (Hom.points p))
    (hs : ∀ y : Y.points _⦋0⦌, ∃ x, (Hom.points p).app _ x = y)
    {A : (animatedAlgebras k) _⦋0⦌} (t : Spec A ⟶ Y) :
    ∃ s : pathReplacement t ⟶ X, s ≫ p = pathReplacement.proj t := by
  have := animatedAlgebras.quasicategory k
  let y := (Hom.points (pathReplacement.incl t)).app _ (Spec.identityPoint A)
  have hy : InfinityCat.IsStronglyInitial y := by
    refine (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration
      (φ := Hom.points (fibreProduct.snd (𝟙 Y) t))
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id t.hom Y.property) _).1 ?_
    exact (congrArg (fun m : Spec A ⟶ Spec A => InfinityCat.IsStronglyInitial
      ((Hom.points m).app (op ⦋0⦌) (Spec.identityPoint A))) (pathReplacement.incl_snd t)).mpr
        (InfinityCat.HomInitial.isStronglyInitial_identity A)
  obtain ⟨x, hx⟩ := hs ((Hom.points (pathReplacement.proj t)).app _ y)
  obtain ⟨f, hf, -⟩ := hp.exists_map_of_isStronglyInitial (Hom.points (pathReplacement.proj t))
    hy x hx
  have hf' : f ≫ X.proj = (pathReplacement t).proj := by
    rw [← Hom.points_proj p, reassoc_of% hf, Hom.points_proj]
  exact ⟨ObjectProperty.homMk (Over.homMk f hf'), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext hf)⟩

/-- A strict product over a prestack is the product with it. -/
theorem isIso_lift_of_isPullback {k : Type u} [CommRing k] {P Γ D : Prestack k} {τ : D ⟶ P}
    {γ : D ⟶ Γ} (h : IsPullback (Hom.points τ) (Hom.points γ) P.proj Γ.proj) :
    IsIso (prod.lift τ γ) := by
  let c := prod.lift τ γ
  have hc : Hom.points c = h.isoPullback.hom :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans h.isoPullback_hom_fst.symm)
      ((pullback.lift_snd _ _ _).trans h.isoPullback_hom_snd.symm)
  have : IsIso ((Over.forget _).map c.hom) := (congrArg IsIso hc).mpr h.isoPullback.isIso_hom
  have : IsIso c.hom := isIso_of_reflects_iso c.hom (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map c) := this
  exact isIso_of_fully_faithful (ObjectProperty.ι _) c

/-- **Pullback along a map that becomes a product with a contractible prestack** over its source
is fully faithful, if points lift. -/
theorem full_and_faithful_sheafPullback_of_selfProduct {k : Type u} [Field k] [CharZero k]
    {X Y Z Γ : Prestack k} {p : X ⟶ Y} (hp : SSet.leftFibrations (Hom.points p))
    (hs : ∀ y : Y.points _⦋0⦌, ∃ x, (Hom.points p).app _ x = y) {a b : Z ⟶ X} {c : Z ⟶ Γ}
    (h : IsPullback (Hom.points a) (Hom.points b) (Hom.points p) (Hom.points p))
    (h' : IsPullback (Hom.points a) (Hom.points c) X.proj Γ.proj)
    [(sheafPullback (toPoint Γ)).Full] [(sheafPullback (toPoint Γ)).Faithful] :
    (sheafPullback p).Full ∧ (sheafPullback p).Faithful := by
  refine full_and_faithful_sheafPullback_of_forall_spec p fun A t => ?_
  obtain ⟨s, hs⟩ := exists_lift_pathReplacement hp hs t
  let τ := fibreProduct.toPathReplacement p t
  have h₁ := isPullback_points_toPathReplacement p t
  rw [← hs] at h₁
  have h₂ : Hom.points (s ≫ p) = Hom.points s ≫ Hom.points p := rfl
  rw [h₂] at h₁
  obtain ⟨m, hm, hm'⟩ : ∃ m : (fibreProduct p t).points ⟶ Z.points,
      m ≫ Hom.points a = Hom.points τ ≫ Hom.points s ∧
        m ≫ Hom.points b = Hom.points (fibreProduct.fst p t) :=
    ⟨_, h.lift_fst _ _ ((Category.assoc _ _ _).trans h₁.w), h.lift_snd _ _ _⟩
  rw [← hm'] at h₁
  have h₃ := (h₁.of_bot hm.symm h).flip.paste_horiz h'.flip
  rw [Hom.points_proj] at h₃
  let γ : fibreProduct p t ⟶ Γ := ObjectProperty.homMk (Over.homMk (m ≫ Hom.points c)
    (h₃.w.trans (Hom.points_proj τ)))
  have := isIso_lift_of_isPullback (τ := τ) (γ := γ) h₃.flip
  rw [← show prod.lift τ γ ≫ prod.fst _ _ = fibreProduct.toPathReplacement p t from
    prod.lift_fst _ _]
  exact full_and_faithful_sheafPullback_comp _
    (full_and_faithful_sheafPullback_prodFst (pathReplacement t) Γ)

/-- **Affine spaces are contractible** for crystals. -/
theorem full_and_faithful_sheafPullback_toPoint_mvPolynomial (k : Type u) [Field k] [CharZero k]
    (n : ℕ) :
    (sheafPullback (toPoint ((functorDeRham k).obj
      (coyoneda.obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))))))).Full ∧
    (sheafPullback (toPoint ((functorDeRham k).obj
      (coyoneda.obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))))))).Faithful := by
  let D := deRhamSpec k
  let A := CommAlgCat.of k (MvPolynomial (Fin n) k)
  have (R : CommAlgCat.{u} k) : Unique (((Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))).obj R) :=
    have : Unique (CommAlgCat.of k k ⟶ R) :=
      ⟨⟨CommAlgCat.ofHom (Algebra.ofId k R)⟩, fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)⟩
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).homEquiv.symm.trans (opEquiv _ _)).unique
  let t := toPoint (D.obj (op (CommAlgCat.of k k)))
  have : IsIso ((Over.forget _).map t.hom) := isIso_proj_functorDeRham_of_unique _
  have : IsIso t.hom := isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map t) := inferInstanceAs (IsIso t.hom)
  have : IsIso t := isIso_of_reflects_iso _ (ObjectProperty.ι _)
  have := isEquivalence_sheafPullback_of_isIso t
  obtain ⟨_, _⟩ := full_and_faithful_algHomPullback_mvPolynomial k n
  have h : (sheafPullback (toPoint (D.obj (op A)))).Full ∧
      (sheafPullback (toPoint (D.obj (op A)))).Faithful := by
    rw [show toPoint (D.obj (op A)) =
      D.map (CommAlgCat.ofHom (Algebra.ofId k (MvPolynomial (Fin n) k))).op ≫ t from
        hom_ext_point _ _, sheafPullback_comp]
    exact ⟨inferInstance, inferInstance⟩
  rw [show toPoint ((functorDeRham k).obj (coyoneda.obj (op A))) =
    (functorDeRham k).map (coyonedaIsoSchemePoints A).hom ≫ toPoint _ from hom_ext_point _ _]
  exact full_and_faithful_sheafPullback_comp _ h

section Elements

open DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k] {Q : ClassicalPrestack k} {A : Q.obj ⥤ Type u}

/-- **Pullback of crystals to a torsor under an affine space** is fully faithful. -/
theorem full_and_faithful_sheafPullback_elementsProj (hA : ∀ a, Nonempty (A.obj a)) {n : ℕ}
    (η : (elementsPrestack Q A).p ⋙ coyoneda.obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))) ≅
      CategoryOfElements.π A ⋙ A) :
    (sheafPullback (deRhamMap (elementsProj Q A))).Full ∧
      (sheafPullback (deRhamMap (elementsProj Q A))).Faithful := by
  let Φ := coyoneda.obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k)))
  let E := elementsPrestack Q A
  let b : (elementsPrestack E (E.p ⋙ Φ)).toBasedCategory ⥤ᵇ E.toBasedCategory :=
    { toFunctor := CategoryOfElements.map η.hom ⋙
        InfinityCat.elementsBaseMap (CategoryOfElements.π A) A
      w := rfl }
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_toPoint_mvPolynomial k n
  have h : IsPullback (pointsMap (elementsProj E (E.p ⋙ Φ))) (pointsMap b)
      (pointsMap (elementsProj Q A)) (pointsMap (elementsProj Q A)) :=
    (isPullback_nerveMap_elementsMap η).flip
  refine full_and_faithful_sheafPullback_of_selfProduct (Γ := (functorDeRham k).obj Φ)
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj Q A)) (fun y => ?_)
    (isPullback_points_deRhamMap h ?_)
    (isPullback_points_deRhamMap_toPoint (X := E) (P := ofFunctor Φ)
      (t := elementsProj E (E.p ⋙ Φ)) (a := elementsPoint E Φ)
      (InfinityCat.isPullback_nerve_elementsBaseMap E.p Φ))
  · let a : ComposableArrows Q.obj 0 := (ClassicalPrestack.deRhamPoints Q).app _ y
    obtain ⟨s⟩ := hA (a.obj 0)
    have hE := (isPullback_deRhamPoints (elementsProj Q A)).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
    obtain ⟨x, -, hx⟩ := Types.exists_of_isPullback hE
      (ComposableArrows.mk₀ (C := E.obj) ⟨a.obj 0, s⟩) y (ComposableArrows.ext₀ rfl)
    exact ⟨x, hx⟩
  · have e : ((elementsProj E (E.p ⋙ Φ)).comp (elementsProj Q A)).toFunctor =
        (b.comp (elementsProj Q A)).toFunctor := rfl
    exact (LanglandsTheory.Hecke.deRhamMap_comp _ _).symm.trans
      ((deRhamMap_congr e).trans (LanglandsTheory.Hecke.deRhamMap_comp _ _))

end Elements

end SatakeTheory.MainEquivalence

end
