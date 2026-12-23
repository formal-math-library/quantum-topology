import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ClosedImmersionAdjointable
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.DerivedGeometry.IndProper.LineProjection
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange

/-!
# Maps to a prestack with a left adjointable diagonal

A map `q : Y ⟶ T` is its graph followed by the projection of `Y × T`.  The graph is a base change
of the diagonal of `T` and the projection one of the map from `Y` to the point, so `q` is
universally left adjointable when these two are.  The diagonal of the de Rham prestack of a
separated scheme of finite type is the de Rham map of a closed immersion.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversallyLeftAdjointable_of_diagonal`: maps to `T`.
* `SatakeTheory.CoarseFunctor.isUniversallyLeftAdjointable_diagonal_schemeDeRham`: the diagonal.
* `SatakeTheory.CoarseFunctor.isUniversallyLeftAdjointable_toSchemeDeRham`: maps to `X_dR`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack
open CategoryTheory.Limits (pullback)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {k : Type u} [CommRing k] {Y T : Prestack k} (q : Y ⟶ T)

/-- The product of a map with a prestack is a strict base change of the map. -/
theorem isPullback_points_map_id :
    IsPullback (Hom.points (prod.map q (𝟙 T))) (Hom.points (prod.fst Y T))
      (Hom.points (prod.fst T T)) (Hom.points q) := by
  refine IsPullback.of_right (h₁₂ := Hom.points (prod.snd T T)) (v₁₃ := T.proj) (h₂₂ := T.proj) ?_
    (congrArg (fun m : prod Y T ⟶ T => Hom.points m) (prod.map_fst _ _))
    (IsPullback.of_hasPullback T.proj T.proj).flip
  rw [show Hom.points (prod.map q (𝟙 T)) ≫ Hom.points (prod.snd T T) = Hom.points (prod.snd Y T)
    from congrArg (fun m : prod Y T ⟶ T => Hom.points m)
      ((prod.map_snd _ _).trans (Category.comp_id _)), Hom.points_proj]
  exact (IsPullback.of_hasPullback Y.proj T.proj).flip

/-- A map followed by the diagonal is the image of its graph. -/
theorem comp_diagonal : q ≫ prod.lift (𝟙 T) (𝟙 T) = prod.lift (𝟙 Y) q ≫ prod.map q (𝟙 T) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.map_fst, ← Category.assoc,
      prod.lift_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.map_snd, ← Category.assoc,
      prod.lift_snd, Category.comp_id]

/-- The graph of a map is a strict base change of the diagonal. -/
theorem isPullback_points_graph :
    IsPullback (Hom.points q) (Hom.points (prod.lift (𝟙 Y) q))
      (Hom.points (prod.lift (𝟙 T) (𝟙 T))) (Hom.points (prod.map q (𝟙 T))) := by
  refine IsPullback.of_bot ?_ (congrArg (fun m : Y ⟶ prod T T => Hom.points m) (comp_diagonal q))
    (isPullback_points_map_id q)
  rw [show Hom.points (prod.lift (𝟙 Y) q) ≫ Hom.points (prod.fst Y T) = 𝟙 _ from
      congrArg (fun m : Y ⟶ Y => Hom.points m) (prod.lift_fst _ _),
    show Hom.points (prod.lift (𝟙 T) (𝟙 T)) ≫ Hom.points (prod.fst T T) = 𝟙 _ from
      congrArg (fun m : T ⟶ T => Hom.points m) (prod.lift_fst _ _)]
  exact IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩

end

variable {k : Type u} [Field k] [CharZero k] {Y T : Prestack k}

/-- **Maps to a prestack whose diagonal is universally left adjointable** are so when their source
is over the point. -/
theorem isUniversallyLeftAdjointable_of_diagonal (q : Y ⟶ T)
    (hY : IsUniversallyLeftAdjointable (toPoint Y))
    (hT : IsUniversallyLeftAdjointable (prod.lift (𝟙 T) (𝟙 T)))
    (hd : leftFibrations (Hom.points (prod.lift (𝟙 T) (𝟙 T)))) :
    IsUniversallyLeftAdjointable q := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have h₁ : IsUniversallyLeftAdjointable (prod.lift (𝟙 Y) q) :=
    hT.of_isPullback (a := q) (g := prod.map q (𝟙 T)) hd (isPullback_points_graph q)
  have h₂ : IsUniversallyLeftAdjointable (prod.snd Y T) :=
    hY.of_isPullback (a := prod.fst Y T) (g := toPoint T) Y.property
      (IsPullback.of_hasPullback Y.proj T.proj)
  rw [← prod.lift_snd (𝟙 Y) q]
  exact IsUniversallyLeftAdjointable.comp (fun A t => h₁.isLeftAdjointableAt_field _) h₂

/-- **The diagonal of the de Rham prestack of a separated scheme of finite type** is universally
left adjointable. -/
theorem isUniversallyLeftAdjointable_diagonal_schemeDeRham
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (hX : IsSeparatedFiniteType X) :
    IsUniversallyLeftAdjointable (prod.lift (𝟙 ((schemeDeRham k).obj X)) (𝟙 _)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _⟩ := hX
  let E := Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))
  let P := Over.mk (pullback.fst X.hom X.hom ≫ X.hom)
  let t : X ⟶ E := Over.homMk X.hom
  let p₁ : P ⟶ X := Over.homMk (pullback.fst X.hom X.hom)
  let p₂ : P ⟶ X := Over.homMk (pullback.snd X.hom X.hom) Limits.pullback.condition.symm
  let d : X ⟶ P := Over.homMk (Limits.pullback.diagonal X.hom) (by simp [P])
  have hd₁ : d ≫ p₁ = 𝟙 X := by ext1; simp [d, p₁]
  have hd₂ : d ≫ p₂ = 𝟙 X := by ext1; simp [d, p₂]
  let T := (schemeDeRham k).obj X
  have sq : IsPullback p₁ p₂ t t := IsPullback.of_map (Over.forget _)
    (Over.OverMorphism.ext Limits.pullback.condition) (IsPullback.of_hasPullback X.hom X.hom)
  have : IsIso ((schemeDeRham k).obj E).proj := isIso_proj_schemeDeRham_final
  have h : IsPullback (Hom.points ((schemeDeRham k).map p₁)) (Hom.points ((schemeDeRham k).map p₂))
      T.proj T.proj :=
    (isPullback_functorDeRham (Scheme.isPullback_schemePoints sq)).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso ((schemeDeRham k).obj E).proj)
      (by simp) (by simp) ((Hom.points_proj _).trans (Category.id_comp _).symm)
      ((Hom.points_proj _).trans (Category.id_comp _).symm)
  have hP : IsPullback (Hom.points (prod.fst T T)) (Hom.points (prod.snd T T)) T.proj T.proj :=
    IsPullback.of_hasPullback _ _
  let e := hP.isoIsPullback _ _ h
  have he : e.hom ≫ ((schemeDeRham k).obj P).proj = (prod T T).proj := by
    rw [← Hom.points_proj ((schemeDeRham k).map p₁), ← Category.assoc, hP.isoIsPullback_hom_fst,
      Hom.points_proj]
  let b : prod T T ⟶ (schemeDeRham k).obj P := ObjectProperty.homMk (Over.homMk e.hom he)
  have hb : IsPointwiseEquivalence b :=
    have : IsIso (Hom.points b) := e.isIso_hom
    isPointwiseEquivalence_of_rlp (MorphismProperty.rlp_of_isIso _ _)
  have : IsClosedImmersion d.left :=
    inferInstanceAs (IsClosedImmersion (Limits.pullback.diagonal X.hom))
  refine (ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion d
    ⟨inferInstanceAs (IsSeparated (pullback.fst X.hom X.hom ≫ X.hom)),
      inferInstanceAs (LocallyOfFiniteType (pullback.fst X.hom X.hom ≫ X.hom)),
      inferInstanceAs (QuasiCompact (pullback.fst X.hom X.hom ≫ X.hom))⟩).of_square
        (isPointwiseEquivalence_id _) hb ?_
  have key : ∀ {p : P ⟶ X} {r : prod T T ⟶ T}, d ≫ p = 𝟙 X → prod.lift (𝟙 T) (𝟙 T) ≫ r = 𝟙 T →
      e.hom ≫ Hom.points ((schemeDeRham k).map p) = Hom.points r →
      Hom.points (𝟙 T ≫ (schemeDeRham k).map d) ≫ Hom.points ((schemeDeRham k).map p) =
        Hom.points (prod.lift (𝟙 T) (𝟙 T) ≫ b) ≫ Hom.points ((schemeDeRham k).map p) := by
    intro p r hp hr h
    refine (congrArg (fun m : T ⟶ T => Hom.points m) (?_ : (𝟙 T ≫ (schemeDeRham k).map d) ≫
      (schemeDeRham k).map p = prod.lift (𝟙 T) (𝟙 T) ≫ r)).trans
        ((congrArg (Hom.points (prod.lift (𝟙 T) (𝟙 T)) ≫ ·) h).symm.trans
          (Category.assoc _ _ _).symm)
    rw [Category.id_comp, ← Functor.map_comp, hp, CategoryTheory.Functor.map_id, hr]
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.hom_ext
    (key hd₁ (prod.lift_fst _ _) (hP.isoIsPullback_hom_fst _ _ _))
    (key hd₂ (prod.lift_snd _ _) (hP.isoIsPullback_hom_snd _ _ _))))

/-- **Maps to the de Rham prestack of a separated scheme of finite type** are universally left
adjointable when their source is over the point. -/
theorem isUniversallyLeftAdjointable_toSchemeDeRham
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (hX : IsSeparatedFiniteType X)
    (q : Y ⟶ (schemeDeRham k).obj X) (hY : IsUniversallyLeftAdjointable (toPoint Y)) :
    IsUniversallyLeftAdjointable q := by
  let T := (schemeDeRham k).obj X
  have hT : IsDiscreteLeftFibration (Limits.pullback.fst T.proj T.proj) :=
    (isDiscreteLeftFibration_functorDeRham _).pullback_fst T.proj
  exact isUniversallyLeftAdjointable_of_diagonal q hY
    (isUniversallyLeftAdjointable_diagonal_schemeDeRham hX)
    (hT.leftFibrations_of_comp (congrArg (fun m : T ⟶ T => Hom.points m) (prod.lift_fst _ _))
      (MorphismProperty.rlp_of_isIso _ (𝟙 T.points)))

end SatakeTheory.CoarseFunctor
