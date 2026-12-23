import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasMembers
import Canon.Lemmas.DerivedGeometry.Postnikov.MemberLocality
import Canon.Lemmas.LanglandsSpectral.LS.Chart.ConnectedAlong
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.PointsIndex

/-!
# Families of diagrams of algebras over a category

A functor from `L` to diagrams of dg algebras of shape `J` gives a family of diagrams of animated
algebras over the nerve of `L`, whose members are the resolved diagrams. Natural maps bijective on
homology give invertible transformations of families, and locality of a left fibration along the
members of a family of cones is locality along the family.

## Main definitions and results

* `LanglandsSpectral.familyPoints`, `LanglandsSpectral.resolvedFamily`: the families.
* `LanglandsSpectral.injectiveAlong_iff_of_isHomologyBijective`,
  `LanglandsSpectral.connectedAlong_iff_of_isHomologyBijective`: invariance.
* `LanglandsSpectral.isWeakEquivalence_precomp_shapeIncl`: descent along a family of cones.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat SatakeTheory.RankOne.InfinityCat DerivedGeometry
open SSet (leftFibrations ι₀ ι₁)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [CommRing k] {J J' : Type} [SmallCategory J] [SmallCategory J']
  {L L' : Type (u + 1)} [Category.{u + 1} L] [Category.{u + 1} L']

/-- The family of animated algebras of semifree algebras depending on a shape and a parameter. -/
def familyPoints (F : AsSmall.{u + 1} J ⥤ L ⥤ (semifreeAlgebras k).Obj) :
    nerve (AsSmall.{u + 1} J) ⊗ nerve L ⟶ animatedAlgebras k :=
  CoherentNerve.nerveFamily F ≫ toAnimated k

variable [Algebra ℚ k]

/-- The resolved values of a family of diagrams, by shape and parameter. -/
abbrev resolvedValues (F : L ⥤ (J ⥤ CommDGAlgCat.{u} k)) :
    AsSmall.{u + 1} J ⥤ L ⥤ (semifreeAlgebras k).Obj :=
  AsSmall.down ⋙ F.flip ⋙ (Functor.whiskeringRight _ _ _).obj (resolveFunctor (k := k))

/-- A family of diagrams of algebras as a family of diagrams of animated algebras. -/
def resolvedFamily (F : L ⥤ (J ⥤ CommDGAlgCat.{u} k)) :
    nerve (AsSmall.{u + 1} J) ⊗ nerve L ⟶ animatedAlgebras k :=
  familyPoints (resolvedValues F)

/-- A member of the family is the resolved diagram. -/
theorem resolvedFamily_at (F : L ⥤ (J ⥤ CommDGAlgCat.{u} k)) (l : L) :
    lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ l : (nerve L) _⦋0⦌)) ≫ resolvedFamily F =
      resolvedDiagram (F.obj l) := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ toAnimated k) (CoherentNerve.nerveFamily_at _ l)).trans ?_)
  rfl

/-- Reindexing the parameters of a family. -/
theorem whiskerLeft_resolvedFamily (H : L' ⥤ L) (F : L ⥤ (J ⥤ CommDGAlgCat.{u} k)) :
    (nerve (AsSmall.{u + 1} J) ◁ nerveMap H) ≫ resolvedFamily F = resolvedFamily (H ⋙ F) :=
  rfl

/-- Reindexing the shape of a family. -/
theorem whiskerRight_resolvedFamily (G : J' ⥤ J) (F : L ⥤ (J ⥤ CommDGAlgCat.{u} k)) :
    (nerveMap (AsSmall.down ⋙ G ⋙ AsSmall.up : AsSmall.{u + 1} J' ⥤ AsSmall.{u + 1} J) ▷ nerve L) ≫
        resolvedFamily F =
      resolvedFamily (F ⋙ (Functor.whiskeringLeft _ _ _).obj G) :=
  rfl

variable {W : Over (animatedAlgebras k : SSet.{u + 1})}

omit [Algebra ℚ k] in
/-- A natural map with invertible edges is an invertible transformation of families. -/
theorem exists_transformation_familyPoints
    {F F' : AsSmall.{u + 1} J ⥤ L ⥤ (semifreeAlgebras k).Obj} (η : F ⟶ F')
    (hη : ∀ a l, InfinityCat.IsInvertibleEdge
      (((nerve.edgeMk ((η.app a).app l)).map (CoherentNerve.ofNerve _)).map (toAnimated k))) :
    ∃ H : (nerve (AsSmall.{u + 1} J) ⊗ nerve L) ⊗ Δ[1] ⟶ animatedAlgebras k,
      IsInvertibleTransformation H ∧ ι₀ ≫ H = familyPoints F ∧ ι₁ ≫ H = familyPoints F' := by
  let w : nerve (AsSmall.{u + 1} (semifreeAlgebras k).Obj) ⟶ animatedAlgebras k :=
    (nerveAsSmallDownIso (semifreeAlgebras k).Obj).hom ≫
      CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k
  let α := Functor.whiskerRight (Functor.uncurry.map η)
    (AsSmall.up : (semifreeAlgebras k).Obj ⥤ AsSmall.{u + 1} (semifreeAlgebras k).Obj)
  let H := ((InfinityCat.nerveProdIso (AsSmall.{u + 1} J) L).inv ▷ Δ[1]) ≫ nerveHomotopy α ≫ w
  refine ⟨H, fun x => ?_, ?_, ?_⟩
  · obtain ⟨⟨a, l⟩, e⟩ : ∃ al : AsSmall.{u + 1} J × L,
        (InfinityCat.nerveProdIso (AsSmall.{u + 1} J) L).inv.app _ x = nerveEquiv.symm al :=
      ⟨_, (nerveEquiv.symm_apply_apply _).symm⟩
    refine InfinityCat.isInvertibleEdge_of_edge_eq (Eq.symm ?_) (hη a l)
    simp only [SSet.Edge.mk'_edge]
    have h : lift (SSet.const x) (𝟙 Δ[1]) ≫
        ((InfinityCat.nerveProdIso (AsSmall.{u + 1} J) L).inv ▷ Δ[1]) =
          lift (SSet.const (nerveEquiv.symm (a, l))) (𝟙 Δ[1]) := by
      rw [← e]
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    change SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ _ ≫ _) = _
    rw [reassoc_of% h]
    refine ((InfinityCat.component_comp _ _ _).trans
      (congrArg (w.app _) (InfinityCat.component_nerveHomotopy α (a, l)))).trans ?_
    refine congrArg ((toAnimated k).app _)
      (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _) ?_)
    refine ComposableArrows.ext₁ rfl rfl ?_
    change (AsSmall.down : AsSmall.{u + 1} (semifreeAlgebras k).Obj ⥤ _).map
        (AsSmall.up.map ((η.app a).app l)) = 𝟙 _ ≫ (η.app a).app l ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl
  · rw [← Category.assoc, ← Category.assoc]
    have h : (ι₀ : nerve (AsSmall.{u + 1} J) ⊗ nerve L ⟶ _) ≫
        ((InfinityCat.nerveProdIso (AsSmall.{u + 1} J) L).inv ▷ Δ[1]) =
          (InfinityCat.nerveProdIso (AsSmall.{u + 1} J) L).inv ≫ ι₀ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [h, Category.assoc, Category.assoc, ι₀_nerveHomotopy_assoc]
    rfl
  · rw [← Category.assoc, ← Category.assoc]
    have h : (ι₁ : nerve (AsSmall.{u + 1} J) ⊗ nerve L ⟶ _) ≫
        ((InfinityCat.nerveProdIso (AsSmall.{u + 1} J) L).inv ▷ Δ[1]) =
          (InfinityCat.nerveProdIso (AsSmall.{u + 1} J) L).inv ≫ ι₁ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [h, Category.assoc, Category.assoc, ι₁_nerveHomotopy_assoc]
    rfl

/-- A natural map bijective on homology is an invertible transformation of resolved families. -/
theorem exists_transformation_resolvedFamily {F F' : L ⥤ (J ⥤ CommDGAlgCat.{u} k)}
    (η : F ⟶ F') (hF : ∀ l j, ∀ n < 0, ((F.obj l).obj j).obj.deg n = ⊥)
    (hF' : ∀ l j, ∀ n < 0, ((F'.obj l).obj j).obj.deg n = ⊥)
    (hη : ∀ l j, IsHomologyBijective ((η.app l).app j)) :
    ∃ H : (nerve (AsSmall.{u + 1} J) ⊗ nerve L) ⊗ Δ[1] ⟶ animatedAlgebras k,
      IsInvertibleTransformation H ∧ ι₀ ≫ H = resolvedFamily F ∧ ι₁ ≫ H = resolvedFamily F' := by
  let η' : resolvedValues F ⟶ resolvedValues F' :=
    Functor.whiskerLeft AsSmall.down (Functor.whiskerRight ((flipFunctor _ _ _).map η)
      ((Functor.whiskeringRight _ _ _).obj (resolveFunctor (k := k))))
  refine exists_transformation_familyPoints η' fun a l => ?_
  exact isInvertibleEdge_resolutionEdge (hF l _) (hF' l _) (hη l _)

section Invariance

variable (hW : leftFibrations W.hom) {Y : SSet.{u + 1}}
  (i : Y ⟶ nerve (AsSmall.{u + 1} J) ⊗ nerve L) {F F' : L ⥤ (J ⥤ CommDGAlgCat.{u} k)}
  (η : F ⟶ F') (hF : ∀ l j, ∀ n < 0, ((F.obj l).obj j).obj.deg n = ⊥)
  (hF' : ∀ l j, ∀ n < 0, ((F'.obj l).obj j).obj.deg n = ⊥)
  (hη : ∀ l j, IsHomologyBijective ((η.app l).app j))

include hW η hF hF' hη

/-- **Injectivity on components is invariant under natural maps bijective on homology.** -/
theorem injectiveAlong_iff_of_isHomologyBijective :
    InjectiveAlong W i (resolvedFamily F) ↔ InjectiveAlong W i (resolvedFamily F') := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨H, hH, h₀, h₁⟩ := exists_transformation_resolvedFamily η hF hF' hη
  exact injectiveAlong_iff_of_transformation hW i H hH h₀ h₁

/-- **Connected fibres are invariant under natural maps bijective on homology.** -/
theorem connectedAlong_iff_of_isHomologyBijective [Mono i] :
    ConnectedAlong W i (resolvedFamily F) ↔ ConnectedAlong W i (resolvedFamily F') := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨H, hH, h₀, h₁⟩ := exists_transformation_resolvedFamily η hF hF' hη
  exact connectedAlong_iff_of_transformation hW i H hH h₀ h₁

end Invariance

/-- **Descent along a family of cones.** -/
theorem isWeakEquivalence_precomp_shapeIncl (hW : leftFibrations W.hom)
    (F : L ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k))
    {Ψ : nerve (AsSmall.{u + 1} J) ⊗ nerve L ⟶ animatedAlgebras k}
    (hΨ : (nerveMap (shapeIncl.{u} J) ▷ nerve L) ≫ resolvedFamily F = Ψ)
    (h : ∀ l, SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
      Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (F.obj l)) ⟶
        Over.mk (resolvedDiagram (F.obj l))) W) :
    HigherCat.IsWeakEquivalence
      (mapOver.precomp (nerveMap (shapeIncl.{u} J) ▷ nerve L) hΨ W.hom) := by
  have := DerivedGeometry.mono_nerveMap_shapeIncl.{u} J
  refine isWeakEquivalence_precomp_whiskerRight hW _ _ hΨ fun x => ?_
  obtain ⟨l, rfl⟩ := ComposableArrows.mk₀_surjective x
  exact (LeftLocalization.isLocalAlong_homMk_iff_of_eq _ (resolvedFamily_at F l) W).2 (h l)

end SatakeTheory.RankOne.LanglandsSpectral

end
