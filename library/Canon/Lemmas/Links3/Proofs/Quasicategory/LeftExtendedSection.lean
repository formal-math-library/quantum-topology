/-
Left extended sections are pointwise left Kan extensions.
-/
import Canon.Lemmas.Links3.Proofs.Quasicategory.PointwiseExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Pointwise

/-!
# Left extended sections

Let `s` be a section over the nerve of `D` of a diagram `F` on `I`, for a functor `G : D ⥤ I`.
At an object `c` of `I` it gives a map from the nerve of the comma category of `G` over `c` to the
value of `F`: each value of `s` is pushed forward to `c`.  The section is left extended along
`j : D₀ ⥤ D` when each of these maps is the pointwise left Kan extension of its restriction to the
comma category of `j ⋙ G` over `c`.

## Main definitions

* `Published3.Links.LeftExtendedSection.valuesAt`: the map of a section at an object.

## Main results

* `Published3.Links.LeftExtendedSection.isLeftExtended_iff`: the criterion.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open SSet (IsColimitCylinder ι₁)
open CartesianMonoidalCategory (fst)
open Canon (NerveSection nerveCylinder)
open Canon.NerveSection (commaProj commaToConst atObject pushforwardNerve)
open InfinityFoundations (IsPointwiseLeftKanExtension)

universe u

noncomputable section

namespace Published3.Links.LeftExtendedSection

variable {I D D₀ : Type} [SmallCategory I] [SmallCategory D] [SmallCategory D₀] {G : D ⥤ I}
  {F : I ⥤ SSet.{u}}

section Values

variable (s : NerveSection (nerveMap G) F) (c : I)

/-- The values of a section at the objects with an arrow to `c`, pushed forward to `c`. -/
def valuesAt : SSet.uliftFunctor.{u, 0}.obj (nerve (CostructuredArrow G c)) ⟶ F.obj c :=
  pushforwardNerve (G := CostructuredArrow.proj G c ⋙ G)
    (s.pullback (nerveMap (CostructuredArrow.proj G c)))
    { app := fun x => x.hom
      naturality := fun _ _ f => (CostructuredArrow.w f).trans (Category.comp_id _).symm }

/-- The value at an object with an arrow to `c`. -/
theorem valuesAt_vertex (x : CostructuredArrow G c) :
    (valuesAt s c).app _ (NerveSlice.vertex.{u} x) =
      (F.map x.hom).app _ (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ x.left)) :=
  rfl

/-- The map of a section at an object, restricted along a functor to the comma category. -/
theorem nerveMap_valuesAt {T : Type} [SmallCategory T] (Q : T ⥤ CostructuredArrow G c) {P : T ⥤ D}
    (hP : Q ⋙ CostructuredArrow.proj G c = P) (β : P ⋙ G ⟶ (Functor.const T).obj c)
    (hβ : ∀ t, HEq (β.app t) (Q.obj t).hom) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap Q) ≫ valuesAt s c =
      pushforwardNerve (G := P ⋙ G) (s.pullback (nerveMap P)) β := by
  subst hP
  refine SSet.hom_ext fun m => ?_
  refine ConcreteCategory.hom_ext _ _ fun w => ?_
  exact congrArg (fun q => (F.map q).app m _) (eq_of_heq (hβ w.down.right)).symm

end Values

variable (j : D₀ ⥤ D) (s : NerveSection (nerveMap G) F)

/-- The arrows of the prism of a comma category to an object under the image of its end. -/
def toValue {d : D} {c : I} (h : G.obj d ⟶ c) :
    commaProj j d ⋙ G ⟶ (Functor.const _).obj c where
  app w := G.map ((commaToConst j d).app w) ≫ h
  naturality w w' f := by
    refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.comp_id _).symm
    exact congrArg (· ≫ h) ((G.map_comp _ _).symm.trans
      (congrArg G.map (((commaToConst j d).naturality f).trans (Category.comp_id _))))

/-- At the end of the prism the arrow is the given one. -/
theorem toValue_one {d : D} {c : I} (h : G.obj d ⟶ c) (x : CostructuredArrow j d) :
    HEq ((toValue j h).app (1, x)) h :=
  heq_of_eq ((congrArg (· ≫ h) (G.map_id d)).trans (Category.id_comp h))

/-- A section is left extended exactly when the prism of each comma category, pushed forward along
each arrow out of the image of its end, is a colimit cocone. -/
theorem isLeftExtended_iff_isColimitCylinder : s.IsLeftExtended j ↔
    ∀ (d : D) (c : I) (h : G.obj d ⟶ c), IsColimitCylinder
      (nerveCylinder _ ≫ atObject j d (s.pullback (nerveMap (commaProj j d))) ≫ F.map h)
      ((F.map h).app _ (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d))) := by
  refine ⟨fun hs d c h => ?_, s.isLeftExtended_of_atObject⟩
  obtain ⟨H, hH, hc⟩ := hs d c h (toValue j h) (toValue_one j h)
  exact ⟨_, H, hH.trans (congrArg (nerveCylinder _ ≫ ·)
    (Canon.NerveSection.pushforwardNerve_eq_atObject _ h (toValue j h) (toValue_one j h))), hc⟩

/-- The prism of the comma category over an object with an arrow to `c`, without these arrows. -/
theorem commaProj_pre {c : I} (x : CostructuredArrow G c) :
    ((𝟭 (Fin 2)).prod (CostructuredArrow.preEquivalence.inverse j x) ⋙
        commaProj (CostructuredArrow.pre j G c) x) ⋙ CostructuredArrow.proj G c =
      commaProj j x.left := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, y⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, y⟩ ⟨i', y'⟩ ⟨h, f⟩
    match i, i' with
    | 0, 0 => exact HEq.rfl
    | 0, 1 => exact HEq.rfl
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact HEq.rfl

/-- The prism of the comma category over an object with an arrow to `c`, in the value at `c`. -/
theorem whiskerRight_valuesAt {c : I} (x : CostructuredArrow G c) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap (CostructuredArrow.preEquivalence.inverse j x)) ▷ Δ[1] ≫
        nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map
          (nerveMap (commaProj (CostructuredArrow.pre j G c) x)) ≫ valuesAt s c =
      nerveCylinder _ ≫ atObject j x.left (s.pullback (nerveMap (commaProj j x.left))) ≫
        F.map x.hom := by
  have h := nerveMap_valuesAt s c _ (commaProj_pre j x) (toValue j x.hom) <| by
    rintro ⟨i, y⟩
    match i with
    | 0 => rfl
    | 1 => exact toValue_one j x.hom y
  exact congrArg (nerveCylinder _ ≫ ·) (h.trans
    (Canon.NerveSection.pushforwardNerve_eq_atObject _ x.hom (toValue j x.hom)
      (toValue_one j x.hom)))

/-- The prism of a comma category ends at its object. -/
theorem ι₁_valuesAt {c : I} (x : CostructuredArrow G c) :
    ι₁ ≫ nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map
        (nerveMap (commaProj (CostructuredArrow.pre j G c) x)) ≫ valuesAt s c =
      SSet.const ((valuesAt s c).app _ (NerveSlice.vertex.{u} x)) := by
  rw [← Category.assoc (nerveCylinder _), ← NerveSlice.toOverVertex_toConst, Category.assoc,
    SSet.ι₁_comp_assoc, reassoc_of% (SSet.overVertex.toConst (NerveSlice.vertex.{u} x)).h₁,
    SSet.const_comp, SSet.comp_const]

/-- **Left extended sections.** A section is left extended along `j` exactly when its map at each
object is the pointwise left Kan extension of the restriction to the comma category of `j`. -/
theorem isLeftExtended_iff [∀ c, SSet.Quasicategory (F.obj c)] : s.IsLeftExtended j ↔
    ∀ c : I, IsPointwiseLeftKanExtension
      (SSet.uliftFunctor.{u, 0}.map (nerveMap (CostructuredArrow.pre j G c)))
      (SSet.uliftFunctor.{u, 0}.map (nerveMap (CostructuredArrow.pre j G c)) ≫ valuesAt s c)
      (valuesAt s c)
      (fst _ _ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (CostructuredArrow.pre j G c)) ≫
        valuesAt s c) := by
  have key : ∀ (c : I) (x : CostructuredArrow G c),
      IsColimitCylinder (nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map
        (nerveMap (commaProj (CostructuredArrow.pre j G c) x)) ≫ valuesAt s c)
          ((valuesAt s c).app _ (NerveSlice.vertex.{u} x)) ↔
        IsColimitCylinder (nerveCylinder _ ≫
          atObject j x.left (s.pullback (nerveMap (commaProj j x.left))) ≫ F.map x.hom)
            ((F.map x.hom).app _ (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ x.left))) :=
    fun c x => by
      have : (CostructuredArrow.preEquivalence.inverse j x).IsEquivalence :=
        (CostructuredArrow.preEquivalence j x).isEquivalence_inverse
      rw [← whiskerRight_valuesAt]
      exact (Canon.RelativeExtension.isColimitCylinder_nerveMap_iff _
        (fun l => Canon.isWeakEquivalence_nerve_structuredArrow_of_isEquivalence _ l)
          (ι₁_valuesAt j s x)).symm
  rw [isLeftExtended_iff_isColimitCylinder]
  refine ⟨fun h c => ?_, fun h d c f => ?_⟩
  · exact (PointwiseExtension.isPointwiseLeftKanExtension_nerve_iff _ _).2
      fun x => (key c x).2 (h x.left c x.hom)
  · exact (key c (CostructuredArrow.mk f)).1
      ((PointwiseExtension.isPointwiseLeftKanExtension_nerve_iff _ _).1 (h c) _)

end Published3.Links.LeftExtendedSection

end
