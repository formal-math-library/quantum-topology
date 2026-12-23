import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.FibreProduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.CartesianPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.DirectImages

/-!
# Points of products and subschemes

Products and fibre products of schemes are those of their points.  The points of a subscheme over
reduced algebras are those with image in it, also in a prestack over the scheme.

## Main results

* `SatakeTheory.Transforms.isCartesian_schemeMap`, `SatakeTheory.Transforms.isProduct_schemeMap`
* `SatakeTheory.Transforms.IsCartesian.mem_range_iff`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open AlgebraicGeometry (Spec Scheme IsImmersion algSpec)
open DerivedGeometry.ClosedSupport (pointRange)

namespace LanglandsTheory.Kashiwara

/-- Cut-out loci depend on the points over reduced algebras alone. -/
theorem CutOut.congr {k : Type u} [CommRing k] {W : ClassicalPrestack k} {S S' O O' : Set W.obj}
    (h : CutOut W S O) (hS : ∀ b, IsReduced (W.p.obj b) → (b ∈ S ↔ b ∈ S'))
    (hO : ∀ b, IsReduced (W.p.obj b) → (b ∈ O ↔ b ∈ O')) : CutOut W S' O' := fun a ha =>
  (h a ha).imp fun _ hT b φ hb => ⟨(hS b hb).symm.trans (hT b φ hb).1,
    (hO b hb).symm.trans (hT b φ hb).2⟩

end LanglandsTheory.Kashiwara

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {X Y Γ D : Over (Spec (.of k))}

theorem schemeMap_comp {Z : Over (Spec (.of k))} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (schemeMap φ).comp (schemeMap ψ) = schemeMap (φ ≫ ψ) := by
  simp only [schemeMap, Functor.map_comp]
  rfl

variable (X) in
theorem schemeMap_id : schemeMap (𝟙 X) = BasedFunctor.id _ := rfl

/-- **Points of fibre products of schemes.** -/
theorem isCartesian_schemeMap {P Q : Over (Spec (.of k))} {p : X ⟶ Y} {j : P ⟶ Y} {a : Q ⟶ P}
    {b : Q ⟶ X} (h : IsPullback a b j p) :
    IsCartesian (schemeMap a) (schemeMap b) (schemeMap j) (schemeMap p) :=
  InfinityCat.isPullback_nerveMap_elements fun R => Prestack.isPullback_schemePoints_app h R

/-- The points of the base are the algebras. -/
theorem isIso_pointsProjection_base :
    IsIso (schemePoints (Over.mk (𝟙 (Spec (.of k))))).pointsProjection := by
  let F := (Scheme.schemePoints (.of k)).obj (Over.mk (𝟙 (Spec (.of k))))
  have h (R) : Subsingleton (F.obj R) := ⟨Over.mkIdTerminal.hom_ext⟩
  let J : CommAlgCat.{u} k ⥤ F.Elements :=
    { obj := fun R => ⟨R, Over.mkIdTerminal.from _⟩
      map := fun f => CategoryOfElements.homMk _ _ f ((h _).elim _ _) }
  have hJ : CategoryOfElements.π F ⋙ J = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (fun x => Sigma.ext rfl (heq_of_eq ((h _).elim _ _))) ?_
    rintro ⟨R, x⟩ ⟨S, y⟩ f
    obtain rfl : x = Over.mkIdTerminal.from _ := (h _).elim _ _
    obtain rfl : y = Over.mkIdTerminal.from _ := (h _).elim _ _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact ⟨nerveMap J, show nerveMap (CategoryOfElements.π F ⋙ J) = _ from hJ ▸ rfl, rfl⟩

/-- **Points of products of schemes.** -/
theorem isProduct_schemeMap {Z : Over (Spec (.of k))} {p : Z ⟶ X} {q : Z ⟶ Y}
    (h : IsPullback p.left q.left X.hom Y.hom) : IsProduct (schemeMap p) (schemeMap q) := by
  let T := Over.mk (𝟙 (Spec (.of k)))
  have h' : IsPullback p q (Over.homMk X.hom : X ⟶ T) (Over.homMk Y.hom : Y ⟶ T) :=
    .of_map (Over.forget _) (Over.mkIdTerminal.hom_ext _ _) h
  have := isIso_pointsProjection_base (k := k)
  exact IsPullback.of_iso (isCartesian_schemeMap h') (.refl _) (.refl _) (.refl _)
    (asIso (schemePoints T).pointsProjection) rfl rfl
    ((pointsMap_pointsProjection _).trans (Category.id_comp _).symm)
    ((pointsMap_pointsProjection _).trans (Category.id_comp _).symm)

/-- The points of an immersed subscheme over reduced algebras. -/
theorem mem_range_schemeMap_iff (i : Γ ⟶ D) [IsImmersion i.left] {z : (schemePoints D).obj}
    (hz : IsReduced ((schemePoints D).p.obj z)) :
    z ∈ Set.range (schemeMap i).obj ↔ pointRange z ⊆ Set.range i.left := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨b, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨(b.2 : _ ⟶ Γ).left x, rfl⟩
  · have : AlgebraicGeometry.IsReduced ((algSpec (.of k)).rightOp.obj z.1).unop.left :=
      have : IsReduced z.1 := hz
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of z.1)))
    obtain ⟨y, hy⟩ := AlgebraicGeometry.exists_lift_over_of_range_subset i z.2 h
    exact ⟨⟨z.1, y⟩, Sigma.ext rfl (heq_of_eq hy)⟩

/-- **The points over an immersed subscheme** over reduced algebras. -/
theorem IsCartesian.mem_range_iff {E E' : ClassicalPrestack k}
    {t : E.toBasedCategory ⥤ᵇ (schemePoints D).toBasedCategory}
    {t' : E'.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory} {i : Γ ⟶ D} [IsImmersion i.left]
    {f : E'.toBasedCategory ⥤ᵇ E.toBasedCategory} (h : IsCartesian f t' t (schemeMap i)) (b : E.obj)
    (hb : IsReduced (E.p.obj b)) :
    b ∈ Set.range f.obj ↔ b ∈ pointsLandingIn t (Set.range i.left) := by
  have hb' : IsReduced ((schemePoints D).p.obj (t.obj b)) := by
    rw [show (schemePoints D).p.obj (t.obj b) = E.p.obj b from Functor.congr_obj t.w b]
    exact hb
  rw [h.range_obj, Set.mem_preimage, mem_range_schemeMap_iff i hb']
  rfl

end SatakeTheory.Transforms
