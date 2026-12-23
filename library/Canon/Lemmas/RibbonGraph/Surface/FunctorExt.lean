/-
Functors out of a skein category are determined by their values on the objects and on the
diagrams, and an embedding of oriented surfaces induces exactly one linear functor of skein
categories, after Cooke, Excision of skein categories and factorisation homology, Remark 1.6.
-/
import Canon.RibbonGraph.Surface.Induced
import Canon.Lemmas.RibbonGraph.Surface.FigureEq
import Canon.Lemmas.RibbonGraph.Surface.MapRelations

/-!
# Functors out of a skein category

The morphisms of a skein category are linear combinations of composites of diagrams. So two
functors out of it that are additive, commute with multiples and agree on the objects and on
the morphisms of diagrams are equal (`RibbonGraphB.SkeinCat.functor_ext`).

For an orientation-preserving embedding `f` of surfaces that sends `U` into `V`, the images of
diagrams under `f × id` keep the relations of the skein category. Hence there is exactly one
functor from the skein category of `U` to that of `V` which is additive, commutes with
multiples, and sends every boundary and every diagram to its image
(`RibbonGraphB.SkeinCat.existsUnique_functor_of_embedding`). In the terms of
`RibbonGraphB.SkeinCat.IsInduced`, where an image of a diagram is any diagram that draws the
image of its figure, this is `RibbonGraphB.SkeinCat.existsUnique_isInduced`.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N]

/-- Two functors out of the skein category that are additive, commute with multiples, and agree
on the objects and on the morphisms of diagrams are equal. -/
theorem functor_ext {U : Opens M} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟]
    {G G' : SkeinCat k θ U ⥤ 𝒟}
    (hadd : ∀ {P Q : SkeinCat k θ U} (f g : P ⟶ Q), G.map (f + g) = G.map f + G.map g)
    (hsmul : ∀ {P Q : SkeinCat k θ U} (a : k) (f : P ⟶ Q), G.map (a • f) = a • G.map f)
    (hadd' : ∀ {P Q : SkeinCat k θ U} (f g : P ⟶ Q), G'.map (f + g) = G'.map f + G'.map g)
    (hsmul' : ∀ {P Q : SkeinCat k θ U} (a : k) (f : P ⟶ Q), G'.map (a • f) = a • G'.map f)
    (hobj : ∀ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, G.obj (obj k θ X) = G'.obj (obj k θ X))
    (hmap : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
      HEq (G.map (homMk k θ T)) (G'.map (homMk k θ T))) : G = G' := by
  have hobj' : ∀ P : SkeinCat k θ U, G.obj P = G'.obj P := by
    intro P
    obtain ⟨X, rfl⟩ := (obj_bijective k θ).2 P
    exact hobj X
  have hz : ∀ {P Q : SkeinCat k θ U}, G.map (0 : P ⟶ Q) = 0 := by
    intro P Q
    simpa using hsmul (0 : k) (0 : P ⟶ Q)
  have hz' : ∀ {P Q : SkeinCat k θ U}, G'.map (0 : P ⟶ Q) = 0 := by
    intro P Q
    simpa using hsmul' (0 : k) (0 : P ⟶ Q)
  refine CategoryTheory.Functor.ext hobj' fun P Q f => ?_
  induction f using hom_induction with
  | id P => simp
  | comp_homMk g T ih =>
    rw [Functor.map_comp, Functor.map_comp, ih,
      (conj_eqToHom_iff_heq _ _ (hobj' _) (hobj' _)).2 (hmap T)]
    simp
  | zero P Q => rw [hz, hz']; simp
  | add f g hf hg => rw [hadd, hadd', hf, hg]; simp
  | smul a f hf => rw [hsmul, hsmul', hf]; simp

variable [T2Space N] (f : M → N) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f)
  (hinj : Function.Injective f)
  (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
  {U : Opens M} {V : Opens N} (hV : ∀ p ∈ U, f p ∈ V)

/-- For an orientation-preserving embedding `f` of surfaces that sends `U` into `V`, there is
exactly one functor from the skein category of `U` to the skein category of `V` that is
additive, commutes with multiples, sends every boundary to its image under `f` and the
morphism of every diagram to the morphism of its image under `f × id`. -/
theorem existsUnique_functor_of_embedding :
    ∃! F : SkeinCat k θ U ⥤ SkeinCat k θ V,
      (∀ {A B : SkeinCat k θ U} (g h : A ⟶ B), F.map (g + h) = F.map g + F.map h) ∧
      (∀ {A B : SkeinCat k θ U} (a : k) (g : A ⟶ B), F.map (a • g) = a • F.map g) ∧
      (∀ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, F.obj (obj k θ X) =
        obj k θ (X.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p))) ∧
      ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
        HEq (F.map (homMk k θ T))
          (homMk k θ (T.map f V hf hV hinj.injOn fun p _ => hdet p)) := by
  have h1 := lift_additive k θ _ _ (homMk_map_eq_of_isomorphic k θ f hf hinj hdet hV)
    (homMk_map_comp_homMk_map k θ f hf hinj hdet hV) (homMk_map_eq_id k θ f hf hinj hdet hV)
    (sum_smul_homMk_map_eq_zero k θ f hf hinj hdet hV)
  have h2 := lift_linear k θ _ _ (homMk_map_eq_of_isomorphic k θ f hf hinj hdet hV)
    (homMk_map_comp_homMk_map k θ f hf hinj hdet hV) (homMk_map_eq_id k θ f hf hinj hdet hV)
    (sum_smul_homMk_map_eq_zero k θ f hf hinj hdet hV)
  have h3 := fun {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y) =>
    lift_map_homMk k θ _ _ (homMk_map_eq_of_isomorphic k θ f hf hinj hdet hV)
      (homMk_map_comp_homMk_map k θ f hf hinj hdet hV) (homMk_map_eq_id k θ f hf hinj hdet hV)
      (sum_smul_homMk_map_eq_zero k θ f hf hinj hdet hV) T
  refine ⟨_, ⟨fun g h => Functor.map_add _, fun a g => h2.map_smul g a, fun X => rfl,
    fun T => heq_of_eq (h3 T)⟩, ?_⟩
  rintro G ⟨gadd, gsmul, gobj, gmap⟩
  exact functor_ext k θ gadd gsmul (fun g h => Functor.map_add _) (fun a g => h2.map_smul g a)
    gobj fun T => (gmap T).trans (heq_of_eq (h3 T)).symm

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  [MonoidalPreadditive C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] [T2Space N] in
/-- The image of a figure under `f × id` is its image by the differentials of `f × id` as
linear maps. -/
theorem _root_.RibbonGraphB.SurfaceFigure.image_eq_map (T : SurfaceFigure M C) :
    T.image f = T.map f :=
  rfl

include hf in
/-- For an orientation-preserving embedding `f` of surfaces, a functor of skein categories has
the values that `f` prescribes exactly when it is additive, commutes with multiples, sends
every boundary to its image and the morphism of every diagram to the morphism of its image
`RibbonGraphB.SurfaceDiagram.map`: the diagrams over `V` whose figure is the image of the figure
of a diagram all give the same morphism. -/
theorem isInduced_iff (F : SkeinCat k θ U ⥤ SkeinCat k θ V) :
    IsInduced k θ f hV hinj.injOn (fun p _ => hdet p) F ↔
      (∀ {A B : SkeinCat k θ U} (g h : A ⟶ B), F.map (g + h) = F.map g + F.map h) ∧
      (∀ {A B : SkeinCat k θ U} (a : k) (g : A ⟶ B), F.map (a • g) = a • F.map g) ∧
      (∀ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, F.obj (obj k θ X) =
        obj k θ (X.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p))) ∧
      ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
        HEq (F.map (homMk k θ T))
          (homMk k θ (T.map f V hf hV hinj.injOn fun p _ => hdet p)) := by
  constructor
  · rintro ⟨hadd, hsmul, hobj, hmap⟩
    refine ⟨hadd, hsmul, hobj, fun T => ?_⟩
    obtain ⟨T', hfig, hheq⟩ := hmap T
    have e : homMk k θ T' = homMk k θ (T.map f V hf hV hinj.injOn fun p _ => hdet p) :=
      homMk_eq_of_figure_eq k θ ((T.figure_map f V hf hV hinj.injOn _).trans hfig.symm)
    rw [← e]
    exact hheq
  · rintro ⟨hadd, hsmul, hobj, hmap⟩
    exact ⟨hadd, hsmul, hobj, fun T =>
      ⟨T.map f V hf hV hinj.injOn fun p _ => hdet p, T.figure_map f V hf hV hinj.injOn _,
        hmap T⟩⟩

include hf in
/-- For an orientation-preserving embedding `f` of surfaces that sends `U` into `V`, exactly
one functor from the skein category of `U` to the skein category of `V` has the values that
`f` prescribes. -/
theorem existsUnique_isInduced :
    ∃! F : SkeinCat k θ U ⥤ SkeinCat k θ V,
      IsInduced k θ f hV hinj.injOn (fun p _ => hdet p) F := by
  obtain ⟨F, hF, huniq⟩ := existsUnique_functor_of_embedding k θ f hf hinj hdet hV
  exact ⟨F, (isInduced_iff k θ f hf hinj hdet hV F).2 hF, fun G hG =>
    huniq G ((isInduced_iff k θ f hf hinj hdet hV G).1 hG)⟩

end SkeinCat

end RibbonGraphB
