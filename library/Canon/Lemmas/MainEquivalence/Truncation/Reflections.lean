import Canon.Lemmas.InfinityCat.LocalObjects.ReflectionEdges
import Canon.Lemmas.InfinityCat.Stable.UniversalOfHomotopyBijective
import Canon.Lemmas.MainEquivalence.Top.StableSubcategory
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Reflections into triangulated subcategories

A morphism of a triangulated category reflects into a class of objects stable under shifts exactly
when its fibre has no maps to the class.  In the homotopy category of a stable infinity-category
such a morphism is a universal arrow to the full subcategory on a triangulated class.

## Main results

* `SatakeTheory.MainEquivalence.bijective_comp_of_distTriang`,
  `SatakeTheory.MainEquivalence.exists_distTriang_of_bijective_comp`: reflections and triangles.
* `SatakeTheory.MainEquivalence.isUniversalArrow_of_isReflectionEdge`: universal arrows.
-/

universe u

open CategoryTheory Pretriangulated SSet Simplicial CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An exact functor carries a triangle on an object to one on every object isomorphic to its
image. -/
theorem exists_distTriang_map {D : Type*} [Category* D] [Preadditive D] [Limits.HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {G : C ⥤ D}
    (hG : IsExactFunctor G) {A M Z : C} {N : D} (i : G.obj M ≅ N) {u : A ⟶ M} {w : M ⟶ Z}
    {δ : Z ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk u w δ ∈ distTriang C) :
    ∃ (u' : G.obj A ⟶ N) (w' : N ⟶ G.obj Z) (δ' : G.obj Z ⟶ (G.obj A)⟦(1 : ℤ)⟧),
      Triangle.mk u' w' δ' ∈ distTriang D := by
  obtain ⟨δ', h⟩ : ∃ δ' : G.obj Z ⟶ (G.obj A)⟦(1 : ℤ)⟧,
    Triangle.mk (G.map u) (G.map w) δ' ∈ distTriang D := hG _ hT
  have h₁ : (G.map u ≫ i.hom) ≫ i.inv = 𝟙 _ ≫ G.map u := by simp
  have h₂ : (i.inv ≫ G.map w) ≫ 𝟙 _ = i.inv ≫ G.map w := Category.comp_id _
  have h₃ : δ' ≫ (𝟙 (G.obj A))⟦(1 : ℤ)⟧' = 𝟙 _ ≫ δ' := by simp
  exact ⟨_, _, δ', isomorphic_distinguished _ h _
    (Triangle.isoMk _ _ (Iso.refl _) i.symm (Iso.refl _) h₁ h₂ h₃)⟩

variable (P : ObjectProperty C) [P.IsStableUnderShift ℤ]

/-- A morphism with fibre left orthogonal to a class reflects into it. -/
theorem bijective_comp_of_distTriang {A M Z Z' : C} {u : A ⟶ M} {w : M ⟶ Z} {δ : Z ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u w δ ∈ distTriang C) (hA : P.leftOrthogonal A) (hZ' : P Z') :
    Function.Bijective fun k : Z ⟶ Z' => w ≫ k := by
  have h : P.leftOrthogonal.trW.isLocal Z' := by
    rw [ObjectProperty.isLocal_trW]
    exact fun _ f hX => hX f hZ'
  exact h _ (ObjectProperty.trW.mk' _ hT hA)

/-- A morphism that reflects into a class stable under shifts has fibre left orthogonal to it. -/
theorem exists_distTriang_of_bijective_comp {M Z : C} {w : M ⟶ Z}
    (hw : ∀ Z', P Z' → Function.Bijective fun k : Z ⟶ Z' => w ≫ k) :
    ∃ (A : C) (u : A ⟶ M) (δ : Z ⟶ A⟦(1 : ℤ)⟧), Triangle.mk u w δ ∈ distTriang C ∧
      P.leftOrthogonal A := by
  obtain ⟨A, u, δ, hT⟩ := distinguished_cocone_triangle₁ w
  refine ⟨A, u, δ, hT, fun Z' f hZ' => ?_⟩
  have hδ : δ ≫ f⟦(1 : ℤ)⟧' = 0 := (hw _ (P.le_shift 1 _ hZ')).1 (by
    have h : w ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
    simp [reassoc_of% h])
  obtain ⟨g', hg'⟩ := Triangle.yoneda_exact₂ _
    (rot_of_distTriang _ (rot_of_distTriang _ hT)) (f⟦(1 : ℤ)⟧' ) hδ
  obtain ⟨g, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective g'
  obtain ⟨l, rfl⟩ := (hw Z' hZ').2 g
  have h : u ≫ w = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hs : (-u⟦(1 : ℤ)⟧' ) ≫ (w ≫ l)⟦(1 : ℤ)⟧' = 0 := by
    rw [Preadditive.neg_comp, ← Functor.map_comp, reassoc_of% h, Limits.zero_comp,
      Functor.map_zero, neg_zero]
  exact (shiftFunctor C (1 : ℤ)).map_injective
    (hg'.trans (hs.trans (Functor.map_zero _ _ _).symm))

end Triangulated

/-- An equivalence of categories lifts reflections. -/
theorem exists_bijective_comp_of_isEquivalence {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    [F.IsEquivalence] {M : A} {W : B} (e : F.obj M ⟶ W) (T : ObjectProperty B)
    (he : ∀ Z, T Z → Function.Bijective fun k : W ⟶ Z => e ≫ k) :
    ∃ (N : A) (f : M ⟶ N), Nonempty (F.obj N ≅ W) ∧
      ∀ Z, T (F.obj Z) → Function.Bijective fun k : N ⟶ Z => f ≫ k := by
  let i := F.objObjPreimageIso W
  obtain ⟨f, hf⟩ := F.map_surjective (e ≫ i.inv)
  refine ⟨F.objPreimage W, f, ⟨i⟩, fun Z hZ => ⟨fun k l h => F.map_injective ?_, fun g => ?_⟩⟩
  · refine (cancel_epi i.inv).1 ((he _ hZ).1 ?_)
    have h' := congrArg F.map h
    simp only [F.map_comp, hf, Category.assoc] at h'
    exact h'
  · obtain ⟨k, hk⟩ := (he _ hZ).2 (F.map g)
    obtain ⟨l, hl⟩ := F.map_surjective (i.hom ≫ k)
    refine ⟨l, F.map_injective ?_⟩
    simp only [F.map_comp, hf, hl, Category.assoc, Iso.inv_hom_id_assoc]
    exact hk

section Edges

variable {C : SSet.{u}} [Quasicategory C] {P : Set (C _⦋0⦌)}

omit [Quasicategory C] in
/-- Reflection edges are determined by their underlying edges. -/
theorem isReflectionEdge_of_edge_eq {x y x' y' : C _⦋0⦌} {e : Edge x y} {e' : Edge x' y'}
    (he : IsReflectionEdge P e) (h : e'.edge = e.edge) : IsReflectionEdge P e' := by
  obtain rfl : x' = x := e'.src_eq.symm.trans ((congrArg (C.δ 1) h).trans e.src_eq)
  obtain rfl : y' = y := e'.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans e.tgt_eq)
  rwa [show e' = e from Edge.ext h]

/-- A reflection edge followed by an invertible edge is a reflection edge. -/
theorem isReflectionEdge_of_compStruct {x y z : C _⦋0⦌} {e : Edge x y} {g : Edge y z}
    {e' : Edge x z} (he : IsReflectionEdge P e) (hg : C.IsInvertibleEdge g.edge)
    (s : Edge.CompStruct e g e') : IsReflectionEdge P e' := by
  intro w hw
  have := (SSet.isInvertibleEdge_iff_isIso_homMk g).1 hg
  have hb := (he w hw).comp
    (asIso (HomotopyCategory.homMk g.toTruncated)).symm.homFromEquiv.bijective
  convert hb using 2 with k
  rw [← (TwoCells.nonempty_compStruct_iff e g e').1 ⟨s⟩]
  simp

/-- **In a stable infinity-category, an edge that reflects the homotopy category into a triangulated
subcategory is a universal arrow to it.** -/
theorem isUniversalArrow_of_isReflectionEdge {hC : IsStableCategory C}
    (B : ObjectProperty (StableHomotopy hC)) [B.IsTriangulated] [B.IsClosedUnderIsomorphisms]
    (hP : ∀ x, x ∈ P ↔ B (hoObj x)) {m : C _⦋0⦌}
    {z : (InfinityCat.fullSubcomplex C P : SSet.{u}) _⦋0⦌}
    {a : Edge m ((InfinityCat.fullSubcomplex C P).ι.app _ z)} (ha : IsReflectionEdge P a) :
    IsUniversalArrow (InfinityCat.fullSubcomplex C P).ι a := by
  obtain ⟨hS, hι⟩ := StableHomotopy.isStableCategory_fullSubcomplex B hP
  have := hS.quasicategory
  have hmem : ∀ x : (InfinityCat.fullSubcomplex C P : SSet.{u}) _⦋0⦌, x.1 ∈ P := fun x =>
    (vertex_mem_fullSubcomplex_iff _).1 x.2
  have hpre := (isRightExact_iff_isColimitCocone _).1 hι
  refine underObjects.isUniversalArrow_of_isStronglyInitial
    (isStronglyInitial_underObjects_of_homMk hS hC _ (fun z hz => ?_)
      (fun w hw => isPushoutSquare_comp_of_preserves (fun _ _ h => hpre _ _ _ h) hw) a
      (fun x δ => ?_) (fun f hf => ?_) (underObjects.base_ofEdge a) ?_)
  · refine ((isFullInclusion_infinityCat_fullSubcomplex P).isZeroVertex_app_iff hC.exists_zero
      fun v hv => ⟨⟨v, (vertex_mem_fullSubcomplex_iff _).2 ((hP v).2 ?_)⟩, rfl⟩).2 hz
    exact B.prop_of_isZero (isZero_hoObj hv)
  · obtain ⟨g, hg⟩ := (ha _ (hmem x)).surjective (HomotopyCategory.homMk δ.toTruncated)
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq g
    exact ⟨Edge.mk ⟨f.edge, mem_fullSubcomplex_of_edge f (hmem z) (hmem x)⟩
      (Subtype.ext f.src_eq) (Subtype.ext f.tgt_eq), hg⟩
  · have h : HomotopyCategory.homMk (f.map (InfinityCat.fullSubcomplex C P).ι).toTruncated = 𝟙 _ :=
      (ha _ (hmem z)).injective (hf.trans (Category.comp_id _).symm)
    have h' : HomotopyCategory.homMk f.toTruncated = 𝟙 _ :=
      (bijective_map_ι_fullSubcomplex _ _).1 (((Truncated.mapHomotopyCategory_homMk _ _).trans
        h).trans (CategoryTheory.Functor.map_id _ _).symm)
    exact h' ▸ inferInstanceAs (IsIso (𝟙 _))
  · rw [SSet.yonedaEquiv_symm_zero, underObjects.homotopy_const_ofEdge, lift_snd_assoc,
      Category.id_comp]

end Edges

end SatakeTheory.MainEquivalence

end
