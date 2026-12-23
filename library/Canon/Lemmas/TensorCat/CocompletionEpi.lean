import Canon.Lemmas.TensorCat.CoendPairing
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Morphisms out of tensor products in a cocomplete category

When a category has small colimits and its tensor product preserves them, a jointly
epimorphic small family stays so after tensoring.

* `TensorCat.eq_of_map_comp`: a colimit-preserving functor preserves jointly epimorphic small
  families.
* `TensorCat.IsPairingOfCoend.eq_of_preservesColimits`: the pairing of the coend is unique.
* `TensorCat.eq_of_forall_tensor_comp`: a morphism out of `M ⊗ N` is determined by the images
  of the objects of a small separating subcategory in `M` and in `N`.
-/

universe v v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

/-- A functor that preserves small colimits preserves jointly epimorphic small families. -/
theorem eq_of_map_comp {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']
    [HasColimitsOfSize.{v, v} D] (E : D ⥤ D') [PreservesColimitsOfSize.{v, v} E] {J : Type v}
    {A : J → D} {M : D} (f : ∀ j, A j ⟶ M)
    (hf : ∀ ⦃Z : D⦄ (s t : M ⟶ Z), (∀ j, f j ≫ s = f j ≫ t) → s = t) {Z : D'}
    (a b : E.obj M ⟶ Z) (h : ∀ j, E.map (f j) ≫ a = E.map (f j) ≫ b) : a = b := by
  have : HasColimit (Discrete.functor A) := inferInstance
  have : Epi (Sigma.desc f) := ⟨fun s t hst => hf s t fun j => by
    rw [← Sigma.ι_desc f j, Category.assoc, Category.assoc, hst]⟩
  have : PreservesFiniteColimits E := PreservesColimitsOfSize.preservesFiniteColimits E
  rw [← cancel_epi (E.map (Sigma.desc f))]
  refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit E A (fun j => Sigma.ι A j)
    (coproductIsCoproduct A)) _ _ fun j => ?_
  change E.map (Sigma.ι A j) ≫ _ = E.map (Sigma.ι A j) ≫ _
  rw [← E.map_comp_assoc, ← E.map_comp_assoc, Sigma.ι_desc]
  exact h j

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v} D]
  [MonoidalCategory D] {ι : C ⥤ D}

omit [MonoidalCategory D] in
/-- The morphisms into the coend from the objects of a skeleton are jointly epimorphic. -/
theorem IsDualCoend.hom_ext_skeleton [LeftRigidCategory C] {F : D}
    {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} (hF : IsDualCoend ι F i) {Z : D} (a b : F ⟶ Z)
    (h : ∀ s : Skeleton C, i ((fromSkeleton C).obj s) ≫ a = i ((fromSkeleton C).obj s) ≫ b) :
    a = b := by
  refine hF.hom_ext fun L => ?_
  obtain ⟨e⟩ : Nonempty (L ≅ (fromSkeleton C).obj (toSkeleton L)) :=
    ⟨((fromSkeletonToSkeletonIso L).symm)⟩
  have hd := hF.1 e.hom
  have : IsIso (ᘁe.hom) := ⟨(ᘁe.inv), by
    rw [← comp_leftAdjointMate, e.inv_hom_id, leftAdjointMate_id], by
    rw [← comp_leftAdjointMate, e.hom_inv_id, leftAdjointMate_id]⟩
  have h' := congrArg (fun x => ι.map (e.hom ▷ (ᘁ((fromSkeleton C).obj (toSkeleton L)) : C)) ≫ x)
    (h (toSkeleton L))
  simp only [← Category.assoc, hd] at h'
  simpa only [Category.assoc, cancel_epi] using h'

/-- The pairing of the coend is unique in a cocomplete category whose tensor product preserves
colimits, for a category with a small skeleton. -/
theorem IsPairingOfCoend.eq_of_preservesColimits [BraidedCategory C] [LeftRigidCategory C]
    [Small.{v} (Skeleton C)] [HasColimitsOfSize.{v, v} D]
    (hl : ∀ M : D, PreservesColimitsOfSize.{v, v} (tensorLeft M))
    (hr : ∀ M : D, PreservesColimitsOfSize.{v, v} (tensorRight M)) [ι.Monoidal] {F : D}
    {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {ω ω' : F ⊗ F ⟶ 𝟙_ D}
    (h : IsPairingOfCoend ι F i ω) (h' : IsPairingOfCoend ι F i ω') : ω = ω' := by
  refine h.eq_of_tensorHom_jointly_epi h' fun a a' haa' => ?_
  let s : Shrink.{v} (Skeleton C) → C := fun j => (fromSkeleton C).obj ((equivShrink _).symm j)
  have hs : ∀ ⦃Z : D⦄ (x y : F ⟶ Z), (∀ j, i (s j) ≫ x = i (s j) ≫ y) → x = y :=
    fun Z x y hxy => h.1.hom_ext_skeleton x y fun t => by
      obtain ⟨j, rfl⟩ := (equivShrink (Skeleton C)).symm.surjective t
      exact hxy j
  have := hr F
  refine eq_of_map_comp (tensorRight F) (fun j => i (s j)) hs a a' fun j => ?_
  have := hl (ι.obj (s j ⊗ (ᘁ(s j) : C)))
  refine eq_of_map_comp (tensorLeft (ι.obj (s j ⊗ (ᘁ(s j) : C)))) (fun l => i (s l)) hs _ _
    fun l => ?_
  change _ ◁ i (s l) ≫ i (s j) ▷ F ≫ a = _ ◁ i (s l) ≫ i (s j) ▷ F ≫ a'
  rw [← Category.assoc, ← tensorHom_def', ← Category.assoc, ← tensorHom_def']
  exact haa' (s j) (s l)

omit [MonoidalCategory C] in
/-- In a cocomplete category with cocontinuous tensor product, a morphism out of `M ⊗ N` is
determined by its composites with the tensor products of morphisms from a small family of
objects that separates morphisms. -/
theorem eq_of_forall_tensor_comp [Small.{v} (Skeleton C)] [HasColimitsOfSize.{v, v} D]
    (hl : ∀ M : D, PreservesColimitsOfSize.{v, v} (tensorLeft M))
    (hr : ∀ M : D, PreservesColimitsOfSize.{v, v} (tensorRight M))
    (hext : ∀ ⦃M N : D⦄ (a b : M ⟶ N),
      (∀ (X : C) (p : ι.obj X ⟶ M), p ≫ a = p ≫ b) → a = b)
    {M N Z : D} (a b : M ⊗ N ⟶ Z)
    (h : ∀ (X Y : C) (p : ι.obj X ⟶ M) (q : ι.obj Y ⟶ N),
      (p ⊗ₘ q) ≫ a = (p ⊗ₘ q) ≫ b) : a = b := by
  let s : Shrink.{v} (Skeleton C) → C := fun j => (fromSkeleton C).obj ((equivShrink _).symm j)
  have hs : ∀ (M : D) ⦃W : D⦄ (x y : M ⟶ W),
      (∀ j : Σ j, (ι.obj (s j) ⟶ M), j.2 ≫ x = j.2 ≫ y) → x = y := fun M W x y hxy =>
    hext x y fun X p => by
      obtain ⟨j, hj⟩ := (equivShrink (Skeleton C)).symm.surjective (toSkeleton X)
      let e : s j ≅ X :=
        eqToIso (congrArg (fromSkeleton C).obj hj) ≪≫ fromSkeletonToSkeletonIso X
      have h1 := hxy ⟨j, ι.map e.hom ≫ p⟩
      rw [Category.assoc, Category.assoc] at h1
      exact (cancel_epi (ι.map e.hom)).1 h1
  have := hr N
  refine eq_of_map_comp (tensorRight N) (fun j : Σ j, (ι.obj (s j) ⟶ M) => j.2) (hs M) a b
    fun j => ?_
  have := hl (ι.obj (s j.1))
  refine eq_of_map_comp (tensorLeft (ι.obj (s j.1)))
    (fun l : Σ l, (ι.obj (s l) ⟶ N) => l.2) (hs N) _ _ fun l => ?_
  change _ ◁ l.2 ≫ j.2 ▷ N ≫ a = _ ◁ l.2 ≫ j.2 ▷ N ≫ b
  rw [← Category.assoc, ← tensorHom_def', ← Category.assoc, ← tensorHom_def']
  exact h _ _ _ _

end TensorCat
