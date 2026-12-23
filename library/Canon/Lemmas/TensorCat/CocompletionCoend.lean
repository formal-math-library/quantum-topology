import Canon.Lemmas.TensorCat.DualCoend
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Functors that preserve small colimits keep the coend

The coend of `X ⊗ X∨` of a category with a small skeleton is the coequalizer of two morphisms
between small coproducts.  So it is kept by every functor that preserves small colimits, such as
tensoring with an object of a cocomplete category with cocontinuous tensor product.

## Main results

* `TensorCat.IsDinaturalDual.eq_of_forall_iso`: a dinatural family is determined by its members at
  the objects of a skeleton.
* `TensorCat.exists_isDinaturalDual`: a family on a skeleton extends.
* `TensorCat.IsDualCoend.map_of_preservesColimits`: functors that preserve small colimits keep the
  coend.
* `TensorCat.IsDualCoend.existsUnique_tensorHom_comp_of_preservesColimits`: `F ⊗ F` is the coend in
  two variables.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ w

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] {ι : C ⥤ D} {J : Type w} {s : J → C}

/-- A dinatural family is determined by its members at the objects of a skeleton. -/
theorem IsDinaturalDual.eq_of_forall_iso (hs : ∀ L : C, ∃ a : J, Nonempty (L ≅ s a)) {Z : D}
    {g g' : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ Z} (hg : IsDinaturalDual ι g)
    (hg' : IsDinaturalDual ι g') (h : ∀ a : J, g (s a) = g' (s a)) (L : C) : g L = g' L := by
  obtain ⟨a, ⟨e⟩⟩ := hs L
  have : IsIso (ᘁe.hom) := ⟨(ᘁe.inv), by
    rw [← comp_leftAdjointMate, e.inv_hom_id, leftAdjointMate_id], by
    rw [← comp_leftAdjointMate, e.hom_inv_id, leftAdjointMate_id]⟩
  rw [← cancel_epi (ι.map (L ◁ (ᘁe.hom))), ← hg e.hom, ← hg' e.hom, h]

/-- A family at the objects of a skeleton that is dinatural for the morphisms between them extends
to a dinatural family. -/
theorem exists_isDinaturalDual (hs : ∀ L : C, ∃ a : J, Nonempty (L ≅ s a)) {Z : D}
    (g : ∀ a : J, ι.obj (s a ⊗ (ᘁ(s a) : C)) ⟶ Z)
    (hg : ∀ ⦃a b : J⦄ (f : s a ⟶ s b), ι.map (f ▷ (ᘁ(s b) : C)) ≫ g b =
      ι.map (s a ◁ (ᘁf)) ≫ g a) :
    ∃ g' : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ Z, IsDinaturalDual ι g' ∧ ∀ a : J, g' (s a) = g a := by
  choose r hr using hs
  let e (L : C) : L ≅ s (r L) := (hr L).some
  refine ⟨fun L => ι.map ((e L).hom ▷ (ᘁL : C) ≫ s (r L) ◁ (ᘁ(e L).inv)) ≫ g (r L),
    fun A B f => ?_, fun a => ?_⟩
  · have h1 : f ▷ (ᘁB : C) ≫ (e B).hom ▷ (ᘁB : C) ≫ s (r B) ◁ (ᘁ(e B).inv) =
        ((e A).hom ▷ (ᘁB : C) ≫ s (r A) ◁ (ᘁ(e B).inv)) ≫
          ((e A).inv ≫ f ≫ (e B).hom) ▷ (ᘁ(s (r B)) : C) := by
      rw [Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        Iso.hom_inv_id_assoc]
    have h2 : ((e A).hom ▷ (ᘁB : C) ≫ s (r A) ◁ (ᘁ(e B).inv)) ≫
        s (r A) ◁ (ᘁ((e A).inv ≫ f ≫ (e B).hom)) =
          A ◁ (ᘁf) ≫ (e A).hom ▷ (ᘁA : C) ≫ s (r A) ◁ (ᘁ(e A).inv) := by
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← comp_leftAdjointMate,
        Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, comp_leftAdjointMate,
        MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
    rw [← ι.map_comp_assoc, h1, ι.map_comp_assoc, hg, ← ι.map_comp_assoc, h2, ι.map_comp_assoc]
  · beta_reduce
    rw [← whisker_exchange, ι.map_comp_assoc, hg, ← ι.map_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← comp_leftAdjointMate, Iso.hom_inv_id]
    simp

/-- **Functors that preserve small colimits keep the coend** of a category with a small skeleton. -/
theorem IsDualCoend.map_of_preservesColimits [Small.{v₁} (Skeleton C)]
    [HasColimitsOfSize.{v₁, v₁} D] {D' : Type u₃} [Category.{v₃} D'] (E : D ⥤ D')
    [PreservesColimitsOfSize.{v₁, v₁} E] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}
    (hF : IsDualCoend ι F i) : IsDualCoend (ι ⋙ E) (E.obj F) fun L => E.map (i L) := by
  let s : Shrink.{v₁} (Skeleton C) → C := fun a => (fromSkeleton C).obj ((equivShrink _).symm a)
  have hs (L : C) : ∃ a, Nonempty (L ≅ s a) := by
    obtain ⟨a, ha⟩ := (equivShrink (Skeleton C)).symm.surjective (toSkeleton L)
    exact ⟨a, ⟨(fromSkeletonToSkeletonIso L).symm ≪≫
      eqToIso (congrArg (fromSkeleton C).obj ha.symm)⟩⟩
  let P (a : Shrink.{v₁} (Skeleton C)) : D := ι.obj (s a ⊗ (ᘁ(s a) : C))
  let Q (f : Σ a b : Shrink.{v₁} (Skeleton C), (s a ⟶ s b)) : D :=
    ι.obj (s f.1 ⊗ (ᘁ(s f.2.1) : C))
  let u : ∐ Q ⟶ ∐ P := Sigma.desc fun f => ι.map (f.2.2 ▷ (ᘁ(s f.2.1) : C)) ≫ Sigma.ι P f.2.1
  let v : ∐ Q ⟶ ∐ P := Sigma.desc fun f => ι.map (s f.1 ◁ (ᘁf.2.2)) ≫ Sigma.ι P f.1
  let p : ∐ P ⟶ F := Sigma.desc fun a => i (s a)
  have hp : u ≫ p = v ≫ p := Sigma.hom_ext _ _ fun f => by
    simpa [u, v, p] using hF.1 f.2.2
  have hlim : Nonempty (IsColimit (Cofork.ofπ p hp)) := by
    refine ⟨Cofork.IsColimit.ofExistsUnique fun c => ?_⟩
    obtain ⟨g, hg, hgs⟩ := exists_isDinaturalDual (ι := ι) hs (fun a => Sigma.ι P a ≫ c.π)
      fun a b f => by simpa [u, v] using congrArg (Sigma.ι Q ⟨a, b, f⟩ ≫ ·) c.condition
    obtain ⟨h, hh, -⟩ := hF.2 g hg
    refine ⟨h, Sigma.hom_ext _ _ fun a => by simp [p, hh, hgs],
      fun h' hh' => hF.hom_ext fun L => ?_⟩
    refine ((hF.1.comp h').eq_of_forall_iso hs hg (fun a => ?_) L).trans (hh L).symm
    rw [hgs, ← hh']
    simp [p]
  obtain ⟨hlim⟩ := hlim
  have : PreservesFiniteColimits E := PreservesColimitsOfSize.preservesFiniteColimits E
  have hE := isColimitCoforkMapOfIsColimit E hp hlim
  have hP := isColimitCofanMkObjOfIsColimit E P (fun a => Sigma.ι P a) (coproductIsCoproduct P)
  have hQ := isColimitCofanMkObjOfIsColimit E Q (fun a => Sigma.ι Q a) (coproductIsCoproduct Q)
  have hd : IsDinaturalDual (ι ⋙ E) fun L => E.map (i L) := fun A B f => by
    simpa only [Functor.comp_map, ← E.map_comp] using congrArg E.map (hF.1 f)
  refine ⟨hd, fun Z g hg => ?_⟩
  let k := Cofan.IsColimit.desc hP fun a => g (s a)
  have hk (a : Shrink.{v₁} (Skeleton C)) : E.map (Sigma.ι P a) ≫ k = g (s a) :=
    Cofan.IsColimit.fac hP _ a
  obtain ⟨h, hh⟩ := Cofork.IsColimit.desc' hE k <| Cofan.IsColimit.hom_ext hQ _ _ fun f => by
    change E.map (Sigma.ι Q f) ≫ E.map u ≫ k = E.map (Sigma.ι Q f) ≫ E.map v ≫ k
    rw [← E.map_comp_assoc, ← E.map_comp_assoc, Sigma.ι_desc, Sigma.ι_desc, E.map_comp_assoc,
      E.map_comp_assoc, hk, hk]
    exact hg f.2.2
  have hh' (a : Shrink.{v₁} (Skeleton C)) : E.map (i (s a)) ≫ h = g (s a) := by
    rw [← hk, ← hh]
    change _ = E.map _ ≫ E.map p ≫ h
    rw [← E.map_comp_assoc, Sigma.ι_desc]
  refine ⟨h, fun L => (hd.comp h).eq_of_forall_iso hs hg hh' L, fun h' hh₂ => ?_⟩
  refine Cofork.IsColimit.hom_ext hE (Cofan.IsColimit.hom_ext hP _ _ fun a => ?_)
  change E.map (Sigma.ι P a) ≫ E.map p ≫ h' = E.map (Sigma.ι P a) ≫ E.map p ≫ h
  rw [← E.map_comp_assoc, ← E.map_comp_assoc, Sigma.ι_desc, hh₂, hh']

section Pair

variable [Small.{v₁} (Skeleton C)] [HasColimitsOfSize.{v₁, v₁} D] [MonoidalCategory D]
  (hl : ∀ M : D, PreservesColimitsOfSize.{v₁, v₁} (tensorLeft M))
  (hr : ∀ M : D, PreservesColimitsOfSize.{v₁, v₁} (tensorRight M)) {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} (hF : IsDualCoend ι F i) {Z : D}
include hl hr hF

/-- In a cocomplete category with cocontinuous tensor product, the morphisms `i_X ⊗ i_Y` are jointly
epimorphic. -/
theorem IsDualCoend.pair_hom_ext_of_preservesColimits {a b : F ⊗ F ⟶ Z}
    (h : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ a = (i X ⊗ₘ i Y) ≫ b) : a = b :=
  (hF.map_of_preservesColimits (tensorRight F)).hom_ext fun X =>
    (hF.map_of_preservesColimits (tensorLeft (ι.obj (X ⊗ (ᘁX : C))))).hom_ext fun Y => by
      change _ ◁ i Y ≫ i X ▷ F ≫ a = _ ◁ i Y ≫ i X ▷ F ≫ b
      simpa only [MonoidalCategory.tensorHom_def', Category.assoc] using h X Y

/-- In a cocomplete category with cocontinuous tensor product, `F ⊗ F` with the morphisms
`i_X ⊗ i_Y` is the coend of `(X ⊗ X∨) ⊗ (Y ⊗ Y∨)` in the two variables. -/
theorem IsDualCoend.existsUnique_tensorHom_comp_of_preservesColimits
    (t : ∀ X Y : C, ι.obj (X ⊗ (ᘁX : C)) ⊗ ι.obj (Y ⊗ (ᘁY : C)) ⟶ Z)
    (ht₁ : ∀ ⦃A B : C⦄ (f : A ⟶ B) (Y : C),
      ι.map (f ▷ (ᘁB : C)) ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫ t B Y =
        ι.map (A ◁ (ᘁf)) ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫ t A Y)
    (ht₂ : ∀ (X : C) ⦃A B : C⦄ (f : A ⟶ B),
      ι.obj (X ⊗ (ᘁX : C)) ◁ ι.map (f ▷ (ᘁB : C)) ≫ t X B =
        ι.obj (X ⊗ (ᘁX : C)) ◁ ι.map (A ◁ (ᘁf)) ≫ t X A) :
    ∃! h : F ⊗ F ⟶ Z, ∀ X Y : C, (i X ⊗ₘ i Y) ≫ h = t X Y := by
  have hR (W : D) := hF.map_of_preservesColimits (tensorRight W)
  have hL := hF.map_of_preservesColimits (tensorLeft F)
  choose k hk huniq using fun Y : C => (hR (ι.obj (Y ⊗ (ᘁY : C)))).2 (fun X => t X Y)
    fun A B f => ht₁ f Y
  have hk' (X Y : C) : i X ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫ k Y = t X Y := hk Y X
  obtain ⟨h, hh, hu⟩ := hL.2 k fun A B f => (hR (ι.obj (A ⊗ (ᘁB : C)))).hom_ext fun X => by
    change i X ▷ _ ≫ F ◁ ι.map (f ▷ (ᘁB : C)) ≫ k B = i X ▷ _ ≫ F ◁ ι.map (A ◁ (ᘁf)) ≫ k A
    rw [← whisker_exchange_assoc, hk', ← whisker_exchange_assoc, hk']
    exact ht₂ X f
  have hh' (Y : C) : F ◁ i Y ≫ h = k Y := hh Y
  refine ⟨h, fun X Y => by rw [MonoidalCategory.tensorHom_def, Category.assoc, hh', hk'],
    fun h₂ hh₂ => hu h₂ fun Y => (huniq Y _ fun X => ?_)⟩
  change i X ▷ _ ≫ F ◁ i Y ≫ h₂ = t X Y
  rw [← hh₂, MonoidalCategory.tensorHom_def, Category.assoc]

end Pair

end TensorCat
