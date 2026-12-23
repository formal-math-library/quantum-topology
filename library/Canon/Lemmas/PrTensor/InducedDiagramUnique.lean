/-
Existence and uniqueness of the diagram induced on composites of bimodule categories.
-/
import Canon.Lemmas.PrTensor.InducedDiagram
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.PrTensor.InducedTransformationExistence
import Canon.PrTensor.InducedDiagram

/-!
# The diagram induced on composites exists and is unique

Two diagrams `Φ₁` and `Φ₂` of bimodule functors between the factors of two composites of bimodule
categories, with bimodule transformations between them, induce a diagram `Φ₃` between the
composites.  Its functors are factorizations through the universal balanced functor, and its
transformations have the components `Φ₁ s m ⊠ Φ₂ s n` at the objects `m ⊠ n`.

## Main results

* `PrTensorLemmas.exists_isInducedDiagram_iff_nonempty_iso`: there is a diagram `Φ₃` such that the
  diagrams induced by `Φ₁` and `Φ₂` are exactly those naturally isomorphic to `Φ₃`.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor PrTensor.BimodCatB

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B C : TensCat k} {M M' : BimodCatB A B}
  {N N' : BimodCatB B C} {Q Q' : BimodCatB A C} {J : Type*} [Category J]

/-- Two diagrams induced by the same pair of diagrams are naturally isomorphic. -/
theorem nonempty_iso_of_isInducedDiagram {c : Composite M N Q} {c' : Composite M' N' Q'}
    {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ Φ₃' : J ⥤ (Q ⟶ Q')}
    (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) (h' : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃') :
    Nonempty (Φ₃ ≅ Φ₃') := by
  obtain ⟨e, he, hs⟩ := h
  obtain ⟨e', he', hs'⟩ := h'
  choose η hη using fun j =>
    PrTensorLemmas.exists_bimodCatHom_iso_of_isInducedFunctorIso c c' (he j) (he' j)
  refine ⟨NatIso.ofComponents η fun {i j} s => ?_⟩
  refine PrTensorLemmas.bimodCatHom_ext_of_composite c _ _ fun m n => ?_
  rw [Hom.comp_val_app, Hom.comp_val_app, hη, hη, ← Category.assoc, hs s m n, Category.assoc,
    Category.assoc, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
  exact (hs' s m n).symm

/-- A diagram naturally isomorphic to an induced diagram is induced by the same pair. -/
theorem isInducedDiagram_of_iso {c : Composite M N Q} {c' : Composite M' N' Q'}
    {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ Φ₃' : J ⥤ (Q ⟶ Q')} (η : Φ₃ ≅ Φ₃')
    (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃' := by
  obtain ⟨e, he, hs⟩ := h
  choose e' he' hee' using fun j =>
    PrTensorLemmas.exists_isInducedFunctorIso_of_iso
      (H := (Φ₃.obj j).toBimoduleFunctor) (H' := (Φ₃'.obj j).toBimoduleFunctor)
      ⟨(η.app j).hom, (η.app j).inv, (η.app j).hom_inv_id, (η.app j).inv_hom_id⟩ (he j)
  refine ⟨e', he', fun {i j} s m n => ?_⟩
  have hn : (Φ₃'.map s).1.app ((c.functor.functor.obj m).obj n) ≫
      (η.inv.app j).1.app ((c.functor.functor.obj m).obj n) =
      (η.inv.app i).1.app ((c.functor.functor.obj m).obj n) ≫
        (Φ₃.map s).1.app ((c.functor.functor.obj m).obj n) :=
    congrArg (fun t : Φ₃'.obj i ⟶ Φ₃.obj j => t.1.app ((c.functor.functor.obj m).obj n))
      (η.inv.naturality s)
  rw [hee', hee']
  change (Φ₃'.map s).1.app ((c.functor.functor.obj m).obj n) ≫
      (η.inv.app j).1.app ((c.functor.functor.obj m).obj n) ≫ (e j m n).hom =
    ((η.inv.app i).1.app ((c.functor.functor.obj m).obj n) ≫ (e i m n).hom) ≫ _
  rw [reassoc_of% hn, hs s m n, Category.assoc]

/-- Every pair of diagrams of bimodule functors induces a diagram on composites. -/
theorem exists_isInducedDiagram (c : Composite M N Q) (c' : Composite M' N' Q')
    (Φ₁ : J ⥤ (M ⟶ M')) (Φ₂ : J ⥤ (N ⟶ N')) :
    ∃ Φ₃ : J ⥤ (Q ⟶ Q'), IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ := by
  have := Q'.isLocallyPresentable
  choose H e he using fun j =>
    PrTensorLemmas.exists_bimodCatHom_isInducedFunctor c c' (Φ₁.obj j) (Φ₂.obj j)
  have key : ∀ (i j : J) (s : i ⟶ j), ∃ γ : H i ⟶ H j, ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((c.functor.functor.obj m).obj n) ≫ (e j m n).hom =
        (e i m n).hom ≫
          (c'.functor.functor.map ((Φ₁.map s).1.app m)).app
              ((Φ₂.obj i).toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj ((Φ₁.obj j).toBimoduleFunctor.toFunctor.obj m)).map
              ((Φ₂.map s).1.app n) := fun i j s =>
    PrTensorLemmas.exists_hom_of_isInducedFunctorIso c.isRelativeDeligneKellyProduct
      (PrTensorLemmas.isCocontinuousLinear_bimodCatHom (H i))
      (PrTensorLemmas.isCocontinuousLinear_bimodCatHom (H j)) Q.leftAction_bilinear.1
      Q.rightAction_bilinear.1 Q'.leftAction_bilinear.1 Q'.rightAction_bilinear.1
      c'.bimoduleStructure.2 (he i) (he j) (Φ₁.map s) (Φ₂.map s)
  choose γ hγ using key
  have hid : ∀ j : J, γ j j (𝟙 j) = 𝟙 (H j) := fun j => by
    refine PrTensorLemmas.bimodCatHom_ext_of_composite c _ _ fun m n => ?_
    rw [← cancel_mono (e j m n).hom, hγ j j (𝟙 j) m n, Φ₁.map_id, Φ₂.map_id]
    change _ = 𝟙 _ ≫ (e j m n).hom
    rw [Category.id_comp]
    change (e j m n).hom ≫ (c'.functor.functor.map (𝟙 _)).app _ ≫
      (c'.functor.functor.obj _).map (𝟙 _) = (e j m n).hom
    simp
  have hcomp : ∀ (i j l : J) (s : i ⟶ j) (t : j ⟶ l),
      γ i l (s ≫ t) = γ i j s ≫ γ j l t := fun i j l s t => by
    refine PrTensorLemmas.bimodCatHom_ext_of_composite c _ _ fun m n => ?_
    have hnat := (c'.functor.functor.map ((Φ₁.map t).1.app m)).naturality ((Φ₂.map s).1.app n)
    rw [← cancel_mono (e l m n).hom, hγ i l (s ≫ t) m n, Hom.comp_val_app, Category.assoc,
      hγ j l t m n, reassoc_of% (hγ i j s m n), Φ₁.map_comp, Φ₂.map_comp, Hom.comp_val_app,
      Hom.comp_val_app, Functor.map_comp, NatTrans.comp_app, Functor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hnat]
  let Φ₃ : J ⥤ (Q ⟶ Q') :=
    { obj := H
      map := fun {i j} s => γ i j s
      map_id := hid
      map_comp := fun {i j l} s t => hcomp i j l s t }
  exact ⟨Φ₃, e, he, fun {i j} s m n => hγ i j s m n⟩

/-- **The induced diagram exists and is unique up to natural isomorphism.**  For all diagrams `Φ₁`
and `Φ₂` of bimodule functors between the factors there is a diagram `Φ₃` between the composites
such that the diagrams induced by `Φ₁` and `Φ₂` are exactly those naturally isomorphic to `Φ₃`. -/
theorem exists_isInducedDiagram_iff_nonempty_iso (c : Composite M N Q) (c' : Composite M' N' Q')
    (Φ₁ : J ⥤ (M ⟶ M')) (Φ₂ : J ⥤ (N ⟶ N')) :
    ∃ Φ₃ : J ⥤ (Q ⟶ Q'), ∀ Φ₃' : J ⥤ (Q ⟶ Q'),
      IsInducedDiagram c c' Φ₁ Φ₂ Φ₃' ↔ Nonempty (Φ₃' ≅ Φ₃) :=
  (exists_isInducedDiagram c c' Φ₁ Φ₂).elim fun Φ₃ h =>
    ⟨Φ₃, fun _ => ⟨fun h' => nonempty_iso_of_isInducedDiagram h' h,
      fun ⟨η⟩ => isInducedDiagram_of_iso η.symm h⟩⟩

end PrTensorLemmas
