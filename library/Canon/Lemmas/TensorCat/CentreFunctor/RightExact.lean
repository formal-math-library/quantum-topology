/-
Right exactness, in each variable, of the functors from the two centres to the centre of the
bimodule endofunctors.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.TensorCat.CentreFunctor.Linear
import Canon.Lemmas.TensorCat.DrinfeldCenterColimit
import Canon.TensorCat.DrinfeldCenter.Rigid

/-!
# Right exactness of the functors to the centre of the bimodule endofunctors

For a finite bimodule category `M` from `C` to `D`, a cocone of bimodule endofunctors that is a
colimit at every object of `M` is a colimit. Hence the two functors `z ↦ z ⊙ₗ -` and
`w ↦ - ⊙ᵣ w` to the centre preserve finite colimits, and so does the functor on pairs in each
variable, since the images of rigid objects are rigid.

* `TensorCat.FinBimodCat.preservesFiniteColimits_sectL_endCentreFunctor`,
  `TensorCat.FinBimodCat.preservesFiniteColimits_sectR_endCentreFunctor`.
* The centre of a finite tensor category has a tensor product that is right exact in each
  variable.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u v' u'

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- The value of a bimodule endofunctor at an object. -/
def evalAt (m : M.carrier) : M.oppositeEndCat ⥤ M.carrier where
  obj F := F.toFunctor.obj m
  map η := η.1.app m

variable {M}

section Pointwise

variable {J : Type u'} [Category.{v'} J] {K : J ⥤ M.oppositeEndCat} {c : Cocone K}

/-- A family of maps `η m` through which transformations `t i` factor along jointly epimorphic
transformations `ℓ i` is a bimodule transformation. -/
theorem natural_and_isBimoduleTransformation_of_factor {I : Type u'} {A : I → (M ⟶ M)}
    {F G : M ⟶ M} (ℓ : ∀ i, A i ⟶ F) (t : ∀ i, A i ⟶ G)
    (η : ∀ m, F.toFunctor.obj m ⟶ G.toFunctor.obj m)
    (hη : ∀ i m, (ℓ i).1.app m ≫ η m = (t i).1.app m)
    (hℓ : ∀ m {X : M.carrier} (f g : F.toFunctor.obj m ⟶ X),
      (∀ i, (ℓ i).1.app m ≫ f = (ℓ i).1.app m ≫ g) → f = g) :
    ∃ hn : ∀ ⦃m m' : M.carrier⦄ (g : m ⟶ m'),
        F.toFunctor.map g ≫ η m' = η m ≫ G.toFunctor.map g,
      IsBimoduleTransformation C.carrier D.carrier
        ({ app := η, naturality := hn } : F.toFunctor ⟶ G.toFunctor) := by
  refine ⟨fun m m' g => hℓ _ _ _ fun i => ?_, fun a m => hℓ _ _ _ fun i => ?_,
    fun m b => hℓ _ _ _ fun i => ?_⟩
  · rw [← NatTrans.naturality_assoc, hη, reassoc_of% (hη i m)]
    exact (t i).1.naturality g
  · change _ ≫ δₗ F.toFunctor a m ≫ a ⊴ₗ η m = _ ≫ η _ ≫ δₗ G.toFunctor a m
    rw [← reassoc_of% ((ℓ i).2.1 a m), ← MonoidalLeftAction.actionHomRight_comp, hη,
      reassoc_of% (hη i _)]
    exact (t i).2.1 a m
  · change _ ≫ δᵣ F.toFunctor m b ≫ η m ⊵ᵣ b = _ ≫ η _ ≫ δᵣ G.toFunctor m b
    rw [← reassoc_of% ((ℓ i).2.2 m b), ← MonoidalRightAction.comp_actionHomLeft, hη,
      reassoc_of% (hη i _)]
    exact (t i).2.2 m b

/-- A cocone of bimodule endofunctors that is a colimit at every object is a colimit. -/
def isColimitOfPointwise (h : ∀ m, IsColimit ((M.evalAt m).mapCocone c)) : IsColimit c where
  desc s :=
    have e := natural_and_isBimoduleTransformation_of_factor (M := M)
      (A := fun j => K.obj j) (F := c.pt) (G := s.pt)
      (fun j => c.ι.app j) (fun j => s.ι.app j) (fun m => (h m).desc ((M.evalAt m).mapCocone s))
      (fun j m => (h m).fac ((M.evalAt m).mapCocone s) j)
      (fun m _ _ _ hfg => (h m).hom_ext hfg)
    ⟨{ app := fun m => (h m).desc ((M.evalAt m).mapCocone s), naturality := e.fst }, e.snd⟩
  fac s j := BimoduleFunctor.hom_ext (by
    ext m
    exact (h m).fac ((M.evalAt m).mapCocone s) j)
  uniq s t ht := BimoduleFunctor.hom_ext (by
    ext m
    exact (h m).uniq ((M.evalAt m).mapCocone s) _ fun j =>
      congrArg (fun η => (M.evalAt m).map η) (ht j))

end Pointwise

/-- A functor to the centre of the bimodule endofunctors preserves finite colimits when its
value at each object does. -/
theorem preservesFiniteColimits_of_evalAt {J : Type u'} [Category.{v'} J]
    (F : J ⥤ DrinfeldCenter M.oppositeEndCat)
    [∀ m, PreservesFiniteColimits (F ⋙ DrinfeldCenter.forget M.oppositeEndCat.carrier ⋙
      M.evalAt m)] :
    PreservesFiniteColimits F :=
  ⟨fun I _ _ => ⟨fun {K} => ⟨fun {c} hc => by
    have hf : IsColimit ((DrinfeldCenter.forget M.oppositeEndCat.carrier).mapCocone
        (F.mapCocone c)) :=
      isColimitOfPointwise fun m => isColimitOfPreserves
        (F ⋙ DrinfeldCenter.forget M.oppositeEndCat.carrier ⋙ M.evalAt m) hc
    have hU : ∀ U : M.oppositeEndCat.carrier,
        PreservesColimit ((K ⋙ F) ⋙ DrinfeldCenter.forget M.oppositeEndCat.carrier)
          (tensorRight U) := fun U =>
      preservesColimit_of_preserves_colimit_cocone hf (isColimitOfPointwise fun m => by
        have : PreservesFiniteColimits U.toFunctor := U.isRightExactLinear.2.2
        exact isColimitOfPreserves U.toFunctor (isColimitOfPreserves
          (F ⋙ DrinfeldCenter.forget M.oppositeEndCat.carrier ⋙ M.evalAt m) hc))
    exact ⟨DrinfeldCenter.isColimitOfForget hf⟩⟩⟩⟩

variable (M)

/-- The forgetful functor of the centre of a finite tensor category is right exact. -/
theorem preservesFiniteColimits_forget (A : FinTensorCat.{w, v, u} k) :
    PreservesFiniteColimits (DrinfeldCenter.forget A.carrier) := by
  obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := A.carrier)
  obtain ⟨r⟩ := A.rigid
  let _ := a
  have : HasFiniteColimits A.carrier := Abelian.hasFiniteColimits
  have : ∀ U : A.carrier, PreservesFiniteColimits (tensorRight U) := fun U =>
    preservesFiniteColimits_tensorRight_of_hasRightDual U
  have : ∀ U : A.carrier, PreservesFiniteColimits (tensorLeft U) := fun U =>
    preservesFiniteColimits_tensorLeft_of_hasLeftDual U
  exact DrinfeldCenter.preservesFiniteColimits_forget

/-- `z ↦ z ⊙ₗ -` is right exact. -/
theorem preservesFiniteColimits_leftCentreFunctor :
    PreservesFiniteColimits M.leftCentreFunctor := by
  have := preservesFiniteColimits_forget C
  have : ∀ m, PreservesFiniteColimits (M.leftCentreFunctor ⋙
      DrinfeldCenter.forget M.oppositeEndCat.carrier ⋙ M.evalAt m) := fun m =>
    have := (M.leftAction_bilinear.2 m).2.2
    comp_preservesFiniteColimits (DrinfeldCenter.forget C.carrier)
      ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m)
  exact preservesFiniteColimits_of_evalAt _

/-- `w ↦ - ⊙ᵣ w` is right exact. -/
theorem preservesFiniteColimits_rightCentreFunctor :
    PreservesFiniteColimits M.rightCentreFunctor := by
  have := preservesFiniteColimits_forget D
  have : ∀ m, PreservesFiniteColimits (M.rightCentreFunctor ⋙
      DrinfeldCenter.forget M.oppositeEndCat.carrier ⋙ M.evalAt m) := fun m =>
    have := (M.rightAction_bilinear.2 m).2.2
    comp_preservesFiniteColimits (DrinfeldCenter.forget D.carrier)
      ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m)
  exact preservesFiniteColimits_of_evalAt _

/-- The functor on pairs, into the opposite endofunctors, is right exact in the left variable. -/
theorem preservesFiniteColimits_sectL_oppositeEndCentreFunctor (w : DrinfeldCenter D.carrier) :
    PreservesFiniteColimits
      (Prod.sectL (DrinfeldCenter C.carrier) w ⋙ M.oppositeEndCentreFunctor) := by
  obtain ⟨r⟩ := D.rigid
  let _ := r
  let _ : ExactPairing (M.rightCentreFunctor.obj w) (M.rightCentreFunctor.obj wᘁ) :=
    Functor.Monoidal.mapExactPairing M.rightCentreFunctor w wᘁ
  let _ : HasRightDual (M.rightCentreFunctor.obj w) := ⟨M.rightCentreFunctor.obj wᘁ⟩
  have := preservesFiniteColimits_tensorRight_of_hasRightDual (M.rightCentreFunctor.obj w)
  have := M.preservesFiniteColimits_leftCentreFunctor
  have := comp_preservesFiniteColimits M.leftCentreFunctor
    (tensorRight (M.rightCentreFunctor.obj w))
  refine preservesFiniteColimits_of_natIso
    (F := M.leftCentreFunctor ⋙ tensorRight (M.rightCentreFunctor.obj w))
    (NatIso.ofComponents (fun z => Iso.refl _) fun f => ?_)
  change _ ▷ _ ≫ 𝟙 _ = 𝟙 _ ≫ (M.leftCentreFunctor.map f ⊗ₘ M.rightCentreFunctor.map (𝟙 w))
  rw [CategoryTheory.Functor.map_id, tensorHom_id, Category.comp_id, Category.id_comp]

/-- The functor on pairs, into the opposite endofunctors, is right exact in the right
variable. -/
theorem preservesFiniteColimits_sectR_oppositeEndCentreFunctor (z : DrinfeldCenter C.carrier) :
    PreservesFiniteColimits
      (Prod.sectR z (DrinfeldCenter D.carrier) ⋙ M.oppositeEndCentreFunctor) := by
  obtain ⟨r⟩ := C.rigid
  let _ := r
  let _ : ExactPairing (M.leftCentreFunctor.obj (ᘁz)) (M.leftCentreFunctor.obj z) :=
    Functor.Monoidal.mapExactPairing M.leftCentreFunctor (ᘁz) z
  let _ : HasLeftDual (M.leftCentreFunctor.obj z) := ⟨M.leftCentreFunctor.obj (ᘁz)⟩
  have := preservesFiniteColimits_tensorLeft_of_hasLeftDual (M.leftCentreFunctor.obj z)
  have := M.preservesFiniteColimits_rightCentreFunctor
  have := comp_preservesFiniteColimits M.rightCentreFunctor
    (tensorLeft (M.leftCentreFunctor.obj z))
  refine preservesFiniteColimits_of_natIso
    (F := M.rightCentreFunctor ⋙ tensorLeft (M.leftCentreFunctor.obj z))
    (NatIso.ofComponents (fun w => Iso.refl _) fun f => ?_)
  change _ ◁ _ ≫ 𝟙 _ = 𝟙 _ ≫ (M.leftCentreFunctor.map (𝟙 z) ⊗ₘ M.rightCentreFunctor.map f)
  rw [CategoryTheory.Functor.map_id, id_tensorHom, Category.comp_id, Category.id_comp]

/-- The passage to the centre of the endofunctors is right exact. -/
theorem preservesFiniteColimits_toEndCentre : PreservesFiniteColimits M.toEndCentre :=
  haveI : M.toEndCentre.IsEquivalence :=
    (DrinfeldCenter.mopEquivalence M.oppositeEndCat.carrier).isEquivalence_functor
  inferInstance

/-- The functor on pairs of central objects is right exact in the left variable. -/
theorem preservesFiniteColimits_sectL_endCentreFunctor (w : DrinfeldCenter D.carrier) :
    PreservesFiniteColimits (Prod.sectL (DrinfeldCenter C.carrier) w ⋙ M.endCentreFunctor) :=
  haveI := M.preservesFiniteColimits_sectL_oppositeEndCentreFunctor w
  haveI := M.preservesFiniteColimits_toEndCentre
  comp_preservesFiniteColimits
    (Prod.sectL (DrinfeldCenter C.carrier) w ⋙ M.oppositeEndCentreFunctor) M.toEndCentre

/-- The functor on pairs of central objects is right exact in the right variable. -/
theorem preservesFiniteColimits_sectR_endCentreFunctor (z : DrinfeldCenter C.carrier) :
    PreservesFiniteColimits (Prod.sectR z (DrinfeldCenter D.carrier) ⋙ M.endCentreFunctor) :=
  haveI := M.preservesFiniteColimits_sectR_oppositeEndCentreFunctor z
  haveI := M.preservesFiniteColimits_toEndCentre
  comp_preservesFiniteColimits
    (Prod.sectR z (DrinfeldCenter D.carrier) ⋙ M.oppositeEndCentreFunctor) M.toEndCentre

/-- Tensoring in the centre of a finite tensor category is right exact. -/
instance preservesFiniteColimits_tensorLeft_center (A : FinTensorCat.{w, v, u} k)
    (X : DrinfeldCenter.linearMonoidalCat k A.carrier) :
    PreservesFiniteColimits (tensorLeft X) := by
  obtain ⟨r⟩ := A.rigid
  let _ := r
  exact preservesFiniteColimits_tensorLeft_of_hasLeftDual
    (show DrinfeldCenter A.carrier from X)

end TensorCat.FinBimodCat
