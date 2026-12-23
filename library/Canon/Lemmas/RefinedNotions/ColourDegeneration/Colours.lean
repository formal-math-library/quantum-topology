/-
The ribbon category of degenerations of weight modules.
-/
import Canon.Lemmas.CGP.ReversedRibbons.Value
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Linking
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Structure
import Canon.Lemmas.QuantumGroup.UnrolledDuality
import Canon.Lemmas.QuantumGroup.UnrolledHopfLink

/-!
# The ribbon category of degenerations

A morphism of weight modules of the unrolled quantum group of `sl(2)` can have a limit along
degenerations of the two modules.  Limits are compatible with composition, tensor products, duals,
braidings and twists, so the degenerations are the links of a linking of the ribbon category of
weight modules, as in `RefinedNotions.Linking`.

## Main definitions

* `RefinedNotions.ColourDegeneration.IsLimit`: limits of morphisms.
* `RefinedNotions.ColourDegeneration.colourLinking r`: the linking by degenerations.
-/

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2 CGP.ReversedRibbons
open scoped TensorProduct

noncomputable section

namespace RefinedNotions.ColourDegeneration

variable {r : ℕ} {V V' W W' X X' Y Y' : WeightModuleB r}

/-- The morphism `f'` is the limit of the morphism `f` along degenerations. -/
def IsLimit (d : Degeneration V V') (e : Degeneration W W') (f : V ⟶ W) (f' : V' ⟶ W') : Prop :=
  ConvergesTo (fun n => (e.equiv n).toLinearMap ∘ₗ f.hom.1 ∘ₗ (d.equiv n).symm.toLinearMap) f'.hom.1

section Linear

variable {d : Degeneration V V'} {e : Degeneration W W'} {k : Degeneration X X'}

/-- Morphisms that correspond under all the isomorphisms of two degenerations. -/
theorem isLimit_of_forall {f : V ⟶ W} {f' : V' ⟶ W'}
    (h : ∀ n v, e.equiv n (f.hom.1 v) = f'.hom.1 (d.equiv n v)) : IsLimit d e f f' := by
  have key (n : ℕ) : (e.equiv n).toLinearMap ∘ₗ f.hom.1 ∘ₗ (d.equiv n).symm.toLinearMap =
      f'.hom.1 :=
    LinearMap.ext fun v => (h n _).trans (congrArg f'.hom.1 ((d.equiv n).apply_symm_apply v))
  simp only [IsLimit, key]
  exact .const _

/-- The inverse of the limit of isomorphisms is the limit of the inverses. -/
theorem IsLimit.inv {f : V ≅ W} {f' : V' ≅ W'} (h : IsLimit d e f.hom f'.hom) :
    IsLimit e d f.inv f'.inv :=
  ConvergesTo.symm (A := fun n => (d.equiv n).symm ≪≫ₗ Degeneration.linearEquiv f ≪≫ₗ e.equiv n)
    (B := Degeneration.linearEquiv f') h

/-- Limits of composites. -/
theorem IsLimit.comp {f : V ⟶ W} {f' : V' ⟶ W'} {g : W ⟶ X} {g' : W' ⟶ X'} (h : IsLimit d e f f')
    (h' : IsLimit e k g g') : IsLimit d k (f ≫ g) (f' ≫ g') := by
  have key (n : ℕ) : (k.equiv n).toLinearMap ∘ₗ (f ≫ g).hom.1 ∘ₗ (d.equiv n).symm.toLinearMap =
      ((k.equiv n).toLinearMap ∘ₗ g.hom.1 ∘ₗ (e.equiv n).symm.toLinearMap) ∘ₗ
        ((e.equiv n).toLinearMap ∘ₗ f.hom.1 ∘ₗ (d.equiv n).symm.toLinearMap) :=
    LinearMap.ext fun v => congrArg (fun w => k.equiv n (g.hom.1 w))
      ((e.equiv n).symm_apply_apply _).symm
  have h := ConvergesTo.comp h' h
  simp only [IsLimit, key]
  exact h

end Linear

variable [NeZero r] (d : Degeneration V V') (e : Degeneration W W') (k : Degeneration X X')

variable {d e k} in
/-- Limits of tensor products. -/
theorem IsLimit.tensorHom {l : Degeneration Y Y'} {f : V ⟶ W} {f' : V' ⟶ W'} {g : X ⟶ Y}
    {g' : X' ⟶ Y'} (h : IsLimit d e f f') (h' : IsLimit k l g g') :
    IsLimit (d.tensor k) (e.tensor l) (f ⊗ₘ g) (f' ⊗ₘ g') := by
  have key (n : ℕ) : ((e.tensor l).equiv n).toLinearMap ∘ₗ (f ⊗ₘ g).hom.1 ∘ₗ
      ((d.tensor k).equiv n).symm.toLinearMap = TensorProduct.map
        ((e.equiv n).toLinearMap ∘ₗ f.hom.1 ∘ₗ (d.equiv n).symm.toLinearMap)
        ((l.equiv n).toLinearMap ∘ₗ g.hom.1 ∘ₗ (k.equiv n).symm.toLinearMap) :=
    TensorProduct.ext' fun _ _ => rfl
  have h := ConvergesTo.map h h'
  simp only [IsLimit, key]
  exact h

/-- The associator of the limits. -/
theorem isLimit_associator :
    IsLimit ((d.tensor e).tensor k) (d.tensor (e.tensor k)) (α_ V W X).hom (α_ V' W' X').hom :=
  isLimit_of_forall fun n => LinearMap.congr_fun
    (f := ((d.tensor (e.tensor k)).equiv n).toLinearMap ∘ₗ (α_ V W X).hom.hom.1)
    (g := (α_ V' W' X').hom.hom.1 ∘ₗ (((d.tensor e).tensor k).equiv n).toLinearMap)
    (TensorProduct.ext_threefold fun _ _ _ => rfl)

/-- The left unitor of the limit. -/
theorem isLimit_leftUnitor :
    IsLimit (.tensor (.ofIso (Iso.refl (𝟙_ _))) d) d (λ_ V).hom (λ_ V').hom :=
  isLimit_of_forall fun n => LinearMap.congr_fun
    (f := (d.equiv n).toLinearMap ∘ₗ (λ_ V).hom.hom.1)
    (g := (λ_ V').hom.hom.1 ∘ₗ
      ((Degeneration.tensor (.ofIso (Iso.refl (𝟙_ _))) d).equiv n).toLinearMap)
    (TensorProduct.ext' fun c v => map_smul (d.equiv n) c v)

/-- The right unitor of the limit. -/
theorem isLimit_rightUnitor :
    IsLimit (d.tensor (.ofIso (Iso.refl (𝟙_ _)))) d (ρ_ V).hom (ρ_ V').hom :=
  isLimit_of_forall fun n => LinearMap.congr_fun
    (f := (d.equiv n).toLinearMap ∘ₗ (ρ_ V).hom.hom.1)
    (g := (ρ_ V').hom.hom.1 ∘ₗ ((d.tensor (.ofIso (Iso.refl (𝟙_ _)))).equiv n).toLinearMap)
    (TensorProduct.ext' fun v c => map_smul (d.equiv n) c v)

/-- The braiding of the limits. -/
theorem isLimit_braiding : IsLimit (d.tensor e) (e.tensor d) (β_ V W).hom (β_ V' W').hom := by
  have key (n : ℕ) : ((e.tensor d).equiv n).toLinearMap ∘ₗ (β_ V W).hom.hom.1 ∘ₗ
      ((d.tensor e).equiv n).symm.toLinearMap =
        (TensorProduct.comm ℂ V'.obj.V W'.obj.V).toLinearMap ∘ₗ
          (TensorProduct.congr (d.equiv n) (e.equiv n)).conj (WeightModuleB.rMatrix V W) := by
    have h : ((e.tensor d).equiv n).toLinearMap ∘ₗ
          (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap =
        (TensorProduct.comm ℂ V'.obj.V W'.obj.V).toLinearMap ∘ₗ
          (TensorProduct.congr (d.equiv n) (e.equiv n)).toLinearMap :=
      TensorProduct.ext' fun _ _ => rfl
    exact LinearMap.ext fun x => LinearMap.congr_fun h _
  have h := (ConvergesTo.const (TensorProduct.comm ℂ V'.obj.V W'.obj.V).toLinearMap).comp
    (convergesTo_rMatrix d e)
  simp only [IsLimit, key]
  exact h

/-- The inverse of the twist of the limit. -/
theorem isLimit_twist_inv : IsLimit d d ((WeightModuleB.twist r).inv.app V)
    ((WeightModuleB.twist r).inv.app V') :=
  convergesTo_ribbonOperator d

/-- The coevaluation of the limit. -/
theorem isLimit_coevaluation :
    IsLimit (.ofIso (Iso.refl (𝟙_ _))) (d.tensor d.dual) (η_ V Vᘁ) (η_ V' V'ᘁ) := by
  refine isLimit_of_forall fun n c => ?_
  let b := Module.finBasis ℂ V.obj.V
  have h : TensorProduct.congr (d.equiv n) (d.equiv n).symm.dualMap
      (_root_.coevaluation ℂ V.obj.V 1) = _root_.coevaluation ℂ V'.obj.V 1 := by
    rw [LinearMap.coevaluation_apply_one_eq_sum_basis b,
      LinearMap.coevaluation_apply_one_eq_sum_basis (b.map (d.equiv n)), map_sum]
    rfl
  have key (c : ℂ) : TensorProduct.congr (d.equiv n) (d.equiv n).symm.dualMap
      (_root_.coevaluation ℂ V.obj.V c) = _root_.coevaluation ℂ V'.obj.V c := by
    rw [← mul_one c, ← smul_eq_mul, map_smul, map_smul, map_smul, h]
  exact key c

/-- The evaluation of the limit. -/
theorem isLimit_evaluation :
    IsLimit (d.dual.tensor d) (.ofIso (Iso.refl (𝟙_ _))) (ε_ V Vᘁ) (ε_ V' V'ᘁ) := by
  refine isLimit_of_forall fun n x => ?_
  have h : contractLeft ℂ V.obj.V = contractLeft ℂ V'.obj.V ∘ₗ
      (TensorProduct.congr (d.equiv n).symm.dualMap (d.equiv n)).toLinearMap :=
    TensorProduct.ext' fun φ v => congrArg φ ((d.equiv n).symm_apply_apply v).symm
  exact LinearMap.congr_fun h x

/-- A link of colours: a degeneration of `V` to `W` and a module whose dual is the twist of `V` by
the Cartan involution. -/
structure ColourLink (V W : WeightModuleB r) where
  /-- The degeneration. -/
  degeneration : Degeneration V W
  /-- The module whose dual is the twist of `V`. -/
  colour : WeightModuleB r
  nonempty_iso : Nonempty ((WeightModuleB.cartan r).obj V ≅ (colourᘁ : WeightModuleB r))

variable {d} in
/-- A degeneration as a link of colours. -/
def ColourLink.ofDegeneration (d : Degeneration V W) : ColourLink V W where
  degeneration := d
  colour := exists_colour.choose V
  nonempty_iso := exists_colour.choose_spec.2.map fun i => i V

variable (r) in
/-- The linking of the weight modules by degenerations. -/
def colourLinking : Linking (WeightModuleB.twist r) where
  Link := ColourLink
  Rel d e f f' := IsLimit d.degeneration e.degeneration f f'
  id _ := isLimit_of_forall fun _ _ => rfl
  comp h h' := h.comp h'
  unit := .ofDegeneration (.ofIso (Iso.refl _))
  tensor d e := .ofDegeneration (d.degeneration.tensor e.degeneration)
  tensorHom h h' := h.tensorHom h'
  associator d e k :=
    have h := isLimit_associator d.degeneration e.degeneration k.degeneration
    ⟨h, h.inv⟩
  leftUnitor d := ⟨isLimit_leftUnitor d.degeneration, (isLimit_leftUnitor d.degeneration).inv⟩
  rightUnitor d := ⟨isLimit_rightUnitor d.degeneration, (isLimit_rightUnitor d.degeneration).inv⟩
  braiding _ _ := ⟨isLimit_braiding _ _, (isLimit_braiding _ _).inv⟩
  dual d := .ofDegeneration d.degeneration.dual
  evaluation _ := isLimit_evaluation _
  coevaluation _ := isLimit_coevaluation _
  twist _ := ⟨IsLimit.inv (f := ((WeightModuleB.twist r).app _).symm)
    (f' := ((WeightModuleB.twist r).app _).symm) (isLimit_twist_inv _), isLimit_twist_inv _⟩

end RefinedNotions.ColourDegeneration
