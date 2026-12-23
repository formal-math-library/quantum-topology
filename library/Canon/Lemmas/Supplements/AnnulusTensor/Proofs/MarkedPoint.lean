/-
Universal shifts for a looped action and a braided module category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedEquivalence
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.Transformations

/-!
# Universal shifts at a marked point

For a looped action and a braided module category, the shift into the category at a marked point is
universal: every other shift extends to that category.  The extension of a universal shift is an
equivalence, and transformations at a marked point are known on inserted objects.  So every
universal shift lifts transformations.

* `Supplements.extension`: the extension of a shift to the category at a marked point.
* `Supplements.isUniversal_loopTensorShift`
* `Supplements.liftsTransformations_of_isUniversal`
-/

universe w u uE uT

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Canon Canon.RightActionEnd
open FactorizationHomology.Bridge

noncomputable section

namespace Supplements

/-- A square of values of a transformation stays one after carrying it along isomorphisms. -/
theorem conj_square {C D : Type*} [Category C] [Category D] {Φ Ψ : D ⥤ C} {X X' Y Y' : D}
    (u : X ≅ Y) (u' : X' ≅ Y') {f : X ⟶ X'} {g : Y ⟶ Y'} (h : f ≫ u'.hom = u.hom ≫ g)
    {t : Φ.obj Y ⟶ Ψ.obj Y} {t' : Φ.obj Y' ⟶ Ψ.obj Y'} (ht : Φ.map g ≫ t' = t ≫ Ψ.map g) :
    Φ.map f ≫ Φ.map u'.hom ≫ t' ≫ Ψ.map u'.inv = (Φ.map u.hom ≫ t ≫ Ψ.map u.inv) ≫ Ψ.map f := by
  have h' : u.inv ≫ f = g ≫ u'.inv := by rw [Iso.inv_comp_eq, ← reassoc_of% h, Iso.hom_inv_id,
    Category.comp_id]
  rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, reassoc_of% ht, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h']

attribute [local instance] endofunctorMonoidalCategory

variable {A : Type u} [Category.{w} A] [MonoidalCategory A] [BraidedCategory A]
  {E : Type uE} [Category.{w} E] {M : Type (w + 1)} [Category.{w} M] [MonoidalLeftAction A M]
  [Canon.BraidedModuleCategory A M] {act : A ⥤ E ⥤ E} [act.Monoidal] {L : LoopedAction act}
  {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G) (c : CoendCowedge A)
  (μB : c.pt ⟶ (algebra adj).X) (hA : RightDualFamily.{w} A) [HasColimitsOfSize.{w, w} M]
  [∀ X : A, PreservesColimitsOfSize.{w, w} (actionLeft M X)]
  {k : Type w} [CommRing k] [Preadditive E] [Linear k E] [Preadditive M] [Linear k M]

variable {D : Type uT} [Category.{w} D] [Preadditive D] [Linear k D] [HasCoequalizers D]
  (Q : MarkedShift (moduleAttachments M L) k D)

local instance (P : E) : PreservesColimitsOfSize.{w, w} ((Q.toLoopBalanced O).functor.obj P) :=
  (Q.bilinear.cocontinuousLinear_left P).preservesColimits

local instance (m : M) :
    PreservesColimitsOfShape WalkingParallelPair ((Q.toLoopBalanced O).functor.flip.obj m) := by
  have := (Q.bilinear.cocontinuousLinear_right m).preservesColimits
  have := preservesSmallestColimits_of_preservesColimits (Q.functor.flip.obj m)
  exact inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (Q.functor.flip.obj m))

/-- The extension of a shift to the category at a marked point. -/
abbrev extension : LoopModule M c μB ⥤ D :=
  (Q.toLoopBalanced O).desc M adj c μB

theorem isCocontinuousLinear_extension [∀ X : A, (actionLeft M X).Additive]
    [∀ X : A, (actionLeft M X).Linear k] :
    IsCocontinuousLinear k (extension adj c μB Q) := by
  have : ((Q.toLoopBalanced O).functor.obj O).Additive :=
    (Q.bilinear.cocontinuousLinear_left O).additive
  have : ((Q.toLoopBalanced O).functor.obj O).Linear k :=
    (Q.bilinear.cocontinuousLinear_left O).linear
  exact ⟨LoopBalanced.desc_additive adj c μB _, LoopBalanced.desc_linear adj c μB _, inferInstance⟩

variable [∀ m : M, PreservesColimitsOfSize.{w, w} (actionRight A m)] [∀ P a, IsIso (tau adj P a)]
  [HasCoequalizers E] [G.ReflectsIsomorphisms] [PreservesColimitsOfShape WalkingParallelPair G]
  (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μB = transpose adj (L.contraction O V))

/-- The extension gives the shift back. -/
def extensionIso : loopTensor adj M c μB hA ⋙ (Functor.whiskeringRight M _ _).obj
    (extension adj c μB Q) ≅ Q.functor :=
  NatIso.ofComponents
    (fun P => NatIso.ofComponents ((Q.toLoopBalanced O).descIso adj c μB hA hμ P)
      ((Q.toLoopBalanced O).descIso_natural_right adj c μB hA hμ P))
    fun g => NatTrans.ext (funext ((Q.toLoopBalanced O).descIso_natural_left adj c μB hA hμ g))

theorem extensionIso_shift (P : E) (a : A) (m : M) :
    (extension adj c μB Q).map (loopShift adj c μB hA P a m).hom ≫
        ((extensionIso adj c μB hA Q hμ).hom.app ((act.obj a).obj P)).app m =
      ((extensionIso adj c μB hA Q hμ).hom.app P).app (a ⊙ₗ m) ≫ (Q.shift P a m).hom :=
  (Q.toLoopBalanced O).descIso_shift adj c μB hA hμ P a m

variable [IsFinitelyAccessibleCategory.{w} A]
  (hdual : ∀ V : A, IsFinitelyPresentable.{w} V → Nonempty (HasRightDual V))
  [Preadditive A] [Linear k A] [G.Additive] [G.Linear k] [PreservesColimitsOfSize.{w, w} G]
  [∀ X : A, (actionLeft M X).Additive] [∀ X : A, (actionLeft M X).Linear k]
  [∀ m : M, (actionRight A m).Additive] [∀ m : M, (actionRight A m).Linear k]

/-- The shift into the category at a marked point is universal. -/
theorem isUniversal_loopTensorShift :
    (loopTensorShift (M := M) (k := k) adj c μB hA hμ hdual).IsUniversal := by
  refine ⟨fun C Q => ?_, fun Θ hΘ ζ hζ => ?_⟩
  · have := PrTensor.hasColimitsOfSize_carrier C
    have := hasColimitsOfSizeShrink.{0, 0, w, w} C.carrier
    exact ⟨_, isCocontinuousLinear_extension adj c μB Q, extensionIso adj c μB hA Q hμ,
      extensionIso_shift adj c μB hA Q hμ⟩
  · have := hΘ.preservesColimits
    exact nonempty_iso_id_of_loopTensor adj c μB hA Θ ζ hζ

variable [IsLocallyPresentable.{w} M] {Q}

include hA hμ hdual in
/-- The extension of a universal shift is an equivalence. -/
theorem isEquivalence_extension (hQ : Q.IsUniversal) : (extension adj c μB Q).IsEquivalence := by
  obtain ⟨F, hF, e, he⟩ := hQ.1 (toPr (loopModuleCategory M c μB hA k))
    (loopTensorShift adj c μB hA hμ hdual)
  let F' : D ⥤ LoopModule M c μB := F
  have : PreservesColimitsOfSize.{w, w} F' := hF.preservesColimits
  obtain ⟨Ψ, hΨ⟩ := exists_equivalence_loopModule adj c μB hA (Q.toLoopBalanced O) F' hμ e he
    (hQ.2 _ (hF.comp (isCocontinuousLinear_extension adj c μB Q)))
  change ((Q.toLoopBalanced O).desc M adj c μB).IsEquivalence
  exact hΨ ▸ Ψ.isEquivalence_functor

include adj c μB hA hμ hdual in
/-- Every universal shift for a looped action and a braided module category lifts
transformations. -/
theorem liftsTransformations_of_isUniversal (hQ : Q.IsUniversal) : LiftsTransformations Q := by
  intro C Φ Ψ hΦ hΨ τ hτ
  let K := loopTensor adj M c μB hA
  let X := extension adj c μB Q
  have hX := isCocontinuousLinear_extension adj c μB Q
  have : X.IsEquivalence := isEquivalence_extension adj c μB hA hμ hdual hQ
  let u (P : E) (m : M) : X.obj ((K.obj P).obj m) ≅ (Q.functor.obj P).obj m :=
    ((extensionIso adj c μB hA Q hμ).app P).app m
  let t (P : E) (m : M) :
      Φ.obj ((Q.functor.obj P).obj m) ⟶ Ψ.obj ((Q.functor.obj P).obj m) := (τ.app P).app m
  have := (hX.comp hΦ).preservesColimits
  obtain ⟨α, hα⟩ := exists_natTrans_loopTensor adj c μB hA (Φ := X ⋙ Φ) (Φ' := X ⋙ Ψ)
    (fun P => { app := fun m => Φ.map (u P m).hom ≫ t P m ≫ Ψ.map (u P m).inv
                naturality := fun m m' f => conj_square (u P m) (u P m')
                  (((extensionIso adj c μB hA Q hμ).hom.app P).naturality f)
                  ((τ.app P).naturality f) })
    (fun {P P'} g m => conj_square (u P m) (u P' m)
      (congr_app ((extensionIso adj c μB hA Q hμ).hom.naturality g) m)
      (congr_app (τ.naturality g) m))
    fun P a m => conj_square (u P (a ⊙ₗ m)) (u ((act.obj a).obj P) m)
      (extensionIso_shift adj c μB hA Q hμ P a m) (hτ P a m)
  let W := (Functor.whiskeringLeft _ _ C.carrier).obj X
  have hW : W.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful W
  have key (θ : Φ ⟶ Ψ) (P : E) (m : M) : θ.app ((Q.functor.obj P).obj m) = t P m ↔
      θ.app (X.obj ((K.obj P).obj m)) = Φ.map (u P m).hom ≫ t P m ≫ Ψ.map (u P m).inv := by
    rw [← cancel_epi (Φ.map (u P m).hom), θ.naturality, ← Category.assoc]
    exact (Iso.eq_comp_inv (Ψ.mapIso (u P m))).symm
  refine ⟨hW.preimage α, fun P m => (key _ P m).2
    ((congr_app (hW.map_preimage α) _).trans (hα P m)), fun θ hθ => hW.map_injective ?_⟩
  · rw [hW.map_preimage]
    exact loopModule_natTrans_ext adj c μB hA (Φ := X ⋙ Φ) (Φ' := X ⋙ Ψ) fun m =>
      ((key θ O m).1 (hθ O m)).trans (hα O m).symm

end Supplements

end
