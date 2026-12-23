/-
The augmentation of the first steps of a transform and twists, over the cheaply checked comparisons.
-/
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelCut.PairingTwist
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelCut.ModuleTwist

/-!
# The augmentation of the first three steps of a transform and twists

The diagonal comparison respects twists, and so does the identification of the external product
with a sheaf in degree zero with the external product taken term by term.  So the augmentation of
the three steps before the pushforward of a transform carries their twist to that of the pullback
tensored with the sheaf.

## Main results

* `KernelCalculus.KhovanovStudies.KernelCut.pullTensorAugmentation_twist`
-/

open CategoryTheory Category Limits ComplexShape HomologicalComplex₂

open CategoryTheory.Linear CategoryTheory.Linear.RightModule

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram

open KhovanovStudies.KernelLift

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelCut

open _root_.KhovanovStudies.KernelCut

open FloerLinks

/-- At an object the comparison given by pairings is the map out of the tensor product that the
pairing there gives. -/
theorem flipApp_descTensorNatIso {P' : Type} [Preorder P'] {Z : GradedRingDiagram P'}
    {C : Type*} [Category C] (F G : C ⥤ Z.Modules) (N : Z.Modules)
    (β : ∀ c, SectionPairing (F.obj c) N (G.obj c))
    (hbij : ∀ c U, Function.Bijective (TensorProduct.lift ((β c).bilin U)))
    (h : ∀ {c c' : C} (f : c ⟶ c') U x y,
      (β c').bilin U (totMap U (F.map f) x) y = totMap U (G.map f) ((β c).bilin U x y)) (c : C) :
    flipApp (F₁ := F) (E := externalProduct Z Z) (P := N)
      (F₂ := tensorWith (Map.diagonal Z).bimodule) (G := G)
      (SectionPairing.descTensorNatIso F G N β hbij h) c = (β c).toPairing.descTensor :=
  rfl

/-- A square of three steps from one stated with maps equal to the comparisons. -/
theorem flipSquare_mk {A B A₂ C : Type*} [Category A] [Category B] [Category A₂] [Category C]
    {R : A ⥤ A} {H : B ⥤ B} {H₂ : C ⥤ C} {F₁ : A ⥤ B} {E : B ⥤ A₂ ⥤ C} {P : A₂} {F₂ : C ⥤ B}
    {G : A ⥤ B} {tw₁ : R ⋙ F₁ ⟶ F₁ ⋙ H} {twV : H ⋙ E.flip.obj P ⟶ E.flip.obj P ⋙ H₂}
    {tw₂ : H₂ ⋙ F₂ ⟶ F₂ ⋙ H} {e : F₁ ⋙ E.flip.obj P ⋙ F₂ ≅ G} {t : R ⋙ G ≅ G ⋙ H} {N : A}
    {p : F₂.obj ((E.obj (F₁.obj N)).obj P) ⟶ G.obj N}
    {p' : F₂.obj ((E.obj (F₁.obj (R.obj N))).obj P) ⟶ G.obj (R.obj N)}
    (hp : flipApp e N = p) (hp' : flipApp e (R.obj N) = p')
    (h : p' ≫ t.hom.app N =
      (F₂.map (flipTwist tw₁ twV N) ≫ tw₂.app ((E.obj (F₁.obj N)).obj P)) ≫ H.map p) :
    FlipSquare tw₁ twV tw₂ e t N := by
  subst hp hp'
  exact h

/-- Comparisons given by pairings carry changes of the categories when the values of the pairings
do. -/
theorem flipSquare_of_reindex {k : Type} [CommRing k] {C D : Type} [SmallCategory C]
    [Preadditive C] [Linear k C] [SmallCategory D] [Preadditive D] [Linear k D]
    {K : PreBimodule k C D}
    [IsLinearBimodule K] {e : C ⥤ C} [e.Additive] [e.Linear k] {g : D ⥤ D} [g.Additive]
    [g.Linear k] {κ : K ⟶ e.op ⋙ K ⋙ restrict g} {A A₂ : Type 1}
    [Category.{0} A] [Category.{0} A₂] {R : A ⥤ A} {F₁ : A ⥤ RightModule k D}
    {E : RightModule k D ⥤ A₂ ⥤ RightModule k C}
    {P : A₂} {G : A ⥤ RightModule k D} (β : ∀ N, Pairing K ((E.obj (F₁.obj N)).obj P) (G.obj N))
    {tw₁ : R ⋙ F₁ ⟶ F₁ ⋙ restrict g}
    {twV : restrict g ⋙ E.flip.obj P ⟶ E.flip.obj P ⋙ restrict e}
    {iso : F₁ ⋙ E.flip.obj P ⋙ tensorWith K ≅ G}
    (hiso : ∀ N, flipApp (E := E) (P := P) (F₂ := tensorWith K) iso N = (β N).descTensor)
    {t : R ⋙ G ≅ G ⋙ restrict g} {N : A}
    {f : (E.obj (F₁.obj (R.obj N))).obj P ⟶ (restrict e).obj ((E.obj (F₁.obj N)).obj P)}
    (hf : flipTwist (E := E) (P := P) (H := restrict g) (H₂ := restrict e) tw₁ twV N = f)
    {t₀ : G.obj (R.obj N) ⟶ (restrict g).obj (G.obj N)} (ht : t.hom.app N = t₀)
    (h : ∀ a b x y, t₀.hom.app b ((β (R.obj N)).app a b x y) =
      (β N).app (e.obj a) (g.obj b) (f.hom.app a x) (reindexValue e g κ a b y)) :
    FlipSquare (E := E) (P := P) (H := restrict g) (H₂ := restrict e) (F₂ := tensorWith K) tw₁ twV
      (tensorReindex e g κ) iso t N := by
  subst hf ht
  exact flipSquare_mk (hiso N) (hiso (R.obj N)) (descTensor_reindex e g κ _ _ _ _ h)

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {Z : GradedRingDiagram P'}
  {X : GradedRingDiagram Q'} (φ : Map Z X) (P : Z.Modules) (m : ℤ)

set_option maxHeartbeats 3000000 in
/-- The diagonal comparison at an object is the map out of the tensor product that the pairing
gives. -/
theorem flipApp_diagonal (N : X.Modules) :
    flipApp (F₁ := tensorWith φ.bimodule) (E := externalProduct Z Z) (P := P)
      (F₂ := tensorWith (Map.diagonal Z).bimodule) (G := φ.pullTensor P)
      (φ.diagonalPullTensorIso P) N = (φ.pullSectionPairing P N).toPairing.descTensor :=
  flipApp_descTensorNatIso (C := X.Modules) (tensorWith φ.bimodule) (φ.pullTensor P) P
    (fun M => φ.pullSectionPairing P M) (fun M U => φ.bijective_lift_pullSectionPairing P M U)
    (fun χ U x y => φ.pullSectionPairing_naturality P U χ x y) N

set_option maxHeartbeats 3000000 in
/-- The diagonal comparison carries the twists of the steps, in the form of three steps. -/
theorem flipSquare_diagonal (N : X.Modules) :
    FlipSquare (R := X.twist m) (H := Z.twist m) (H₂ := (Z.prod Z).twist m)
      (F₁ := tensorWith φ.bimodule) (E := externalProduct Z Z) (P := P)
      (F₂ := tensorWith (Map.diagonal Z).bimodule) (G := φ.pullTensor P)
      (pullTwist φ m) (externalTwistAt P m) (pullTwist (Map.diagonal Z) m)
      (φ.diagonalPullTensorIso P) (pullTensorTwistIso φ P m) N :=
  flipSquare_of_reindex (k := ℂ) (K := (Map.diagonal Z).bimodule)
    (e := Site.shiftWeight (X := Z.prod Z) m) (g := Site.shiftWeight (X := Z) m)
    (κ := ((Map.diagonal Z).bimoduleShift m).hom)
    (fun N => (φ.pullSectionPairing P N).toPairing)
    (flipApp_diagonal φ P)
    (f := externalPullTwist φ m P N) rfl
    (t₀ := (pullTensorTwistIso φ P m).hom.app N) rfl (pairValue_twist φ m P N)

/-- The augmentation of the bar complex of a map carries twists in degree zero. -/
theorem keepsInDegreeZero_barToTensor :
    KeepsInDegreeZero (barToTensor φ.bimodule) (twistBarIso φ m) (pullTwist φ m) :=
  fun N => barReindex_comp_barToTensor _ _ _ N

/-- With a sheaf in degree zero the twist of the external product is the one term by term. -/
theorem middleSquare_externalTotalModule :
    MiddleSquare (a := (HomologicalComplex.single Z.Modules (up ℤ) 0).obj P)
      (externalTotalTwistLeft (Z := Z) m).hom (totalModuleIso (externalProduct Z Z) P)
      (termwiseMap (externalTwistAt P m)) :=
  fun K => externalTotalModule_twist P m (externalTwistAt P m) (fun _ => rfl) K

/-- **The augmentation of the first three steps carries their twist to that of the pullback tensored
with `P`.** -/
theorem pullTensorAugmentation_twist
    (M : CochainComplex X.Modules ℤ) :
    ThreeStepsSquare (twistTotalisationBarIso φ m).hom (externalTotalTwistLeft (Z := Z) m).hom
      (twistTotalisationBarIso (Map.diagonal Z) m).hom
      (a := (HomologicalComplex.single Z.Modules (up ℤ) 0).obj P)
      (FloerLinks.augmentThreeSteps (barToTensor φ.bimodule)
        (totalModuleIso (externalProduct Z Z) P)
        (barToTensor (Map.diagonal Z).bimodule) (φ.diagonalPullTensorIso P))
      (squareMap (pullTensorTwistIso φ P m)) M :=
  threeStepsSquare_augment (A := X.Modules) (B := Z.Modules) (C := (Z.prod Z).Modules)
    (barToTensor φ.bimodule) (barToTensor (Map.diagonal Z).bimodule)
    (φ.diagonalPullTensorIso P) (totalModuleIso (externalProduct Z Z) P)
    (twistBarIso φ m) (pullTwist φ m) (keepsInDegreeZero_barToTensor φ m)
    (twistBarIso (Map.diagonal Z) m) (pullTwist (Map.diagonal Z) m)
    (keepsInDegreeZero_barToTensor (Map.diagonal Z) m)
    (externalTotalTwistLeft (Z := Z) m).hom (externalTwistAt P m)
    (middleSquare_externalTotalModule P m)
    (pullTensorTwistIso φ P m) (flipSquare_diagonal φ P m) M

end KernelCalculus.KhovanovStudies.KernelCut

end
