/-
Monoidal functors from diagrams of categories over Segal's category.
-/
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal functors from diagrams of categories over Segal's category

A diagram of categories over `Γ` with invertible Segal functors has a monoidal category at `⟨1⟩`. A
functor from it to a monoidal category is monoidal when it takes the fold of an object over `⟨2⟩` to
the tensor product of its two images, and objects from `⟨0⟩` to the unit, compatibly over `⟨3⟩` and
`⟨1⟩`.

## Main definitions

* `StatementNotions.GammaReading P F`: such comparisons for a functor `F`.

## Main results

* `StatementNotions.GammaReading.nonempty_monoidal`
-/

universe v u v' u'

open CategoryTheory MonoidalCategory CategoryTheory.Prod HigherCat HigherCat.SegalDiagram

namespace StatementNotions

variable (P : SegalGamma ⥤ Cat.{v, u}) {M : Type u'} [Category.{v'} M] [MonoidalCategory M]

/-- Comparisons of tensor products of images with images of folds, and of the unit with the images
of objects from `⟨0⟩`. -/
structure GammaReading (F : gammaLevel P 1 ⥤ M) where
  /-- The fold of an object over `⟨2⟩` goes to the tensor product. -/
  comp : pair P ⋙ F.prod F ⋙ tensor M ≅ gammaPr P gammaFold ⋙ F
  /-- Objects from `⟨0⟩` go to the unit. -/
  unit : (Functor.const (gammaLevel P 0)).obj (𝟙_ M) ≅ gammaPr P gammaFromZero ⋙ F

namespace GammaReading

variable {P} {F : gammaLevel P 1 ⥤ M} (R : GammaReading P F) {m : ℕ}
  {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)}

/-- The comparison along a decomposition. -/
def split (s : GammaSplit a b c) (W : gammaLevel P m) :
    F.obj ((gammaPr P a).obj W) ⊗ F.obj ((gammaPr P b).obj W) ≅ F.obj ((gammaPr P c).obj W) :=
  (F.mapIso ((cmp _ _ s.fst_eq).app W) ⊗ᵢ F.mapIso ((cmp _ _ s.snd_eq).app W)) ≪≫
    R.comp.app ((gammaPr P s.map).obj W) ≪≫ F.mapIso ((cmp _ _ s.fold_eq).app W).symm

/-- The comparison of the unit with the image under the map that forgets all elements. -/
def base (W : gammaLevel P m) :
    𝟙_ M ≅ F.obj ((gammaPr P (gammaToZero m ≫ gammaFromZero)).obj W) :=
  R.unit.app ((gammaPr P (gammaToZero m)).obj W) ≪≫ F.mapIso ((cmp _ _ rfl).app W).symm

/-- Equalities before and after a morphism from a tensor product change nothing. -/
theorem tensorHom_eqToHom_comp_heq {x x' y y' z z' : M} (ex : x = x') (ey : y = y') (ez : z' = z)
    (f : x' ⊗ y' ⟶ z') : (eqToHom ex ⊗ₘ eqToHom ey) ≫ f ≫ eqToHom ez ≍ f := by
  subst ex ey ez
  simp

/-- The comparison along a decomposition is that of the object over `⟨2⟩`. -/
theorem split_heq (s : GammaSplit a b c) (W : gammaLevel P m) :
    (R.split s W).hom ≍ R.comp.hom.app ((gammaPr P s.map).obj W) := by
  simp only [split, SegalDiagram.cmp, Iso.trans_hom, tensorIso_hom, Functor.mapIso_hom, Iso.app_hom,
    eqToIso.hom, eqToHom_app, eqToHom_map, Iso.symm_hom, Iso.app_inv, eqToIso.inv]
  exact tensorHom_eqToHom_comp_heq _ _ _ _

/-- The comparison of the unit is that of the object over `⟨0⟩`. -/
theorem base_heq (W : gammaLevel P m) :
    (R.base W).hom ≍ R.unit.hom.app ((gammaPr P (gammaToZero m)).obj W) := by
  simp only [base, SegalDiagram.cmp, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    eqToHom_app, eqToHom_map, Iso.symm_hom, Iso.app_inv, eqToIso.inv]
  exact comp_eqToHom_heq _ _

variable (hP : SegalDiagram P)

/-- The comparison of tensor products, as a natural isomorphism. -/
noncomputable def tensorNatIso : F.prod F ⋙ tensor M ≅ hP.tensorFunctor ⋙ F :=
  have := hP.isEquivalence_pair
  ((Functor.whiskeringLeft _ _ M).obj (pair P)).preimageIso
    (R.comp ≪≫ Functor.isoWhiskerRight hP.pairIso.symm F)

/-- The comparison of the tensor product of two images with the fold. -/
theorem tensorNatIso_app_pair (S : gammaLevel P 2) :
    (R.tensorNatIso hP).hom.app ((pair P).obj S) ≫ F.map (hP.pairIso.hom.app S) =
      R.comp.hom.app S := by
  have := hP.isEquivalence_pair
  rw [show (R.tensorNatIso hP).hom.app ((pair P).obj S) =
      (R.comp ≪≫ Functor.isoWhiskerRight hP.pairIso.symm F).hom.app S from
    congrArg (fun t => NatTrans.app t S)
      (((Functor.whiskeringLeft _ _ M).obj (pair P)).map_preimage _)]
  simp [← F.map_comp]

/-- The comparison of tensor products. -/
noncomputable def tensorIso (x y : gammaLevel P 1) :
    F.obj x ⊗ F.obj y ≅ F.obj (hP.tensorFunctor.obj (x, y)) :=
  (R.tensorNatIso hP).app (x, y)

/-- **Images of folds** are comparisons along decompositions. -/
theorem tensorIso_map_fold (s : GammaSplit a b c) {W : gammaLevel P m} {x y : gammaLevel P 1}
    (ix : x ⟶ (gammaPr P a).obj W) (iy : y ⟶ (gammaPr P b).obj W) :
    (R.tensorIso hP x y).hom ≫ F.map (hP.fold s ix iy) =
      (F.map ix ⊗ₘ F.map iy) ≫ (R.split s W).hom := by
  let ν := R.tensorNatIso hP
  let S := (gammaPr P s.map).obj W
  have nat : ∀ {x x' y y' : gammaLevel P 1} (f : x ⟶ x') (g : y ⟶ y'),
      (ν.hom.app (x, y) : F.obj x ⊗ F.obj y ⟶ _) ≫ F.map (hP.tensorFunctor.map (f ×ₘ g)) =
        (F.map f ⊗ₘ F.map g) ≫ ν.hom.app (x', y') := fun f g => (ν.hom.naturality (f ×ₘ g)).symm
  rw [hP.fold_eq, F.map_comp, F.map_comp, F.map_comp]
  change ν.hom.app (x, y) ≫ _ = _
  rw [← Category.assoc, nat, Category.assoc, ← Category.assoc (ν.hom.app _), nat, Category.assoc,
    ← Category.assoc (ν.hom.app _)]
  erw [R.tensorNatIso_app_pair hP S]
  simp [split, SegalDiagram.cmp, S, eqToHom_app]

/-- **A functor with compatible comparisons is monoidal.** -/
theorem nonempty_monoidal
    (assoc : ∀ W : gammaLevel P 3, (α_ _ _ _).hom ≫ F.obj ((gammaPr P _).obj W) ◁
        (R.split split₂₃ W).hom ≫ (R.split split₁₂₃' W).hom =
      (R.split split₁₂ W).hom ▷ F.obj ((gammaPr P _).obj W) ≫ (R.split split₁₂₃ W).hom)
    (left : ∀ W : gammaLevel P 1, (R.base W).hom ▷ F.obj ((gammaPr P _).obj W) ≫
      (R.split (GammaSplit.unitLeft (SegalGamma.segalMorphism 1 0)) W).hom = (λ_ _).hom)
    (right : ∀ W : gammaLevel P 1, F.obj ((gammaPr P _).obj W) ◁ (R.base W).hom ≫
      (R.split (GammaSplit.unitRight (SegalGamma.segalMorphism 1 0)) W).hom = (ρ_ _).hom) :
    letI := hP.monoidalCategory
    Nonempty F.Monoidal := by
  let := hP.monoidalCategory
  let μ := R.tensorIso hP
  have nat : ∀ {x x' y y' : gammaLevel P 1} (f : x ⟶ x') (g : y ⟶ y'),
      (F.map f ⊗ₘ F.map g) ≫ (μ x' y').hom =
        (μ x y).hom ≫ F.map (hP.tensorFunctor.map (f ×ₘ g)) := fun f g =>
    (R.tensorNatIso hP).hom.naturality (f ×ₘ g)
  let η : 𝟙_ M ≅ F.obj hP.unitObj := R.unit.app (hP.lift Fin.elim0)
  have hη : ∀ W : gammaLevel P 1, η.hom ≫ F.map (hP.baseIso W).hom = (R.base W).hom := fun W => by
    have h := R.unit.hom.naturality (hP.zeroIso (hP.lift Fin.elim0)
      ((gammaPr P (gammaToZero 1)).obj W)).hom
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      Functor.comp_map] at h
    simp [η, baseIso, base, h]
  refine ⟨Functor.CoreMonoidal.toMonoidal
    { εIso := η
      μIso := μ
      μIso_hom_natural_left := fun {X Y} f X' => ?_
      μIso_hom_natural_right := fun {X Y} X' f => ?_
      associativity := fun x y z => ?_
      left_unitality := fun x => ?_
      right_unitality := fun x => ?_ }⟩
  · have h := nat f (𝟙 X')
    rwa [F.map_id, tensorHom_id] at h
  · have h := nat (𝟙 X') f
    rwa [F.map_id, id_tensorHom] at h
  · change (μ x y).hom ▷ F.obj z ≫ (μ _ z).hom ≫ F.map (hP.assocIso x y z).hom =
      (α_ _ _ _).hom ≫ F.obj x ◁ (μ y z).hom ≫ (μ x _).hom
    rw [← cancel_mono (F.map (hP.foldIso split₁₂₃' (hP.tripleIso₁ x y z)
      (hP.foldIso split₂₃ (hP.tripleIso₂ x y z) (hP.tripleIso₃ x y z))).hom)]
    simp only [foldIso, asIso_hom, Category.assoc, ← F.map_comp, μ]
    rw [hP.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃', tensorIso_map_fold,
      tensorIso_map_fold, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.id_comp, tensorIso_map_fold,
      tensorIso_map_fold]
    have h := congrArg (((F.map (hP.tripleIso₁ x y z).hom ⊗ₘ F.map (hP.tripleIso₂ x y z).hom) ⊗ₘ
      F.map (hP.tripleIso₃ x y z).hom) ≫ ·) (assoc (hP.lift ![x, y, z])).symm
    rw [← tensorHom_id, ← id_tensorHom, associator_naturality_assoc] at h
    simpa only [tensorHom_comp_tensorHom_assoc, Category.comp_id] using h
  · change (λ_ (F.obj x)).hom = η.hom ▷ F.obj x ≫ (μ _ x).hom ≫ F.map (hP.leftIso x).hom
    rw [← cancel_mono (F.map (hP.liftIso₁ x).hom)]
    simp only [Category.assoc, ← F.map_comp, μ]
    rw [hP.leftIso_fold (GammaSplit.unitLeft _), tensorIso_map_fold, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, hη]
    rw [← leftUnitor_naturality, ← left, ← id_tensorHom, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  · change (ρ_ (F.obj x)).hom = F.obj x ◁ η.hom ≫ (μ x _).hom ≫ F.map (hP.rightIso x).hom
    rw [← cancel_mono (F.map (hP.liftIso₁ x).hom)]
    simp only [Category.assoc, ← F.map_comp, μ]
    rw [hP.rightIso_fold (GammaSplit.unitRight _), tensorIso_map_fold, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, hη]
    rw [← rightUnitor_naturality, ← right, ← id_tensorHom, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

end GammaReading

end StatementNotions
