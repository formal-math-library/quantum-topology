/-
The lines of a finite abelian group with the braiding of a bicharacter, as extensions of vector
spaces with the trivial lift.
-/
import Canon.Lemmas.TensorCat.Picard.InequivalentExtensions
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.TensorCat.Picard.LiftedExtension

/-!
# Bicharacters are gauge redundancy of the extensions of vector spaces

For a bicharacter `c` on a finite abelian group `A` the lines of `A` braided by `c`, graded by `A`
with trivial action, extend vector spaces with the trivial lift. All these extensions are
equivalent: from `c` to `d` the lines are kept and the translation by `g` is identified by the
character `d(g, -) / c(g, -)`.

* `TensorCat.VecG.bicharacterExtension`: the extension of a bicharacter.
* `TensorCat.VecG.bicharacterExtension_isEquivalent`: any two are equivalent.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat.VecG

/-- The zero-dimensional lines: vector spaces, as the lines of the group with one element. -/
abbrev pointCat : FinTensorCat.{0, 0, 1} ℂ :=
  FinTensorCat.vecG ℂ (mulAbelianCocycles₃.toCocycle (trivialAbelian PUnit.{1}))

/-- Their braiding. -/
@[implicit_reducible] def pointBraided : BraidedCategory pointCat.carrier :=
  inferInstanceAs (BraidedCategory (Lines PUnit.{1}))

attribute [local instance] pointBraided

/-- A scaling of the second factor after an exchange changes the scalars of the exchange. -/
theorem braidingIso_comp_whiskerRight {k : Type} [CommRing k] {G : Type} [CommGroup G]
    {ω : mulCocycles₃ G kˣ} (c c' : G → G → kˣ) (X Y : VecG k ω) (s : Y.ι → kˣ)
    (h : ∀ i j, c (X.deg i) (Y.deg j) * s j = c' (X.deg i) (Y.deg j)) :
    (braidingIso c X Y).hom ≫ (monoIso (Equiv.refl _) (Obj.DegPreserving.refl Y) s).hom ▷ X =
      (braidingIso c' X Y).hom := by
  rw [monoIso_hom, mono_whiskerRight, braidingIso_hom, braidingIso_hom, mono_comp_mono]
  refine mono_congr (fun _ => rfl) fun p => ?_
  rw [← Units.val_mul]
  exact congrArg Units.val (h p.1 p.2)

/-- A diagonal morphism with all scalars `1` is the identity. -/
theorem monoIso_hom_eq_id {k : Type} [CommRing k] {G : Type} [CommGroup G]
    {ω : mulCocycles₃ G kˣ} (X : VecG k ω) (s : X.ι → kˣ) (h : ∀ i, s i = 1) :
    (monoIso (Equiv.refl _) (Obj.DegPreserving.refl X) s).hom = 𝟙 X := by
  rw [monoIso_hom]
  exact (mono_refl_eq_id_iff X _).2 fun i => by rw [h i, Units.val_one]

variable {A : Type} [CommGroup A] [Finite A]

/-- A bicharacter is `1` at the neutral element. -/
def bicharacterHom (c : A →* A →* ℂˣ) :
    AbelianCocycleHom (trivialAbelian PUnit.{1})
      (mulAbelianCocycles₃.ofBicharacter (fun a b => c a b) (fun a b d => by simp)
        (fun a b d => by simp)) where
  toMonoidHom := 1
  map_cocycle _ _ _ := rfl
  map_braid _ _ := by
    change c 1 1 = 1
    simp

/-- The extension of vector spaces by the lines of `A` braided by the bicharacter `c`. -/
def bicharacterBase (c : A →* A →* ℂˣ) : BraidedGCrossedExtension ℂ A pointCat.carrier :=
  extensionOfHom (MonoidHom.id A) (bicharacterHom c)
    (fun _ => ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩)
    Function.surjective_id (fun _ _ _ => rfl)

/-- The extension of vector spaces with the trivial lift. -/
def bicharacterExtension (c : A →* A →* ℂˣ) :
    LiftedExtension
      (MonoidalFunctor.trivial (Discrete A) (BraidedAutGroupoid ℂ pointCat.carrier)) where
  extension := bicharacterBase c
  liftIso g := NatIso.ofComponents
    (fun b => ((bicharacterBase c).total.crossed.grading.component 1).isoMk (Iso.refl _))
    (fun f => ObjectProperty.hom_ext _ ((Category.comp_id _).trans (Category.id_comp _).symm))
  liftIso_monoidal g :=
    let F := pushOfHom (MonoidHom.id A) (bicharacterHom c)
    { unit := ObjectProperty.hom_ext _ (by
        change (𝟙 _ ≫ ε F) ≫ 𝟙 _ = ε F ≫ F.map (𝟙 _)
        simp)
      tensor := fun X Y => ObjectProperty.hom_ext _ (by
        let X' : Lines PUnit.{1} := X
        let Y' : Lines PUnit.{1} := Y
        change (𝟙 (F.obj X' ⊗ F.obj Y') ≫ μ F X' Y') ≫ 𝟙 _ =
          (𝟙 (F.obj X') ⊗ₘ 𝟙 (F.obj Y')) ≫ μ F X' Y' ≫ F.map (𝟙 _)
        simp) }
  liftIso_γ g h b := by
    have htens : autTensorator (MonoidalFunctor.trivial (Discrete A)
        (BraidedAutGroupoid ℂ pointCat.carrier)) (rfl : g * h = g * h) b = 𝟙 b :=
      (Category.comp_id _).trans rfl
    rw [htens]
    let b' : Lines PUnit.{1} := b
    let F := pushOfHom (MonoidHom.id A) (bicharacterHom c)
    change 𝟙 (F.obj b') ≫ 𝟙 _ = 𝟙 (F.obj b') ≫ 𝟙 _ ≫ F.map (𝟙 b')
    simp

/-- The lines of `A` braided by `c`, over the lines with trivial braiding. -/
def bicharacterCrossed (c : A →* A →* ℂˣ) : BraidedGCrossed ℂ A (Lines A) :=
  crossedOfHom (mulAbelianCocycles₃.ofBicharacter (fun a b => c a b) (fun a b d => by simp)
    (fun a b d => by simp)) (MonoidHom.id A)

/-- The character by which the translation by `g` is identified. -/
def gaugeIso (c d : A →* A →* ℂˣ) (g : A) (X : Lines A) : X ≅ X :=
  monoIso (Equiv.refl _) (Obj.DegPreserving.refl X) fun i => d g (X.deg i) / c g (X.deg i)

omit [Finite A] in
/-- The identification commutes with morphisms. -/
theorem gaugeIso_naturality (c d : A →* A →* ℂˣ) (g : A) {X Y : Lines A} (f : X ⟶ Y) :
    f ≫ (gaugeIso c d g Y).hom = (gaugeIso c d g X).hom ≫ f := by
  refine hom_ext fun i j => ?_
  rw [gaugeIso, gaugeIso, monoIso_hom, monoIso_hom]
  erw [mat_comp_mono, mat_mono_comp]
  change mat f i j * ((d g (Y.deg j) / c g (Y.deg j) : ℂˣ) : ℂ) =
    ((d g (X.deg i) / c g (X.deg i) : ℂˣ) : ℂ) * mat f i j
  by_cases e : X.deg i = Y.deg j
  · rw [e, mul_comm]
  · simp [mat_eq_zero f e]

omit [Finite A] in
/-- On objects of degree `1` the identification is the identity. -/
theorem gaugeIso_eq_id (c d : A →* A →* ℂˣ) (g : A) (X : Lines A) (hX : ∀ i, X.deg i = 1) :
    (gaugeIso c d g X).hom = 𝟙 X :=
  monoIso_hom_eq_id X _ fun i => by rw [hX i, map_one, map_one, div_one]

omit [Finite A] in
/-- Followed by the identification the braiding of `c` is that of `d`. -/
theorem braidingIso_comp_gaugeIso (c d : A →* A →* ℂˣ) (g : A) (X Y : Lines A)
    (hX : ∀ i, X.deg i = g) :
    (braidingIso (fun a b => c a b) X Y).hom ≫ (gaugeIso c d g Y).hom ▷ X =
      (braidingIso (fun a b => d a b) X Y).hom :=
  braidingIso_comp_whiskerRight _ _ X Y _ fun i j => by rw [hX i, mul_div_cancel]

/-- The lines braided by `c` and by `d` are equivalent crossed categories. -/
def gaugeHom (c d : A →* A →* ℂˣ) :
    BraidedGCrossed.Hom (bicharacterCrossed c) (bicharacterCrossed d) where
  functor := 𝟭 (Lines A)
  isTensorFunctor := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  map_component _ _ h := h
  η g := NatIso.ofComponents (fun X => gaugeIso c d g X) (fun f => gaugeIso_naturality c d g f)
  η_monoidal g :=
    { unit := by
        change (𝟙 _ ≫ 𝟙 _) ≫ (gaugeIso c d g (𝟙_ (Lines A))).hom = 𝟙 _ ≫ 𝟙 _
        simp only [Category.id_comp]
        refine ((Category.id_comp _).symm.trans (Category.id_comp _)).trans (hom_ext fun i j => ?_)
        change (if i = j then ((d g 1 / c g 1 : ℂˣ) : ℂ) else 0) = if i = j then 1 else 0
        simp
      tensor := fun X Y => by
        change (𝟙 _ ≫ 𝟙 _) ≫ (gaugeIso c d g (X ⊗ Y)).hom =
          ((gaugeIso c d g X).hom ⊗ₘ (gaugeIso c d g Y).hom) ≫ 𝟙 _ ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
        refine Eq.trans ?_ (tensorHom_mono (Equiv.refl _) (Obj.DegPreserving.refl X) _
          (Equiv.refl _) (Obj.DegPreserving.refl Y) _).symm
        refine mono_congr (he := Obj.DegPreserving.refl (X ⊗ Y)) (fun _ => rfl) fun p => ?_
        rw [← Units.val_mul]
        change ((d g (X.deg p.1 * Y.deg p.2) / c g (X.deg p.1 * Y.deg p.2) : ℂˣ) : ℂ) = _
        rw [map_mul, map_mul, mul_div_mul_comm] }
  η_γ g h X := by
    change (gaugeIso c d g X).hom ≫ (gaugeIso c d h X).hom ≫ 𝟙 _ =
      𝟙 _ ≫ (gaugeIso c d (g * h) X).hom
    simp only [Category.id_comp, Category.comp_id]
    refine (mono_comp_mono (Equiv.refl _) (Obj.DegPreserving.refl X) _ (Equiv.refl _)
      (Obj.DegPreserving.refl X) _).trans
        (mono_congr (he' := Obj.DegPreserving.refl X) (fun _ => rfl) fun i => ?_)
    rw [← Units.val_mul]
    refine congrArg Units.val ?_
    change d g (X.deg i) / c g (X.deg i) * (d h (X.deg i) / c h (X.deg i)) =
      d (g * h) (X.deg i) / c (g * h) (X.deg i)
    rw [map_mul, map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply, mul_div_mul_comm]
  map_braiding g X hX Y := by
    change (braidingIso (fun a b => c a b) X Y).hom ≫ 𝟙 _ ≫ (gaugeIso c d g Y).hom ▷ X =
      𝟙 _ ≫ (braidingIso (fun a b => d a b) X Y).hom
    simp only [Category.id_comp]
    exact braidingIso_comp_gaugeIso c d g X Y hX

/-- **Any two bicharacters give equivalent extensions.** -/
theorem bicharacterExtension_isEquivalent (c d : A →* A →* ℂˣ) :
    (bicharacterExtension c).IsEquivalent (bicharacterExtension d) := by
  let F : BraidedGCrossed.Hom (bicharacterExtension c).extension.total.crossed
      (bicharacterExtension d).extension.total.crossed := gaugeHom c d
  let P := pushOfHom (MonoidHom.id A) (bicharacterHom c)
  refine ⟨F, inferInstanceAs (𝟭 (Lines A)).IsEquivalence,
    Functor.rightUnitor _, { unit := ?_, tensor := fun X Y => ?_ }, fun g b => ?_⟩
  · change (𝟙 _ ≫ 𝟙 _ ≫ ε P) ≫ 𝟙 _ = 𝟙 _ ≫ ε P
    simp
  · let X' : Lines PUnit.{1} := X
    let Y' : Lines PUnit.{1} := Y
    change (𝟙 _ ≫ 𝟙 _ ≫ μ P X' Y') ≫ 𝟙 _ = (𝟙 (P.obj X') ⊗ₘ 𝟙 (P.obj Y')) ≫ 𝟙 _ ≫ μ P X' Y'
    simp
  · let b' : Lines PUnit.{1} := b
    change 𝟙 (P.obj b') ≫ 𝟙 _ = (gaugeIso c d g (P.obj b')).hom ≫ 𝟙 (P.obj b') ≫ 𝟙 _
    rw [gaugeIso_eq_id c d g (P.obj b') fun _ => rfl]
    exact congrArg (fun m => 𝟙 (P.obj b') ≫ m) (Category.id_comp _).symm

end TensorCat.VecG

end
