/-
The tower algebra and its bimodules in the limit category of a tower.
-/
import Canon.Lemmas.TensorCat.FusionTower.Sector
import Canon.Published5.TowerBimodule.Monoidal

/-!
# The tower algebra and its bimodules in the limit category

The proofs take the tower `W_n` of one object `A`. In the limit category `TensorCat.TowerLimit A`
the morphisms from `c` to `d` are the direct limit of the spaces `Hom (W_n ⊗ c, W_n ⊗ d)`. The
endomorphisms of its unit object form the tower algebra `Published5.TowerAlgebra` of the constant
sequence `A`, and the morphisms from the unit object to `c` form the bimodule
`Published5.towerBimodule` of `c`.

## Main definitions

* `Links5.towerAlgEquiv`: the isomorphism from the tower algebra to the endomorphisms of the unit
  object.
* `Links5.towerHom`: the bijection from the bimodule of `c` to the morphisms from the unit object
  to `c`.

## Main results

* `Links5.towerHom_smul`, `Links5.towerHom_map`, `Links5.towerHom_mul`: the actions, the maps and
  the products of the bimodules correspond to composites in the limit category.
-/

namespace Links5

open CategoryTheory MonoidalCategory MulOpposite Published5 Subfactor
open TensorCat (TowerLimit towerAlg)
open scoped TensorProduct

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The two versions of the tower of an object are isomorphic. -/
def towerIso (A : C) : ∀ n, Published5.towerObj (fun _ => A) n ≅ TensorCat.towerObj A n
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso A (towerIso A n)

section Level

variable {Y W : C} (e : Y ≅ W) {U V : C}

/-- The morphism from `W ⊗ 𝟙` to `W ⊗ U` of a morphism from `Y` to `Y ⊗ U`. -/
def towerLevel (f : Y ⟶ Y ⊗ U) : W ⊗ 𝟙_ C ⟶ W ⊗ U :=
  (ρ_ W).hom ≫ e.inv ≫ f ≫ e.hom ▷ U

/-- Tensoring with `A` from the left corresponds to the amplification. -/
theorem towerLevel_whisker (A : C) (f : Y ⟶ Y ⊗ U) :
    towerLevel (whiskerLeftIso A e) (A ◁ f ≫ (α_ A Y U).inv) =
      (α_ A W (𝟙_ C)).hom ≫ A ◁ towerLevel e f ≫ (α_ A W U).inv := by
  simp [towerLevel]

/-- Composition with a morphism `g` of the right factor. -/
theorem towerLevel_comp (f : Y ⟶ Y ⊗ U) (g : U ⟶ V) :
    towerLevel e (f ≫ Y ◁ g) = towerLevel e f ≫ W ◁ g := by
  simp [towerLevel, whisker_exchange]

/-- The product of two morphisms. -/
theorem towerLevel_mul (f : Y ⟶ Y ⊗ U) (g : Y ⟶ Y ⊗ V) :
    towerLevel e (g ≫ f ▷ V ≫ (α_ Y U V).hom) =
      towerLevel e g ≫ W ◁ (λ_ V).inv ≫ (α_ W (𝟙_ C) V).inv ≫ towerLevel e f ▷ V ≫
        (α_ W U V).hom := by
  simp [towerLevel]

/-- The morphisms from `Y` to `Y ⊗ U` are the morphisms from `W ⊗ 𝟙` to `W ⊗ U`. -/
theorem towerLevel_bijective (U : C) : Function.Bijective (towerLevel e (U := U)) := by
  refine ⟨fun f g h => (cancel_mono (e.hom ▷ U)).1 ?_,
    fun f => ⟨e.hom ≫ (ρ_ W).inv ≫ f ≫ e.inv ▷ U, by simp [towerLevel]⟩⟩
  simpa [towerLevel] using h

end Level

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] (A : C)

/-- The maps of the two direct systems correspond. -/
theorem towerLevel_homMap (U : C) (i j : ℕ) (h : i ≤ j)
    (f : Published5.towerObj (fun _ => A) i ⟶ Published5.towerObj (fun _ => A) i ⊗ U) :
    towerLevel (towerIso A j) (Tower.homMap ℂ (fun _ => A) U i j h f) =
      TensorCat.towerAmpLE A (𝟙_ C) U h (towerLevel (towerIso A i) f) := by
  induction j, h using Nat.le_induction with
  | base => rw [Tower.homMap_self, TensorCat.towerAmpLE_refl]
  | succ n hn ih =>
    rw [Tower.homMap_succ _ _ _ _ _ hn, TensorCat.towerAmpLE_succ _ _ _ hn, ← ih,
      TensorCat.towerAmp_apply]
    exact towerLevel_whisker _ A _

/-- The morphism from the unit object to `U` in the limit category of an element of the bimodule of
`U`. -/
noncomputable def towerHom (U : C) :
    towerBimodule ℂ (fun _ => A) U →+ ((⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨U⟩) :=
  (DirectLimit.Module.lift ℂ ℕ
    (fun n => Published5.towerObj (fun _ => A) n ⟶ Published5.towerObj (fun _ => A) n ⊗ U)
    (Tower.homMap ℂ (fun _ => A) U)
    (fun n =>
      { toFun f := TowerLimit.homMk n (towerLevel (towerIso A n) f)
        map_add' f g := by
          rw [← TowerLimit.homMk_add]
          simp [towerLevel]
        map_smul' r f := by
          rw [RingHom.id_apply, ← TowerLimit.homMk_smul]
          simp [towerLevel] })
    fun i j h f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [towerLevel_homMap]
      exact TowerLimit.homMk_towerAmpLE h _).toAddMonoidHom

variable {A} in
/-- The value at the class of a morphism `f` from `P n` to `P n ⊗ U`. -/
theorem towerHom_of {U : C} (n : ℕ)
    (f : Published5.towerObj (fun _ => A) n ⟶ Published5.towerObj (fun _ => A) n ⊗ U) :
    towerHom A U (towerBimodule.of ℂ (fun _ => A) U n f) =
      TowerLimit.homMk n (towerLevel (towerIso A n) f) :=
  rfl

/-- The bimodule of `U` consists of the morphisms from the unit object to `U`. -/
theorem towerHom_bijective (U : C) : Function.Bijective (towerHom A U) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨n, f, rfl⟩ := (towerBimodule.eventually x).exists
    rw [towerHom_of, ← TowerLimit.homMk_zero n, TowerLimit.homMk_eq_homMk_iff] at hx
    obtain ⟨k, hk, _, h⟩ := hx
    rw [map_zero, ← towerLevel_homMap] at h
    rw [← towerBimodule.of_homMap n k hk, (towerLevel_bijective (towerIso A k) U).1 (h.trans ?_),
      map_zero]
    simp [towerLevel]
  · obtain ⟨n, f, rfl⟩ := TowerLimit.exists_homMk x
    obtain ⟨f, rfl⟩ := (towerLevel_bijective (towerIso A n) U).2 f
    exact ⟨_, towerHom_of n f⟩

variable {A}

/-- The map of bimodules of a morphism `g` is the composition with `g`. -/
theorem towerHom_map {U V : C} (g : U ⟶ V) (x : towerBimodule ℂ (fun _ => A) U) :
    towerHom A V ((towerBimodule.map g).hom x) = towerHom A U x ≫ TowerLimit.ofHom A g := by
  obtain ⟨n, f, rfl⟩ := (towerBimodule.eventually x).exists
  rw [towerBimodule.map_of, towerHom_of, towerHom_of, TowerLimit.ofHom_eq_homMk g n,
    TowerLimit.homMk_comp_homMk, towerLevel_comp]

/-- The product of two elements `x` and `y` is `y ≫ (x ⊗ V)`. -/
theorem towerHom_mul {U V : C} (x : towerBimodule ℂ (fun _ => A) U)
    (y : towerBimodule ℂ (fun _ => A) V) : towerHom A (U ⊗ V) (towerBimodule.mul x y) =
      towerHom A V y ≫ TowerLimit.ofHom A (λ_ V).inv ≫
        TowerLimit.whiskerRight (towerHom A U x) V := by
  obtain ⟨n, ⟨f, rfl⟩, g, rfl⟩ :=
    ((towerBimodule.eventually x).and (towerBimodule.eventually y)).exists
  rw [towerBimodule.mul_of, towerHom_of, towerHom_of, towerHom_of, TowerLimit.whiskerRight_homMk,
    TowerLimit.ofHom_eq_homMk _ n, TowerLimit.homMk_comp_homMk, TowerLimit.homMk_comp_homMk,
    towerLevel_mul]

variable (A) in
/-- The endomorphism of the unit object in the limit category of an element of the tower algebra. -/
noncomputable def towerEnd : TowerAlgebra ℂ (fun _ => A) →+
    ((⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) :=
  (towerHom A (𝟙_ C)).comp ((towerBimodule.ε ℂ (fun _ => A)).hom.toAddMonoidHom.comp
    (regularBimod.equiv ℂ (TowerAlgebra ℂ (fun _ => A))).toAddMonoidHom)

/-- The value at the class of an endomorphism `a` of `P n`. -/
theorem towerEnd_of (n : ℕ) (a : End (Published5.towerObj (fun _ => A) n)) :
    towerEnd A (TowerAlgebra.of ℂ (fun _ => A) n a) =
      TowerLimit.homMk n ((ρ_ _).hom ≫ ((towerIso A n).inv ≫ a ≫ (towerIso A n).hom) ≫
        (ρ_ _).inv) := by
  change towerHom A _ (towerBimodule.unitMap ℂ (fun _ => A) (.of ℂ (fun _ => A) n a)) = _
  rw [towerBimodule.unitMap_of, towerHom_of]
  simp [towerLevel]

variable (A) in
theorem towerEnd_bijective : Function.Bijective (towerEnd A) := by
  have h := (ConcreteCategory.isIso_iff_bijective _).1
    (towerBimodule.isIso_ε (k := ℂ) (X := fun _ => A))
  exact ((towerHom_bijective A _).comp (h.comp (regularBimod.equiv ℂ _).bijective) :)

theorem towerEnd_mul (a b : TowerAlgebra ℂ (fun _ => A)) :
    towerEnd A (a * b) = towerEnd A b ≫ towerEnd A a := by
  obtain ⟨n, ⟨a, rfl⟩, b, rfl⟩ := (a.eventually.and b.eventually).exists
  rw [← map_mul, towerEnd_of, towerEnd_of, towerEnd_of, TowerLimit.homMk_comp_homMk]
  simp [End.mul_def]

theorem towerEnd_algebraMap (r : ℂ) :
    towerEnd A (algebraMap ℂ (TowerAlgebra ℂ (fun _ => A)) r) = r • 𝟙 _ := by
  rw [← AlgHom.commutes (TowerAlgebra.of ℂ (fun _ => A) 0), towerEnd_of,
    ← TowerLimit.homMk_id _ 0, ← TowerLimit.homMk_smul]
  have h (Y : C) : (algebraMap ℂ (End Y) r : Y ⟶ Y) = r • 𝟙 Y := rfl
  rw [h]
  simp

variable (A) in
/-- The isomorphism from the tower algebra to the algebra of the endomorphisms of the unit object in
the limit category. -/
noncomputable def towerAlgEquiv : TowerAlgebra ℂ (fun _ => A) ≃ₐ[ℂ] towerAlg A :=
  .ofBijective
    { toFun := towerEnd A
      map_one' := by
        rw [← map_one (algebraMap ℂ _), towerEnd_algebraMap, one_smul]
        rfl
      map_mul' := towerEnd_mul
      map_zero' := map_zero (towerEnd A)
      map_add' := map_add (towerEnd A)
      commutes' := towerEnd_algebraMap }
    (towerEnd_bijective A)

/-- The actions of the tower algebra on the bimodule of `U`: `a x b` is `b ≫ x ≫ (a ⊗ U)`. -/
theorem towerHom_smul {U : C} (a b : TowerAlgebra ℂ (fun _ => A))
    (x : towerBimodule ℂ (fun _ => A) U) : towerHom A U ((a ⊗ₜ[ℂ] op b) • x) =
      towerEnd A b ≫ towerHom A U x ≫ TowerLimit.unitWhiskerHom U (towerEnd A a) := by
  obtain ⟨n, ⟨⟨a, rfl⟩, b, rfl⟩, f, rfl⟩ :=
    ((a.eventually.and b.eventually).and (towerBimodule.eventually x)).exists
  rw [towerBimodule.smul_of, towerEnd_of, towerEnd_of, towerHom_of, towerHom_of,
    TowerLimit.unitWhiskerHom_def, TowerLimit.whiskerRight_homMk, TowerLimit.ofHom_eq_homMk _ n,
    TowerLimit.ofHom_eq_homMk _ n]
  simp only [TowerLimit.homMk_comp_homMk]
  simp [towerLevel]

end Links5
