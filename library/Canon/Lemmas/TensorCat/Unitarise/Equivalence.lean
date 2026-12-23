/-
A linear monoidal full embedding of C*-fusion categories is monoidally isomorphic to a unitary
monoidal functor.
-/
import Canon.Lemmas.TensorCat.Unitarise.Daggerise
import Canon.Lemmas.TensorCat.Unitarise.PositiveCocycle
import Canon.TensorCat.UnitaryEquivalence

/-!
# Unitarising a monoidal functor between C*-fusion categories

Let `C` and `D` be C*-fusion categories (`TensorCat.IsCStarFusion`) and `F : C ⥤ D` a
`ℂ`-linear monoidal functor that is full and faithful.  Then `F` is isomorphic, by a monoidal
natural isomorphism, to a unitary monoidal functor: one that commutes with the daggers and has
unitary structure isomorphisms.  The isomorphic functor is `F` conjugated by automorphisms of
its values (`TensorCat.conjFunctor`), so it is braided when `F` is.

The proof has two steps.

* A linear functor between C*-categories is conjugate to a dagger functor
  (`TensorCat.exists_isDaggerFunctor_conjFunctor`).
* For a monoidal dagger functor `G` with tensor isomorphisms `μ`, the endomorphisms `t X Y` of
  `X ⊗ Y` with `G (t X Y) = μ† ≫ μ` (`TensorCat.tensorGram`) are natural, self-adjoint,
  positive and satisfy the 2-cocycle identity.  A positive 2-cocycle is a coboundary
  (`TensorCat.exists_positive_primitive_of_twoCocycle`): `t X Y ≫ u (X ⊗ Y) = u X ⊗ u Y` for
  positive natural automorphisms `u X`.  Conjugating `G` by the images of square roots of the
  `u X` makes the tensor isomorphisms unitary
  (`TensorCat.exists_isUnitaryMonoidalFunctor_conjFunctor`).
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [IsFusion ℂ D] [DaggerCategory D] [IsCStarFusion D]
  (G : C ⥤ D) [G.Monoidal]

/-- The adjoints of the tensor isomorphisms of a monoidal dagger functor are natural. -/
theorem map_tensorHom_comp_dagger_μ (hG : IsDaggerFunctor G) {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    G.map (f ⊗ₘ g) ≫ dagger (μ G Y₁ Y₂) = dagger (μ G X₁ X₂) ≫ (G.map f ⊗ₘ G.map g) := by
  have h := congrArg dagger (μ_natural G (dagger f) (dagger g))
  rw [dagger_comp, dagger_comp, IsUnitaryFusion.dagger_tensorHom, ← hG, ← hG, ← hG,
    IsUnitaryFusion.dagger_tensorHom, dagger_dagger, dagger_dagger] at h
  exact h.symm

variable [G.Full]

/-- The endomorphism `t` of `X ⊗ Y` with `G t = μ† ≫ μ`, for a full monoidal functor `G` with
tensor isomorphism `μ : G X ⊗ G Y ⟶ G (X ⊗ Y)`. -/
noncomputable def tensorGram (X Y : C) : X ⊗ Y ⟶ X ⊗ Y :=
  G.preimage (dagger (μ G X Y) ≫ μ G X Y)

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  [IsFusion ℂ D] [IsCStarFusion D] in
/-- The image of `tensorGram` is `μ† ≫ μ`. -/
theorem map_tensorGram (X Y : C) : G.map (tensorGram G X Y) = dagger (μ G X Y) ≫ μ G X Y :=
  G.map_preimage _

variable [G.Faithful]

omit [IsFusion ℂ C] [IsCStarFusion C] [IsFusion ℂ D] [IsCStarFusion D] in
/-- The endomorphisms `tensorGram` are self-adjoint. -/
theorem dagger_tensorGram (hG : IsDaggerFunctor G) (X Y : C) :
    dagger (tensorGram G X Y) = tensorGram G X Y := by
  apply G.map_injective
  rw [hG, map_tensorGram, dagger_comp, dagger_dagger]

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  [IsFusion ℂ D] [IsCStarFusion D] in
/-- The endomorphisms `tensorGram` are invertible. -/
theorem isIso_tensorGram (X Y : C) : IsIso (tensorGram G X Y) := by
  have h1 : IsIso (dagger (μ G X Y)) := (daggerIso (Functor.Monoidal.μIso G X Y)).isIso_hom
  have : IsIso (G.map (tensorGram G X Y)) := by
    rw [map_tensorGram]
    infer_instance
  exact isIso_of_fully_faithful G _

/-- The endomorphisms `tensorGram` are natural. -/
theorem tensorHom_comp_tensorGram (hG : IsDaggerFunctor G) {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ tensorGram G Y₁ Y₂ = tensorGram G X₁ X₂ ≫ (f ⊗ₘ g) := by
  apply G.map_injective
  rw [G.map_comp, G.map_comp, map_tensorGram, map_tensorGram,
    reassoc_of% (map_tensorHom_comp_dagger_μ G hG f g), Category.assoc, μ_natural]

omit [IsCStarFusion C] in
/-- The endomorphisms `tensorGram` are positive: on a non-zero morphism `g` from a simple
object, `g ≫ t ≫ g†` is a positive multiple of the identity. -/
theorem tensorGram_pos (hG : IsDaggerFunctor G) {X Y S : C} [Simple S] (g : S ⟶ X ⊗ Y)
    (hg : g ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ g ≫ tensorGram G X Y ≫ dagger g = (c : ℂ) • 𝟙 S := by
  have hS := bijective_algebraMap_end_of_simple' S
  -- the image of `g ≫ t ≫ g†` is `h ≫ h†`, which is `k ≫ k†` for an endomorphism `k`
  obtain ⟨k, hk⟩ := IsCStarFusion.cstarPositive (C := D) (G.map g ≫ dagger (μ G X Y))
  obtain ⟨k₀, rfl⟩ := G.map_surjective k
  obtain ⟨y, rfl⟩ := exists_smul_id_eq hS k₀
  have key : g ≫ tensorGram G X Y ≫ dagger g = (y * starRingEnd ℂ y) • 𝟙 S := by
    apply G.map_injective
    have h1 : G.map ((y * starRingEnd ℂ y) • 𝟙 S) =
        G.map (y • 𝟙 S) ≫ dagger (G.map (y • 𝟙 S)) := by
      rw [← hG, ← G.map_comp, dagger_smul, dagger_id, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, smul_smul]
    rw [h1, ← hk, G.map_comp, G.map_comp, map_tensorGram, hG, dagger_comp, dagger_dagger]
    simp only [Category.assoc]
  have hy : y ≠ 0 := by
    rintro rfl
    rw [zero_smul, G.map_zero, Limits.zero_comp] at hk
    have h2 := IsCStarCat.eq_zero_of_comp_dagger_self _ hk
    have : IsIso (dagger (μ G X Y)) := (daggerIso (Functor.Monoidal.μIso G X Y)).isIso_hom
    have h3 : G.map g = 0 := by
      rw [← cancel_mono (dagger (μ G X Y)), h2, Limits.zero_comp]
    exact hg (G.map_injective (by rw [h3, G.map_zero]))
  refine ⟨Complex.normSq y, Complex.normSq_pos.2 hy, ?_⟩
  rw [key, Complex.mul_conj]

/-- The endomorphisms `tensorGram` satisfy the 2-cocycle identity. -/
theorem tensorGram_cocycle (hG : IsDaggerFunctor G) (X Y Z : C) :
    tensorGram G X Y ▷ Z ≫ tensorGram G (X ⊗ Y) Z ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ tensorGram G Y Z ≫ tensorGram G X (Y ⊗ Z) := by
  have h1 : G.map (tensorGram G X Y ▷ Z) ≫ dagger (μ G (X ⊗ Y) Z) =
      dagger (μ G (X ⊗ Y) Z) ≫ (dagger (μ G X Y) ≫ μ G X Y) ▷ G.obj Z := by
    have h := map_tensorHom_comp_dagger_μ G hG (tensorGram G X Y) (𝟙 Z)
    rwa [tensorHom_id, G.map_id, tensorHom_id, map_tensorGram] at h
  have h2 : G.map (X ◁ tensorGram G Y Z) ≫ dagger (μ G X (Y ⊗ Z)) =
      dagger (μ G X (Y ⊗ Z)) ≫ G.obj X ◁ (dagger (μ G Y Z) ≫ μ G Y Z) := by
    have h := map_tensorHom_comp_dagger_μ G hG (𝟙 X) (tensorGram G Y Z)
    rwa [id_tensorHom, G.map_id, id_tensorHom, map_tensorGram] at h
  -- the adjoint of the associativity law of `μ`
  have h3 : dagger (μ G (X ⊗ Y) Z) ≫ dagger (μ G X Y) ▷ G.obj Z ≫
      (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom =
      G.map (α_ X Y Z).hom ≫ dagger (μ G X (Y ⊗ Z)) ≫ G.obj X ◁ dagger (μ G Y Z) := by
    have h := congrArg dagger (Functor.LaxMonoidal.associativity G X Y Z)
    simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerRight,
      IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_associator, Category.assoc] at h
    rw [← hG, IsUnitaryFusion.dagger_associator] at h
    rw [← cancel_epi (G.map (α_ X Y Z).inv), reassoc_of% h, Iso.inv_hom_id, Category.comp_id,
      ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, Category.id_comp]
  apply G.map_injective
  calc G.map (tensorGram G X Y ▷ Z ≫ tensorGram G (X ⊗ Y) Z ≫ (α_ X Y Z).hom)
      = (G.map (tensorGram G X Y ▷ Z) ≫ dagger (μ G (X ⊗ Y) Z)) ≫ μ G (X ⊗ Y) Z ≫
          G.map (α_ X Y Z).hom := by
        rw [G.map_comp, G.map_comp, map_tensorGram]
        simp only [Category.assoc]
    _ = dagger (μ G (X ⊗ Y) Z) ≫ dagger (μ G X Y) ▷ G.obj Z ≫
          (μ G X Y ▷ G.obj Z ≫ μ G (X ⊗ Y) Z ≫ G.map (α_ X Y Z).hom) := by
        rw [h1, comp_whiskerRight]
        simp only [Category.assoc]
    _ = (dagger (μ G (X ⊗ Y) Z) ≫ dagger (μ G X Y) ▷ G.obj Z ≫
          (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom) ≫ G.obj X ◁ μ G Y Z ≫ μ G X (Y ⊗ Z) := by
        rw [Functor.LaxMonoidal.associativity]
        simp only [Category.assoc]
    _ = G.map (α_ X Y Z).hom ≫ (dagger (μ G X (Y ⊗ Z)) ≫
          G.obj X ◁ (dagger (μ G Y Z) ≫ μ G Y Z)) ≫ μ G X (Y ⊗ Z) := by
        rw [h3, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
    _ = G.map ((α_ X Y Z).hom ≫ X ◁ tensorGram G Y Z ≫ tensorGram G X (Y ⊗ Z)) := by
        rw [← h2, G.map_comp, G.map_comp, map_tensorGram]
        simp only [Category.assoc]

/-- A full and faithful monoidal dagger functor between C*-fusion categories becomes a unitary
monoidal functor after conjugation by a family of automorphisms of its values. -/
theorem exists_isUnitaryMonoidalFunctor_conjFunctor (hG : IsDaggerFunctor G) :
    ∃ w : ∀ X, G.obj X ≅ G.obj X, IsUnitaryMonoidalFunctor (conjFunctor G w) := by
  obtain ⟨u, hnat, hiso, hsa, hpos, hmul⟩ :=
    exists_positive_primitive_of_twoCocycle (tensorGram G)
      (fun f g => tensorHom_comp_tensorGram G hG f g) (dagger_tensorGram G hG)
      (isIso_tensorGram G) (fun _ _ _ _ g hg => tensorGram_pos G hG g hg)
      (tensorGram_cocycle G hG)
  -- square roots of the `u X`
  have hs : ∀ X : C, ∃ s : X ⟶ X, IsIso s ∧ u X = s ≫ dagger s := fun X =>
    have := hiso X
    exists_isIso_eq_comp_dagger_of_forall_simple (u X) (hsa X) fun S _ g => hpos X S g
  choose s hs₁ hs₂ using hs
  let w : ∀ X, G.obj X ≅ G.obj X := fun X => G.mapIso (@asIso _ _ _ _ (s X) (hs₁ X))
  have hw : ∀ X, (w X).hom ≫ dagger (w X).hom = G.map (u X) := fun X => by
    change G.map (s X) ≫ dagger (G.map (s X)) = G.map (u X)
    rw [← hG, ← G.map_comp, ← hs₂]
  have hR1 : ∀ {X Y : C} (f : X ⟶ Y), G.map (dagger f) ≫ (w X).hom ≫ dagger (w X).hom =
      (w Y).hom ≫ dagger (w Y).hom ≫ dagger (G.map f) := by
    intro X Y f
    rw [hw, ← Category.assoc (w Y).hom, hw, ← hG, ← G.map_comp, ← G.map_comp, hnat (dagger f)]
  have hR2 : ∀ X Y : C, μ G X Y ≫ ((w (X ⊗ Y)).hom ≫ dagger (w (X ⊗ Y)).hom) ≫
      dagger (μ G X Y) = ((w X).hom ≫ dagger (w X).hom) ⊗ₘ ((w Y).hom ≫ dagger (w Y).hom) := by
    intro X Y
    rw [hw, hw, hw]
    have h1 : u (X ⊗ Y) ≫ tensorGram G X Y = u X ⊗ₘ u Y := by
      have h := congrArg dagger (hmul X Y)
      rwa [dagger_comp, hsa, dagger_tensorGram G hG, IsUnitaryFusion.dagger_tensorHom, hsa,
        hsa] at h
    have h2 : G.map (u (X ⊗ Y)) ≫ dagger (μ G X Y) = G.map (u X ⊗ₘ u Y) ≫ δ G X Y := by
      rw [← h1, G.map_comp, map_tensorGram, Category.assoc, Category.assoc,
        Functor.Monoidal.μ_δ, Category.comp_id]
    rw [h2, ← μ_natural_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have hdag : IsDaggerFunctor (conjFunctor G w) := isDaggerFunctor_conjFunctor G w hR1
  have hμ := dagger_μ_conjFunctor G w hR2
  exact ⟨w, hdag, hμ, dagger_ε_of_dagger_μ (conjFunctor G w) hdag hμ⟩

/-- A `ℂ`-linear monoidal functor between C*-fusion categories that is full and faithful becomes
a unitary monoidal functor after two conjugations by automorphisms of its values: the first
makes it a dagger functor, the second makes its structure isomorphisms unitary. -/
theorem exists_isUnitaryMonoidalFunctor_conjFunctor_conjFunctor (F : C ⥤ D) [F.Monoidal]
    [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful] :
    ∃ (w₁ : ∀ X, F.obj X ≅ F.obj X)
      (w₂ : ∀ X, (conjFunctor F w₁).obj X ≅ (conjFunctor F w₁).obj X),
      IsUnitaryMonoidalFunctor (conjFunctor (conjFunctor F w₁) w₂) := by
  obtain ⟨w₁, h₁⟩ := exists_isDaggerFunctor_conjFunctor F
  have : (conjFunctor F w₁).Full := Functor.Full.of_iso (conjFunctorIso F w₁)
  have : (conjFunctor F w₁).Faithful := Functor.Faithful.of_iso (conjFunctorIso F w₁)
  obtain ⟨w₂, h₂⟩ := exists_isUnitaryMonoidalFunctor_conjFunctor (conjFunctor F w₁) h₁
  exact ⟨w₁, w₂, h₂⟩

/-- A `ℂ`-linear braided monoidal functor between braided C*-fusion categories that is full and
faithful is isomorphic, by a monoidal natural isomorphism, to a braided monoidal functor that is
unitary. -/
theorem exists_braided_iso_isUnitaryMonoidalFunctor [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful] :
    ∃ (G : C ⥤ D) (_ : G.Braided) (i : F ≅ G),
      NatTrans.IsMonoidal i.hom ∧ IsUnitaryMonoidalFunctor G := by
  obtain ⟨w₁, w₂, h⟩ := exists_isUnitaryMonoidalFunctor_conjFunctor_conjFunctor F
  refine ⟨conjFunctor (conjFunctor F w₁) w₂, inferInstance,
    conjFunctorIso F w₁ ≪≫ conjFunctorIso (conjFunctor F w₁) w₂, ?_, h⟩
  rw [Iso.trans_hom]
  infer_instance

end TensorCat
