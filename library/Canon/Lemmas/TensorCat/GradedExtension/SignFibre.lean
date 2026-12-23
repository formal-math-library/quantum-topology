/-
A twist of the graded vector spaces without a fibre functor.
-/
import Canon.Lemmas.TensorCat.GradedExtension.SignTwistExample
import Canon.TensorCat.GradedExtension.Realisation
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The twist by the sign has no fibre functor

* `TensorCat.SignTwistExample.isEmpty_fibreFunctor`: an extension twisted equivalent by the sign
  to the vector spaces graded by `ℤ/2` has no linear tensor functor to the vector spaces.
-/

noncomputable section

namespace TensorCat.SignTwistExample

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe u v w

/-- A line commutes with a form on its square. -/
theorem fgModuleCat_snake {k : Type u} [Field k] {X : FGModuleCat.{u} k}
    (hX : Module.finrank k X.obj = 1) (f : X ⊗ X ⟶ 𝟙_ (FGModuleCat.{u} k)) :
    (α_ X X X).hom ≫ X ◁ f ≫ (ρ_ X).hom = f ▷ X ≫ (λ_ X).hom := by
  obtain ⟨b, -, hb⟩ := finrank_eq_one_iff'.1 hX
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro x y z
  obtain ⟨r, rfl⟩ := hb x
  obtain ⟨s, rfl⟩ := hb y
  obtain ⟨t, rfl⟩ := hb z
  change (f.hom.hom ((s • b) ⊗ₜ[k] (t • b)) : k) • (r • b) =
    (f.hom.hom ((r • b) ⊗ₜ[k] (s • b)) : k) • (t • b)
  simp only [TensorProduct.smul_tmul_smul, map_smul, smul_smul, smul_eq_mul]
  congr 1
  ring

/-- A monoidal functor carries a snake with a scalar to a snake with the same scalar. -/
theorem map_snake {k : Type u} [Field k] {A B : Type*} [Category A] [Category B] [Preadditive A]
    [Preadditive B] [Linear k A] [Linear k B] [MonoidalCategory A] [MonoidalCategory B]
    (F : A ⥤ B) [F.Additive] [F.Linear k] [F.Monoidal] {x : A} (f : x ⊗ x ⟶ 𝟙_ A) (r : k)
    (h : r • ((α_ x x x).hom ≫ x ◁ f ≫ (ρ_ x).hom) = f ▷ x ≫ (λ_ x).hom) :
    let f' := μ F x x ≫ F.map f ≫ η F
    r • ((α_ (F.obj x) (F.obj x) (F.obj x)).hom ≫ F.obj x ◁ f' ≫ (ρ_ (F.obj x)).hom) =
      f' ▷ F.obj x ≫ (λ_ (F.obj x)).hom := by
  intro f'
  have e := congrArg (fun g => μ F x x ▷ F.obj x ≫ μ F (x ⊗ x) x ≫ F.map g) h
  simp only [Functor.map_smul, Linear.comp_smul, Functor.map_comp] at e
  rw [Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc,
    ← μ_natural_left_assoc] at e
  convert e using 1
  · simp [f']
  · simp [f']

/-- Through a functor with a tensorator that twists the associativity at `x` by `r`, a snake of
`x` becomes a snake with the scalar `r`. -/
theorem twist_snake {k : Type u} [Field k] {A B : Type*} [Category A] [Category B] [Preadditive A]
    [Preadditive B] [Linear k A] [Linear k B] [MonoidalCategory A] [MonoidalCategory B]
    (U : A ⥤ B) [U.Additive] [U.Linear k] (J : ∀ a b, U.obj a ⊗ U.obj b ≅ U.obj (a ⊗ b))
    (hJ : ∀ {a a' b b' : A} (f : a ⟶ a') (f' : b ⟶ b'),
      (U.map f ⊗ₘ U.map f') ≫ (J a' b').hom = (J a b).hom ≫ U.map (f ⊗ₘ f'))
    (u : 𝟙_ B ≅ U.obj (𝟙_ A)) {x : A} (r : k) (φ : x ⊗ x ⟶ 𝟙_ A)
    (hr : (J x x).hom ▷ U.obj x ≫ (J (x ⊗ x) x).hom ≫ U.map (r • (α_ x x x).hom) =
      (α_ (U.obj x) (U.obj x) (U.obj x)).hom ≫ U.obj x ◁ (J x x).hom ≫ (J x (x ⊗ x)).hom)
    (hl : u.hom ▷ U.obj x ≫ (J (𝟙_ A) x).hom ≫ U.map (λ_ x).hom = (λ_ (U.obj x)).hom)
    (hρ : U.obj x ◁ u.hom ≫ (J x (𝟙_ A)).hom ≫ U.map (ρ_ x).hom = (ρ_ (U.obj x)).hom)
    (hφ : (α_ x x x).hom ≫ x ◁ φ ≫ (ρ_ x).hom = φ ▷ x ≫ (λ_ x).hom) :
    let f := (J x x).hom ≫ U.map φ ≫ u.inv
    (α_ (U.obj x) (U.obj x) (U.obj x)).hom ≫ U.obj x ◁ f ≫ (ρ_ (U.obj x)).hom =
      r • (f ▷ U.obj x ≫ (λ_ (U.obj x)).hom) := by
  intro f
  have n₁ := hJ φ (𝟙 x)
  have n₂ := hJ (𝟙 x) φ
  simp only [CategoryTheory.Functor.map_id, tensorHom_id, id_tensorHom] at n₁ n₂
  have h := congrArg (fun m => m ≫ U.map (x ◁ φ ≫ (ρ_ x).hom)) hr
  simp only [Category.assoc] at h
  rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    ← Functor.map_comp, hφ, Functor.map_comp, ← reassoc_of% n₁, Functor.map_comp,
    ← reassoc_of% n₂] at h
  have l : (J (𝟙_ A) x).hom ≫ U.map (λ_ x).hom = u.inv ▷ U.obj x ≫ (λ_ (U.obj x)).hom := by
    rw [← hl, inv_hom_whiskerRight_assoc]
  have l' : (J x (𝟙_ A)).hom ≫ U.map (ρ_ x).hom = U.obj x ◁ u.inv ≫ (ρ_ (U.obj x)).hom := by
    rw [← hρ, whiskerLeft_inv_hom_assoc]
  rw [l, l'] at h
  simpa [f] using h.symm

/-- Composition through an object with one line. -/
theorem mat_comp_line {X Y Z : VecG ℂ (1 : groupCohomology.mulCocycles₃ Z2 ℂˣ)} [Subsingleton Y.ι]
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : X.ι) (q : Z.ι) (y : Y.ι) :
    VecG.mat (f ≫ g) p q = VecG.mat f p y * VecG.mat g y q := by
  rw [VecG.mat_comp_apply, Fintype.sum_subsingleton _ y]

theorem neg_one_smul_eq {M : Type*} [AddCommGroup M] [Module ℂ M] {a b : M} {r : ℂ}
    (h : a = r • b) (hr : r = -1) : (-1 : ℂ) • a = b := by
  subst h hr
  rw [smul_smul, neg_mul_neg, one_mul, one_smul]

variable {P : Type w} [Category.{v} P] [MonoidalCategory P] {S : BrauerPicardPresentation ℂ base P}
  {T : MonoidalFunctor (Discrete Z2) P}

/-- **No fibre functor on the twist by the sign.** -/
theorem isEmpty_fibreFunctor (R : extension.Realisation S T) {R' : RealisedExtension S T}
    (t : RealisedExtension.TwistEquiv sign ⟨extension, R⟩ R')
    (F : R'.extension.total.carrier ⥤ FGModuleCat.{0} ℂ) [F.Additive] [F.Linear ℂ] :
    IsEmpty F.Monoidal := ⟨fun _ => by
  let g : Z2 := Multiplicative.ofAdd 1
  let D := VecG ℂ (1 : groupCohomology.mulCocycles₃ Z2 ℂˣ)
  let x : D := VecG.single ℂ (1 : groupCohomology.mulCocycles₃ Z2 ℂˣ) g
  have hg : g * g = 1 := by decide
  let e : PUnit.{1} × PUnit.{1} ≃ PUnit.{1} := Equiv.punitProd PUnit
  let φ : x ⊗ x ≅ 𝟙_ D := VecG.monoIso (X := x ⊗ x) (Y := 𝟙_ D) e (fun _ => hg.symm) fun _ => 1
  have hφ : (α_ x x x).hom ≫ x ◁ φ.hom ≫ (ρ_ x).hom = φ.hom ▷ x ≫ (λ_ x).hom := by
    apply VecG.hom_ext
    rintro ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ ⟨⟩
    have : Subsingleton (x ⊗ 𝟙_ D : D).ι := inferInstanceAs (Subsingleton (PUnit.{1} × PUnit.{1}))
    have : Subsingleton (𝟙_ D ⊗ x : D).ι := inferInstanceAs (Subsingleton (PUnit.{1} × PUnit.{1}))
    refine (VecG.mat_associator_hom_comp x x x _ _ _).trans ?_
    refine (congrArg (_ * ·) (mat_comp_line (x ◁ φ.hom) (ρ_ x).hom _ _ (⟨⟩, ⟨⟩))).trans ?_
    refine Eq.trans ?_ (mat_comp_line (φ.hom ▷ x) (λ_ x).hom _ _ (⟨⟩, ⟨⟩)).symm
    refine (congrArg (· * _) (Units.val_one (α := ℂ))).trans ((one_mul _).trans ?_)
    refine congr_arg₂ (· * ·) ?_ ?_
    · exact ((VecG.mat_whiskerLeft x φ.hom _ _).trans (if_pos rfl)).trans
        ((VecG.mat_whiskerRight φ.hom x _ _).trans (if_pos rfl)).symm
    · refine ((VecG.mat_rightUnitor_hom x (⟨⟩, ⟨⟩) ⟨⟩).trans (if_pos rfl)).trans ?_
      refine Eq.trans ?_ ((VecG.mat_leftUnitor_hom x (⟨⟩, ⟨⟩) ⟨⟩).trans (if_pos rfl)).symm
      change ((1 : ℂˣ) : ℂ) = (((1 : ℂˣ))⁻¹ : ℂˣ)
      simp
  let U : D ⥤ R'.extension.total.carrier := t.functor
  have : U.Additive := t.isRightExactLinear.1
  have : U.Linear ℂ := t.isRightExactLinear.2.1
  obtain ⟨u, hu⟩ := t.exists_unitIso
  let f := (t.tensorIso x x).hom ≫ U.map φ.hom ≫ u.inv
  have hx : (⟨extension, R⟩ : RealisedExtension S T).extension.grading.component g x := fun _ => rfl
  have hs : ((sign g g g : ℂˣ) : ℂ) = -1 := by simp [sign, g]
  have h0 := twist_snake (A := D) U t.tensorIso (fun f f' => t.tensorIso_naturality f f') u (x := x)
    ((sign g g g : ℂˣ) : ℂ) φ.hom (t.tensorIso_assoc hx hx hx) (hu x).1 (hu x).2 hφ
  have hU : (-1 : ℂ) • ((α_ (U.obj x) (U.obj x) (U.obj x)).hom ≫ U.obj x ◁ f ≫
      (ρ_ (U.obj x)).hom) = f ▷ U.obj x ≫ (λ_ (U.obj x)).hom := neg_one_smul_eq h0 hs
  have h := map_snake F f (-1 : ℂ) hU
  let f' := μ F (U.obj x) (U.obj x) ≫ F.map f ≫ η F
  have hfi : IsIso f' := by
    have : IsIso f := (t.tensorIso x x ≪≫ U.mapIso φ ≪≫ u.symm).isIso_hom
    dsimp [f']; infer_instance
  have hK : Module.finrank ℂ (F.obj (U.obj x)).obj = 1 := by
    have h := (FGModuleCat.isoToLinearEquiv (asIso f')).finrank_eq
    have h' : Module.finrank ℂ (F.obj (U.obj x)).obj * Module.finrank ℂ (F.obj (U.obj x)).obj = 1 :=
      Module.finrank_tensorProduct.symm.trans (h.trans (Module.finrank_self ℂ))
    exact Nat.eq_one_of_mul_eq_one_right h'
  change _ = f' ▷ _ ≫ _ at h
  rw [← fgModuleCat_snake hK f'] at h
  have hn : (α_ (F.obj (U.obj x)) (F.obj (U.obj x)) (F.obj (U.obj x))).hom ≫
      F.obj (U.obj x) ◁ f' ≫ (ρ_ (F.obj (U.obj x))).hom ≠ 0 := fun h0 => by
    obtain ⟨b, hb0, -⟩ := finrank_eq_one_iff'.1 hK
    have : 𝟙 (F.obj (U.obj x)) = 0 := by
      rw [← IsIso.inv_hom_id ((α_ (F.obj (U.obj x)) (F.obj (U.obj x)) (F.obj (U.obj x))).hom ≫
        F.obj (U.obj x) ◁ f' ≫ (ρ_ (F.obj (U.obj x))).hom)]
      exact (congrArg _ h0).trans Limits.comp_zero
    exact hb0 (congrArg (fun m : F.obj (U.obj x) ⟶ F.obj (U.obj x) => m.hom.hom b) this)
  exact absurd (smul_left_injective ℂ hn (h.trans (one_smul ℂ _).symm))
    (by norm_num)⟩

end TensorCat.SignTwistExample

end
