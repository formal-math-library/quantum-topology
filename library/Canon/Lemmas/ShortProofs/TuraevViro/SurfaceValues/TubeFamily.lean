/-
Families of colours that glue a circle bijectively.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeBijective
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeColours
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# Families that glue a circle

The sum over pairs of colours that makes the vertices of the tube does not depend on names or
isomorphism classes of the colours on the second disc.  So one representative of each simple
object of the centre, evaluated against its dual, glues a circle bijectively.

## Main results

* `tubeGlue_comp_iso`: isomorphic colours of the second disc.
* `bijective_tubeGlue_of_equiv`: families numbered by the simple objects of the centre.
* `bijective_tubeGlue_evaluation`: **simple colours evaluated against their duals.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat StateSum
open TuraevViro.Excision
open scoped TensorProduct DirectSum

section Change

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  {I : Type*} {z₁ z₂ z₂' : I → Center C} (π : ∀ i, (z₂ i).1 ⊗ (z₁ i).1 ⟶ 𝟙_ C)

open Classical in
/-- Isomorphic colours of the second disc give the same vertices of the tube. -/
theorem tubeGlue_comp_iso (a : ∀ i, z₂' i ≅ z₂ i) (A B : C) :
    tubeGlue k z₁ z₂ π A B ∘ₗ (DFinsupp.mapRange.linearEquiv fun i => TensorProduct.congr
      (LinearEquiv.refl k (𝟙_ C ⟶ (z₁ i).1 ⊗ A))
      (Linear.homCongr k (Iso.refl (𝟙_ C))
        (whiskerRightIso ((Center.forget C).mapIso (a i)) B))).toLinearMap =
      tubeGlue k z₁ z₂' (fun i => (a i).hom.f ▷ (z₁ i).1 ≫ π i) A B := by
  refine DirectSum.linearMap_ext k fun i => TensorProduct.ext' fun x y => funext fun κ => ?_
  let Q := DFinsupp.mapRange.linearEquiv fun i => TensorProduct.congr
      (LinearEquiv.refl k (𝟙_ C ⟶ (z₁ i).1 ⊗ A))
      (Linear.homCongr k (Iso.refl (𝟙_ C))
        (whiskerRightIso ((Center.forget C).mapIso (a i)) B))
  have hQ : Q (DirectSum.lof k I (fun i => (𝟙_ C ⟶ (z₁ i).1 ⊗ A) ⊗[k] (𝟙_ C ⟶ (z₂' i).1 ⊗ B))
      i (x ⊗ₜ[k] y)) = DirectSum.lof k I
        (fun i => (𝟙_ C ⟶ (z₁ i).1 ⊗ A) ⊗[k] (𝟙_ C ⟶ (z₂ i).1 ⊗ B)) i
        (x ⊗ₜ[k] (y ≫ (a i).hom.f ▷ B)) := by
    change Q (DFinsupp.single i (x ⊗ₜ[k] y)) = DFinsupp.single i _
    simp only [Q, DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, Linear.homCongr_apply]
    simp
    rfl
  have h₁ := tubeGlue_lof_tmul k z₁ z₂ π A B i x (y ≫ (a i).hom.f ▷ B) κ
  have h₂ := tubeGlue_lof_tmul k z₁ z₂' (fun i => (a i).hom.f ▷ (z₁ i).1 ≫ π i) A B i x y κ
  have h₃ : circleVertex (z₂ i) (contractLeg (π i) x) (y ≫ (a i).hom.f ▷ B) κ.out =
      circleVertex (z₂' i) (contractLeg ((a i).hom.f ▷ (z₁ i).1 ≫ π i) x) y κ.out :=
    (circleVertex_comp_whiskerRight (a i).hom _ _ _).trans
      (congrArg (fun R => circleVertex (z₂' i) R y κ.out) (comp_contractLeg _ _ _))
  exact (congrArg (fun t => tubeGlue k z₁ z₂ π A B t κ) hQ).trans (h₁.trans (h₃.trans h₂.symm))

open Classical in
/-- The families of colours may be renamed. -/
theorem bijective_tubeGlue_comp {J : Type*} (σ : J ≃ I) {A B : C}
    (h : Function.Bijective (tubeGlue k (z₁ ∘ σ) (z₂ ∘ σ) (fun j => π (σ j)) A B)) :
    Function.Bijective (tubeGlue k z₁ z₂ π A B) := by
  let M := fun i : I => (𝟙_ C ⟶ (z₁ i).1 ⊗ A) ⊗[k] (𝟙_ C ⟶ (z₂ i).1 ⊗ B)
  let F := DirectSum.toModule k J (⨁ i, M i) fun j => DirectSum.lof k I M (σ j)
  have hF : Function.Bijective F := by
    refine ⟨fun x y hxy => DFinsupp.ext fun j => ?_, fun y => ?_⟩
    · have key : ∀ z : ⨁ j : J, M (σ j), F z (σ j) = z j := fun z => by
        induction z using DirectSum.induction_on with
        | zero => simp
        | add z z' hz hz' => simp [hz, hz']
        | of l m =>
          rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
          by_cases hl : l = j
          · subst hl
            simp [DirectSum.lof_eq_of]
          · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of,
              DirectSum.of_eq_of_ne _ _ _ (σ.injective.ne (Ne.symm hl)),
              DirectSum.of_eq_of_ne _ _ _ (Ne.symm hl)]
      exact (key x).symm.trans ((congrArg (· (σ j)) hxy).trans (key y))
    · induction y using DirectSum.induction_on with
      | zero => exact ⟨0, map_zero F⟩
      | add y y' hy hy' =>
        obtain ⟨x, rfl⟩ := hy
        obtain ⟨x', rfl⟩ := hy'
        exact ⟨x + x', map_add F x x'⟩
      | of i m =>
        obtain ⟨j, rfl⟩ := σ.surjective i
        refine ⟨DirectSum.lof k J (fun j => M (σ j)) j m, ?_⟩
        simp only [F, DirectSum.toModule_lof]
        rfl
  have key : tubeGlue k z₁ z₂ π A B ∘ₗ F =
      tubeGlue k (z₁ ∘ σ) (z₂ ∘ σ) (fun j => π (σ j)) A B :=
    DirectSum.linearMap_ext k fun j => TensorProduct.ext' fun x y => funext fun κ =>
      (congrFun (congrArg (tubeGlue k z₁ z₂ π A B)
        (DirectSum.toModule_lof (φ := fun j => DirectSum.lof k I M (σ j)) k j
          (x ⊗ₜ[k] y))) κ).trans
        ((tubeGlue_lof_tmul k z₁ z₂ π A B (σ j) x y κ).trans
          (tubeGlue_lof_tmul k (z₁ ∘ σ) (z₂ ∘ σ) (fun j => π (σ j)) A B j x y κ).symm)
  have hc : Function.Bijective (tubeGlue k z₁ z₂ π A B ∘ F) := by
    rw [← LinearMap.coe_comp, key]
    exact h
  exact (Function.Bijective.of_comp_iff _ hF).1 hc

end Change

section Simples

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (hdim : (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) ≠ 0)
  {J : Type t} (σ : J ≃ SimpleClass (DrinfeldCenter C))

include hdim in
/-- Colours on the second disc isomorphic to one representative of each simple object of the
centre, paired exactly with those on the first, glue a circle bijectively. -/
theorem bijective_tubeGlue_of_equiv {z₁ : J → Center C} {z₂ : J → DrinfeldCenter C}
    (a : ∀ j, z₂ j ≅ (σ j).out) (π : ∀ j, (z₂ j : Center C).1 ⊗ (z₁ j).1 ⟶ 𝟙_ C)
    (hπ : ∀ j (W : C), Function.Bijective fun φ : 𝟙_ C ⟶ (z₁ j).1 ⊗ W => contractLeg (π j) φ)
    (A B : C) :
    Function.Bijective (tubeGlue k z₁ (fun j => (z₂ j : Center C)) π A B) := by
  refine bijective_tubeGlue_comp k π σ.symm ?_
  let b : ∀ c, (c.out : Center C) ≅ (z₂ (σ.symm c) : Center C) := fun c =>
    (eqToIso (congrArg (fun c => (c.out : DrinfeldCenter C)) (σ.apply_symm_apply c).symm) ≪≫
      (a (σ.symm c)).symm)
  have h : Function.Bijective (tubeGlue k (fun c => z₁ (σ.symm c))
      (fun c : SimpleClass (DrinfeldCenter C) => (c.out : Center C))
      (fun c => (b c).hom.f ▷ (z₁ (σ.symm c)).1 ≫ π (σ.symm c)) A B) :=
    bijective_tubeGlue k hdim _ _ (fun c W => by
      let e := Iso.homFromEquiv (Z := (W : C)) ((Center.forget C).mapIso (b c)).symm
      refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
        (e.bijective.comp (hπ (σ.symm c) W))
      exact comp_contractLeg _ _ _) A B
  rw [← tubeGlue_comp_iso k _ b A B] at h
  exact (Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)).1 h

include hdim in
/-- **One representative of each simple object of the centre, evaluated against its dual, glues a
circle bijectively.** -/
theorem bijective_tubeGlue_evaluation {z : J → DrinfeldCenter C} (a : ∀ j, z j ≅ (σ j).out)
    (A B : C) :
    Function.Bijective (tubeGlue k (fun j => (z j : Center C))
      (fun j => (((z j)ᘁ : DrinfeldCenter C) : Center C))
      (fun j => (ε_ (z j) ((z j)ᘁ : DrinfeldCenter C)).f) A B) := by
  have hZ : IsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion k (inferInstance : IsFusion k C) <| by
      rwa [PivotalCategoryB.categoryDim]
  have ha : ∀ j, Nonempty (((z j)ᘁ : DrinfeldCenter C) ≅ (SimpleClass.dual k (σ j)).out) :=
    fun j => by
      obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k (σ j)
      let _ := p
      exact ⟨rightDualIso inferInstance (exactPairingCongrLeft (a j))⟩
  exact bijective_tubeGlue_of_equiv k hdim
    (σ.trans (Function.Involutive.toPerm _ (SimpleClass.dual_involutive k))) (fun j => (ha j).some)
    (fun j => (ε_ (z j) ((z j)ᘁ : DrinfeldCenter C)).f)
    (fun j W => bijective_contractLeg ((z j : Center C).1) (((z j : Center C).1)ᘁ : C) W) A B

end Simples

end ShortProofs.TuraevViroExtended
