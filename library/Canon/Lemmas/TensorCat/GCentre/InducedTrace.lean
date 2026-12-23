/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.TensorCat.GCentre.InductionAdjoint
import Canon.Lemmas.TensorCat.GCentre.Pivotal
import Canon.Lemmas.TensorCat.GCentre.SegmentDual

/-!
# Traces through induced objects

Let `S` represent the simple objects of degree `1` of a spherical graded category `C`, with
dimensions `d i`, and let `V` be an object of the `G`-centre. The trace of a morphism from `V` to
the induction of an object `W` followed by a morphism back to `V` is `∑ i, d i * d i` times the
trace of an endomorphism of the dual `W'` of `W`
(`Grading.GCentre.scalarTraceForm_comp_induced`).

* `Grading.GCentre.coevaluation_descComp`: the parts at `Z` of two morphisms out of induced objects,
  paired by a morphism of the centre, give the loop `Z` times the pairing of the restrictions.
* `Grading.GCentre.rightMate_whiskerRight_bent`: the mate of a morphism of the centre is a morphism
  of the centre, for pairings that commute with the half-braidings.
-/

universe w w' v u

noncomputable section

namespace StateSum

open CategoryTheory MonoidalCategory TensorCat

attribute [local instance] PivotalCategoryB.leftDualPairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {X : C}

/-- The trace form times the identity of the unit object is the left trace. -/
theorem scalarTraceForm_smul_id (f : X ⟶ X) :
    scalarTraceForm k X f • 𝟙 (𝟙_ C) = PivotalCategoryB.leftTrace f := by
  rw [← sphericalTrace_eq_scalarTraceForm, sphericalTrace_smul_id]

/-- The trace of an endomorphism of a dual object `Xᘁ`, closed with the object `X` itself. -/
theorem scalarTraceForm_rightDual_smul_id (f : (Xᘁ : C) ⟶ (Xᘁ : C)) :
    scalarTraceForm k (Xᘁ : C) f • 𝟙 (𝟙_ C) = η_ X (Xᘁ : C) ≫ X ◁ f ≫ ε_ (Xᘁ : C) X := by
  rw [scalarTraceForm_smul_id, PivotalCategoryB.leftTrace_eq,
    ← Pivotal.leftTrace_eq_of_matesAgree _ _ _ (PivotalCategoryB.matesAgree_id_rightDual X)]
  rfl

end StateSum

namespace TensorCat.Grading.GCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open CenterInduction Pivotal

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] {γ : Grading G C}

section Comm

omit [RightRigidCategory C]

/-- The parts at `Z` of two morphisms out of induced objects, paired by a morphism `e` that
commutes with the half-braidings: the loop `Z` closes around the pairing of the two morphisms. -/
theorem coevaluation_descComp {V N : γ.GCentre} (e : V.1 ⊗ N.1 ⟶ 𝟙_ C) {W W' : C}
    [ExactPairing W W'] (Φ : W ⟶ V.1) (Ψ : W' ⟶ N.1) (Z Z' : C) (hZ : γ.component 1 Z)
    [ExactPairing Z Z'] [ExactPairing Z' Z]
    (he : e ▷ Z ≫ (λ_ Z).hom ≫ (ρ_ Z).inv = (α_ V.1 N.1 Z).hom ≫ V.1 ◁ (N.2.β Z hZ).hom ≫
      (α_ V.1 Z N.1).inv ≫ (V.2.β Z hZ).hom ▷ N.1 ≫ (α_ Z V.1 N.1).hom ≫ Z ◁ e)
    {t c : k} (ht : η_ Z' Z ≫ ε_ Z Z' = t • 𝟙 _) (hc : η_ W W' ≫ (Φ ⊗ₘ Ψ) ≫ e = c • 𝟙 _) :
    η_ (Z' ⊗ W ⊗ Z) (Z' ⊗ W' ⊗ Z) ≫ (descComp V Φ Z Z' hZ ⊗ₘ descComp N Ψ Z Z' hZ) ≫ e =
      (t * c) • 𝟙 _ := by
  -- the inner coevaluation of `Z` and the second evaluation form a zigzag
  have step : ∀ {A B X Y : C} (D : A ⊗ Z ⟶ X) (g : B ⟶ Z ⊗ Y),
      𝟙 _ ⊗≫ A ◁ η_ Z Z' ▷ B ⊗≫ D ▷ (Z' ⊗ B) ⊗≫ X ◁ Z' ◁ g ⊗≫ X ◁ ε_ Z Z' ▷ Y ⊗≫ 𝟙 (X ⊗ Y) =
        A ◁ g ⊗≫ D ▷ Y := by
    intro A B X Y D g
    calc
      _ = 𝟙 _ ⊗≫ A ◁ η_ Z Z' ▷ B ⊗≫ ((D ▷ Z') ▷ B ≫ (X ⊗ Z') ◁ g) ⊗≫ X ◁ ε_ Z Z' ▷ Y ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (η_ Z Z' ▷ B ≫ (Z ⊗ Z') ◁ g) ⊗≫ (D ▷ (Z' ⊗ Z) ≫ X ◁ ε_ Z Z') ▷ Y ⊗≫
            𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = A ◁ g ⊗≫ A ◁ (η_ Z Z' ▷ Z ⊗≫ Z ◁ ε_ Z Z') ▷ Y ⊗≫ D ▷ Y := by
        rw [← whisker_exchange, ← whisker_exchange]; monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hN : descComp N Ψ Z Z' hZ = Z' ◁ (Ψ ▷ Z ≫ (N.2.β Z hZ).hom) ≫ (α_ Z' Z N.1).inv ≫
      ε_ Z Z' ▷ N.1 ≫ (λ_ N.1).hom := rfl
  rw [summandPairing_coevaluation, MonoidalCategory.tensorHom_def]
  refine Eq.trans ?_ ((congrArg (fun t => η_ Z' Z ⊗≫ Z' ◁ η_ W W' ▷ Z ⊗≫ t ≫ e)
    (step ((α_ Z' W Z).hom ≫ descComp V Φ Z Z' hZ) (Ψ ▷ Z ≫ (N.2.β Z hZ).hom))).trans ?_)
  · rw [hN]
    monoidal
  calc
    _ = η_ Z' Z ⊗≫ Z' ◁ η_ W W' ▷ Z ⊗≫ Z' ◁ W ◁ Ψ ▷ Z ⊗≫
          Z' ◁ (W ◁ (N.2.β Z hZ).hom ≫ Φ ▷ (Z ⊗ N.1)) ⊗≫ Z' ◁ (V.2.β Z hZ).hom ▷ N.1 ⊗≫
            (ε_ Z Z' ▷ (V.1 ⊗ N.1) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 _ := by
      dsimp only [descComp]
      monoidal
    _ = η_ Z' Z ⊗≫ Z' ◁ η_ W W' ▷ Z ⊗≫ Z' ◁ W ◁ Ψ ▷ Z ⊗≫ Z' ◁ Φ ▷ (N.1 ⊗ Z) ⊗≫
          Z' ◁ ((α_ V.1 N.1 Z).hom ≫ V.1 ◁ (N.2.β Z hZ).hom ≫ (α_ V.1 Z N.1).inv ≫
            (V.2.β Z hZ).hom ▷ N.1 ≫ (α_ Z V.1 N.1).hom ≫ Z ◁ e) ⊗≫ ε_ Z Z' := by
      rw [whisker_exchange Φ, ← whisker_exchange (ε_ Z Z')]
      monoidal
    _ = η_ Z' Z ⊗≫ Z' ◁ η_ W W' ▷ Z ⊗≫ Z' ◁ (W ◁ Ψ ≫ Φ ▷ N.1) ▷ Z ⊗≫ Z' ◁ e ▷ Z ⊗≫
          ε_ Z Z' := by
      rw [← he]
      monoidal
    _ = η_ Z' Z ≫ Z' ◁ ((λ_ Z).inv ≫ (η_ W W' ≫ (Φ ⊗ₘ Ψ) ≫ e) ▷ Z ≫ (λ_ Z).hom) ≫ ε_ Z Z' := by
      rw [whisker_exchange, MonoidalCategory.tensorHom_def]
      monoidal
    _ = _ := by
      rw [hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, Iso.inv_hom_id, MonoidalLinear.whiskerLeft_smul,
        MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, ht,
        smul_smul, mul_comm]

omit [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] in
/-- Let `s'` and `s` commute with the evaluation of a pairing of `I` with `I'`. When a morphism
from an object of the centre to `I` intertwines its half-braiding with `s`, its mate intertwines
`s'` with the half-braiding of the dual. -/
theorem rightMate_whiskerRight_bent {V : γ.GCentre} {N I I' : C} [ExactPairing V.1 N]
    [ExactPairing I I'] {U : C} (hU : γ.component 1 U) (s : I ⊗ U ⟶ U ⊗ I) (s' : I' ⊗ U ⟶ U ⊗ I')
    (hs : (α_ I' I U).hom ≫ I' ◁ s ≫ (α_ I' U I).inv ≫ s' ▷ I ≫ (α_ U I' I).hom ≫ U ◁ ε_ I I' =
      ε_ I I' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv)
    (p : V.1 ⟶ I) (hp : p ▷ U ≫ s = (V.2.β U hU).hom ≫ U ◁ p) :
    rightMate V.1 N I I' p ▷ U ≫ V.2.bent N U hU = s' ≫ U ◁ rightMate V.1 N I I' p := by
  have key : ∀ t : I' ⊗ U ⟶ U ⊗ N, t = 𝟙 _ ⊗≫ (I' ⊗ U) ◁ η_ V.1 N ⊗≫
      (t ▷ V.1 ≫ (α_ U N V.1).hom ≫ U ◁ ε_ V.1 N ≫ (ρ_ U).hom) ▷ N ⊗≫ 𝟙 _ := by
    intro t
    symm
    calc
      _ = 𝟙 _ ⊗≫ ((I' ⊗ U) ◁ η_ V.1 N ≫ t ▷ (V.1 ⊗ N)) ⊗≫ U ◁ ε_ V.1 N ▷ N ⊗≫ 𝟙 _ := by
        monoidal
      _ = t ⊗≫ U ◁ (N ◁ η_ V.1 N ⊗≫ ε_ V.1 N ▷ N) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = t := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [key (_ ≫ V.2.bent N U hU), key (s' ≫ _)]
  refine congrArg (fun t => 𝟙 _ ⊗≫ (I' ⊗ U) ◁ η_ V.1 N ⊗≫ t ▷ N ⊗≫ 𝟙 (U ⊗ N)) ?_
  have hr := ExactPairing.rotate_evaluation V.1 N (V.2.β U hU).inv
  have hm := rightMate_evaluation V.1 N I I' p
  calc
    _ = 𝟙 _ ⊗≫ rightMate V.1 N I I' p ▷ (U ⊗ V.1) ⊗≫
          (ExactPairing.rotate V.1 N (V.2.β U hU).inv ▷ V.1 ≫ (α_ U N V.1).hom ≫ U ◁ ε_ V.1 N ≫
            (ρ_ U).hom) := by
      dsimp only [RelativeHalfBraiding.bent]
      monoidal
    _ = 𝟙 _ ⊗≫ (rightMate V.1 N I I' p ▷ (U ⊗ V.1) ≫ N ◁ (V.2.β U hU).inv) ⊗≫
          ε_ V.1 N ▷ U ⊗≫ 𝟙 _ := by
      rw [hr]
      monoidal
    _ = 𝟙 _ ⊗≫ I' ◁ (V.2.β U hU).inv ⊗≫ (rightMate V.1 N I I' p ▷ V.1 ≫ ε_ V.1 N) ▷ U ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ I' ◁ ((V.2.β U hU).inv ≫ p ▷ U) ⊗≫
          (ε_ I I' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv) ≫ (ρ_ U).hom := by
      rw [hm]
      monoidal
    _ = 𝟙 _ ⊗≫ I' ◁ ((V.2.β U hU).inv ≫ p ▷ U ≫ s) ⊗≫ s' ▷ I ⊗≫ U ◁ ε_ I I' ⊗≫ 𝟙 _ := by
      rw [← hs]
      monoidal
    _ = 𝟙 _ ⊗≫ ((I' ⊗ U) ◁ p ≫ s' ▷ I) ⊗≫ U ◁ ε_ I I' ⊗≫ 𝟙 _ := by
      rw [hp, Iso.inv_hom_id_assoc]
      monoidal
    _ = 𝟙 _ ⊗≫ s' ▷ V.1 ⊗≫ U ◁ (I' ◁ p ≫ ε_ I I') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [← hm]
      monoidal

end Comm

variable [PivotalCategoryB C]

omit [Linear k C] [MonoidalLinear k C] in
/-- The evaluation of an object of the centre with its dual, for the pivotal structure, commutes
with the half-braidings. -/
theorem leftDualPairing_evaluation_comm (V : γ.GCentre) (Z : C) (hZ : γ.component 1 Z) :
    ε_ (V.1ᘁ : C) V.1 ▷ Z ≫ (λ_ Z).hom ≫ (ρ_ Z).inv = (α_ V.1 (V.1ᘁ : C) Z).hom ≫
      V.1 ◁ V.2.bent (V.1ᘁ : C) Z hZ ≫ (α_ V.1 Z (V.1ᘁ : C)).inv ≫
        (V.2.β Z hZ).hom ▷ (V.1ᘁ : C) ≫ (α_ Z V.1 (V.1ᘁ : C)).hom ≫ Z ◁ ε_ (V.1ᘁ : C) V.1 := by
  let _ := rightRigid γ
  let _ := pivotal γ
  have e1 : RelativeCenter.Hom.f (ε_ (Vᘁ : γ.GCentre) V) = ε_ (V.1ᘁ : C) V.1 := rfl
  have h := RelativeCenter.Hom.comm (ε_ (Vᘁ : γ.GCentre) V) Z hZ
  rw [e1] at h
  refine h.trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))

variable [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  (hS : γ.IsRepresentativeSimples k 1 S) [∀ V, HasBiproduct (summand S (duals S) V)]

/-- The trace of a composite `V ⟶ indObj W ⟶ V` of two morphisms that commute with the
half-braidings is `∑ i, d i * d i` times the trace of an endomorphism of the dual `W'` of `W`: the
mate `indObj W' ⟶ W'` of the restriction of `g ≫ f` to `W`, itself restricted to `W'`. -/
theorem scalarTraceForm_comp_indObj {V : γ.GCentre} (W W' : C) [ExactPairing W W'] {d : Fin n → k}
    (hd : ∀ i, rightTrace (S i) ((S i)ᘁ : C) (𝟙 _) = d i • 𝟙 _) (hd0 : ∀ i, d i ≠ 0)
    (f : V.1 ⟶ indObj S (duals S) W) (g : indObj S (duals S) W ⟶ V.1)
    (hf : ∀ i, f ▷ S i ≫ indHom hS W (S i) ((S i)ᘁ : C) (hS.mem i) =
      (V.2.β (S i) (hS.mem i)).hom ≫ S i ◁ f)
    (hg : ∀ i, g ▷ S i ≫ (V.2.β (S i) (hS.mem i)).hom =
      indHom hS W (S i) ((S i)ᘁ : C) (hS.mem i) ≫ S i ◁ g) :
    letI := biprodPairing (summand S (duals S) W) (summand S (duals S) W') (fun i => (d i)⁻¹)
      fun i => inv_ne_zero (hd0 i)
    StateSum.scalarTraceForm k V.1 (f ≫ g) = (∑ i, d i * d i) *
      StateSum.scalarTraceForm k W' (indUnit hS W' ≫ rightMate W W' (indObj S (duals S) W)
        (indObj S (duals S) W') ((indUnit hS W ≫ g) ≫ f)) := by
  let P : ExactPairing (indObj S (duals S) W) (indObj S (duals S) W') :=
    biprodPairing (summand S (duals S) W) (summand S (duals S) W') (fun i => (d i)⁻¹)
      fun i => inv_ne_zero (hd0 i)
  let N : γ.GCentre := letI := rightRigid γ; (Vᘁ : γ.GCentre)
  let m : indObj S (duals S) W' ⟶ (V.1ᘁ : C) :=
    rightMate V.1 (V.1ᘁ : C) (indObj S (duals S) W) (indObj S (duals S) W') f
  let r : (V.1ᘁ : C) ⟶ W' := rightMate W W' V.1 (V.1ᘁ : C) (indUnit hS W ≫ g)
  have hm : ∀ i, m ▷ S i ≫ (N.2.β (S i) (hS.mem i)).hom =
      indHom hS W' (S i) ((S i)ᘁ : C) (hS.mem i) ≫ S i ◁ m := fun i =>
    rightMate_whiskerRight_bent (hS.mem i) _ _
      (segHom_segHom_biprodEv hS hS W W' hd hd0 hd hd0 (S i) ((S i)ᘁ : C) (hS.mem i) (one_mul 1))
      f (hf i)
  have hx : η_ W W' ≫ ((indUnit hS W ≫ g) ⊗ₘ (indUnit hS W' ≫ m)) ≫ ε_ (V.1ᘁ : C) V.1 =
      StateSum.scalarTraceForm k W' ((indUnit hS W' ≫ m) ≫ r) • 𝟙 (𝟙_ C) := by
    have h := coevaluation_rightMate W W' V.1 (V.1ᘁ : C) (indUnit hS W ≫ g)
    rw [StateSum.scalarTraceForm_comp_comm, StateSum.scalarTraceForm_rightDual_smul_id,
      MonoidalCategory.tensorHom_def, Category.assoc, ← reassoc_of% h,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
  have hterm : ∀ i, η_ (summand S (duals S) W i) (summand S (duals S) W' i) ≫
      (biproduct.ι (summand S (duals S) W) i ⊗ₘ biproduct.ι (summand S (duals S) W') i) ≫
        (g ⊗ₘ m) ≫ ε_ (V.1ᘁ : C) V.1 =
      (d i * StateSum.scalarTraceForm k W' ((indUnit hS W' ≫ m) ≫ r)) • 𝟙 (𝟙_ C) := by
    intro i
    have h1 : biproduct.ι (summand S (duals S) W) i ≫ g =
        descComp V (indUnit hS W ≫ g) (S i) ((S i)ᘁ : C) (hS.mem i) := by
      rw [← indIota_descHom hS, descHom_indUnit hS W V g hg, indIota_family]
    have h2 : biproduct.ι (summand S (duals S) W') i ≫ m =
        descComp N (indUnit hS W' ≫ m) (S i) ((S i)ᘁ : C) (hS.mem i) := by
      rw [← indIota_descHom hS, descHom_indUnit hS W' N m hm, indIota_family]
      rfl
    have h3 : η_ ((S i)ᘁ : C) (S i) ≫ ε_ (S i) ((S i)ᘁ : C) = d i • 𝟙 _ := by
      rw [← hd i, ← PivotalCategoryB.rightTrace_eq, ← IsSpherical.leftTrace_eq_rightTrace,
        PivotalCategoryB.leftTrace_eq, Pivotal.leftTrace, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    rw [tensorHom_comp_tensorHom_assoc, h1, h2]
    exact coevaluation_descComp _ _ _ _ _ _ (leftDualPairing_evaluation_comm V _ _) h3 hx
  have hη : η_ (indObj S (duals S) W) (indObj S (duals S) W') =
      ∑ i, ((d i)⁻¹)⁻¹ • (η_ (summand S (duals S) W i) (summand S (duals S) W' i) ≫
        (biproduct.ι (summand S (duals S) W) i ⊗ₘ biproduct.ι (summand S (duals S) W') i)) := rfl
  have hc := coevaluation_rightMate V.1 (V.1ᘁ : C) (indObj S (duals S) W) (indObj S (duals S) W') f
  have key : StateSum.scalarTraceForm k V.1 (f ≫ g) • 𝟙 (𝟙_ C) =
      ((∑ i, d i * d i) * StateSum.scalarTraceForm k W' ((indUnit hS W' ≫ m) ≫ r)) • 𝟙 (𝟙_ C) := by
    rw [StateSum.scalarTraceForm_smul_id, IsSpherical.leftTrace_eq_rightTrace,
      PivotalCategoryB.rightTrace_eq, Pivotal.rightTrace, comp_whiskerRight, Category.assoc,
      ← reassoc_of% hc, ← MonoidalCategory.tensorHom_def'_assoc, hη, Preadditive.sum_comp,
      Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Linear.smul_comp, Category.assoc, hterm, smul_smul, inv_inv, mul_assoc]
  refine ((IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)).1 key).trans ?_
  rw [Category.assoc]
  refine congrArg (fun t => (∑ i, d i * d i) * StateSum.scalarTraceForm k W' (indUnit hS W' ≫ t)) ?_
  exact (rightMate_comp (indUnit hS W ≫ g) f).symm

/-- **Traces through induced objects.** The trace of a composite `p ≫ q` through the induction of
`W` is `∑ i, d i * d i` times the trace of the endomorphism of the dual `W'` of `W` composed of the
mate of `p`, restricted to `W'`, and the mate of the restriction of `q` to `W`. -/
theorem scalarTraceForm_comp_induced {V : γ.GCentre} (W W' N : C) [ExactPairing W W']
    [ExactPairing V.1 N] {d : Fin n → k}
    (hd : ∀ i, rightTrace (S i) ((S i)ᘁ : C) (𝟙 _) = d i • 𝟙 _) (hd0 : ∀ i, d i ≠ 0)
    (p : V ⟶ induced hS W) (q : induced hS W ⟶ V) :
    letI := biprodPairing (summand S (duals S) W) (summand S (duals S) W') (fun i => (d i)⁻¹)
      fun i => inv_ne_zero (hd0 i)
    StateSum.scalarTraceForm k V.1 (p ≫ q).f = (∑ i, d i * d i) *
      StateSum.scalarTraceForm k W' (indUnit hS W' ≫
        rightMate V.1 N (indObj S (duals S) W) (indObj S (duals S) W') p.f ≫
          rightMate W W' V.1 N (indUnit hS W ≫ q.f)) := by
  let P : ExactPairing (indObj S (duals S) W) (indObj S (duals S) W') :=
    biprodPairing (summand S (duals S) W) (summand S (duals S) W') (fun i => (d i)⁻¹)
      fun i => inv_ne_zero (hd0 i)
  refine (scalarTraceForm_comp_indObj hS W W' hd hd0 p.f q.f (fun i => p.comm (S i) (hS.mem i))
    fun i => q.comm (S i) (hS.mem i)).trans ?_
  exact congrArg (fun t => (∑ i, d i * d i) * StateSum.scalarTraceForm k W' (indUnit hS W' ≫ t))
    (rightMate_comp (Y' := N) (Z := indObj S (duals S) W) (indUnit hS W ≫ q.f) p.f)

end TensorCat.Grading.GCentre
