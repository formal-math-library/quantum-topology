/-
The vectors of the states of a triangle of a triangulated surface form a basis.
-/
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.TuraevViro.Extended.StateVector
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The basis of the states of a triangle

The vectors that `TuraevViro.DiscClosure.triangleStateVector` attaches to the states of a
triangle of a surface are the images of a basis of the space of the model, or of its dual basis
for the trace pairing, under turning strands around the triangle.  Hence they form a basis of
the space of the triangle, and `TuraevViro.DiscClosure.triangleCoordinates` are its coordinates.

## Main results

* `TuraevViro.bijective_tracePairing_sphericalTrace`: the trace pairing of a spherical fusion
  category is perfect.
* `TuraevViro.DiscClosure.bijective_linearCombination_triangleStateVector`: the basis.
* `TuraevViro.DiscClosure.triangleCoordinates_triangleStateVector`: the coordinates of the vector
  of a state.
-/

universe w v u

noncomputable section

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum PreAbstractSimplicialComplex
open StringNet (boundaryWord pivotalCoevaluation)

section Turning

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The trace pairing of a spherical fusion category identifies the morphisms `X ⟶ Y` with the
linear forms on the morphisms `Y ⟶ X`. -/
theorem bijective_tracePairing_sphericalTrace (X Y : C) :
    Function.Bijective (tracePairing (sphericalTrace k) X Y) := by
  obtain ⟨b, b', hb⟩ := exists_isDualPair_scalarTraceForm k ‹IsFusion k C› X Y
  rw [sphericalTrace_eq_scalarTraceForm]
  refine ⟨fun f g h => ?_, fun φ => ⟨∑ i, φ (b' i) • b i, LinearMap.ext fun y => ?_⟩⟩
  · rw [← hb.1 f, ← hb.1 g]
    simp only [h]
  · conv_rhs => rw [← hb.2 y, map_sum]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [IsAlgClosed k] in
/-- The image of a basis under a bijective linear map, as a spanning independent family. -/
theorem bijective_linearCombination_of_basis {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ι : Type*} [Fintype ι] (G : V →ₗ[k] W)
    (hG : Function.Bijective G) (b : Module.Basis ι k V) (v : ι → W) (hv : ∀ i, v i = G (b i)) :
    Function.Bijective (Fintype.linearCombination k v) := by
  have h : ⇑(Fintype.linearCombination k v) = G ∘ b.equivFun.symm := by
    funext c
    simp [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply, hv, map_sum]
  rw [h]
  exact hG.comp b.equivFun.symm.bijective

/-- A morphism `B ⟶ A ⊗ D` with the strand `B` turned to the end. -/
def turnOutgoing (A B D : C) : (B ⟶ A ⊗ D) →ₗ[k] (𝟙_ C ⟶ A ⊗ D ⊗ (Bᘁ : C) ⊗ 𝟙_ C) where
  toFun f := η_ B (Bᘁ) ≫ f ▷ (Bᘁ : C) ≫ (α_ A D (Bᘁ : C)).hom ≫ A ◁ D ◁ (ρ_ (Bᘁ : C)).inv
  map_add' f g := by simp
  map_smul' a f := by simp

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [PivotalCategoryB C] in
theorem bijective_turnOutgoing (A B D : C) : Function.Bijective (turnOutgoing k A B D) := by
  have h : ⇑(turnOutgoing k A B D) =
      (fun g => g ≫ (α_ A D (Bᘁ : C)).hom ≫ A ◁ D ◁ (ρ_ (Bᘁ : C)).inv) ∘
        tensorRightHomEquiv (𝟙_ C) B (Bᘁ) (A ⊗ D) ∘ fun f => (λ_ B).hom ≫ f := by
    funext f
    simp only [turnOutgoing, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
      tensorRightHomEquiv, Equiv.coe_fn_mk, Category.assoc]
    monoidal
  rw [h]
  refine Function.Bijective.comp ?_ ((Equiv.bijective _).comp ?_)
  · exact ((((whiskerLeftIso D (ρ_ (Bᘁ : C)).symm) |> whiskerLeftIso A |>
      (α_ A D (Bᘁ : C)).trans)).homToEquiv).bijective
  · exact ((λ_ B).symm.homFromEquiv).bijective

/-- A morphism `A ⊗ D ⟶ B` with the strands `A` and `D` turned to the beginning. -/
def turnIncoming (A B D : C) :
    (A ⊗ D ⟶ B) →ₗ[k] (𝟙_ C ⟶ (Dᘁ : C) ⊗ (Aᘁ : C) ⊗ B ⊗ 𝟙_ C) where
  toFun g := pivotalCoevaluation D ≫ (Dᘁ : C) ◁ ((λ_ D).inv ≫ pivotalCoevaluation A ▷ D ≫
    (α_ (Aᘁ : C) A D).hom ≫ (Aᘁ : C) ◁ g ≫ (Aᘁ : C) ◁ (ρ_ B).inv)
  map_add' f g := by simp
  map_smul' a f := by simp

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
theorem bijective_turnIncoming (A B D : C) : Function.Bijective (turnIncoming k A B D) := by
  let : ExactPairing (Aᘁ : C) A := exactPairingCongrRight (PivotalCategoryB.pivotalIso A)
  let : ExactPairing (Dᘁ : C) D := exactPairingCongrRight (PivotalCategoryB.pivotalIso D)
  have hA : η_ (Aᘁ : C) A = pivotalCoevaluation A := rfl
  have hD : η_ (Dᘁ : C) D = pivotalCoevaluation D := rfl
  have h : ⇑(turnIncoming k A B D) =
      tensorLeftHomEquiv (𝟙_ C) (Dᘁ : C) D ((Aᘁ : C) ⊗ B ⊗ 𝟙_ C) ∘ (fun f => (ρ_ D).hom ≫ f) ∘
        (fun f => f ≫ (Aᘁ : C) ◁ (ρ_ B).inv) ∘ tensorLeftHomEquiv D (Aᘁ : C) A B := by
    funext g
    simp only [turnIncoming, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
      tensorLeftHomEquiv, Equiv.coe_fn_mk, Category.assoc, hA, hD]
    monoidal
  rw [h]
  refine (Equiv.bijective _).comp (Function.Bijective.comp ?_ (Function.Bijective.comp ?_
    (Equiv.bijective _)))
  · exact ((ρ_ D).symm.homFromEquiv).bijective
  · exact ((whiskerLeftIso (Aᘁ : C) (ρ_ B).symm).homToEquiv).bijective

end Turning

namespace DiscClosure

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (l : K.OrdEdge → SimpleClass C)

open Classical in
/-- The vectors of the states of a triangle form a basis of the space of the triangle. -/
theorem bijective_linearCombination_triangleStateVector (t : K.OrdTriangle) :
    Function.Bijective (Fintype.linearCombination k (S.triangleStateVector k l t)) := by
  set a := label k (l t.edge0) with ha
  set b := label k (l t.edge1) with hb
  set c := label k (l t.edge2) with hc
  have hfin : Module.Finite k ((categoryModel k C).H a b c) := (categoryModel k C).finite a b c
  by_cases h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P
  · let Φ := LinearEquiv.ofBijective _
      (bijective_tracePairing_sphericalTrace k (a.1 ⊗ c.1 : C) b.1)
    refine bijective_linearCombination_of_basis k
      ((Linear.rightComp k (𝟙_ C)
          (eqToHom (S.boundaryWord_of_mem (fun e => (l e).out) t h).symm)) ∘ₗ
        turnIncoming k a.1 b.1 c.1 ∘ₗ Φ.symm.toLinearMap) ?_
      (modelBasis k a b c).dualBasis _ fun i => ?_
    · exact ((eqToIso (S.boundaryWord_of_mem (fun e => (l e).out) t h).symm
        ).homToEquiv).bijective.comp ((bijective_turnIncoming k _ _ _).comp Φ.symm.bijective)
    · rw [triangleStateVector, dif_pos h]
      show _ = (turnIncoming k a.1 b.1 c.1) (Φ.symm ((modelBasis k a b c).dualBasis i)) ≫
        eqToHom (S.boundaryWord_of_mem (fun e => (l e).out) t h).symm
      have hi : modelDualBasis k a b c i = Φ.symm ((modelBasis k a b c).dualBasis i) := by
        rw [modelDualBasis, inverseOrZero,
          dif_pos (bijective_tracePairing_sphericalTrace k (a.1 ⊗ c.1 : C) b.1),
          Module.Basis.coe_dualBasis]
        rfl
      rw [← hi]
      rfl
  · refine bijective_linearCombination_of_basis k
      ((Linear.rightComp k (𝟙_ C)
          (eqToHom (S.boundaryWord_of_notMem (fun e => (l e).out) t h).symm)) ∘ₗ
        turnOutgoing k a.1 b.1 c.1) ?_ (modelBasis k a b c) _ fun i => ?_
    · exact ((eqToIso (S.boundaryWord_of_notMem (fun e => (l e).out) t h).symm
        ).homToEquiv).bijective.comp (bijective_turnOutgoing k _ _ _)
    · rw [triangleStateVector, dif_neg h]
      rfl

open Classical in
/-- The coordinates of the vector of a state are `1` at the state and `0` elsewhere. -/
theorem triangleCoordinates_triangleStateVector (t : K.OrdTriangle) (i : State k l t) :
    S.triangleCoordinates k l t (S.triangleStateVector k l t i) = Pi.single i 1 := by
  have hb := S.bijective_linearCombination_triangleStateVector k l t
  rw [triangleCoordinates, inverseOrZero, dif_pos hb, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
  simp [Fintype.linearCombination_apply_single]

end DiscClosure

end TuraevViro
