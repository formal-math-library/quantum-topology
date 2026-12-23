import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.LineForms
import Canon.Lemmas.LanglandsSatake.Pinning.CocyclePullback

/-!
# Base change of the pulled back tautological line

The pull back of `O(-1)` to a scheme over the projective line is an invertible module, and its
pull back along a further morphism is the pull back along the composite.

## Main results

* `GromovWitten.isInvertible_pullbackTautologicalLine`.
* `GromovWitten.nonempty_pullback_tautologicalLine_iso`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ClassicalLanglands LanglandsSatake
open Scheme.Modules (IsGenerator pullbackSec)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GromovWitten

variable {k : Type} [Field k] {C C' : Scheme.{0}} (g : C' ⟶ C) (φ : C ⟶ (projectiveLine k).left)

/-- The transition functions of the tautological line are `1` on the diagonal. -/
theorem tautologicalTransition_self (i : Fin 2) : tautologicalTransition φ i i = 1 := by
  rw [tautologicalTransition, coordinateRatio_self_eq_one, map_one]
  exact map_one _

/-- The transition functions of the tautological line form a cocycle. -/
theorem tautologicalTransition_cocycle (i j l : Fin 2) (T : C.Opens)
    (hi : T ≤ φ ⁻¹ᵁ standardChart k i) (hj : T ≤ φ ⁻¹ᵁ standardChart k j)
    (hl : T ≤ φ ⁻¹ᵁ standardChart k l) :
    restrictFun (le_inf hi hl) (tautologicalTransition φ i l) =
      restrictFun (le_inf hj hl) (tautologicalTransition φ j l) *
        restrictFun (le_inf hi hj) (tautologicalTransition φ i j) := by
  rw [mul_comm]
  exact (restrictFun_restrictFun _ _ _).trans ((tautologicalTransition_mul φ i j l hi hj).trans
    (congrArg _ (restrictFun_restrictFun _ _ _).symm))

/-- The transition functions pulled back are those of the composite. -/
theorem preimageCocycle_tautologicalTransition (i j : Fin 2) :
    preimageCocycle g (U := fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) i j =
      tautologicalTransition (g ≫ φ) i j :=
  app_restrictFun g inf_le_left _

/-- The frame of the tautological line over a chart, on which the coordinate is `1`. -/
def tautologicalFrame (i : Fin 2) : Γ(pullbackTautologicalLine φ, φ ⁻¹ᵁ standardChart k i) :=
  cocycleFrame (U := fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition_cocycle φ) i

/-- The frame of the tautological line over a chart generates it. -/
theorem isGenerator_tautologicalFrame (i : Fin 2) :
    IsGenerator (pullbackTautologicalLine φ) (tautologicalFrame φ i) :=
  isFrame_cocycleFrame (X := Over.mk (φ ≫ (projectiveLine k).hom))
    (tautologicalTransition_self φ) (tautologicalTransition_cocycle φ) i

/-- The pull back of the tautological line is invertible. -/
theorem isInvertible_pullbackTautologicalLine : (pullbackTautologicalLine φ).IsInvertible :=
  Scheme.Modules.isInvertible_of_isGenerator fun x =>
    let ⟨i, hi⟩ := Opens.mem_iSup.1 ((iSup_preimage_standardChart φ).ge
      (show x ∈ (⊤ : C.Opens) from trivial))
    ⟨_, hi, _, isGenerator_tautologicalFrame φ i⟩

/-- The pull back of the tautological line along a composite. -/
theorem nonempty_pullback_tautologicalLine_iso :
    Nonempty ((Scheme.Modules.pullback g).obj (pullbackTautologicalLine φ) ≅
      pullbackTautologicalLine (g ≫ φ)) := by
  have := (isInvertible_pullbackTautologicalLine φ).isQuasicoherent
  have ht : preimageCocycle g (U := fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) =
      tautologicalTransition (g ≫ φ) :=
    funext fun i => funext fun j => preimageCocycle_tautologicalTransition g φ i j
  let ψ : pullbackTautologicalLine φ ⟶ (Scheme.Modules.pushforward g).obj
      (cocycleLine (fun i => g ⁻¹ᵁ φ ⁻¹ᵁ standardChart k i)
        (preimageCocycle g (tautologicalTransition φ))) :=
    cocyclePullbackMap g (tautologicalTransition φ)
  have hψ : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm ψ) := by
    refine Scheme.Modules.isIso_of_frames _ fun x => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 ((iSup_preimage_standardChart φ).ge
      (show g x ∈ (⊤ : C.Opens) from trivial))
    refine ⟨g ⁻¹ᵁ φ ⁻¹ᵁ standardChart k i, hi, Fin 1, inferInstance, _,
      Scheme.Modules.isFrame_pullbackSec g (isGenerator_tautologicalFrame φ i).isFrame, ?_⟩
    have h := Scheme.Modules.homEquiv_symm_app_pullbackSec g ψ _ (tautologicalFrame φ i)
    refine (congrArg (CurveBridge.IsFrame _) (funext fun _ => h)).mpr ?_
    exact IsGenerator.isFrame (isFrame_cocycleFrame (X := Over.mk ((g ≫ φ) ≫ (projectiveLine k).hom))
      (U := fun i => g ⁻¹ᵁ φ ⁻¹ᵁ standardChart k i)
      (preimageCocycle_self g (tautologicalTransition_self φ))
      (preimageCocycle_mul g (tautologicalTransition_cocycle φ)) i)
  exact ⟨asIso (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm ψ) ≪≫
    eqToIso (congrArg (cocycleLine _) ht)⟩

end GromovWitten

end
