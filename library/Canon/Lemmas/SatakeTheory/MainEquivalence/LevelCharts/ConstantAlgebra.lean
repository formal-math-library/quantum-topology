import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Frames
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.FibreCoordinates
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.FrameChanges

/-!
# The constant Lie algebra of a level chart

The changes of the level frame and the translations of the functions of a level chart are a Lie
algebra of derivations, over the parameters of each family a basis of the derivations to it.

## Main results

* `SatakeTheory.MainEquivalence.IsLevelChart.exists_isConstantAlgebra`
-/

noncomputable section

universe u

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.FamilyDerivation

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakeTheory.MainEquivalence

variable {k H R S : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] {C : TwoChartCurve k} {n ℓ N r : ℕ} {c : Fin n → Fin n → H}
  {f : R →ₐ[k] S} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C S}
  {φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})} {x : Fin r → R}

/-- The derivations along a map out of a level chart. -/
private def levelEquiv (hT : IsLevelChart T φ x) (h : TwoChartTorsor.Hom f T T') :
    FamilyDerivation h ≃ₗ[S] (Fin ℓ → EvalModule T'.P₀ c (Ideal.span {C.t ^ N})) × (Fin r → S) :=
  .ofBijective ((onSections φ).prod (onParameters x)) (hT.bijective h)

/-- **The constant Lie algebra of a level chart**: the changes of the frame and the translations. -/
theorem IsLevelChart.exists_isConstantAlgebra (hT : IsLevelChart T φ x)
    (hc : FDComod.IsComatrix (k := k) c) :
    ∃ θ : LevelAlgebra k N ℓ × (Fin r → k) →ₗ⁅k⁆ Atiyah T, IsConstantAlgebra θ ∧
      (∀ u j, (θ u).eval₀ (φ j) = changeFrame φ u.1 j) ∧
      ∀ u i, (θ u).base (x i) = algebraMap k R (u.2 i) := by
  let θ : LevelAlgebra k N ℓ × (Fin r → k) →ₗ[k] Atiyah T :=
    ((levelEquiv hT (TwoChartTorsor.Hom.id T)).symm.restrictScalars k).toLinearMap ∘ₗ
      (changeFrame φ).prodMap ((Algebra.linearMap k R).compLeft (Fin r))
  have hθ (u) : levelEquiv hT (TwoChartTorsor.Hom.id T) (θ u) =
      (changeFrame φ u.1, fun i ↦ algebraMap k R (u.2 i)) :=
    (levelEquiv hT (TwoChartTorsor.Hom.id T)).apply_symm_apply _
  have h₁ (u j) : (θ u).eval₀ (φ j) = changeFrame φ u.1 j := congrFun (congrArg Prod.fst (hθ u)) j
  have h₂ (u i) : (θ u).base (x i) = algebraMap k R (u.2 i) := congrFun (congrArg Prod.snd (hθ u)) i
  have hlie (u v) : θ ⁅u, v⁆ = ⁅θ u, θ v⁆ := by
    refine (levelEquiv hT (TwoChartTorsor.Hom.id T)).injective ((hθ _).trans
      (Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)))
    · have h (u v) : ⁅θ u, ⁅θ v, φ j⁆⁆ = changeFrame φ (u.1 * v.1) j := by
        rw [lie_eval₀, lie_eval₀, h₁, eval₀_changeFrame, ← changeFrame_changeFrame]
        exact congrArg (fun ψ ↦ changeFrame ψ v.1 j) (funext (h₁ u))
      refine Eq.trans ?_ (lie_lie (θ u) (θ v) (φ j)).symm
      rw [h, h]
      exact congrFun (map_sub (changeFrame φ) (u.1 * v.1) (v.1 * u.1)) j
    · have h (u v) : (θ u).base ((θ v).base (x i)) = 0 :=
        (congrArg _ (h₂ v i)).trans (base_algebraMap _ _)
      have hv : ⁅u, v⁆.2 i = 0 := sub_eq_zero.2 (mul_comm _ _)
      exact ((congrArg _ hv).trans (map_zero _)).trans
        (sub_eq_zero.2 ((h u v).trans (h v u).symm)).symm
  refine ⟨{ θ with map_lie' := hlie _ _ }, fun {S} _ _ {f} {T'} h ↦ ?_, h₁, h₂⟩
  refine (congrArg (IsBaseChange S) (LinearMap.ext fun u ↦ (levelEquiv hT h).injective ?_)).mp
    (((hT.isLevelFrame.map hc h).isBaseChange_changeFrame.prodMap _ _
      ((IsBaseChange.linearMap k S).finitePow (Fin r))).comp
        (IsBaseChange.ofEquiv (levelEquiv hT h).symm))
  refine ((levelEquiv hT h).apply_symm_apply _).trans (Prod.ext (funext fun j ↦ ?_)
    (funext fun i ↦ ?_))
  · exact (map_changeFrame h φ u.1 j).symm.trans
      ((congrArg _ (h₁ u j)).symm.trans (ofSource_eval₀ (θ u) _).symm)
  · exact (f.commutes _).symm.trans (congrArg f (h₂ u i)).symm

end SatakeTheory.MainEquivalence
