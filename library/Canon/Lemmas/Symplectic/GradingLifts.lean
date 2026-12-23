/-
The gradings of a Lagrangian submanifold are the lifts of its squared phase.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Grading
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.SquaredPhase
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.TraceGradings

/-!
# Gradings are lifts

A Lagrangian submanifold `L` of a Kähler manifold with a complex volume form `η` has the squared
phase `α : L → S¹`, `α(y) = η(ξ)² / |η(ξ)|²` for the orthonormal bases `ξ` of the tangent spaces.
The gradings of `L` are the continuous functions `θ` with `exp(2πi θ) = α`.

## Main results

* `EmbeddedKahler.exists_phase_isGrading_iff`: gradings are the lifts of the squared phase.
* `EmbeddedKahler.exists_isGrading_iff_add_int`: the gradings if the first cohomology vanishes.
-/

open FurtherTheory.SymplecticKhovanov Module SeidelSmith Set
open scoped ContDiff Manifold

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L : Set E}

/-- **Gradings are the lifts of the squared phase.**  Let `L` be a Lagrangian submanifold of a
Kähler manifold with the volume form `η`.  There is a continuous map `α : L → S¹` with
`α(y) = η(ξ)² / |η(ξ)|²` for every orthonormal basis `ξ` of the tangent space of `L` at `y`, and the
gradings of `L` are the continuous functions `θ` with `exp(2πi θ) = α`. -/
theorem exists_phase_isGrading_iff (hι : @IsKahlerEmbedding E _ _ d M _ _ ι)
    (hη : IsVolumeFormOn (range ι) η) (hL : HigherBord.IsSubmanifold d L) (hLY : L ⊆ range ι)
    (hω : ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0) :
    ∃ α : C(L, Circle), (∀ (y : L) (ξ : Fin d → E), Orthonormal ℂ ξ →
        Submodule.span ℝ (range ξ) = tangent L y →
          η y ξ ≠ 0 ∧ (α y : ℂ) = η y ξ ^ 2 / (‖η y ξ‖ : ℂ) ^ 2) ∧
      ∀ θ : E → ℝ, IsGrading η L θ ↔
        ContinuousOn θ L ∧ ∀ y : L, Circle.exp (2 * Real.pi * θ y) = α y := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hle : ∀ y, tangent L y ≤ tangent (range ι) y := fun y =>
    Submodule.span_mono (tangentConeAt_mono hLY)
  obtain ⟨α, hα⟩ := exists_continuousMap_phase_tangent hL
    (hη.1.mono fun p hp => ⟨hLY hp.1, fun i => hle _ (hp.2 i)⟩) fun y hy v hv hvL => by
      obtain ⟨z, rfl⟩ := hLY hy
      obtain ⟨w, hw, hw0⟩ := hη.2 _ (hLY hy)
      refine apply_ne_zero_of_isotropic (T := LinearMap.range (complexDifferential hι z)) ?_
        (fun i => (mem_tangent_range_iff hι).1 (hw i)) hw0 hv
        (fun i => (mem_tangent_range_iff hι).1 (hle _ (hvL i)))
        fun i j => hω _ hy _ (hvL i) _ (hvL j)
      rw [LinearMap.finrank_range_of_inj (f := complexDifferential hι z)
        (injective_mfderiv_of_isKahlerEmbedding hι z)]
      simp
  refine ⟨α, fun y ξ hξ hs => phase_eq_of_basis (hα y)
    (hξ.linearIndependent.restrict_scalars' ℝ) hs, fun θ => and_congr_right fun _ =>
      ⟨fun h y => phase_unique (h y y.2) (hα y), fun h y hy => ?_⟩⟩
  exact h ⟨y, hy⟩ ▸ hα ⟨y, hy⟩

/-- **Gradings of a Lagrangian submanifold with vanishing first cohomology.**  If `L` is connected
and every homomorphism from its fundamental group to the integers is trivial, then `L` has a
grading, and the others differ from it by an integer. -/
theorem exists_isGrading_iff_add_int (hι : @IsKahlerEmbedding E _ _ d M _ _ ι)
    (hη : IsVolumeFormOn (range ι) η) (hL : HigherBord.IsSubmanifold d L) (hLY : L ⊆ range ι)
    (hω : ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0)
    [ConnectedSpace L] (h1 : ∀ (x : L) (φ : FundamentalGroup L x →* Multiplicative ℤ), φ = 1) :
    ∃ θ : E → ℝ, ∀ θ' : E → ℝ, IsGrading η L θ' ↔ ∃ m : ℤ, ∀ y ∈ L, θ' y = θ y + m := by
  classical
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have := hL.locallyPathConnectedSpace
  have : PathConnectedSpace L := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨α, -, hα⟩ := exists_phase_isGrading_iff hι hη hL hLY hω
  obtain ⟨x⟩ := (inferInstance : Nonempty L)
  obtain ⟨F, hF⟩ := Circle.exists_lift_of_forall_map_eq_one α x fun γ =>
    (Circle.fundamentalGroupEquiv (α x)).injective ((DFunLike.congr_fun (h1 x
      ((Circle.fundamentalGroupEquiv (α x)).toMonoidHom.comp (FundamentalGroup.map α x))) γ).trans
        (map_one _).symm)
  let θ : E → ℝ := fun y => if h : y ∈ L then F ⟨y, h⟩ / (2 * Real.pi) else 0
  have hθF : ∀ y : L, θ y = F y / (2 * Real.pi) := fun y => dif_pos y.2
  have hθ : IsGrading η L θ := (hα θ).2 ⟨continuousOn_iff_continuous_domRestrict.2
    ((F.continuous.div_const _).congr fun y => (hθF y).symm), fun y => by
      rw [hθF, mul_div_cancel₀ _ Real.two_pi_pos.ne', hF]⟩
  have hm : ∀ (m : ℤ) (y : L), Circle.exp (2 * Real.pi * (θ y + m)) = α y := fun m y => by
    rw [← ((hα θ).1 hθ).2 y]
    exact Circle.exp_eq_exp.2 ⟨m, by ring⟩
  refine ⟨θ, fun θ' => ⟨fun h => ?_, fun ⟨m, h⟩ => (hα θ').2
    ⟨(hθ.1.add continuousOn_const).congr h, fun y => by rw [h y y.2, hm]⟩⟩⟩
  obtain ⟨hc, h⟩ := (hα θ').1 h
  obtain ⟨m, hx⟩ := Circle.exp_eq_exp.1 ((h x).trans (((hα θ).1 hθ).2 x).symm)
  refine ⟨m, fun y hy => mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  exact Circle.isCoveringMap_exp.eqOn_of_comp_eqOn
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) (continuousOn_const.mul hc)
    (continuousOn_const.mul (hθ.1.add continuousOn_const))
    (fun y hy => (h ⟨y, hy⟩).trans (hm m ⟨y, hy⟩).symm) x.2
    (show 2 * Real.pi * θ' x = 2 * Real.pi * (θ x + m) by rw [hx]; ring) hy

end EmbeddedKahler
