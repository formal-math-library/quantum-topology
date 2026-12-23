/-
The Seiberg-Witten notions of the frame model on the empty manifold.
-/
import Canon.SeibergWitten.Linearization
import Canon.Lemmas.SpectralFlow.Flow

/-!
# The frame model on the empty manifold

On the empty manifold all statements which hold almost everywhere hold, and all spaces of classes
of functions are trivial.  So every configuration is a monopole for every perturbation, it is
irreducible and non-degenerate, and the path of operators used for its sign is constant, with
spectral flow zero.  These facts serve as a smallest model of the notions, for instance in
counter-proofs.

* `SeibergWitten.isMonopole_of_isEmpty`, `SeibergWitten.isIrreducible_of_isEmpty`,
  `SeibergWitten.isNondegenerate_of_isEmpty`: every configuration of the empty manifold is a
  non-degenerate irreducible monopole.
* `SeibergWitten.isSpectralFlow_linearizationPath_of_isEmpty`: the path of operators of a
  configuration of the empty manifold has spectral flow zero.
* `SeibergWitten.monopoleSign_of_isEmpty`: its sign is `1`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter

namespace SeibergWitten

/-- On the empty manifold the classes of functions modulo equality almost everywhere form a
trivial space. -/
theorem subsingleton_germ_of_isEmpty {M : Type*} [MeasurableSpace M] [IsEmpty M] (μ : Measure M)
    (V : Type*) :
    Subsingleton ((ae μ).Germ V) :=
  ⟨fun a b => by
    induction a using Filter.Germ.inductionOn with
    | _ f =>
      induction b using Filter.Germ.inductionOn with
      | _ g => exact congrArg _ (funext fun x => isEmptyElim x)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [IsEmpty M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- On the empty manifold the Sobolev space `L²_1` of jets is trivial. -/
theorem subsingleton_frameSobolevJets_of_isEmpty (he : IsLocalFrameOn I E ∞ e univ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] :
    Subsingleton ↥(frameSobolevJets V he) :=
  ⟨fun _ _ => Subtype.ext (Lp.ext (Eventually.of_forall fun x => isEmptyElim x))⟩

/-- On the empty manifold every configuration is a monopole for every perturbation. -/
theorem isMonopole_of_isEmpty (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (c : Configuration he) : IsMonopole he u η c :=
  Eventually.of_forall fun x => isEmptyElim x

/-- On the empty manifold every configuration is irreducible, for every vector field: the
manifold is compact, the field is smooth without zeros, and every function is `1` almost
everywhere. -/
theorem isIrreducible_of_isEmpty (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : Configuration he) : IsIrreducible he u c :=
  ⟨Finite.compactSpace, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
    fun _ _ => Eventually.of_forall fun x => isEmptyElim x⟩

/-- On the empty manifold every configuration is non-degenerate for every perturbation: the
operator `T_(ψ,A)` is a bijection between trivial spaces. -/
theorem isNondegenerate_of_isEmpty (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (c : Configuration he) : IsNondegenerate he u η c := by
  have h1 := subsingleton_frameSobolevJets_of_isEmpty he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
  have h2 := subsingleton_germ_of_isEmpty (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
  refine ⟨isMonopole_of_isEmpty he u η c, isIrreducible_of_isEmpty he u c,
    fun a b _ => Subsingleton.elim a b, SetLike.ext fun g => ?_⟩
  rw [Subsingleton.elim g 0]
  exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩

/-- On the empty manifold the path of operators `T_(tψ,A)` of a configuration has spectral flow
zero over `[0, 1]`: the operators act in a trivial space. -/
theorem isSpectralFlow_linearizationPath_of_isEmpty (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : Configuration he) :
    SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 0 := by
  have h2 := subsingleton_germ_of_isEmpty (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
  have hconst : linearizationPath he u c = fun _ => linearizationPath he u c 0 := by
    funext t
    unfold linearizationPath
    congr 1
    funext x
    exact isEmptyElim x
  rw [hconst]
  refine SpectralFlow.isSpectralFlow_constant zero_le_one zero_lt_one
    ((Submodule.eq_bot_iff _).2 fun x _ => Subsingleton.elim x 0)
    ((Submodule.eq_bot_iff _).2 fun x _ => Subsingleton.elim x 0) ?_
  exact Module.Finite.of_finite

/-- On the empty manifold every configuration has the sign `1`. -/
theorem monopoleSign_of_isEmpty (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : Configuration he) : monopoleSign he u c = 1 := by
  unfold monopoleSign
  rw [if_pos]
  exact ⟨Finite.compactSpace, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩, 0,
    isSpectralFlow_linearizationPath_of_isEmpty he u c, Even.zero⟩

end SeibergWitten
