/-
Gauge equivalence, closed two-forms and the count of monopoles on the empty manifold.
-/
import Canon.SeibergWitten.Count
import Canon.Lemmas.SeibergWitten.EmptyManifold

/-!
# The count of monopoles on the empty manifold

On the empty manifold every function is of every Sobolev class, all configurations are equal and
gauge equivalent, and every two-form is a closed two-form of class `L²_k`.  The moduli space of
monopoles is a single point, of sign `1`, so the count of monopoles is `1` for every
perturbation.  These facts continue `Canon.Lemmas.SeibergWitten.EmptyManifold` and serve as a
smallest model in counter-proofs.

* `SeibergWitten.memFrameL2Sobolev_of_isEmpty`, `SeibergWitten.mem_closedTwoForms_of_isEmpty`
* `SeibergWitten.gaugeEquivalent_of_isEmpty`
* `SeibergWitten.isMonopoleCount_iff_of_isEmpty`: the count of monopoles is `1` and only `1`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [IsEmpty M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- On the empty manifold every function is a weak derivative of every function. -/
theorem isWeakFrameDeriv_of_isEmpty (he : IsLocalFrameOn I E ∞ e univ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (i : Fin 3) (f g : M → V) :
    IsWeakFrameDeriv he i f g := by
  intro w _ _
  have h0 : frameVolume e = 0 := Measure.eq_zero_of_isEmpty _
  rw [h0]
  exact ⟨integrable_zero_measure, integrable_zero_measure, by simp⟩

/-- On the empty manifold every function is of Sobolev class `L²_k`. -/
theorem memFrameL2Sobolev_of_isEmpty (he : IsLocalFrameOn I E ∞ e univ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (k : ℕ) (f : M → V) :
    MemFrameL2Sobolev he k f := by
  have h0 : frameVolume e = 0 := Measure.eq_zero_of_isEmpty _
  have hL : MemLp f 2 (frameVolume e) := by
    rw [h0]
    exact memLp_measure_zero
  induction k with
  | zero => exact hL
  | succ k ih => exact ⟨hL, fun _ => f, fun i => ⟨isWeakFrameDeriv_of_isEmpty he i f f, ih⟩⟩

/-- On the empty manifold every two-form is a closed two-form of class `L²_k`. -/
theorem mem_closedTwoForms_of_isEmpty (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : η ∈ closedTwoForms he k := by
  have h0 : frameVolume e = 0 := Measure.eq_zero_of_isEmpty _
  refine ⟨fun i j => memFrameL2Sobolev_of_isEmpty he k _, fun w _ _ => ?_⟩
  rw [h0]
  exact ⟨integrable_zero_measure, by simp⟩

/-- On the empty manifold any two configurations are gauge equivalent, for every vector
field. -/
theorem gaugeEquivalent_of_isEmpty (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c c' : Configuration he) : GaugeEquivalent he u c c' :=
  ⟨fun _ => 1, ⟨memFrameL2Sobolev_of_isEmpty he 2 _, Eventually.of_forall fun x => isEmptyElim x⟩,
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
    fun _ _ => 0, fun i => isWeakFrameDeriv_of_isEmpty he i _ _,
    Eventually.of_forall fun x => isEmptyElim x⟩

/-- On the empty manifold a finite set of configurations which holds exactly one configuration
gauge equivalent to a given one is a single point, and the sum of the signs over it is `1`. -/
theorem sum_monopoleSign_eq_one_of_isEmpty (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) {R : Finset (Configuration he)} {c : Configuration he}
    (hR : ∃! r, r ∈ R ∧ GaugeEquivalent he u c r) : ∑ r ∈ R, monopoleSign he u r = 1 := by
  have hsub := subsingleton_frameSobolevJets_of_isEmpty he (ℍ[ℝ] × (Fin 3 → ℝ))
  obtain ⟨r, ⟨hr, -⟩, -⟩ := hR
  have hR1 : R = {r} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨hr, fun x _ => Subsingleton.elim x r⟩
  rw [hR1, Finset.sum_singleton, monopoleSign_of_isEmpty]

/-- **The count of monopoles on the empty manifold** is `1`, for every perturbation: the moduli
space is a single point, of sign `1`. -/
theorem isMonopoleCount_iff_of_isEmpty (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (n : ℤ) :
    IsMonopoleCount he u η n ↔ n = 1 := by
  have hsub := subsingleton_frameSobolevJets_of_isEmpty he (ℍ[ℝ] × (Fin 3 → ℝ))
  have hlist : ∀ c : Configuration he, IsMonopole he u η c →
      ∃! r, r ∈ ({0} : Finset (Configuration he)) ∧ GaugeEquivalent he u c r := fun c _ =>
    ⟨0, ⟨Finset.mem_singleton_self _, gaugeEquivalent_of_isEmpty he u c 0⟩,
      fun r hr => Finset.mem_singleton.1 hr.1⟩
  constructor
  · rintro ⟨-, -, hsum⟩
    rw [hsum {0} (fun r _ => isMonopole_of_isEmpty he u η r) hlist,
      sum_monopoleSign_eq_one_of_isEmpty he u (hlist 0 (isMonopole_of_isEmpty he u η 0))]
  · rintro rfl
    refine ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
      ⟨{0}, fun r _ => isMonopole_of_isEmpty he u η r, hlist⟩, fun R _ hR => ?_⟩
    rw [sum_monopoleSign_eq_one_of_isEmpty he u (hR 0 (isMonopole_of_isEmpty he u η 0))]

end SeibergWitten
