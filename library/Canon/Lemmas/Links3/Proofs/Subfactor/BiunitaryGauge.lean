import Canon.Gauge.GaugeEquivalence
import Canon.SmallIndexSubfactors.BiunitaryConnection

/-!
# Gauge equivalence of biunitary connections

Two notions are called gauge equivalence.  `SmallIndexSubfactors.GaugeEq` is about the values of a
connection on the cells of four graphs, with a phase for every edge as a gauge;
`Gauge.GaugeEquivalent` is about connection forms on a trivial principal bundle, with a smooth map
to the group as a gauge.  Both are the official notions of their sources, and they differ: on one
cell the first relation has a class for every absolute value, while over a point the second one
has a single class.

## Main results

* `Published3.Links.BiunitaryGauge.gaugeEq_iff_norm_eq`: the classes on one cell.
* `Published3.Links.BiunitaryGauge.gaugeEquivalent_of_subsingleton`: one class over a point.
* `Published3.Links.BiunitaryGauge.exists_not_gaugeEq`: no translation of cell values into
  connections over a point carries one relation to the other.
-/

open SmallIndexSubfactors
open scoped Manifold ContDiff

namespace Published3.Links.BiunitaryGauge

/-- On a single cell two connections are gauge equivalent if and only if their values have the same
absolute value. -/
theorem gaugeEq_iff_norm_eq (W W' : Cells Unit Unit Unit Unit) :
    GaugeEq W W' ↔ ‖W () () () ()‖ = ‖W' () () () ()‖ := by
  constructor
  · rintro ⟨g, rfl⟩
    simp [act, Circle.norm_coe]
  · intro h
    obtain ⟨c, hc⟩ : ∃ c : Circle, (c : ℂ) * W () () () () = W' () () () () := by
      rcases eq_or_ne (W () () () ()) 0 with h0 | h0
      · exact ⟨1, by rw [h0, mul_zero, eq_comm, ← norm_eq_zero, ← h, h0, norm_zero]⟩
      · refine ⟨⟨W' () () () () / W () () () (), ?_⟩, div_mul_cancel₀ _ h0⟩
        rw [Submonoid.unitSphere, ← SetLike.mem_coe]
        simp [← h, h0]
    refine ⟨fun e => if e = .inl (.inl ((), ())) then c else 1, ?_⟩
    funext x u z y
    simpa [act, phase] using hc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- Over a manifold of dimension zero any two connection forms are gauge equivalent. -/
theorem gaugeEquivalent_of_subsingleton (A A' : Gauge.Connection I M G) :
    Gauge.GaugeEquivalent A A' := by
  refine ⟨⟨fun _ => 1, contMDiff_const, fun _ => G.one_mem, fun _ => isUnit_one, fun _ => ?_⟩,
    fun x v => ?_⟩
  · rw [Ring.inverse_one]
    exact G.one_mem
  · have : Subsingleton (TangentSpace I x) := inferInstanceAs (Subsingleton E)
    obtain rfl : v = 0 := Subsingleton.elim _ _
    have h (B : Gauge.Connection I M G) : B x ![0] = 0 := (B x).map_coord_zero 0 rfl
    simp [h]

/-- **The two notions of gauge equivalence differ.** However the values on one cell are turned
into connection forms over a manifold of dimension zero, some values that are not gauge equivalent
become gauge equivalent. -/
theorem exists_not_gaugeEq (F : Cells Unit Unit Unit Unit → Gauge.Connection I M G) :
    ∃ W W', Gauge.GaugeEquivalent (F W) (F W') ∧ ¬ GaugeEq W W' :=
  ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 1, gaugeEquivalent_of_subsingleton _ _, fun h => by
    simpa using (gaugeEq_iff_norm_eq _ _).1 h⟩

end Published3.Links.BiunitaryGauge
