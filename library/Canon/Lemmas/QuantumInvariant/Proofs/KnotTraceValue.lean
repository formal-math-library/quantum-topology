/-
The quantum invariant of a knot and the universal invariant of a bottom tangle.
-/
import Canon.Lemmas.QuantumInvariant.KnotValueUnique
import Canon.Lemmas.QuantumInvariant.Proofs.QuantumTraceValue

/-!
# The quantum invariant of a knot is a quantum trace

`QuantumInvariant.IsKnotValue` computes the quantum invariant of a knot from a closed braid.  Let a
bottom tangle with one arc close up to the knot, with any framing.  The invariant is the quantum
trace of its universal invariant, with the dependence on the framing divided out.

## Main result

* `QuantumInvariant.isKnotValue_iff_eq_quantumTrace`
-/

open PowerSeries QuantumGroup
open scoped Manifold

namespace QuantumInvariant

open Canon.FormalQuantumGroup

/-- **`θ(κ) = q ^ (-c w / 2) tr_q^V(J_T)`.** Let the knot `κ` of `ℝ³` be the closure of the bottom
tangle drawn by `T`, with the framing `w`, and let `V` be a module of finite rank over `ℂ⟦h⟧` of
`U_h(𝔤)` with highest weight `wt`, for a simple Lie algebra `𝔤`. Then the value of the quantum
invariant `θ` of `κ`, at `v = e^{h/2}`, is the quantum trace of `V` at the universal invariant `J_T`,
deframed: multiplied by `q ^ (-c w / 2)`, where `c` is the quadratic Casimir number of `V`. -/
theorem isKnotValue_iff_eq_quantumTrace {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (w₀ : {w : List I // C.IsLongestWord w})
    {s : (LaurentSeries ℂ)ˣ} (hs : (s : LaurentSeries ℂ) =
      HahnSeries.ofPowerSeries ℤ ℂ (rescale (1 / (2 * C.index : ℂ)) (exp ℂ)))
    {κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : L.toLink.IsotopicB κ.toSphere) {T : List (List Diagram.Elementary)}
    (hT : Diagram.Sliced.IsClosureLink T 1 L) (wt : I → ℤ) {V : Type} [AddCommGroup V]
    [Module ℂ⟦X⟧ V] [Module.Free ℂ⟦X⟧ V] [Module.Finite ℂ⟦X⟧ V]
    (ρ : UhB ℂ C (UhB.halfParameter ℂ) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ V) {v : V}
    (hV : Published3.DrinfeldJimbo.IsHighestWeightModule ρ wt v) (x : LaurentSeries ℂ) :
    IsKnotValue C s wt κ x ↔
      x = IsKnotValue.deframe C s wt (L.framing 0) (HahnSeries.ofPowerSeries ℤ ℂ
        (Hadic.completedPowerForm ℂ (fun _ : Fin 1 =>
            Hopf.quantumCharacter ρ (UhB.rootK ℂ C (UhB.halfParameter ℂ) (-C.twoRho)))
          (UhB.universalInvariant ℂ C hC.1 w₀ T 1))) := by
  have h := (isLinkValue_iff_eq_quantumTraces C hC w₀ hs hT (fun _ => wt) (fun _ => ρ) (fun _ => v)
    (fun _ => hV) _).2 rfl
  have key : IsKnotValue C s wt κ _ := ⟨L, _, hL, h, rfl⟩
  exact ⟨fun hx => hx.unique C s wt key, fun hx => hx ▸ key⟩

end QuantumInvariant
