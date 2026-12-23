/-
The quantum invariant of a coloured framed link and the universal invariant of a bottom tangle.
-/
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.Proofs.UniversalInvariant.ColourSeparation
import Canon.Lemmas.QuantumInvariant.Proofs.UniversalInvariant.Trace

/-!
# The quantum invariant of a link is the quantum trace of the universal invariant

`QuantumInvariant.IsLinkValue` computes the quantum invariant of a coloured framed link from a
closed braid. Let the framed link be the closure of a bottom tangle `T`. Then the invariant is the
product of the quantum traces of the colours at the universal invariant `J_T` of `U_h(𝔤)`.

## Main result

* `QuantumInvariant.isLinkValue_iff_eq_quantumTraces`
-/

open PowerSeries QuantumGroup
open scoped Manifold

namespace QuantumInvariant

open Canon.FormalQuantumGroup UniversalInvariant

/-- **`J_L(V_1, …, V_n) = (tr_q^{V_1} ⊗ … ⊗ tr_q^{V_n})(J_T)`.** Let the framed link `L` be the
closure of the bottom tangle drawn by `T`, and let `V i` be a module of finite rank over `ℂ⟦h⟧` of
`U_h(𝔤)` with highest weight `wt i`, for a simple Lie algebra `𝔤`. Then the value of the quantum
invariant of `L` with the colours `wt`, at `v = e^{h/2}`, is the product of the quantum traces of
the `V i` at the universal invariant `J_T`. -/
theorem isLinkValue_iff_eq_quantumTraces {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (w₀ : {w : List I // C.IsLongestWord w})
    {s : (LaurentSeries ℂ)ˣ} (hs : (s : LaurentSeries ℂ) =
      HahnSeries.ofPowerSeries ℤ ℂ (rescale (1 / (2 * C.index : ℂ)) (exp ℂ)))
    {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : List (List Diagram.Elementary)} (hT : Diagram.Sliced.IsClosureLink T n L)
    (wt : Fin n → I → ℤ) {V : Fin n → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ⟦X⟧ (V i)]
    [∀ i, Module.Free ℂ⟦X⟧ (V i)] [∀ i, Module.Finite ℂ⟦X⟧ (V i)]
    (ρ : ∀ i, UhB ℂ C (UhB.halfParameter ℂ) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (V i)) (v : ∀ i, V i)
    (hV : ∀ i, Published3.DrinfeldJimbo.IsHighestWeightModule (ρ i) (wt i) (v i))
    (x : LaurentSeries ℂ) :
    IsLinkValue C s L wt x ↔
      x = HahnSeries.ofPowerSeries ℤ ℂ (Hadic.completedPowerForm ℂ
        (fun i => Hopf.quantumCharacter (ρ i) (UhB.rootK ℂ C (UhB.halfParameter ℂ) (-C.twoRho)))
        (UhB.universalInvariant ℂ C hC.1 w₀ T n)) := by
  obtain ⟨g, rfl⟩ : ∃ g : Fin n → I → ℕ, wt = fun i j => (g i j : ℤ) :=
    ⟨fun i j => (wt i j).toNat, funext fun i => funext fun j =>
      (Int.toNat_of_nonneg (nonneg_of_isHighestWeightModule (hV i) j)).symm⟩
  have h := Bridge.UhFormal.isStandardData_toOther (k := ℂ) hC w₀.2
  have := h.isSymmetrisedCartan
  choose size Λ top htop hΛ _ using fun i => exists_colourRep h (m := fun j => (g i j : ℤ))
    fun j => by simp [Canon.CartanDatum.weightLattice]
  obtain ⟨m, u, e, hu⟩ := L.exists_isFramedClosure
  let E := Equiv.ofBijective e hu.bijective
  have hE : ∀ i, E.symm (e i) = i := E.symm_apply_apply
  have key : colouredTrace Λ h (E.symm ∘ ReshetikhinTuraev.Component.mk u) u =
      Hadic.completedPowerForm ℂ
        (fun i => Hopf.quantumCharacter (ρ i) (UhB.rootK ℂ C (UhB.halfParameter ℂ) (-C.twoRho)))
        (UhB.universalInvariant ℂ C hC.1 w₀ T n) := by
    refine PowerSeries.ext fun N => ?_
    have hN := (mk_colouredTrace_eq_lift hC.2.2 h Λ hΛ htop hT hu E.symm (N + 1)).trans
      (.trans (congrArg (fun f => PiTensorProduct.lift (MultilinearMap.compLinearMap _ f) _)
        (funext fun i => congrArg (fun j => truncFunctional (N := N + 1)
          ((Λ j).toMatrixRep.balancedTrace w₀.1)) (hE i)))
        (mk_quantumTraces_universalInvariant (N := N + 1) hC.1 w₀ h hT.1 _ ρ v hV Λ hΛ).symm)
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hN
    exact sub_eq_zero.1 (hN N N.lt_succ_self)
  have hval := isLinkValue_colouredTrace hC.2.2 h Λ hΛ hu E.symm
  have hs' : laurentParam ((C.index : ℂ)⁻¹) = s := by
    refine Units.ext (.trans ?_ hs.symm)
    change HahnSeries.ofPowerSeries ℤ ℂ (rescale _ (exp ℂ)) = _
    congr 3
    rw [map_div₀, map_one, map_ofNat, one_div, one_div, mul_inv]
  rw [key, hs'] at hval
  simp only [hE] at hval
  exact ⟨fun hx => hx.unique hval, fun hx => hx ▸ hval⟩

end QuantumInvariant
