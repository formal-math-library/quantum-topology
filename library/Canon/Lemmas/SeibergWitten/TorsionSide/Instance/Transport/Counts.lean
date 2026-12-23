/-
The monopole data of matched pieces in the bases of the monopole counts.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Counts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Basis
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Zero

/-!
# Counts along matchings of the ends

A datum of a piece at an integral class, pulled back along a linear matching of the ends and read
in the basis of the counts, is a datum of the matched piece at the class pulled back, with the
same monopoles and the classes translated by half the difference of the centres.  This is what
`SeibergWitten.TorsionSide.MonopoleCounts.value_eq_of_endMatching` asks of the monopole counts,
given the comparison of signs.

## Main results

* `SeibergWitten.TorsionSide.Comparison.exists_datum_of_endMatching`: the datum and its zeros.
-/

open Module

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (sgn : ∀ (P : TorusManifold) (d : P.Data P.basisH), d.Zero → ℤ)
  {E M : (ofDegree fillSign glueSign).Piece}

/-- **A datum at a class gives one at the class pulled back**, with the zeros corresponding, the
classes translated and the signs multiplied by that of the matching. -/
theorem exists_datum_of_endMatching {F : EndMatching E.manifold M.manifold}
    {L : Fin M.manifold.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hL : F.IsLinear L)
    {s : M.manifold.H} (hs : M.base.1 + 2 • s = TorusManifold.mapH F.map E.base.1)
    {α : M.manifold.H →+ ℤ} {ν : ℤˣ}
    (hsgn : ∀ (d : M.manifold.Data M.manifold.basisH), d.periods = intClass M.manifold.basisH α →
      ∀ z : (d.pullback F hL).Zero, sgn _ d (d.zeroEquiv hL z) =
        (ν : ℤ) * sgn _ ((d.pullback F hL).changeBasis E.manifold.basisH) z)
    (d : M.manifold.Data M.manifold.basisH) (hd : d.periods = intClass M.manifold.basisH α) :
    ∃ d₀ : E.manifold.Data E.manifold.basisH,
      d₀.periods = intClass E.manifold.basisH (α.comp (TorusManifold.mapH F.map)) ∧
      ∃ e : d₀.Zero ≃ d.Zero,
        (∀ z, d.relClass M.base.1 (e z) =
          s + TorusManifold.mapH F.map (d₀.relClass E.base.1 z)) ∧
        ∀ z, sgn _ d (e z) = (ν : ℤ) * sgn _ d₀ z := by
  refine ⟨(d.pullback F hL).changeBasis E.manifold.basisH, funext fun l => ?_,
    d.zeroEquiv hL, fun z => ?_, hsgn d hd⟩
  · refine ((d.pullback F hL).periods_changeBasis E.manifold.basisH (c := 1)
      (α := α.comp (TorusManifold.mapH F.map)) (fun j => ?_) l).trans (one_mul _)
    rw [one_mul]
    refine (congrFun hd j).trans ?_
    show (α _ : ℝ) = (α (F.homologyEquiv (F.homologyEquiv.symm _)) : ℝ)
    rw [F.homologyEquiv.apply_symm_apply]
    rfl
  · rw [(d.pullback F hL).relClass_changeBasis E.manifold.basisH E.base.2.2 z]
    exact d.relClass_zeroEquiv hL E.base.2.2 M.base.2.2 hs.symm z

end SeibergWitten.TorsionSide.Comparison

end
