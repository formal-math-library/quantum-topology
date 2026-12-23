/-
The monopoles of data are natural along linear matchings of the ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Parity
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SignRules
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ZeroSignTransport
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Counts

/-!
# Naturality along linear matchings

Read the signs of zeros against the chosen outward fields of the pieces, and let the signs
against two fields differ by the signs of a closing.  Then a linear matching of the ends
multiplies the signs of all zeros of all data by one sign: it compares the chosen field of one
piece, carried along, with that of the other.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.chosenSign_zeroEquiv`: the sign of a zero carried
  along a linear matching.
* `SeibergWitten.TorsionSide.Comparison.exists_chosenSign_zeroEquiv`: one sign for a matching.
* `SeibergWitten.TorsionSide.Comparison.exists_natural_chosenSign`: the naturality.
-/

open Module

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

/-- **The sign of a zero carried along a linear matching** compares, by the signs of any closing,
the chosen field of the first piece carried along with that of the second, as soon as a change
of the outward field multiplies the signs by those of a closing. -/
theorem TorusManifold.Data.chosenSign_zeroEquiv
    (hchange : ∀ (P : TorusManifold) (κ : P.Closing) (Q₁ Q₂ : P.OutwardField)
      (d : P.Data P.basisH) (z : d.Zero),
      d.zeroSign Q₁ z = ((κ.fieldSign Q₁ * κ.fieldSign Q₂ : ℤˣ) : ℤ) * d.zeroSign Q₂ z)
    {E M : TorusManifold} {F : EndMatching E M}
    {L : Fin M.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hL : F.IsLinear L)
    (κ : M.Closing) (hQ : ∃ Q : E.OutwardField, Q.bound ≤ -1)
    (hQ' : ∃ Q : M.OutwardField, Q.bound ≤ -1) (d : M.Data M.basisH)
    (z : (d.pullback F hL).Zero) :
    d.chosenSign (d.zeroEquiv hL z) =
      ((κ.fieldSign (hQ.choose.map F) * κ.fieldSign hQ'.choose : ℤˣ) : ℤ) *
        ((d.pullback F hL).changeBasis E.basisH).chosenSign z := by
  rw [mul_comm (κ.fieldSign (hQ.choose.map F)) (κ.fieldSign hQ'.choose)]
  refine (hchange M κ hQ'.choose (hQ.choose.map F) d _).trans (congrArg _ ?_)
  refine (d.zeroSign_zeroEquiv hL hQ.choose z).trans ?_
  exact ((d.pullback F hL).zeroSign_changeBasis E.basisH hQ.choose z).symm

namespace Comparison

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}

/-- **A linear matching of the ends multiplies the signs of all zeros of all data by one sign**,
as soon as a change of the outward field multiplies the signs by those of a closing. -/
theorem exists_chosenSign_zeroEquiv
    (hchange : ∀ (P : TorusManifold) (κ : P.Closing) (Q₁ Q₂ : P.OutwardField)
      (d : P.Data P.basisH) (z : d.Zero),
      d.zeroSign Q₁ z = ((κ.fieldSign Q₁ * κ.fieldSign Q₂ : ℤˣ) : ℤ) * d.zeroSign Q₂ z)
    {E M : TorusManifold} {F : EndMatching E M}
    {L : Fin M.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hL : F.IsLinear L) :
    ∃ ν : ℤˣ, ∀ (d : M.Data M.basisH) (z : (d.pullback F hL).Zero),
      d.chosenSign (d.zeroEquiv hL z) =
        (ν : ℤ) * ((d.pullback F hL).changeBasis E.basisH).chosenSign z := by
  classical
  obtain ⟨κ⟩ := M.nonempty_closing
  -- the signs of the two fields
  refine ⟨if h : (∃ Q : E.OutwardField, Q.bound ≤ -1) ∧ (∃ Q : M.OutwardField, Q.bound ≤ -1) then
    κ.fieldSign (h.1.choose.map F) * κ.fieldSign h.2.choose else 1, fun d z => ?_⟩
  have hE := TorusManifold.exists_outwardField_bound_le
    ((d.pullback F hL).changeBasis E.basisH).isFrame (-1)
  have hM := TorusManifold.exists_outwardField_bound_le d.isFrame (-1)
  rw [dif_pos ⟨hE, hM⟩]
  exact TorusManifold.Data.chosenSign_zeroEquiv hchange hL κ hE hM d z

/-- **The monopoles of data are natural along linear matchings**, with one sign for each
matching, as soon as a change of the outward field multiplies the signs by those of a closing. -/
theorem exists_natural_chosenSign
    (hchange : ∀ (P : TorusManifold) (κ : P.Closing) (Q₁ Q₂ : P.OutwardField)
      (d : P.Data P.basisH) (z : d.Zero),
      d.zeroSign Q₁ z = ((κ.fieldSign Q₁ * κ.fieldSign Q₂ : ℤˣ) : ℤ) * d.zeroSign Q₂ z)
    (E M : (ofDegree fillSign glueSign).Piece) (F : EndMatching E.manifold M.manifold)
    (L : Fin M.manifold.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hL : F.IsLinear L)
    (s : M.manifold.H) (hs : M.base.1 + 2 • s = TorusManifold.mapH F.map E.base.1)
    (α : M.manifold.H →+ ℤ) :
    ∃ ν : ℤˣ, ∀ d : M.manifold.Data M.manifold.basisH,
      d.periods = intClass M.manifold.basisH α →
      ∃ d₀ : E.manifold.Data E.manifold.basisH,
        d₀.periods = intClass E.manifold.basisH (α.comp (TorusManifold.mapH F.map)) ∧
        ∃ e : d₀.Zero ≃ d.Zero,
          (∀ z, d.relClass M.base.1 (e z) =
            s + TorusManifold.mapH F.map (d₀.relClass E.base.1 z)) ∧
          ∀ z, d.chosenSign (e z) = (ν : ℤ) * d₀.chosenSign z := by
  obtain ⟨ν, hν⟩ := exists_chosenSign_zeroEquiv hchange hL
  exact ⟨ν, fun d hd =>
    exists_datum_of_endMatching (fun _ d z => d.chosenSign z) hL hs (fun d _ z => hν d z) d hd⟩

end Comparison

end SeibergWitten.TorsionSide

end
