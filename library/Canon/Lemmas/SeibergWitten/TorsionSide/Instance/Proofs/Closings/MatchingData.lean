/-
The data of matched exteriors of closures for the monopole counts.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.MatchingClosing
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.OutwardShift
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ZeroSignTransport
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Counts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Slope
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.PositiveFrame

/-!
# Data along matchings from the sphere

A matching of two exteriors from the sphere is linear and carries meridional closings to
meridional closings, so the product of their signs compares the chosen field of the second
exterior with the chosen one of the first carried along.  When that is also how the signs of
monopoles change along linear matchings, the monopole counts carry a datum along the matching
with the translation of the centres and the product of the signs of the closings.

## Main results

* `SeibergWitten.TorsionSide.BraidClosure.Decoration.exists_outwardField`: fields of the exteriors.
* `SeibergWitten.TorsionSide.BraidClosure.Decoration.exists_datum_of_isSphereMatching`: the data.
* `SeibergWitten.TorsionSide.TorusManifold.sgn_zeroEquiv_of_zeroSign`: its hypothesis on the signs
  for signs of zeros against chosen fields.
-/

open scoped Manifold ContDiff
open Knot Braid Module

noncomputable section

namespace SeibergWitten.TorsionSide

/-- **Signs read against chosen fields change along a linear matching as the fields do**: if the
sign of a zero is that against the chosen field and a change of field multiplies it by the signs
of a closing, a matching multiplies it by the signs of the field carried and of the chosen one. -/
theorem TorusManifold.sgn_zeroEquiv_of_zeroSign
    (sgn : ∀ (P : TorusManifold) (d : P.Data P.basisH), d.Zero → ℤ)
    (hzero : ∀ (P : TorusManifold) (h : ∃ Q : P.OutwardField, Q.bound ≤ -1)
      (d : P.Data P.basisH) (z : d.Zero), sgn P d z = d.zeroSign h.choose z)
    (hchange : ∀ (P : TorusManifold) (κ : P.Closing) (Q₁ Q₂ : P.OutwardField)
      (d : P.Data P.basisH) (z : d.Zero),
      d.zeroSign Q₁ z = ((κ.fieldSign Q₁ * κ.fieldSign Q₂ : ℤˣ) : ℤ) * d.zeroSign Q₂ z)
    {E M : TorusManifold} (F : EndMatching E M)
    (L : Fin M.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hL : F.IsLinear L)
    (κ : M.Closing) (hQ : ∃ Q : E.OutwardField, Q.bound ≤ -1)
    (hQ' : ∃ Q : M.OutwardField, Q.bound ≤ -1) (δ : M.Data M.basisH)
    (z : (δ.pullback F hL).Zero) :
    sgn M δ (δ.zeroEquiv hL z) =
      ((κ.fieldSign (hQ.choose.map F) * κ.fieldSign hQ'.choose : ℤˣ) : ℤ) *
        sgn E ((δ.pullback F hL).changeBasis E.basisH) z := by
  rw [hzero M hQ', hchange _ κ hQ'.choose (hQ.choose.map F), δ.zeroSign_zeroEquiv hL,
    mul_comm (κ.fieldSign hQ'.choose)]
  refine congrArg _ ?_
  erw [hzero E hQ ((δ.pullback F hL).changeBasis E.basisH) z]
  exact ((δ.pullback F hL).zeroSign_changeBasis E.basisH hQ.choose z).symm

end SeibergWitten.TorsionSide

namespace SeibergWitten.TorsionSide.BraidClosure.Decoration

attribute [local instance] TorusSystem.addCommGroupH

variable {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (P : Decoration (Comparison.closingSigns glueSign))

include P in
/-- The exterior of a closure has an outward field from height `-1` on. -/
theorem exists_outwardField (d : Σ x, BraidClosure x) :
    ∃ Q : (exterior d).OutwardField, Q.bound ≤ -1 := by
  have : ConnectedSpace (exterior d).carrier := (P.base d).2.1
  obtain ⟨e, he, -⟩ := (exterior d).exists_positiveFrame
  exact TorusManifold.exists_outwardField_bound_le he (-1)

variable (sgn : ∀ (P : TorusManifold) (d : P.Data P.basisH), d.Zero → ℤ)

/-- **A datum carried along a matching from the sphere**, with the classes translated and the
signs those of the meridional closings, when the signs of monopoles change along linear matchings
as those of the fields chosen. -/
theorem exists_datum_of_isSphereMatching
    (hmer : ∀ d : Σ x, BraidClosure x, IsMeridional d.2.tube (P.closing d))
    (hsgn : ∀ {E M : TorusManifold} (F : EndMatching E M)
      (L : Fin M.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hL : F.IsLinear L)
      (κ : M.Closing) (hQ : ∃ Q : E.OutwardField, Q.bound ≤ -1)
      (hQ' : ∃ Q : M.OutwardField, Q.bound ≤ -1)
      (δ : M.Data M.basisH) (z : (δ.pullback F hL).Zero),
        sgn M δ (δ.zeroEquiv hL z) =
          ((κ.fieldSign (hQ.choose.map F) * κ.fieldSign hQ'.choose : ℤˣ) : ℤ) *
            sgn E ((δ.pullback F hL).changeBasis E.basisH) z)
    {d d' : Σ x, BraidClosure x} (F : EndMatching (P.piece d).manifold (P.piece d').manifold)
    (hF : IsSphereMatching F) {s : (P.piece d').manifold.H}
    (hs : (P.base d').1 + 2 • s = TorusManifold.mapH F.map (P.base d).1)
    (δ : (P.piece d').manifold.Data (P.piece d').manifold.basisH)
    (hδ : δ.periods = intClass (P.piece d').manifold.basisH (meridianClass d')) :
    ∃ δ₀ : (P.piece d).manifold.Data (P.piece d).manifold.basisH,
      δ₀.periods = intClass (P.piece d).manifold.basisH
        ((meridianClass d').comp (TorusManifold.mapH F.map)) ∧
      ∃ e : δ₀.Zero ≃ δ.Zero,
        (∀ z, δ.relClass (P.base d').1 (e z) =
          s + TorusManifold.mapH F.map (δ₀.relClass (P.base d).1 z)) ∧
        ∀ z, sgn _ δ (e z) = (((Comparison.closingSigns glueSign).sign (P.closing d) *
          (Comparison.closingSigns glueSign).sign (P.closing d') : ℤˣ) : ℤ) * sgn _ δ₀ z := by
  obtain ⟨L, hL⟩ := F.exists_isLinear_of_slope fun i =>
    let ⟨k, hk⟩ := hF.exists_torusMap_eq i
    ⟨1, 0, k, 1, by simp, hk⟩
  refine Comparison.exists_datum_of_endMatching sgn (E := P.piece d) (M := P.piece d') hL hs
    (fun δ' _ z => ?_) δ hδ
  have h := hF.sign_mul_sign (hmer d) (hmer d') (P.exists_outwardField d)
    (P.exists_outwardField d')
  change sgn _ δ' (δ'.zeroEquiv hL z) =
    ((TorusManifold.Closing.sign (P.closing d) *
      TorusManifold.Closing.sign (P.closing d') : ℤˣ) : ℤ) * _
  rw [h]
  exact hsgn F L hL (P.closing d') _ _ δ' z

end SeibergWitten.TorsionSide.BraidClosure.Decoration

end
