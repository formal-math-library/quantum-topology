/-
The monopole counts of the torus system from counts on data.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Classes
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Admissible
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.PushEq

/-!
# The monopole counts of connected pieces with centres

On pieces decorated by centres the data of a piece are the regular data in a basis of its first
homology modulo torsion, the monopoles their zeros with the classes against the centre.  Given
signs of the zeros, finiteness, existence, persistence and the rules of long necks on cappings
to closed manifolds these are monopole counts.

## Main definitions

* `SeibergWitten.TorsionSide.Comparison.monopoleCounts`: the counts.
-/

open Filter Topology GroupRing Module

noncomputable section

namespace SeibergWitten.TorsionSide

/-- A basis of the first homology modulo torsion. -/
def TorusManifold.basisH (P : TorusManifold) : Basis (Fin (finrank ℤ P.H)) ℤ P.H :=
  Module.finBasis ℤ P.H

namespace Comparison

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (sgn : ∀ (P : TorusManifold) (d : P.Data P.basisH), d.Zero → ℤ)

/-- **The monopole counts** of connected pieces with centres. -/
def monopoleCounts
    (hfin : ∀ (P : (ofDegree fillSign glueSign).Piece) (d : P.manifold.Data P.manifold.basisH)
      (k : ℝ),
      {z : d.Zero | P.manifold.basisH.constr ℤ d.periods (d.relClass P.base.1 z) ≤ k}.Finite)
    (hex : ∀ (P : TorusManifold), ConnectedSpace P.carrier →
      ∀ x : Fin (finrank ℤ P.H) → ℝ,
        (∀ i, ∃ g ∈ testClasses P i, P.basisH.constr ℤ x g ≠ 0) →
          ∃ d : P.Data P.basisH, d.periods = x)
    (hpers : ∀ (P : (ofDegree fillSign glueSign).Piece) (d : P.manifold.Data P.manifold.basisH)
      (k : ℝ),
      ∀ᶠ x in 𝓝 d.periods, ∃ d' : P.manifold.Data P.manifold.basisH, d'.periods = x ∧
        ∀ h, P.manifold.basisH.constr ℤ x h ≤ k →
          mapSeries (d'.relClass P.base.1) (sgn _ d') h =
            if P.manifold.basisH.constr ℤ d.periods h ≤ k + 1 then
              mapSeries (d.relClass P.base.1) (sgn _ d) h else 0)
    (hcap : ∀ {E : (ofDegree fillSign glueSign).Piece}
      (c : (ofDegree fillSign glueSign).Capping E) (β : c.closed.manifold.H →+ ℤ) (r : ℝ)
      (d₀ : E.manifold.Data E.manifold.basisH)
      (d : c.closed.manifold.Data c.closed.manifold.basisH),
      0 < r → E.manifold.IsAdmissible (β.comp c.incl) →
      d₀.periods = r • intClass E.manifold.basisH (β.comp c.incl) →
      d.periods = r • intClass c.closed.manifold.basisH β →
        mapSeries c.incl (mapSeries (d₀.relClass E.base.1) (sgn _ d₀)) =
          seriesAction c.factor (mapSeries (d.relClass c.closed.base.1) (sgn _ d)))
    (hcapGlue : ∀ {E₁ E₂ M : (ofDegree fillSign glueSign).Piece}
      (f : (ofDegree fillSign glueSign).Glue E₁ E₂ M) (c : (ofDegree fillSign glueSign).Capping M)
      (β : c.closed.manifold.H →+ ℤ) (d : c.closed.manifold.Data c.closed.manifold.basisH),
      E₁.manifold.IsAdmissible ((β.comp c.incl).comp f.gluing.inclH₁) →
      E₂.manifold.IsAdmissible ((β.comp c.incl).comp f.gluing.inclH₂) →
      M.manifold.IsAdmissible (β.comp c.incl) →
      d.periods = intClass c.closed.manifold.basisH β →
      ∃ (d₁ : E₁.manifold.Data E₁.manifold.basisH) (d₂ : E₂.manifold.Data E₂.manifold.basisH),
        d₁.periods = intClass E₁.manifold.basisH ((β.comp c.incl).comp f.gluing.inclH₁) ∧
        d₂.periods = intClass E₂.manifold.basisH ((β.comp c.incl).comp f.gluing.inclH₂) ∧
        mapSeries c.incl (seriesAction (AddMonoidAlgebra.single f.shift (f.sign : ℤ))
          (mapSeries (f.gluing.inclH₁.coprod f.gluing.inclH₂)
            (prodSeries (mapSeries (d₁.relClass E₁.base.1) (sgn _ d₁))
              (mapSeries (d₂.relClass E₂.base.1) (sgn _ d₂))))) =
          seriesAction c.factor (mapSeries (d.relClass c.closed.base.1) (sgn _ d)))
    (hfillable : ∀ (P : (ofDegree fillSign glueSign).Piece) (α : P.manifold.H →+ ℤ),
      P.manifold.IsAdmissible α → 0 < P.manifold.numEnds →
      ∃ (M : (ofDegree fillSign glueSign).Piece) (f : (ofDegree fillSign glueSign).Fill P M)
        (β : M.manifold.H →+ ℤ),
        β.comp f.filling.inclH = α ∧ β f.filling.core ≠ 0) :
    MonopoleCounts (ofDegree fillSign glueSign) where
  rank P := finrank ℤ P.manifold.H
  basis P := P.manifold.basisH
  Datum P := P.manifold.Data P.manifold.basisH
  cl d := d.periods
  Zero d := d.Zero
  cls {P d} z := d.relClass P.base.1 z
  sgn {_ d} z := sgn _ d z
  finite_le {P} d k := hfin P d k
  exists_datum P x hx := hex P.manifold P.base.2.1 x hx
  persists {P} d k := hpers P d k
  push_eq {_} n r d d' hr hd hd' :=
    push_eq_of_capping (K := ofDegree fillSign glueSign) (basis := fun P => P.manifold.basisH)
      (Datum := fun P => P.manifold.Data P.manifold.basisH) (cl := fun {_} d => d.periods)
      (Zero := fun {_} d => d.Zero) (cls := fun {P d} z => d.relClass P.base.1 z)
      (sgn := fun {_ d} z => sgn _ d z)
      (fun {P} d k => hfin P d k) (fun P x hx => hex P.manifold P.base.2.1 x hx) hfillable
      (fun {_} _ _ d _ h => d.isAdmissible h)
      (fun {E} c β r d₀ d h₀ h₁ h₂ h₃ => hcap c β r d₀ d h₀ h₁ h₂ h₃) n r d d' hr hd hd'
  exists_fill := hfillable
  cap c β d₀ d h h₀ h₁ :=
    hcap c β 1 d₀ d one_pos h (h₀.trans (one_smul _ _).symm) (h₁.trans (one_smul _ _).symm)
  cap_glue f c β d h₁ h₂ h hd := hcapGlue f c β d h₁ h₂ h hd

end Comparison

end SeibergWitten.TorsionSide

end
