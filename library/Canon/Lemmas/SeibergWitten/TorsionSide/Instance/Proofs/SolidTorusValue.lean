/-
The value of the solid torus in the monopole counts.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.PositiveFrame
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.SolidTorusValue.Data
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.SolidTorusValue.Solid

/-!
# The value of the solid torus in the monopole counts

The product of a torus and the line has data with one monopole at each admissible class.  So with
signs `± 1` the monopole valuation is a signed monomial there, and at the exterior of the unknot,
times `t - 1`, as well.

## Main results

* `SeibergWitten.TorsionSide.Unknot.exists_valueAlong_cylinder`: the value of the product.
* `SeibergWitten.TorsionSide.Unknot.exists_solid`: the value of the solid torus.
-/

open Filter Topology GroupRing AddMonoidAlgebra Module

noncomputable section

namespace SeibergWitten.TorsionSide.Unknot

attribute [local instance] TorusSystem.addCommGroupH MonopoleCounts.homologyGroup

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}

/-- **A product of a torus and the line has a signed monomial as value** for every valuation
given by counts on data with their monopoles and signs `± 1` on it. -/
theorem exists_valueAlong_cylinder {W : TorusManifold} [ConnectedSpace W.carrier]
    (C : W.CylinderCoordinates) (h₀ : ∀ q, C.torusMap 0 q = q)
    (h₁ : ∀ q, C.torusMap 1 q = q.swap)
    (D : MonopoleCounts (Comparison.ofDegree fillSign glueSign))
    (bW : (Comparison.ofDegree fillSign glueSign).Base W)
    (hD : ∀ (α : W.H →+ ℤ) (d : W.Data W.basisH) (z₀ : d.Zero),
      d.periods = intClass W.basisH α → (∀ z, z = z₀) →
      ∃ (d' : D.Datum ⟨W, bW⟩) (z' : D.Zero d') (ε : ℤˣ),
        D.cl d' = intClass (D.basis ⟨W, bW⟩) α ∧ (∀ z, z = z') ∧ D.sgn z' = ε)
    (φ : W.H →+ ℤ) (hφ : W.IsAdmissible φ) :
    ∃ (e : ℤ) (η : ℤˣ), D.valuation.valueAlong ⟨W, bW⟩ φ =
      ⇑(single e (η : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff := by
  obtain ⟨e₀, he₀, hpos⟩ := W.exists_positiveFrame
  obtain ⟨d, z₀, hd, hz⟩ := C.exists_data_unique_zero h₀ h₁ he₀ hpos hφ
  obtain ⟨d', z', ε, hcl, hz', hε⟩ := hD φ d z₀ hd hz
  exact ⟨_, ε, D.valueAlong_eq_single (P := ⟨W, bW⟩) hφ hcl z' hz' hε⟩

/-- **The value of the solid torus**: in the monopole counts with signs `± 1` on the product of a
torus and the line, the value at the exterior of the unknot along a class one on the meridian,
times `t - 1`, is a signed monomial. -/
theorem exists_solid (sgn : ∀ (P : TorusManifold) (d : P.Data P.basisH), d.Zero → ℤ)
    (hsgn : ∀ (d : cylinder.Data cylinder.basisH) (z : d.Zero), IsUnit (sgn cylinder d z))
    (hcentre : ∃ m : cylinder.H, cylinder.IsCentre m)
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hfill : ∀ m, cylinder.IsCentre m → piece.IsCentre (filling.inclH m + filling.core))
    (hfillSign : ∃ σ, fillSign filling σ)
    (hfin : ∀ (P : (Comparison.ofDegree fillSign glueSign).Piece)
      (d : P.manifold.Data P.manifold.basisH) (k : ℝ),
      {z : d.Zero | P.manifold.basisH.constr ℤ d.periods (d.relClass P.base.1 z) ≤ k}.Finite)
    (hex : ∀ (P : TorusManifold), ConnectedSpace P.carrier →
      ∀ x : Fin (finrank ℤ P.H) → ℝ,
        (∀ i, ∃ g ∈ testClasses P i, P.basisH.constr ℤ x g ≠ 0) →
          ∃ d : P.Data P.basisH, d.periods = x)
    (hpers hcap hcapGlue hfillable)
    (b : (Comparison.ofDegree fillSign glueSign).Base piece) (c : piece.H →+ ℤ)
    (hc : c (narrowTube.pieceMeridian 0) = 1) :
    ∃ (b₁ : ℤ) (ε : ℤˣ), seriesAction (single 1 1 - 1)
        ((Comparison.monopoleCounts sgn hfin hex hpers hcap hcapGlue
          hfillable).valuation.valueAlong ⟨piece, b⟩ c) =
      ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff :=
  have : ConnectedSpace cylinder.carrier := connectedSpace_cylinder
  exists_solid_of_cylinder hcentre heven hfill hfillSign
    (fun bW φ hφ => exists_valueAlong_cylinder cylinderCoordinates (fun _ => rfl) (fun _ => rfl)
      (Comparison.monopoleCounts sgn hfin hex hpers hcap hcapGlue hfillable) bW
      (fun _ d z₀ hd hz => by
        obtain ⟨ε, hε⟩ := hsgn d z₀
        exact ⟨d, z₀, ε, hd, hz, hε.symm⟩) φ hφ) b c hc

end SeibergWitten.TorsionSide.Unknot

end
