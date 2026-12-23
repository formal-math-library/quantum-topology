/-
The exteriors of closed braids for the monopole counts.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings.Markov
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings.Signs
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings.Unknot
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.FillCentre
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.Restricts
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotValue

/-!
# The exteriors of closed braids for the monopole counts

Decorated exteriors of closures with closings, the correspondence of the monopoles along matchings
from the sphere, the data of the crossings with their grids of twists, the value of the solid torus
and the equation of the value at the trefoil give exteriors of closed braids centred by their
decorations, with the value at the unknot: the
braid inputs of the formula for a surgery.  The value at the exterior of any closure
is, up to a sign, the value at the chosen one.

## Main results

* `SeibergWitten.TorsionSide.BraidClosure.Decoration.exists_braidExteriors`: the exteriors.
-/

open GroupRing AddMonoidAlgebra Braid Braid.BraidGroup

noncomputable section

namespace SeibergWitten.TorsionSide.BraidClosure.Decoration

attribute [local instance] TorusSystem.addCommGroupH MonopoleCounts.homologyGroup

variable {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}

/-- **The exteriors of closed braids of the counts**: centred by the decorations, with a value at
every closure which is that at the chosen one up to a sign, and with the value and the centre at
the unknot. -/
theorem exists_braidExteriors
    (D : MonopoleCounts (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign))
    (P : Decoration (Comparison.closingSigns glueSign))
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hsign : ∀ {E M : TorusManifold} (f : TorusFilling E M), f.IsSlopeStandard →
      ∃ σ : ℤˣ, f.HasSign σ)
    (hglue : ∀ (g : TorusGluing Unknot.cylinder Unknot.cylinder Unknot.cylinder) m,
      g.IsLinear → Unknot.cylinder.IsCentre m →
      Unknot.cylinder.IsCentre (g.inclH₁ m + g.inclH₂ m))
    (hglueSign : ∀ g : TorusGluing Unknot.cylinder Unknot.cylinder Unknot.cylinder,
      g.IsLinear → ∃ σ, glueSign g σ)
    (hdata : ∀ (d d' : Σ x, BraidClosure x)
      (F : EndMatching (P.piece d).manifold (P.piece d').manifold),
      IsSphereMatching F →
      ∀ s : (P.piece d').manifold.H,
        (P.base d').1 + 2 • s = TorusManifold.mapH F.map (P.base d).1 →
        ∀ δ : D.Datum (P.piece d'),
          D.cl δ = intClass (D.basis (P.piece d')) (meridianClass d') →
          ∃ δ₀ : D.Datum (P.piece d),
            D.cl δ₀ = intClass (D.basis (P.piece d))
              ((meridianClass d').comp (TorusManifold.mapH F.map)) ∧
            ∃ e : D.Zero δ₀ ≃ D.Zero δ,
              (∀ z, D.cls (e z) = s + TorusManifold.mapH F.map (D.cls z)) ∧
              ∀ z, D.sgn (e z) = (((Comparison.closingSigns glueSign).sign (P.closing d) *
                (Comparison.closingSigns glueSign).sign (P.closing d') : ℤˣ) : ℤ) * D.sgn z)
    (closures : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
      BraidClosure ⟨n, α * σ i * γ⟩ × BraidClosure ⟨n, α * (σ i)⁻¹ * γ⟩ ×
        BraidClosure ⟨n, α * γ⟩)
    (crossing : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
      ClosedCrossing (Comparison.closingSigns glueSign)
        (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign)
        D.valuation (piece := P.piece) meridianClass P.closing
        ⟨_, (closures n α γ i).1⟩ ⟨_, (closures n α γ i).2.1⟩ ⟨_, (closures n α γ i).2.2⟩)
    (hgrid : ∀ (n : ℕ) (i : Fin (n - 1)),
      HasTwistGrid (HahnSeries.single 1 1 - HahnSeries.single (-1) 1)
        (fun β : BraidGroup n =>
          HahnSeries.single 0 ((Comparison.closingSigns glueSign).sign
              (P.closing ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩) : ℤ) *
            (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ)
                glueSign).value D.valuation (P.piece ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩)
              (meridianClass ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩)) i)
    (hsolid : ∀ (b : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
        glueSign).Base Unknot.piece)
      (c : Unknot.piece.H →+ ℤ), c (Unknot.narrowTube.pieceMeridian 0) = 1 →
      ∃ (b₁ : ℤ) (ε : ℤˣ), seriesAction (single 1 1 - 1)
          (D.valuation.valueAlong ⟨Unknot.piece, b⟩ c) =
        ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    {b' : ℤ} {ε' : ℤˣ} (hvalue : seriesAction (listDenominator [2, 3])
        (D.valuation.valueAlong
          (P.piece ⟨⟨2, σ (0 : Fin 1) ^ 3⟩, Unknot.closure ⟨2, σ (0 : Fin 1) ^ 3⟩⟩)
          (meridianClass _)) =
      ⇑(single b' (ε' : ℤ) * (single 6 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff) :
    ∃ B : BraidExteriors D.valuation,
      (∀ x, B.centre x =
        (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).centre
          (B.piece x) (B.cls x)) ∧
      (∀ d : Σ x, BraidClosure x, ∃ ν : ℤˣ,
        (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).value
            D.valuation (B.piece d.1) (B.cls d.1) =
          HahnSeries.single 0 (ν : ℤ) *
            (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ)
              glueSign).value D.valuation (P.piece d) (meridianClass d)) ∧
      ∃ (b₁ : ℤ) (ε : ℤˣ),
        seriesAction (single 1 1 - 1) (D.valuation.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
          ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff ∧
        (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).centre
            (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) + 2 * b₁ = 1 := by
  have hmarkov := fun d d' h => P.markov_of_monopoleCounts D heven hdata d d' h
  have : ConnectedSpace Unknot.cylinder.carrier := Unknot.connectedSpace_cylinder
  have hU : Unknot.filling.IsSlopeStandard :=
    (Drilling.isStandard_filling (Drilling.drill Unknot.axisTubes)
      (Drilling.refl Unknot.axisTubes.tail)).isSlopeStandard
  obtain ⟨b₁, ε, hval, hcen, -⟩ := P.exists_unknot_inputs
    (TorusManifold.exists_isCentre Unknot.cylinder) heven
    (fun m hm => Unknot.filling.isCentre_inclH_add_core hU hm
      fun m' hm' => heven _ m' m inferInstance hm' hm)
    hglue (hsign Unknot.filling hU)
    hglueSign hsolid
  let C := P.toBraidClosings hmarkov closures crossing hgrid
  refine ⟨C.toBraidCrossings.toBraidExteriors (C.toBraidCrossings.normalized_unknot_ne_zero hval)
    (C.toBraidCrossings.normalized_trefoil_ne hval hvalue), fun _ => rfl,
    fun d => ?_, b₁, ε, hval, hcen⟩
  obtain ⟨x, c⟩ := d
  refine ⟨(Comparison.closingSigns glueSign).sign (P.closing ⟨x, Unknot.closure x⟩) *
    (Comparison.closingSigns glueSign).sign (P.closing ⟨x, c⟩), ?_⟩
  refine mul_left_cancel₀ (HahnSeries.single_ne_zero
      ((Comparison.closingSigns glueSign).sign (P.closing ⟨x, Unknot.closure x⟩)).ne_zero)
    ((hmarkov ⟨x, Unknot.closure x⟩ ⟨x, c⟩ (Relation.EqvGen.refl _)).trans ?_)
  rw [← mul_assoc, HahnSeries.single_mul_single, add_zero, ← Units.val_mul, ← mul_assoc,
    Int.units_mul_self, one_mul]

end SeibergWitten.TorsionSide.BraidClosure.Decoration

end
