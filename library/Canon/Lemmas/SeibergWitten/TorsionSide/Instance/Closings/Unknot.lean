/-
The unknot among the closed braids of the geometric system.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotCentre

/-!
# The unknot among the closed braids

The chosen closure of the braid on one strand has the narrow tube, so its decorated exterior is
filled from a decorated product of a torus and the line which glues to itself.  With the value of
the solid torus there these are the inputs on the unknot of
`SeibergWitten.TorsionSide.BraidClosings.exists_toBraidExteriors_unknot` and of the formula for
a surgery.

## Main results

* `SeibergWitten.TorsionSide.BraidClosure.Decoration.exists_unknot_inputs`: the inputs.
-/

open GroupRing AddMonoidAlgebra Braid Braid.BraidGroup

noncomputable section

namespace SeibergWitten.TorsionSide.BraidClosure.Decoration

attribute [local instance] TorusSystem.addCommGroupH MonopoleCounts.homologyGroup

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  {J : Valuation (geometricSystem (Comparison.ofDegree fillSign glueSign))}

/-- The geometry at a decorated closure with the narrow tube. -/
private theorem exists_filling_of_eq_closureTube
    (hcentre : ∃ m : Unknot.cylinder.H, Unknot.cylinder.IsCentre m)
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hfill : ∀ m, Unknot.cylinder.IsCentre m →
      Unknot.piece.IsCentre (Unknot.filling.inclH m + Unknot.filling.core))
    (hglue : ∀ (g : TorusGluing Unknot.cylinder Unknot.cylinder Unknot.cylinder) m,
      g.IsLinear → Unknot.cylinder.IsCentre m →
      Unknot.cylinder.IsCentre (g.inclH₁ m + g.inclH₂ m))
    (hfillSign : ∃ σ, fillSign Unknot.filling σ)
    (hglueSign : ∀ g : TorusGluing Unknot.cylinder Unknot.cylinder Unknot.cylinder,
      g.IsLinear → ∃ σ, glueSign g σ)
    {C : ClosureTube (1 : BraidGroup 1)} (hC : C = Unknot.closureTube)
    (b : (Comparison.ofDegree fillSign glueSign).Base
      (linkPiece C.tube (Manifold.sphereOrientation 3)))
    (c : (linkPiece C.tube (Manifold.sphereOrientation 3)).H →+ ℤ)
    (hc : ∀ i, c (C.tube.pieceMeridian i) = 1) :
    ∃ (W : (Comparison.ofDegree fillSign glueSign).Piece)
      (f : (Comparison.ofDegree fillSign glueSign).Fill W ⟨_, b⟩)
      (g : (Comparison.ofDegree fillSign glueSign).Glue W W W),
      W.manifold.IsAdmissible (c.comp f.filling.inclH) ∧
        (c.comp f.filling.inclH).comp g.gluing.inclH₁ = c.comp f.filling.inclH ∧
        (c.comp f.filling.inclH).comp g.gluing.inclH₂ = c.comp f.filling.inclH ∧
        c f.filling.core = 1 := by
  subst hC
  obtain ⟨bW, f, g, hf, h₁, h₂⟩ :=
    Unknot.exists_filling_selfGluing hcentre heven hfill hglue hfillSign hglueSign b
  have hc₀ : c (Unknot.narrowTube.pieceMeridian 0) = 1 := hc (0 : Fin 1)
  refine ⟨⟨Unknot.cylinder, bW⟩, f, g, hf ▸ (Unknot.isAdmissible_cylinder c hc₀).2, ?_, ?_, ?_⟩
  · rw [h₁]
    rfl
  · rw [h₂]
    rfl
  · rw [hf]
    exact (congrArg c Unknot.core_filling).trans hc₀

variable {Γ : ClosingSigns (geometricSystem (Comparison.ofDegree fillSign glueSign))}
  (P : Decoration Γ)

/-- **The inputs on the unknot**: at the chosen closure of the braid on one strand a value whose
product with `t - 1` is a monomial, centred as `± 1 / (T - T⁻¹)`, and a piece filling to it along
a core of class one and glued to itself keeping the class. -/
theorem exists_unknot_inputs
    (hcentre : ∃ m : Unknot.cylinder.H, Unknot.cylinder.IsCentre m)
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hfill : ∀ m, Unknot.cylinder.IsCentre m →
      Unknot.piece.IsCentre (Unknot.filling.inclH m + Unknot.filling.core))
    (hglue : ∀ (g : TorusGluing Unknot.cylinder Unknot.cylinder Unknot.cylinder) m,
      g.IsLinear → Unknot.cylinder.IsCentre m →
      Unknot.cylinder.IsCentre (g.inclH₁ m + g.inclH₂ m))
    (hfillSign : ∃ σ, fillSign Unknot.filling σ)
    (hglueSign : ∀ g : TorusGluing Unknot.cylinder Unknot.cylinder Unknot.cylinder,
      g.IsLinear → ∃ σ, glueSign g σ)
    (hsolid : ∀ (b : (Comparison.ofDegree fillSign glueSign).Base Unknot.piece)
      (c : Unknot.piece.H →+ ℤ), c (Unknot.narrowTube.pieceMeridian 0) = 1 →
      ∃ (b₁ : ℤ) (ε : ℤˣ), seriesAction (single 1 1 - 1) (J.valueAlong ⟨Unknot.piece, b⟩ c) =
        ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff) :
    ∃ (b₁ : ℤ) (ε : ℤˣ),
      seriesAction (single 1 1 - 1)
          (J.valueAlong (P.piece ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩)
            (meridianClass ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩)) =
        ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff ∧
      (Comparison.ofDegreeCentring fillSign glueSign).centre
          (P.piece ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩)
          (meridianClass ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩) + 2 * b₁ = 1 ∧
      ∃ (W : (Comparison.ofDegree fillSign glueSign).Piece)
        (f : (Comparison.ofDegree fillSign glueSign).Fill W
          (P.piece ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩))
        (g : (Comparison.ofDegree fillSign glueSign).Glue W W W),
        W.manifold.IsAdmissible
            ((meridianClass ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩).comp f.filling.inclH) ∧
          ((meridianClass ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩).comp f.filling.inclH).comp
              g.gluing.inclH₁ =
            (meridianClass ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩).comp f.filling.inclH ∧
          ((meridianClass ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩).comp f.filling.inclH).comp
              g.gluing.inclH₂ =
            (meridianClass ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩).comp f.filling.inclH ∧
          meridianClass ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩ f.filling.core = 1 := by
  have hc : ∀ i, meridianClass ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩
      ((Unknot.closure ⟨1, 1⟩).tube.pieceMeridian i) = 1 :=
    meridianClass_pieceMeridian ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩
  obtain ⟨b₁, ε, h, hcen⟩ := Unknot.exists_solid_centred hcentre heven hfill hglue hfillSign
    hglueSign hsolid (P.base ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩) _ hc
  exact ⟨b₁, ε, h, hcen, exists_filling_of_eq_closureTube hcentre heven hfill hglue hfillSign
    hglueSign Unknot.closure_one (P.base ⟨⟨1, 1⟩, Unknot.closure ⟨1, 1⟩⟩) _ hc⟩

end SeibergWitten.TorsionSide.BraidClosure.Decoration

end
