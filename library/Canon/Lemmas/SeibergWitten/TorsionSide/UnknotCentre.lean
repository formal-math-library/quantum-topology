/-
The centre of the value at the exterior of the unknot, in the system decorated by degrees.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation.Naturality
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotGeometry
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotValue

/-!
# The centre at the unknot

When connected pieces have centres of degrees which differ by even classes, and fillings and
gluings carry centres to centres and have signs, the value of the solid torus fixes its centre:
at the closure of the braid on one strand with the narrow tube it is `± 1 / (T - T⁻¹)`.

## Main results

* `SeibergWitten.TorsionSide.Unknot.exists_filling_selfGluing`: the decorated geometry.
* `SeibergWitten.TorsionSide.Unknot.centre_add_eq_one`: at the piece of the unknot.
* `SeibergWitten.TorsionSide.Unknot.centre_cylinder_add_eq_zero`: at the cylinder.
* `SeibergWitten.TorsionSide.Unknot.exists_solid_centred`: at the chosen closure.
-/

open GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

namespace Unknot

attribute [local instance] MonopoleCounts.homologyGroup

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  {J : Valuation (geometricSystem (Comparison.ofDegree fillSign glueSign))}

/-- **The filling and the self-gluing at the unknot.**  Whatever the decoration of the piece, a
decorated product of a torus and the line fills to it and glues to itself, keeping all classes. -/
theorem exists_filling_selfGluing
    (hcentre : ∃ m : cylinder.H, cylinder.IsCentre m)
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hfill : ∀ m, cylinder.IsCentre m → piece.IsCentre (filling.inclH m + filling.core))
    (hglue : ∀ (g : TorusGluing cylinder cylinder cylinder) m, g.IsLinear → cylinder.IsCentre m →
      cylinder.IsCentre (g.inclH₁ m + g.inclH₂ m))
    (hfillSign : ∃ σ, fillSign filling σ)
    (hglueSign : ∀ g : TorusGluing cylinder cylinder cylinder, g.IsLinear → ∃ σ, glueSign g σ)
    (b : (Comparison.ofDegree fillSign glueSign).Base piece) :
    ∃ (bW : (Comparison.ofDegree fillSign glueSign).Base cylinder)
      (f : (Comparison.ofDegree fillSign glueSign).Fill ⟨cylinder, bW⟩ ⟨piece, b⟩)
      (g : (Comparison.ofDegree fillSign glueSign).Glue ⟨cylinder, bW⟩ ⟨cylinder, bW⟩
        ⟨cylinder, bW⟩),
      f.filling = filling ∧ g.gluing.inclH₁ = AddMonoidHom.id cylinder.H ∧
        g.gluing.inclH₂ = AddMonoidHom.id cylinder.H := by
  obtain ⟨m, hm⟩ := hcentre
  have h0 : cylinder.IsCentre 0 :=
    cylinderCoordinates.isCentre_zero torusMap_cylinderCoordinates_mul hm
      (fun m' m'' => heven cylinder m' m'' connectedSpace_cylinder) fun g hg => hglue g m hg hm
  have : PathConnectedSpace piece.carrier := pathConnectedSpace_piece
  obtain ⟨s, hs⟩ := heven piece _ b.1 inferInstance (hfill 0 h0) b.2.2
  obtain ⟨σ, hσ⟩ := hfillSign
  obtain ⟨g, h₁, h₂⟩ := cylinderCoordinates.exists_selfGluing_ofDegree fillSign glueSign
    torusMap_cylinderCoordinates_mul hglueSign connectedSpace_cylinder h0
  exact ⟨⟨0, connectedSpace_cylinder, h0⟩, ⟨filling, s, σ, by rw [hs]; abel, hσ⟩, g, rfl, h₁, h₂⟩

/-- **The centre at the piece of the unknot.**  Whatever the decoration of the piece, a value
whose product with `t - 1` is a monomial is centred as `± 1 / (T - T⁻¹)`. -/
theorem centre_add_eq_one
    (hcentre : ∃ m : cylinder.H, cylinder.IsCentre m)
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hfill : ∀ m, cylinder.IsCentre m → piece.IsCentre (filling.inclH m + filling.core))
    (hglue : ∀ (g : TorusGluing cylinder cylinder cylinder) m, g.IsLinear → cylinder.IsCentre m →
      cylinder.IsCentre (g.inclH₁ m + g.inclH₂ m))
    (hfillSign : ∃ σ, fillSign filling σ)
    (hglueSign : ∀ g : TorusGluing cylinder cylinder cylinder, g.IsLinear → ∃ σ, glueSign g σ)
    (b : (Comparison.ofDegree fillSign glueSign).Base piece) {c : piece.H →+ ℤ}
    (hc : c (narrowTube.pieceMeridian 0) = 1) {b₁ : ℤ} {ε : ℤˣ}
    (hsolid : seriesAction (single 1 1 - 1) (J.valueAlong ⟨piece, b⟩ c) =
      ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff) :
    (Comparison.ofDegreeCentring fillSign glueSign).centre ⟨piece, b⟩ c + 2 * b₁ = 1 := by
  obtain ⟨bW, f, g, hf, h₁, h₂⟩ :=
    exists_filling_selfGluing hcentre heven hfill hglue hfillSign hglueSign b
  have hW : cylinder.IsAdmissible (c.comp f.filling.inclH) :=
    hf ▸ (isAdmissible_cylinder c hc).2
  refine Centring.centre_add_eq_of_solidTorus (J := J) f hW g
    (AddMonoidHom.ext fun x => ?_) (AddMonoidHom.ext fun x => ?_) (Or.inl ?_) hsolid
  · show c (f.filling.inclH (g.gluing.inclH₁ x)) = c (f.filling.inclH x)
    rw [h₁]
    rfl
  · show c (f.filling.inclH (g.gluing.inclH₂ x)) = c (f.filling.inclH x)
    rw [h₂]
    rfl
  · show c f.filling.core = 1
    rw [hf, core_filling, hc]

/-- **The centre at the product of a torus and the line**: whatever its decoration, a unit value
along a class one on the meridian is centred without a power of `T`. -/
theorem centre_cylinder_add_eq_zero
    (hcentre : ∃ m : cylinder.H, cylinder.IsCentre m)
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hglue : ∀ (g : TorusGluing cylinder cylinder cylinder) m, g.IsLinear → cylinder.IsCentre m →
      cylinder.IsCentre (g.inclH₁ m + g.inclH₂ m))
    (hglueSign : ∀ g : TorusGluing cylinder cylinder cylinder, g.IsLinear → ∃ σ, glueSign g σ)
    {c : piece.H →+ ℤ} (hc : c (narrowTube.pieceMeridian 0) = 1)
    (bW : (Comparison.ofDegree fillSign glueSign).Base cylinder) (e : ℤ) (η : ℤˣ)
    (hv : J.valueAlong ⟨cylinder, bW⟩ (c.comp filling.inclH) =
      ⇑(single e (η : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff) :
    (Comparison.ofDegreeCentring fillSign glueSign).centre ⟨cylinder, bW⟩
      (c.comp filling.inclH) + 2 * e = 0 := by
  obtain ⟨m, hm⟩ := hcentre
  have h0 : cylinder.IsCentre 0 :=
    cylinderCoordinates.isCentre_zero torusMap_cylinderCoordinates_mul hm
      (fun m' m'' => heven cylinder m' m'' connectedSpace_cylinder) fun g hg => hglue g m hg hm
  obtain ⟨k, hk⟩ := heven cylinder 0 bW.1 connectedSpace_cylinder h0 bW.2.2
  obtain ⟨g, hg, h₁, h₂⟩ := cylinderCoordinates.exists_selfGluing
  obtain ⟨σ, hσ⟩ := hglueSign g (hg torusMap_cylinderCoordinates_mul)
  let G : (Comparison.ofDegree fillSign glueSign).Glue ⟨cylinder, bW⟩ ⟨cylinder, bW⟩
      ⟨cylinder, bW⟩ :=
    ⟨g, k, σ, by rw [h₁, h₂, AddMonoidHom.id_apply, hk, zero_add], hσ⟩
  refine Centring.centre_add_eq_zero_of_self_gluing (J := J) G (AddMonoidHom.ext fun x => ?_)
    (AddMonoidHom.ext fun x => ?_) (isAdmissible_cylinder c hc).2 hv
  · show c (filling.inclH (g.inclH₁ x)) = c (filling.inclH x)
    rw [h₁]
    rfl
  · show c (filling.inclH (g.inclH₂ x)) = c (filling.inclH x)
    rw [h₂]
    rfl

/-- **The centred value at the chosen closure of the braid on one strand.**  With centres of
degrees as above and the value of the solid torus at the piece of the unknot, the closure with
the narrow tube has a monomial as the product with `t - 1`, centred as `± 1 / (T - T⁻¹)`. -/
theorem exists_solid_centred
    (hcentre : ∃ m : cylinder.H, cylinder.IsCentre m)
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hfill : ∀ m, cylinder.IsCentre m → piece.IsCentre (filling.inclH m + filling.core))
    (hglue : ∀ (g : TorusGluing cylinder cylinder cylinder) m, g.IsLinear → cylinder.IsCentre m →
      cylinder.IsCentre (g.inclH₁ m + g.inclH₂ m))
    (hfillSign : ∃ σ, fillSign filling σ)
    (hglueSign : ∀ g : TorusGluing cylinder cylinder cylinder, g.IsLinear → ∃ σ, glueSign g σ)
    (hsolid : ∀ (b : (Comparison.ofDegree fillSign glueSign).Base piece) (c : piece.H →+ ℤ),
      c (narrowTube.pieceMeridian 0) = 1 → ∃ (b₁ : ℤ) (ε : ℤˣ),
        seriesAction (single 1 1 - 1) (J.valueAlong ⟨piece, b⟩ c) =
          ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (b : (Comparison.ofDegree fillSign glueSign).Base
      (linkPiece (closure ⟨1, 1⟩).tube (Manifold.sphereOrientation 3)))
    (c : (linkPiece (closure ⟨1, 1⟩).tube (Manifold.sphereOrientation 3)).H →+ ℤ)
    (hc : ∀ i, c ((closure ⟨1, 1⟩).tube.pieceMeridian i) = 1) :
    ∃ (b₁ : ℤ) (ε : ℤˣ),
      seriesAction (single 1 1 - 1) (J.valueAlong ⟨_, b⟩ c) =
        ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff ∧
      (Comparison.ofDegreeCentring fillSign glueSign).centre ⟨_, b⟩ c + 2 * b₁ = 1 := by
  revert b c hc
  rw [closure_one]
  intro b c hc
  have hc₀ : c (narrowTube.pieceMeridian 0) = 1 := hc (0 : Fin 1)
  obtain ⟨b₁, ε, h⟩ := hsolid b c hc₀
  exact ⟨b₁, ε, h,
    centre_add_eq_one hcentre heven hfill hglue hfillSign hglueSign b hc₀ h⟩

end Unknot

end SeibergWitten.TorsionSide

end
