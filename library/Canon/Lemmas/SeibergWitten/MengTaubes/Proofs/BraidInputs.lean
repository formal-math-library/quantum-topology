/-
The braid inputs of the Meng-Taubes theorem from the rules of the monopoles on data.
-/
import Canon.Lemmas.SeibergWitten.MengTaubes.CablePresentation
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.PantsBand
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.SurgeryBands
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings.Trefoil
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.DegreeRules
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.Exteriors
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.GlueRules
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation.Invariant

/-!
# The braid inputs from the rules of the monopoles on data

Where data exist at all admissible classes, fillings and gluings have signs, the monopoles are
natural along linear matchings and the solid torus has its value, decorated closures with their
crossings give the exteriors of closed braids with the value at the unknot and the values
of pairs of pants.  These give, for every surgery presentation with a cable, the centred bands to
the exterior of its braid.

## Main results

* `SeibergWitten.MengTaubes.exists_pantsBase`: the value of the pair of pants along the fibre.
* `SeibergWitten.MengTaubes.exists_cableBands`: the bands of presentations with cables.
* `SeibergWitten.MengTaubes.exists_braidInputs`: the exteriors, the unknot and the pairs of pants.
-/

open scoped Manifold ContDiff
open Set Metric Knot SingularHomology GroupRing AddMonoidAlgebra Braid Braid.BraidGroup Module

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide TorusManifold

attribute [local instance] TorusSystem.addCommGroupH MonopoleCounts.homologyGroup

/-- **The value of the pair of pants along the fibre**, from that of the solid torus. -/
theorem exists_pantsBase
    {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
    (hex : ∀ (P : TorusManifold), ConnectedSpace P.carrier →
      ∀ x : Fin (finrank ℤ P.H) → ℝ,
        (∀ i, ∃ g ∈ testClasses P i, P.basisH.constr ℤ x g ≠ 0) →
          ∃ d : P.Data P.basisH, d.periods = x)
    (hsign : ∀ {E M : TorusManifold} (f : TorusFilling E M), f.IsSlopeStandard →
      ∃ σ : ℤˣ, f.HasSign σ)
    (hglueSign : ∀ {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M), f.IsLinear →
      ∃ σ : ℤˣ, glueSign f σ)
    (J : Valuation (geometricSystem
      (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign)))
    (hsolid : ∀ (b : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
        glueSign).Base Unknot.piece)
      (c : Unknot.piece.H →+ ℤ), c (Unknot.narrowTube.pieceMeridian 0) = 1 →
      ∃ (b₁ : ℤ) (ε : ℤˣ), seriesAction (single 1 1 - 1)
          (J.valueAlong ⟨Unknot.piece, b⟩ c) =
        ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff) :
    ∃ (b₁ : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Base
        Pants.piece) (e : ℤ) (η : ℤˣ),
      J.valueAlong ⟨Pants.piece, b₁⟩ Pants.fibreClass =
        ⇑(single e (η : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff ∧
      (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).centre
        ⟨Pants.piece, b₁⟩ Pants.fibreClass + 2 * e = -1 := by
  have : ConnectedSpace Unknot.cylinder.carrier := Unknot.connectedSpace_cylinder
  have := Unknot.pathConnectedSpace_piece
  have : ConnectedSpace Unknot.piece.carrier := PathConnectedSpace.connectedSpace
  obtain ⟨c₁, ⟨hc₁, -⟩⟩ := Unknot.narrowTube.existsUnique_hom_pieceMeridian fun _ => 1
  obtain ⟨m₁, hm₁⟩ := Unknot.piece.exists_isCentre
  obtain ⟨b', ε', hs⟩ := hsolid ⟨m₁, ‹_›, hm₁⟩ c₁ (hc₁ 0)
  exact Pants.exists_valueAlong_fibreClass
    (Z := Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign)
    (Comparison.ofDegree_restricts_of_exists_data hex hsign) ⟨m₁, ‹_›, hm₁⟩ (hc₁ 0) hs
    fun bW e' η' hv => Unknot.centre_cylinder_add_eq_zero
      (TorusManifold.exists_isCentre Unknot.cylinder)
      (TorusManifold.exists_eq_add_two_nsmul_of_exists_data hex)
      (fun g m hg hm => Comparison.isCentre_inclH_add_of_exists_data hex g hg hm hm)
      (fun g hg => hglueSign g hg) (hc₁ 0) bW e' η' hv

/-- **The bands of all surgery presentations with a cable**, from the gluings with pairs of
pants, their values, the naturality along matchings and the exteriors of closures. -/
theorem exists_cableBands {K : Comparison} {J : Valuation (geometricSystem K)}
    {Z : Centring (geometricSystem K)} (B : BraidExteriors J)
    (hglue : ∀ {E P M : TorusManifold} [PathConnectedSpace P.carrier]
      [PathConnectedSpace M.carrier] (f : TorusGluing E P M), f.numSeams = 1 → f.IsLinear →
        ∀ F : EndMatching P Pants.piece, (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
        ∀ b : K.Base E, ∃ (b₂ : K.Base P) (bM : K.Base M) (s : M.H) (σ : ℤˣ),
          K.IsGlueComparison b b₂ bM f s σ)
    (hpants : ∀ (P : TorusManifold) (F : EndMatching P Pants.piece),
      (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) → ∀ (b : K.Base P) (φ : P.H →+ ℤ),
        φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
        ∃ (e : ℤ) (ε : ℤˣ), J.valueAlong (K.piece P b) φ =
          ⇑(single e (ε : ℤ) *
            (single (φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
            AddMonoidAlgebra ℤ ℤ).coeff ∧
          Z.centre (K.piece P b) φ +
            (2 * e + φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) = 0)
    (hinv : ∀ E M, IsEndMatchingInvariant J Z E M)
    (hexterior : ∀ (x : Σ n, Braid.BraidGroup n) (C : BraidClosure x),
      ∃ (bC : K.Base (BraidClosure.exterior ⟨x, C⟩)) (ν : ℤˣ),
        Z.value J (B.piece x) (B.cls x) = HahnSeries.single 0 (ν : ℤ) *
          Z.value J (K.piece (BraidClosure.exterior ⟨x, C⟩) bC)
            (BraidClosure.meridianClass ⟨x, C⟩)) :
      ∀ (M' : Type) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
        [IsManifold (𝓡 3) ∞ M'] [T2Space M'] [CompactSpace M'] [SecondCountableTopology M']
        [ConnectedSpace M'] (o' : Manifold.Orientation (𝓡 3) M') (c : (closedPiece o').H →+ ℤ)
        (p : CablePresentation o' c) (φ : Fin (p.num + 1) → TorusDiffeomorph),
        (∀ i x y, φ i (x * y) = φ i x * φ i y) →
        ∀ (i₀ : C(((linkPiece p.tube (Manifold.sphereOrientation 3)).reparam φ).carrier, M')),
        (∀ y, i₀ y = p.map y.1) →
        ∀ b₀ : K.Base ((linkPiece p.tube (Manifold.sphereOrientation 3)).reparam φ),
          ∃ (N : (geometricSystem K).Piece) (cN : (geometricSystem K).H N →+ ℤ)
            (q : CablePath J
              (K.piece ((linkPiece p.tube (Manifold.sphereOrientation 3)).reparam φ) b₀)
              (c.comp (TorusManifold.mapH i₀)) N cN p.cable),
            q.IsCentred Z ∧ ∃ ν : ℤˣ,
              Z.value J (B.piece ⟨p.strands + 1, p.braid⟩) (B.cls ⟨p.strands + 1, p.braid⟩) =
                HahnSeries.single 0 (ν : ℤ) * Z.value J N cN := by
  intro M' _ _ _ _ _ _ _ o' c p φ hφ i₀ hi₀ b₀
  exact B.exists_surgeryBands hglue hpants hinv hexterior p.tube p.map p.meridian p.meridian_eq
    p.copies p.one_le_copies c p.apply_meridian p.preservesOrientation p.sum_linkingMatrix_mul
    p.braid p.closure p.sameExterior φ hφ i₀ hi₀ b₀

/-- **The braid inputs**: exteriors of closed braids centred by their decorations with the values
at every closure, the value at the unknot and the values of the pairs of pants. -/
theorem exists_braidInputs
    {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
    (hex : ∀ (P : TorusManifold), ConnectedSpace P.carrier →
      ∀ x : Fin (finrank ℤ P.H) → ℝ,
        (∀ i, ∃ g ∈ testClasses P i, P.basisH.constr ℤ x g ≠ 0) →
          ∃ d : P.Data P.basisH, d.periods = x)
    (hsign : ∀ {E M : TorusManifold} (f : TorusFilling E M), f.IsSlopeStandard →
      ∃ σ : ℤˣ, f.HasSign σ)
    (hglueSign : ∀ {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M), f.IsLinear →
      ∃ σ : ℤˣ, glueSign f σ)
    (D : MonopoleCounts (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign))
    (hnatural : ∀ (E M : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
        glueSign).Piece) (F : EndMatching E.manifold M.manifold)
      (L : Fin M.manifold.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)), F.IsLinear L →
      ∀ s : M.manifold.H, M.base.1 + 2 • s = TorusManifold.mapH F.map E.base.1 →
      ∀ α : M.manifold.H →+ ℤ, M.manifold.IsAdmissible α → ∃ ν : ℤˣ, ∀ d : D.Datum M,
        D.cl d = intClass (D.basis M) α → ∃ d₀ : D.Datum E,
          D.cl d₀ = intClass (D.basis E) (α.comp (TorusManifold.mapH F.map)) ∧
            ∃ e : D.Zero d₀ ≃ D.Zero d,
              (∀ z, D.cls (e z) = s + TorusManifold.mapH F.map (D.cls z)) ∧
              ∀ z, D.sgn (e z) = (ν : ℤ) * D.sgn z)
    (hsolid : ∀ (b : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
        glueSign).Base Unknot.piece)
      (c : Unknot.piece.H →+ ℤ), c (Unknot.narrowTube.pieceMeridian 0) = 1 →
      ∃ (b₁ : ℤ) (ε : ℤˣ), seriesAction (single 1 1 - 1)
          (D.valuation.valueAlong ⟨Unknot.piece, b⟩ c) =
        ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (P : BraidClosure.Decoration (Comparison.closingSigns glueSign))
    (hmatched : ∀ (d d' : Σ x, BraidClosure x)
      (F : EndMatching (P.piece d).manifold (P.piece d').manifold),
      BraidClosure.IsSphereMatching F →
      ∀ s : (P.piece d').manifold.H,
        (P.base d').1 + 2 • s = TorusManifold.mapH F.map (P.base d).1 →
        ∀ δ : D.Datum (P.piece d'),
          D.cl δ = intClass (D.basis (P.piece d')) (BraidClosure.meridianClass d') →
          ∃ δ₀ : D.Datum (P.piece d),
            D.cl δ₀ = intClass (D.basis (P.piece d))
              ((BraidClosure.meridianClass d').comp (TorusManifold.mapH F.map)) ∧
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
        D.valuation (piece := P.piece) BraidClosure.meridianClass P.closing
        ⟨_, (closures n α γ i).1⟩ ⟨_, (closures n α γ i).2.1⟩ ⟨_, (closures n α γ i).2.2⟩)
    (hgrid : ∀ (n : ℕ) (i : Fin (n - 1)),
      HasTwistGrid (HahnSeries.single 1 1 - HahnSeries.single (-1) 1)
        (fun β : BraidGroup n =>
          HahnSeries.single 0 ((Comparison.closingSigns glueSign).sign
              (P.closing ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩) : ℤ) *
            (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ)
                glueSign).value D.valuation (P.piece ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩)
              (BraidClosure.meridianClass ⟨⟨n, β⟩, Unknot.closure ⟨n, β⟩⟩)) i) :
    ∃ B : BraidExteriors D.valuation,
      (∀ x, B.centre x =
        (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).centre
          (B.piece x) (B.cls x)) ∧
      (∃ (b₁ : ℤ) (ε : ℤˣ),
        seriesAction (single 1 1 - 1) (D.valuation.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
          ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff ∧
        (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).centre
            (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) + 2 * b₁ = 1) ∧
      (∀ (x : Σ n, Braid.BraidGroup n) (C : BraidClosure x),
        ∃ (bC : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Base
            (BraidClosure.exterior ⟨x, C⟩)) (ν : ℤˣ),
          (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).value
              D.valuation (B.piece x) (B.cls x) =
            HahnSeries.single 0 (ν : ℤ) *
              (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ)
                  glueSign).value D.valuation
                ⟨BraidClosure.exterior ⟨x, C⟩, bC⟩ (BraidClosure.meridianClass ⟨x, C⟩)) ∧
      ∀ (P : TorusManifold) (F : EndMatching P Pants.piece),
        (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
        ∀ (b : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Base P)
          (φ : P.H →+ ℤ),
          φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
          ∃ (e : ℤ) (ε : ℤˣ), D.valuation.valueAlong ⟨P, b⟩ φ =
            ⇑(single e (ε : ℤ) *
              (single (φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
              AddMonoidAlgebra ℤ ℤ).coeff ∧
            (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ)
                glueSign).centre ⟨P, b⟩ φ +
              (2 * e + φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) = 0 := by
  have heven := TorusManifold.exists_eq_add_two_nsmul_of_exists_data hex
  have hK : (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Restricts :=
    Comparison.ofDegree_restricts_of_exists_data hex hsign
  have hinv : ∀ E M, IsEndMatchingInvariant D.valuation
      (Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign) E M :=
    fun E M => D.isEndMatchingInvariant E M heven hnatural
  have hglue : ∀ (g : TorusGluing Unknot.cylinder Unknot.cylinder Unknot.cylinder) m,
      g.IsLinear → Unknot.cylinder.IsCentre m →
      Unknot.cylinder.IsCentre (g.inclH₁ m + g.inclH₂ m) := fun g m hg hm =>
    have : ConnectedSpace Unknot.cylinder.carrier := Unknot.connectedSpace_cylinder
    Comparison.isCentre_inclH_add_of_exists_data hex g hg hm hm
  obtain ⟨b₁, e, η, hbase, hcentre⟩ := exists_pantsBase hex hsign hglueSign D.valuation hsolid
  obtain ⟨e', η', hvalue⟩ := BraidClosure.exists_trefoil_value hK hinv b₁ hbase P
    (Unknot.closure ⟨2, σ (0 : Fin 1) ^ 3⟩)
  obtain ⟨B, hB, hvalues, hunknot⟩ := P.exists_braidExteriors D heven hsign hglue
    (fun g hg => hglueSign g hg) hmatched closures crossing hgrid hsolid hvalue
  exact ⟨B, hB, hunknot, fun x C => ⟨P.base ⟨x, C⟩, hvalues ⟨x, C⟩⟩, fun Q F hF b ψ hψ =>
    Pants.exists_band_of_pantsTorusMap (fun E => hinv E _) b₁ hbase hcentre (m := b₁.1)
      (fun _ => rfl) Q F hF b ψ hψ⟩

end SeibergWitten.MengTaubes

end
