/-
The Meng-Taubes theorem from monopole counts of the torus system.
-/
import Canon.Bridge.Proofs.SeibergWitten.SeriesTorsion
import Canon.Lemmas.CWComplex.TorsionModel.MilnorUniverse
import Canon.Lemmas.EulerStructure.IntegralMilnorTorsion
import Canon.Lemmas.SeibergWitten.HalfClassFibre.Proofs.Finite
import Canon.Lemmas.SeibergWitten.MengTaubes.CablePresentation
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.MilnorConditional
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.MilnorFromCounts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Centre
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedModel
import Canon.Lemmas.Topology.CWComplex.HomeomorphUniverse

/-!
# The Milnor torsion from the counts on pieces

The theorem of Meng and Taubes follows from monopole counts on the connected pieces decorated by
centres, the exteriors of closed braids with the value at the unknot, the centred bands of the
cables of presentations and the reading of the data of a closed model by the structures.  The
closed model has the image of a Milnor torsion as one of its torsions, and outside the zero set
of one element of the group ring the series along a class is that of the torsion.

## Main results

* `SeibergWitten.MengTaubes.exists_forall_mul_doubledSeries_eq_of_counts`: the series against
  the torsion of `M` on the closed model.
* `SeibergWitten.MengTaubes.milnorTorsion_of_monopoleCounts`: the theorem.
-/

universe u

open scoped Manifold ContDiff LaurentPolynomial algebraMap
open AlgebraicTopology Set Metric Module GroupRing Knot SingularHomology

noncomputable section

namespace Alexander

/-- The image along a class of a pushed element. -/
theorem groupRingHom_mapDomainRingEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (φ : H →+ ℤ) (y : MonoidAlgebra ℤ (Multiplicative G)) :
    groupRingHom (AddMonoidHom.toMultiplicative φ)
        (MonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.toMultiplicative e) y) =
      groupRingHom (AddMonoidHom.toMultiplicative (φ.comp e.toAddMonoidHom)) y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g r => simp [groupRingHom, tpow]

end Alexander

namespace SeibergWitten.MengTaubes

open TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

/-- **The series of the closed model against the torsion of `M`**: if `x / s` is a Milnor torsion
of `M`, there is `d ≠ 0` such that along every class `ψ` of `M` with `ψ d ≠ 0` the series of the
model times `s` is, read in `T` and up to a signed power of it, `x`. -/
theorem exists_forall_mul_doubledSeries_eq_of_counts
    {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
    {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
    (hK : (Comparison.ofDegree fillSign glueSign).Restricts)
    (D : MonopoleCounts (Comparison.ofDegree fillSign glueSign))
    (B : BraidExteriors D.valuation)
    (hB : ∀ x, B.centre x = (Comparison.ofDegreeCentring fillSign glueSign).centre (B.piece x)
      (B.cls x))
    (hunknot : ∃ (b₁ : ℤ) (ε : ℤˣ),
      seriesAction (AddMonoidAlgebra.single 1 1 - 1)
          (D.valuation.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
        ⇑(AddMonoidAlgebra.single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff ∧
      (Comparison.ofDegreeCentring fillSign glueSign).centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) +
        2 * b₁ = 1)
    (hband : ∀ (M' : Type) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
      [IsManifold (𝓡 3) ∞ M'] [T2Space M'] [CompactSpace M'] [SecondCountableTopology M']
      [ConnectedSpace M'] (o' : Manifold.Orientation (𝓡 3) M') (c : (closedPiece o').H →+ ℤ)
      (p : CablePresentation o' c) (φ : Fin (p.num + 1) → TorusDiffeomorph),
      (∀ i x y, φ i (x * y) = φ i x * φ i y) →
      ∀ (i₀ : C(((linkPiece p.tube (Manifold.sphereOrientation 3)).reparam φ).carrier, M')),
      (∀ y, i₀ y = p.map y.1) →
      ∀ b₀ : (Comparison.ofDegree fillSign glueSign).Base
          ((linkPiece p.tube (Manifold.sphereOrientation 3)).reparam φ),
        ∃ (N : (geometricSystem (Comparison.ofDegree fillSign glueSign)).Piece)
          (cN : (geometricSystem (Comparison.ofDegree fillSign glueSign)).H N →+ ℤ)
          (q : CablePath D.valuation
            ((Comparison.ofDegree fillSign glueSign).piece
              ((linkPiece p.tube (Manifold.sphereOrientation 3)).reparam φ) b₀)
            (c.comp (TorusManifold.mapH i₀)) N cN p.cable),
          q.IsCentred (Comparison.ofDegreeCentring fillSign glueSign) ∧ ∃ ν : ℤˣ,
            (Comparison.ofDegreeCentring fillSign glueSign).value D.valuation
                (B.piece ⟨p.strands + 1, p.braid⟩) (B.cls ⟨p.strands + 1, p.braid⟩) =
              HahnSeries.single 0 (ν : ℤ) *
                (Comparison.ofDegreeCentring fillSign glueSign).value D.valuation N cN)
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [Topology.CWComplex (Set.univ : Set M)] [Topology.CWComplex.Finite (Set.univ : Set M)]
    {P : TorusManifold} [CompactSpace P.carrier] [ConnectedSpace P.carrier]
    (b : (Comparison.ofDegree fillSign glueSign).Base (closedPiece P.orientation))
    (Φ : P.carrier ≃ₜ M) {τ} (hτ : Topology.CWComplex.IsMilnorTorsion (X := M) τ)
    {s x : MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))}
    (hτs : τ * algebraMap _ (FractionRing _) s = algebraMap _ (FractionRing _) x) :
    ∃ d : MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
      d ≠ 0 ∧ ∀ ψ : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ,
        ψ ≠ 0 → Alexander.groupRingHom (AddMonoidHom.toMultiplicative ψ) d ≠ 0 →
        ∃ Q : LaurentSeries ℤ, Q ≠ 0 ∧ ∃ (k : ℤ) (σ : ℤˣ),
          Q * (doubleHom (AddMonoidAlgebra.mapDomain ψ
              ((AddMonoidAlgebra.toMultiplicative ℤ _).symm s)) *
            doubledSeries (D.valuation.valueAlong
              ((Comparison.ofDegree fillSign glueSign).piece (closedPiece P.orientation) b)
              (ψ.comp ((closedPiece P.orientation).homologyEquiv Φ).toAddMonoidHom :
                (closedPiece P.orientation).H →+ ℤ))) =
          HahnSeries.single k (σ : ℤ) * (Q * doubleHom (AddMonoidAlgebra.mapDomain ψ
            ((AddMonoidAlgebra.toMultiplicative ℤ _).symm x))) := by
  obtain ⟨b₁, ε, hsolid, hcentre⟩ := hunknot
  obtain ⟨_, _⟩ := Topology.CWComplex.exists_finite_of_homeomorph Φ.symm
  let e : integralH1 P.carrier ⧸ AddCommGroup.torsion (integralH1 P.carrier) ≃+
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) :=
    (closedPiece P.orientation).homologyEquiv Φ
  obtain ⟨τ', hτ', hx'⟩ := hτ.exists_push Φ.symm e.symm (fun g => (AddEquiv.symm_apply_eq _).2
    (congrArg QuotientAddGroup.mk (singularHomologyCongr_symm_apply Φ.symm 1 g).symm)) hτs
  obtain ⟨d, hd, hall⟩ := BraidExteriors.exists_forall_mul_doubledSeries_eq_of_bands hK B hB
    hsolid hcentre P.orientation b (fun n L R g μ a c hg hμ ha hca hN hl r β C hC =>
      hband P.carrier P.orientation c ⟨n, L, R, g, μ, a, hg, hμ, ha, hca, hN, hl, r, β, C, hC⟩)
    hτ' hx'
  refine ⟨MonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.toMultiplicative e) d,
    (map_ne_zero_iff _ (RingEquiv.injective _)).2 hd, fun ψ hψ hψd => ?_⟩
  obtain ⟨-, Q, hQ, k, σ, h⟩ := hall (ψ.comp e.toAddMonoidHom)
    (fun h0 => hψ (AddMonoidHom.ext fun q => (congrArg ψ (e.apply_symm_apply q)).symm.trans
      (DFunLike.congr_fun h0 (e.symm q))))
    (fun h0 => hψd ((Alexander.groupRingHom_mapDomainRingEquiv e ψ d).trans h0))
  have hback : ∀ r, Alexander.groupRingHom
      (AddMonoidHom.toMultiplicative (ψ.comp e.toAddMonoidHom))
      (MonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.toMultiplicative e.symm) r) =
        AddMonoidAlgebra.mapDomain ψ ((AddMonoidAlgebra.toMultiplicative ℤ _).symm r) := fun r => by
    rw [Alexander.groupRingHom_mapDomainRingEquiv, ← Alexander.groupRingHom_eq_mapDomain]
    congr
    exact AddMonoidHom.ext fun q => congrArg ψ (e.apply_symm_apply q)
  rw [← hback, ← hback]
  exact ⟨Q, hQ, k, σ, h⟩

/-- **The theorem of Meng and Taubes from the counts on the pieces.** -/
theorem milnorTorsion_of_monopoleCounts
    {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
    {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
    (hK : (Comparison.ofDegree fillSign glueSign).Restricts)
    (D : MonopoleCounts (Comparison.ofDegree fillSign glueSign))
    (B : BraidExteriors D.valuation)
    (hB : ∀ x, B.centre x = (Comparison.ofDegreeCentring fillSign glueSign).centre (B.piece x)
      (B.cls x))
    (hunknot : ∃ (b₁ : ℤ) (ε : ℤˣ),
      seriesAction (AddMonoidAlgebra.single 1 1 - 1)
          (D.valuation.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
        ⇑(AddMonoidAlgebra.single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff ∧
      (Comparison.ofDegreeCentring fillSign glueSign).centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) +
        2 * b₁ = 1)
    (hband : ∀ (M' : Type) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
      [IsManifold (𝓡 3) ∞ M'] [T2Space M'] [CompactSpace M'] [SecondCountableTopology M']
      [ConnectedSpace M'] (o' : Manifold.Orientation (𝓡 3) M') (c : (closedPiece o').H →+ ℤ)
      (p : CablePresentation o' c) (φ : Fin (p.num + 1) → TorusDiffeomorph),
      (∀ i x y, φ i (x * y) = φ i x * φ i y) →
      ∀ (i₀ : C(((linkPiece p.tube (Manifold.sphereOrientation 3)).reparam φ).carrier, M')),
      (∀ y, i₀ y = p.map y.1) →
      ∀ b₀ : (Comparison.ofDegree fillSign glueSign).Base
          ((linkPiece p.tube (Manifold.sphereOrientation 3)).reparam φ),
        ∃ (N : (geometricSystem (Comparison.ofDegree fillSign glueSign)).Piece)
          (cN : (geometricSystem (Comparison.ofDegree fillSign glueSign)).H N →+ ℤ)
          (q : CablePath D.valuation
            ((Comparison.ofDegree fillSign glueSign).piece
              ((linkPiece p.tube (Manifold.sphereOrientation 3)).reparam φ) b₀)
            (c.comp (TorusManifold.mapH i₀)) N cN p.cable),
          q.IsCentred (Comparison.ofDegreeCentring fillSign glueSign) ∧ ∃ ν : ℤˣ,
            (Comparison.ofDegreeCentring fillSign glueSign).value D.valuation
                (B.piece ⟨p.strands + 1, p.braid⟩) (B.cls ⟨p.strands + 1, p.braid⟩) =
              HahnSeries.single 0 (ν : ℤ) *
                (Comparison.ofDegreeCentring fillSign glueSign).value D.valuation N cN)
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [Topology.CWComplex (Set.univ : Set M)] [Topology.CWComplex.Finite (Set.univ : Set M)]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hb : 1 ≤ bettiNumber 1 M)
    (hread₂ : 2 ≤ bettiNumber 1 M → ∀ (P : (Comparison.ofDegree fillSign glueSign).Piece),
      P.manifold.numEnds = 0 → ∀ Φ : P.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M,
      P.manifold.orientation.Preserves o Φ →
      ∃ (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ)
        (m₀ : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
        (∀ S, IsInvariant o S (SW S)) ∧ (∀ S, ∃ c, IsHalfChernClass o S c) ∧
        ∀ ψ : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ, ψ ≠ 0 → ∀ d : D.Datum P,
          D.cl d = intClass (D.basis P)
            (ψ.comp (P.manifold.homologyEquiv Φ.toHomeomorph).toAddMonoidHom) →
          (∃ ν : ℤˣ, ∀ h, D.datumSeries d h = ν *
            ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
              (_ : IsHalfChernClass o S (P.manifold.homologyEquiv Φ.toHomeomorph h + m₀)), SW S) ∧
          ∀ S c, IsHalfChernClass o S c → SW S ≠ 0 → ∃ z : D.Zero d,
            P.manifold.homologyEquiv Φ.toHomeomorph (D.cls z) + m₀ = c)
    (hread₁ : bettiNumber 1 M = 1 → ∀ (P : (Comparison.ofDegree fillSign glueSign).Piece),
      P.manifold.numEnds = 0 → ∀ Φ : P.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M,
      P.manifold.orientation.Preserves o Φ →
      ∀ (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ)
        (c₀ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)), α c₀ = 1 →
      ∃ (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ)
        (m₀ : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
        (∀ S, HasStretchedCount o S c₀ (SW S)) ∧
        ∀ β : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ,
          (∀ g, β (QuotientAddGroup.mk g) = α g) → ∀ d : D.Datum P,
          D.cl d = intClass (D.basis P)
            (β.comp (P.manifold.homologyEquiv Φ.toHomeomorph).toAddMonoidHom) →
          ∃ ν : ℤˣ, ∀ h, D.datumSeries d h = ν *
            ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
              (_ : IsHalfChernClass o S (P.manifold.homologyEquiv Φ.toHomeomorph h + m₀)), SW S) :
    (2 ≤ bettiNumber 1 M →
      ∃ SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ,
        (∀ S n, IsInvariant o S n ↔ n = SW S) ∧
        (Function.support SW).Finite ∧
        ∃ m : MonoidAlgebra ℤ (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
          {m' : MonoidAlgebra ℤ (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) |
            Topology.CWComplex.IsMilnorTorsion (X := M)
              (m' : FractionRing (MonoidAlgebra ℤ (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))) ∧
            MonoidAlgebra.mapDomain (fun h => h⁻¹) m' = m'} = {m, -m} ∧
          ∃ ε : ℤˣ, ∀ c, ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
              (_ : IsHalfChernClass o S c), SW S =
            ε * m.coeff (Multiplicative.ofAdd c)) ∧
    (bettiNumber 1 M = 1 →
      ∀ (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ)
        (c₀ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)), α c₀ = 1 →
      ∃ SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ,
        (∀ g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : M => TangentSpace (𝓡∂ 3) x),
          (∃ φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯, IsWindingHom (fun x => (φ x : ℂ)) α ∧
            ∀ S, IsLimitInvariant g o φ S (SW S)) ∧
          ∀ φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯, IsWindingHom (fun x => (φ x : ℂ)) α →
            ∀ S n, IsLimitInvariant g o φ S n → n = SW S) ∧
        (∀ j : ℤ,
          {S | SW S ≠ 0 ∧ IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))}.Finite) ∧
        ∃ (a : GroupRing.expansionSubalgebra (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))
          (ε : ℤˣ) (m : ℤ),
          Topology.CWComplex.IsMilnorTorsion (X := M)
            (a : FractionRing (MonoidAlgebra ℤ (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))) ∧
          ∀ j : ℤ,
            ((∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
                (_ : IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))),
              SW S : ℤ) : ℚ) =
              ε * GroupRing.tExpansion (Multiplicative.ofAdd (QuotientAddGroup.mk c₀)) a
                (Multiplicative.ofAdd (QuotientAddGroup.mk ((j - m) • c₀)))) := by
  obtain ⟨P₀, Φ, hP₀, hcompact, hconn, hΦ⟩ := TorusManifold.exists_closedModel o
  have := hcompact
  have := hconn
  have : ConnectedSpace (closedPiece P₀.orientation).carrier := hconn
  obtain ⟨m, hm⟩ := (closedPiece P₀.orientation).exists_isCentre
  let b : (Comparison.ofDegree fillSign glueSign).Base (closedPiece P₀.orientation) :=
    ⟨m, hconn, hm⟩
  let P := (Comparison.ofDegree fillSign glueSign).piece (closedPiece P₀.orientation) b
  let e := (closedPiece P₀.orientation).homologyEquiv Φ.toHomeomorph
  refine milnorTorsion_of_counts M o hb (fun hb₂ => ?_) fun hb₁ α c₀ hc₀ => ?_
  · obtain ⟨SW, m₀, hinv, hcls, hread⟩ := hread₂ hb₂ P rfl Φ hΦ
    obtain ⟨y, hy⟩ := Topology.CWComplex.exists_isMilnorTorsion_algebraMap ⟨o⟩ hb₂
    obtain ⟨d, hd, hall⟩ := exists_forall_mul_doubledSeries_eq_of_counts hK D B hB hunknot hband b
      Φ.toHomeomorph hy (s := 1) (x := y) (by rw [map_one, mul_one])
    have := Module.Finite.equiv e.toIntLinearEquiv
    have := Module.Free.of_equiv e.toIntLinearEquiv
    have : Nontrivial ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) := by
      obtain ⟨g, hg⟩ := exists_not_isOfFinOrder_of_rank_pos
        (lt_of_lt_of_le zero_lt_one (hb.trans_eq ((bettiNumber_eq_rank 1 M).trans
          (congrArg (fun inst : Module ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) => @Module.rank ℤ _ _ _ inst)
            (Subsingleton.elim _ _)))))
      exact ⟨QuotientAddGroup.mk g.toAdd, 0, fun h => hg ((isOfFinOrder_ofAdd_iff (x := g.toAdd)).2
        ((QuotientAddGroup.eq_zero_iff _).1 h))⟩
    obtain ⟨φ, hφ, hφd⟩ := exists_groupRingHom_ne_zero hd
    refine exists_invariants_of_monopoleCounts o hb₂ D (P := P) rfl e m₀ SW hinv hcls
      (finite_setOf_isHalfChernClass o) (isOpenCone_setOf_groupRingHom_ne_zero d) ⟨φ, hφ, hφd⟩
      (fun ψ hψ => hψ.1) (fun ψ hψ => hread ψ hψ.1) y hy fun ψ hψ => ?_
    obtain ⟨Q, hQ, k, σ, h⟩ := hall ψ hψ.1 hψ.2
    refine ⟨Q, hQ, k, σ, ?_⟩
    rw [← Alexander.groupRingHom_eq_mapDomain ψ 1, map_one, map_one, one_mul] at h
    exact h
  · obtain ⟨SW, m₀, hcount, hread⟩ := hread₁ hb₁ P rfl Φ hΦ α c₀ hc₀
    obtain ⟨τ, hτ, x, hx⟩ :=
      Topology.CWComplex.exists_isMilnorTorsion_mul_sq (M := M) ⟨o⟩ hb c₀
    let β : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ :=
      QuotientAddGroup.lift _ α fun g hg =>
        AddMonoidHom.mem_ker.2 ((isOfFinAddOrder_iff_eq_zero _).1 (α.isOfFinAddOrder hg))
    have hβ₀ : β (QuotientAddGroup.mk c₀) = 1 := hc₀
    obtain ⟨d, hd, hall⟩ := exists_forall_mul_doubledSeries_eq_of_counts hK D B hB hunknot hband b
      Φ.toHomeomorph hτ hx
    have hinj : Function.Injective β := (injective_iff_map_eq_zero β).2 fun q hq => by
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
      refine (QuotientAddGroup.eq_zero_iff g).2
        (AddCommGroup.isOfFinAddOrder_of_apply_eq_zero_of_rank_le_one ?_ hc₀ hq)
      rw [← bettiNumber_eq_rank 1 M, hb₁]
    have hβd : Alexander.groupRingHom (AddMonoidHom.toMultiplicative β) d ≠ 0 := by
      rw [Alexander.groupRingHom_eq_mapDomain]
      intro h
      exact hd ((AddMonoidAlgebra.toMultiplicative ℤ _).symm.injective
        (AddMonoidAlgebra.mapDomain_injective hinj (h.trans
          (by simp [AddMonoidAlgebra.mapDomain]))))
    refine exists_stretchedCounts_of_monopoleCounts o hb₁ D (P := P) rfl e m₀ α hc₀ β
      (fun g => rfl) SW hcount (finite_setOf_isHalfChernClass o) (hread β fun g => rfl) hτ
      ?_ hx (hall β (fun h0 => by simp [h0] at hβ₀) hβd)
    refine pow_mem ?_ 2
    refine Submonoid.subset_closure (Or.inr ⟨_, fun hfin => ?_, rfl⟩)
    exact one_ne_zero (hβ₀.symm.trans ((isOfFinAddOrder_iff_eq_zero _).1
      (β.isOfFinAddOrder (isOfFinOrder_ofAdd_iff.1 hfin))))

end SeibergWitten.MengTaubes

end
