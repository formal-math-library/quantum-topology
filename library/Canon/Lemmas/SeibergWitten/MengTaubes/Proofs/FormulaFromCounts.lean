/-
The formula for a homology S¹ × S² from monopole counts of the torus system.
-/
import Canon.Bridge.Proofs.SeibergWitten.SeriesTorsion
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.Lemmas.CWComplex.MilnorTorsionUnique
import Canon.Lemmas.SeibergWitten.MengTaubes.CablePresentation
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.Conditional
import Canon.Lemmas.SeibergWitten.MengTaubes.ValueCount
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Centre
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedModel
import Canon.Lemmas.SeibergWitten.TorsionSide.TorsionSymmetry

/-!
# The formula from the counts on pieces

The formula of Meng and Taubes for a closed manifold with infinite cyclic first homology follows
from monopole counts on the connected pieces decorated by centres, the exteriors of closed braids
with the value at the unknot, the count of each structure in the zeros of a closed piece and the
centred bands of the cable of a presentation.  The rules for the torsions of a presentation are
those of `SeibergWitten.TorsionSide.exists_surgeryPresentation_torsion`.  The torsion of the closed
model is `Δ / (T - 1)²` for an Alexander polynomial `Δ`, and these rules make `Δ` symmetric up to a
unit, so that a multiple of it is the normalised Alexander polynomial of the manifold.

## Main results

* `Alexander.exists_milnorTorsion_of_homeomorph`: the torsion of the closed model.
* `SeibergWitten.MengTaubes.formula_of_counts`: the formula.
-/

universe u

open scoped Manifold ContDiff LaurentPolynomial
open AlgebraicTopology CategoryTheory Set Metric Module GroupRing Knot SingularHomology

noncomputable section

namespace Alexander

/-- **The torsion of a homology `S¹ × S²`**: let `N` be a finite complex homeomorphic to a closed
oriented three-manifold, with infinite cyclic first homology on `t`.  A homomorphism `π` which
sends `T ^ n` to the class of `n t` sends `(T - 1) ^ 2` and an Alexander polynomial of `N` to the
denominator and the numerator of a Milnor torsion of `N`. -/
theorem exists_milnorTorsion_of_homeomorph {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ConnectedSpace N] [Topology.CWComplex (Set.univ : Set N)]
    [Topology.CWComplex.Finite (Set.univ : Set N)] (φ : N ≃ₜ M) (t : integralH1 N)
    (ht : ∀ h : integralH1 N, ∃ j : ℤ, h = j • t) (ht' : ∀ j : ℤ, j • t = 0 → j = 0)
    (π : ℤ[T;T⁻¹] →+* MonoidAlgebra ℤ (Multiplicative
      (integralH1 N ⧸ AddCommGroup.torsion (integralH1 N))))
    (hπ : ∀ n : ℤ, π (LaurentPolynomial.T n) =
      MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (QuotientAddGroup.mk (n • t)))) :
    ∃ τ, Topology.CWComplex.IsMilnorTorsion (X := N) τ ∧ ∃ Δ, IsAlexanderPolynomial N Δ ∧
      τ * algebraMap _ (FractionRing _) (π ((LaurentPolynomial.T 1 - 1) ^ 2)) =
        algebraMap _ _ (π Δ) := by
  let _ := φ.chartedSpacePullback (H := EuclideanHalfSpace 3)
  have := φ.isManifold_pullback (𝓡∂ 3) (∞ : WithTop ℕ∞)
  have : IsManifold (𝓡∂ 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : BoundarylessManifold (𝓡∂ 3) N :=
    ⟨fun x => BoundarylessManifold.isInteriorPoint' (I := 𝓡∂ 3) (φ x)⟩
  let Ψ := φ.diffeomorphPullback (𝓡∂ 3) (∞ : WithTop ℕ∞)
  have hor : Manifold.IsOrientableB (𝓡∂ 3) N :=
    ⟨o.comap Ψ (Ψ.contMDiff.of_le (by simp)) fun x =>
      (Ψ.isLocalDiffeomorph x).bijective_mfderiv (by simp)⟩
  obtain ⟨τ, hτ⟩ := Topology.CWComplex.IsMilnorTorsion.exists_of_connectedSpace (X := N)
  obtain ⟨Δ, hΔ, h⟩ := hτ.exists_isAlexanderPolynomial_mul_sq_eq hor t ht ht'
    ((algebraMap _ _).comp π) (fun n => congrArg (algebraMap _ _) (hπ n))
  exact ⟨τ, hτ, Δ, hΔ, by simpa only [map_pow, map_sub, map_one, RingHom.comp_apply] using h⟩

end Alexander

namespace SeibergWitten.MengTaubes

open TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

/-- **The formula of Meng and Taubes from the counts on the pieces.** -/
theorem formula_of_counts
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
    (o : Manifold.Orientation (𝓡∂ 3) M)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0)
    (hcount : ∀ (P : (Comparison.ofDegree fillSign glueSign).Piece),
      P.manifold.numEnds = 0 → ∀ Φ : P.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M,
      P.manifold.orientation.Preserves o Φ →
      ∀ c : P.manifold.H →+ ℤ,
        c ((P.manifold.homologyEquiv Φ.toHomeomorph).symm (QuotientAddGroup.mk t)) = 1 →
        ∀ d : D.Datum P, D.cl d = intClass (D.basis P) c → ∃ ν : ℤˣ,
          ∀ (j : ℤ) (S : SmoothEulerStructure (𝓡∂ 3) M),
            IsHalfChernClass o S (QuotientAddGroup.mk (j • t)) →
            HasStretchedCount o S t ((ν : ℤ) *
              ∑ᶠ z : {z : D.Zero d // 2 * c (D.cls z) + c P.base.1 = 2 * j}, D.sgn z.1)) :
    (∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial M Δ) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial M Δ → ∃ ε : ℤˣ, ∀ d : ℕ, 0 < d →
      (∃ S : SmoothEulerStructure (𝓡∂ 3) M,
        IsHalfChernClass o S (QuotientAddGroup.mk (d • t))) ∧
      ∀ S : SmoothEulerStructure (𝓡∂ 3) M, IsHalfChernClass o S (QuotientAddGroup.mk (d • t)) →
        ∀ g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : M => TangentSpace (𝓡∂ 3) x),
        (∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
          (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (u : (x : M) → TangentSpace (𝓡∂ 3) x)
          (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (k : ℕ)
          (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x, ((he.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
          (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) →
          ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) →
          SmoothEulerStructure.mk u hu = S → 2 ≤ k →
          η ∈ smallPerturbations he u k → IsSuitable he u k η →
          IsMonopoleCount he u η (ε * ∑ᶠ j : ℕ, (j : ℤ) * Δ.coeff ((d : ℤ) + j))) ∧
        ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
          (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (u : (x : M) → TangentSpace (𝓡∂ 3) x)
          (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (k : ℕ)
          (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x, ((he.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
          (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
          ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) ∧
          SmoothEulerStructure.mk u hu = S ∧ 2 ≤ k ∧
          η ∈ smallPerturbations he u k ∧ IsSuitable he u k η := by
  -- the model and its triangulation
  obtain ⟨P₀, Φ, hP₀, hcompact, hconn, hΦ⟩ := TorusManifold.exists_closedModel o
  have := hcompact
  have := hconn
  obtain ⟨U, -⟩ := TriangulationB.exists_isOfClass_one (I := 𝓡 3) (M := P₀.carrier)
  let _ := U.cwComplex
  have : Topology.CWComplex.Finite (Set.univ : Set P₀.carrier) := U.finite_cwComplex
  have : ConnectedSpace (closedPiece P₀.orientation).carrier := hconn
  obtain ⟨m, hm⟩ := (closedPiece P₀.orientation).exists_isCentre
  let b : (Comparison.ofDegree fillSign glueSign).Base (closedPiece P₀.orientation) :=
    ⟨m, hconn, hm⟩
  -- the class
  let f : integralH1 P₀.carrier ≃+ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :=
    (singularHomologyCongr ℤ Φ.toHomeomorph 1).toAddEquiv
  let t₀ : integralH1 P₀.carrier := f.symm t
  have hgen : ∀ h : integralH1 P₀.carrier, ∃ j : ℤ, h = j • t₀ := fun h => by
    obtain ⟨j, hj⟩ := ht (f h)
    exact ⟨j, f.injective (hj.trans (by rw [map_zsmul, f.apply_symm_apply]))⟩
  have hfree : ∀ j : ℤ, j • t₀ = 0 → j = 0 := fun j hj => ht' j (by
    rw [← f.apply_symm_apply t, ← map_zsmul]
    exact (congrArg f hj).trans (map_zero f))
  let u₀ : ℤ →+ integralH1 P₀.carrier ⧸ AddCommGroup.torsion (integralH1 P₀.carrier) :=
    (QuotientAddGroup.mk' _).comp (zmultiplesHom _ t₀)
  have hu₀ : Function.Bijective u₀ := by
    refine ⟨(injective_iff_map_eq_zero u₀).2 fun n hn => ?_, fun q => ?_⟩
    · obtain ⟨r, hr, hr'⟩ :=
        isOfFinAddOrder_iff_nsmul_eq_zero.1 ((QuotientAddGroup.eq_zero_iff _).1 hn)
      rw [zmultiplesHom_apply, ← natCast_zsmul, smul_smul] at hr'
      exact (mul_eq_zero.1 (hfree _ hr')).resolve_left (by omega)
    · obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨j, rfl⟩ := hgen h
      exact ⟨j, rfl⟩
  let c₀ : integralH1 P₀.carrier ⧸ AddCommGroup.torsion (integralH1 P₀.carrier) →+ ℤ :=
    (AddEquiv.ofBijective u₀ hu₀).symm.toAddMonoidHom
  let c : (closedPiece P₀.orientation).H →+ ℤ := c₀
  have hcu : ∀ n, c₀ (u₀ n) = n := (AddEquiv.ofBijective u₀ hu₀).symm_apply_apply
  have hc₁ : c (((closedPiece P₀.orientation).homologyEquiv Φ.toHomeomorph).symm
      (QuotientAddGroup.mk t)) = 1 := by
    rw [show ((closedPiece P₀.orientation).homologyEquiv Φ.toHomeomorph).symm
        (QuotientAddGroup.mk t) = u₀ 1 from (AddEquiv.symm_apply_eq _).2 ?_]
    · exact hcu 1
    · exact congrArg QuotientAddGroup.mk
        ((congrArg f (one_zsmul t₀)).trans (f.apply_symm_apply t)).symm
  have hc : c ≠ 0 := fun h => by
    simp [h] at hc₁
  -- the torsion of the model along the class
  let π : ℤ[T;T⁻¹] →+* MonoidAlgebra ℤ (Multiplicative
      (integralH1 P₀.carrier ⧸ AddCommGroup.torsion (integralH1 P₀.carrier))) :=
    (AddMonoidAlgebra.toMultiplicative ℤ _).toRingHom.comp
      (AddMonoidAlgebra.mapDomainRingHom ℤ u₀)
  have hπ : ∀ r : ℤ[T;T⁻¹],
      Alexander.groupRingHom (AddMonoidHom.toMultiplicative c₀) (π r) = r := fun r => by
    rw [Alexander.groupRingHom_eq_mapDomain]
    show AddMonoidAlgebra.mapDomain _ ((AddMonoidAlgebra.toMultiplicative ℤ _).symm
      (AddMonoidAlgebra.toMultiplicative ℤ _ (AddMonoidAlgebra.mapDomain u₀ r))) = r
    rw [RingEquiv.symm_apply_apply, GroupRing.mapDomain_mapDomain,
      show ⇑c₀ ∘ ⇑u₀ = id from funext hcu]
    simp [AddMonoidAlgebra.mapDomain]
  obtain ⟨τ, hτ, Δ₀, hΔ₀, hτΔ⟩ := Alexander.exists_milnorTorsion_of_homeomorph o Φ.toHomeomorph t₀
    hgen hfree π (fun n => by
      show AddMonoidAlgebra.toMultiplicative ℤ _
        (AddMonoidAlgebra.mapDomain u₀ (AddMonoidAlgebra.single n 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.toMultiplicative_single]
      rfl)
  obtain ⟨d, hd₀, hall⟩ := exists_surgeryPresentation_torsion P₀.orientation hτ hτΔ
  have hinj : Function.Injective c₀ := (AddEquiv.ofBijective u₀ hu₀).symm.injective
  have hcd : Alexander.groupRingHom (AddMonoidHom.toMultiplicative c₀) d ≠ 0 := by
    rw [Alexander.groupRingHom_eq_mapDomain]
    intro h
    exact hd₀ ((AddMonoidAlgebra.toMultiplicative ℤ _).symm.injective
      (AddMonoidAlgebra.mapDomain_injective hinj (h.trans
        (by simp [AddMonoidAlgebra.mapDomain]))))
  let θ := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
  obtain ⟨num, L, R, g, μ, a, hg, hμ, ha, hca, hN, hl, r, β, C, τA, τL, τM, hsame, hA, hcable,
    hsurg, δ, e, hM⟩ := hall c₀ hc hcd θ (IsFractionRing.injective _ _)
  let p : CablePresentation P₀.orientation c :=
    ⟨num, L, R, g, μ, a, hg, hμ, ha, hca, hN, hl, r, β, C, hsame⟩
  replace hM : τM * (θ (LaurentPolynomial.T 1) - 1) ^ 2 =
      ((δ : ℤ) : FractionRing ℤ[T;T⁻¹]) * θ (LaurentPolynomial.T e) * θ Δ₀ := by
    have h := ((congrArg (fun r => τM * θ r) (hπ _).symm).trans hM).trans
      (congrArg (fun r => θ (((δ : ℤ) : ℤ[T;T⁻¹]) * LaurentPolynomial.T e * r)) (hπ _))
    simpa only [map_mul, map_pow, map_sub, map_one, map_intCast] using h
  have hcores : ∀ i, c ((closedPiece P₀.orientation).classMap
      (integralH1.map (μ i) integralH1.circleGenerator)) ≠ 0 := fun i => by
    rw [hca]
    exact_mod_cast Nat.one_le_iff_ne_zero.1 (ha i)
  -- the normalised Alexander polynomial
  obtain ⟨Δ₁, ⟨v, hv⟩, hΔ₁⟩ := hΔ₀.exists_associated_isNormalizedAlexanderPolynomial
    (Burau.associated_invert_of_torsion θ (IsFractionRing.injective _ _) β
      (fun l hl => (List.mem_append.1 hl).elim (fun h => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn).1 h
        exact neg_ne_zero.2 (hcores i)) (p.cable_ne_zero l)) hA hcable hsurg ⟨δ, e, hM⟩)
  have hΔM : Alexander.IsNormalizedAlexanderPolynomial M Δ₁ :=
    ⟨hΔ₁.1.of_homeomorph Φ.toHomeomorph, hΔ₁.2⟩
  refine formula_of_stretched M o t ht ht' ⟨Δ₁, hΔM⟩ fun Δ hΔ => ?_
  obtain rfl : Δ = Δ₁ :=
    Alexander.IsConwayNormalized.eq_of_isAlexanderPolynomial hΔ.2 hΔM.2 hΔ.1 hΔM.1
  obtain ⟨ε, k, hε⟩ : ∃ (ε : ℤˣ) (k : ℤ),
      Δ₀ = ((ε : ℤ) : ℤ[T;T⁻¹]) * LaurentPolynomial.T k * Δ := by
    obtain ⟨k, hk | hk⟩ := LaurentPolynomial.int_isUnit_iff.1 v⁻¹.isUnit
    · exact ⟨1, k, by rw [← hv, Units.val_one, Int.cast_one, one_mul, ← hk, mul_comm Δ₀,
        Units.inv_mul_cancel_left]⟩
    · exact ⟨-1, k, by rw [← hv, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_one_mul, ← hk, mul_comm Δ₀, Units.inv_mul_cancel_left]⟩
  -- the value
  obtain ⟨b₁, ε₁, hsolid, hcentre⟩ := hunknot
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hvalue := BraidExteriors.exists_coeff_value_eq_sum_of_geometric_surgery hK B β
    (hB _) (hB _) hsolid hcentre hg b μ hμ c
    hcores p.cable_ne_zero (hband P₀.carrier P₀.orientation c p) hΔ.2.1
    (fun h => by simpa [h] using hΔ.2.2) θ (IsFractionRing.injective _ _) hA hcable hsurg
    ⟨δ * ε, e + k, by
      rw [hM, hε]
      simp only [map_mul, map_intCast, LaurentPolynomial.T_add, Units.val_mul, Int.cast_mul]
      ring⟩
  have hadm : (closedPiece P₀.orientation).IsAdmissible c :=
    TorusManifold.isAdmissible_of_numEnds_eq_zero _ rfl hc
  obtain ⟨z, hz⟩ := D.exists_datum_intClass
    (P := (Comparison.ofDegree fillSign glueSign).piece (closedPiece P₀.orientation) b) hadm
  exact stretchedCounts_of_value (Z := Comparison.ofDegreeCentring fillSign glueSign)
    (P := (Comparison.ofDegree fillSign glueSign).piece (closedPiece P₀.orientation) b) (c := c)
    (d := z) hadm hz
    (hcount ((Comparison.ofDegree fillSign glueSign).piece (closedPiece P₀.orientation) b) rfl Φ hΦ
      c hc₁ z hz) hvalue

end SeibergWitten.MengTaubes

end
