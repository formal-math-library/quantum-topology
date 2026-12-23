/-
Turaev's theorems from centred braids and the filling equations of surgery presentations.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.TorsorHalfSpace
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.TuraevFromSurgery
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Counts
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.ParallelConway
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SurgeryBase
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SurgeryData

/-!
# Turaev's theorems from centred braids and filling equations

The exteriors of braids with centres give the polynomial of the parallels of a surgery link as
its Conway function, and with a charge of a glued field this is the surgery formula of the
torsion.  So the theorems of Turaev follow from the braid inputs and, for surgery presentations,
the filling equations of the series of the structures, whose translate is the class of one field
less half its charge against the centre of the exterior.

## Main results

* `SeibergWitten.MengTaubes.turaev_of_fillings`: both theorems.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology Set Metric Module GroupRing Manifold SingularHomology Knot SpinorCocycle
open AddMonoidAlgebra
open Manifold3.EightResolution (torusAxisFst)

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide TorusManifold

attribute [local instance] TorusSystem.addCommGroupH

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  {J : TorsionSide.Valuation (geometricSystem (Comparison.ofDegree fillSign glueSign))}

/-- **Turaev's theorems from centred braids and filling equations.** -/
theorem turaev_of_fillings (B : BraidExteriors J)
    (hB : ∀ x, B.centre x =
      (Comparison.ofDegreeCentring fillSign glueSign).centre (B.piece x) (B.cls x))
    {b₁ : ℤ} {ε₁ : ℤˣ}
    (hsolid : seriesAction (single 1 1 - 1) (J.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
      ⇑(single b₁ (ε₁ : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : (Comparison.ofDegreeCentring fillSign glueSign).centre (B.piece ⟨1, 1⟩)
      (B.cls ⟨1, 1⟩) + 2 * b₁ = 1)
    (hglue : ∀ {E P M : TorusManifold} [PathConnectedSpace P.carrier]
      [PathConnectedSpace M.carrier] (f : TorusGluing E P M), f.numSeams = 1 → f.IsLinear →
        ∀ F : EndMatching P Pants.piece, (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
        ∀ b : (Comparison.ofDegree fillSign glueSign).Base E,
          ∃ (b₂ : (Comparison.ofDegree fillSign glueSign).Base P)
            (bM : (Comparison.ofDegree fillSign glueSign).Base M) (s : M.H) (σ : ℤˣ),
          (Comparison.ofDegree fillSign glueSign).IsGlueComparison b b₂ bM f s σ)
    (hpants : ∀ (P : TorusManifold) (F : EndMatching P Pants.piece),
      (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
      ∀ (b : (Comparison.ofDegree fillSign glueSign).Base P) (φ : P.H →+ ℤ),
        φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
        ∃ (e : ℤ) (ε : ℤˣ), J.valueAlong ((Comparison.ofDegree fillSign glueSign).piece P b) φ =
          ⇑(single e (ε : ℤ) *
            (single (φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
            AddMonoidAlgebra ℤ ℤ).coeff ∧
          (Comparison.ofDegreeCentring fillSign glueSign).centre
            ((Comparison.ofDegree fillSign glueSign).piece P b) φ +
            (2 * e + φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) = 0)
    (hinv : ∀ E M, IsEndMatchingInvariant J (Comparison.ofDegreeCentring fillSign glueSign) E M)
    (hexterior : ∀ (x : Σ n, Braid.BraidGroup n) (C : BraidClosure x),
      ∃ (bC : (Comparison.ofDegree fillSign glueSign).Base (BraidClosure.exterior ⟨x, C⟩)) (ν : ℤˣ),
        (Comparison.ofDegreeCentring fillSign glueSign).value J (B.piece x) (B.cls x) =
          HahnSeries.single 0 (ν : ℤ) *
          (Comparison.ofDegreeCentring fillSign glueSign).value J
            ((Comparison.ofDegree fillSign glueSign).piece (BraidClosure.exterior ⟨x, C⟩) bC)
            (BraidClosure.meridianClass ⟨x, C⟩))
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hb : 1 ≤ bettiNumber 1 M) (w : HomologyOrientation M)
    (hfill : ∀ (X : Canon.ClosedOrientedManifold 3) [ConnectedSpace X.carrier]
      [SecondCountableTopology X.carrier] (Φ : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M),
      (Manifold.Orientation.ofOther X.orientation).Preserves o Φ →
      ∀ (Ψ : SmoothEulerStructure (𝓡∂ 3) M ≃ SmoothEulerStructure (𝓡 3) X.carrier),
      (∀ u (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
        Ψ (SmoothEulerStructure.mk u hu) = SmoothEulerStructure.mk _
          (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := Φ) hu)) →
      ∀ (e : Fin 3 → (x : X.carrier) → TangentSpace (𝓡 3) x)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (μc : singularChain X.carrier 3),
      IsFundamentalCycle (Manifold.Orientation.ofOther X.orientation) μc →
      ∀ (T : TriangulationB M) [Topology.CWComplex (Set.univ : Set M)]
        [Topology.CWComplex.Finite (Set.univ : Set M)] (e₀ : Topology.CWComplex.EulerStructure M)
        (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (m : ℤ),
      (∀ S, SmoothEulerStructure.IsCanonical (𝓡∂ 3) T (δ S +ᵥ e₀) S) →
      Function.Bijective (fun h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) => m • h) →
      (∀ (v v' : ∀ x : X.carrier, TangentSpace (𝓡 3) x)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
        (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
        (c : (singularChainComplexB ℤ M).cycles 1),
        ((singularChainComplexB ℤ M).iCycles 1).hom c = singularChainTransfer Φ.toHomeomorph 1
          (capChain 1 2 3 (cochain (fieldMap he v hv)) μc -
            capChain 1 2 3 (cochain (fieldMap he v' hv')) μc) →
        ((singularChainComplexB ℤ M).homologyπ 1).hom c =
          m • (δ (Ψ.symm (SmoothEulerStructure.mk v hv)) -
            δ (Ψ.symm (SmoothEulerStructure.mk v' hv')))) →
      ∀ (L : Canon.SpatialFramedLink) [NeZero L.numComponents]
        (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
        (ψ : Canon.SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier)
        (hg : L.toLink.IsSurgeryGluing X.orientation τ ψ σ)
        (R : Tube (Link.ofPeriodOne L.toLink (Equiv.refl _)).toSphere),
      R = (Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere →
      ∀ (γ : Fin L.numComponents → C(Circle, X.carrier)),
      L.toLink.HasTubeFramings τ L.framingNumber →
      Manifold3.IsSurgeryMap o3 R 0 1
        (Manifold.Orientation.ofOther X.orientation) ψ →
      (∀ i (z : Circle),
        γ i z = ψ (R i (0, (z : ℂ)))) →
      ∀ (π : (linkPiece (R.twist fun _ => 1)
          o3).H →+ Fin L.numComponents → ℤ),
      (∀ i, π ((R.twist fun _ => 1).pieceMeridian i) = Pi.single i 1) →
      ∀ (incl : (linkPiece (R.twist fun _ => 1)
          o3).H →+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)),
      (∀ i, incl ((R.twist fun _ => 1).pieceMeridian i) =
        singularHomologyCongr ℤ Φ.toHomeomorph 1
          (integralH1.map (γ i) integralH1.circleGenerator)) →
      ∃ (φ₀ : Fin L.numComponents → TorusDiffeomorph)
        (_ : ∀ i x y, φ₀ i (x * y) = φ₀ i x * φ₀ i y)
        (b₀ : (Comparison.ofDegree fillSign glueSign).Base ((linkPiece
          (R.twist fun _ => 1) o3).reparam φ₀))
        (v : ∀ x : M, TangentSpace (𝓡∂ 3) x)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v)
        (k d : Fin L.numComponents → ℤ) (ν : ℤˣ),
        L.toLink.HasCharge X.orientation τ ψ σ
          (SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) X.carrier ∞) _
            (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := Φ) hv)) k ∧
        (∀ i, k i = π b₀.1 i + 2 * d i) ∧
        ∀ φ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) →+ ℤ,
          (∀ i, φ (incl ((R.twist fun _ => 1).pieceMeridian i)) ≠ 0) →
          ∃ (D : (closedPiece (Manifold.Orientation.ofOther X.orientation)).Data
              (closedPiece (Manifold.Orientation.ofOther X.orientation)).basisH)
            (F : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) → ℤ),
            (∀ x, (closedPiece (Manifold.Orientation.ofOther X.orientation)).basisH.constr ℤ
                D.periods ((closedPiece (Manifold.Orientation.ofOther X.orientation)).classMap x) =
              (φ (singularHomologyCongr ℤ Φ.toHomeomorph 1 x) : ℝ)) ∧
            HasStructureCounts D Ψ δ F ∧ IsFiniteBelow φ F ∧
            seriesAction (∏ i, (single (-incl ((R.twist fun _ => 1).pieceMeridian i)) 1 - 1)) F =
              seriesAction (single (δ (SmoothEulerStructure.mk v hv) -
                  ∑ i, d i • incl ((R.twist fun _ => 1).pieceMeridian i)) (ν : ℤ))
                (mapSeries incl (J.series ((Comparison.ofDegree fillSign glueSign).piece
                  ((linkPiece (R.twist fun _ => 1) o3).reparam φ₀) b₀)
                  (φ.comp incl)))) :
    (2 ≤ bettiNumber 1 M →
      (∀ e : SmoothEulerStructure (𝓡∂ 3) M,
        ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
          ∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
            q = algebraMap _ _ x) ∧
      (∃ ε : ℤˣ, ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
        ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
          (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
            q = algebraMap _ _ x) ∧
          ∀ n : ℤ, IsInvariant o e n ↔ n = ε * x.coeff 1) ∧
      {e : SmoothEulerStructure (𝓡∂ 3) M | ∃ n : ℤ, n ≠ 0 ∧ IsInvariant o e n}.Finite) ∧
    (bettiNumber 1 M = 1 →
      ∃ ε : ℤˣ, ∀ (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)),
      AddSubgroup.zmultiples (QuotientAddGroup.mk t :
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) = ⊤ →
      ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ (a b : GroupRing.expansionSubalgebra (Multiplicative
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) (n : ℤ),
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔ q = a) ∧
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e.conj w q ↔ q = b) ∧
        (∀ m : ℤ, IsChamberInvariant o e t m ↔ m = n) ∧
        GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 = (ε : ℤ) * n ∧
        GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 =
          GroupRing.tExpansion (Multiplicative.ofAdd t) b 1) := by
  classical
  -- a class of infinite order and the presentation
  obtain ⟨p, hp⟩ : ∃ p : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) →+ ℤ, p ≠ 0 := by
    obtain ⟨g, hg⟩ := exists_not_isOfFinOrder_of_rank_pos
      (lt_of_lt_of_le zero_lt_one (hb.trans_eq ((bettiNumber_eq_rank 1 M).trans
        (congrArg (fun inst : Module ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) => @Module.rank ℤ _ _ _ inst)
          (Subsingleton.elim _ _)))))
    obtain ⟨-, α, -, -, hα⟩ := Manifold.exists_isWindingHom_apply_ne_zero (𝓡∂ 3) (t := g.toAdd)
      fun h => hg ((isOfFinOrder_ofAdd_iff (x := g.toAdd)).2 h)
    exact ⟨α, fun h => hα (by rw [h]; rfl)⟩
  obtain ⟨X, hX, Φ, L, τ, ψ, σ, hg, γ, μ, fA, π, incl, hn, hΦ, hτ, hψ, hγ, hR, hfA, hπ, hμ, hincl,
    hpμ, hpar, -, -, heq⟩ := exists_surgery_data o w p hp
  have : NeZero L.numComponents := ⟨hn⟩
  have : SecondCountableTopology X.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) _
  -- the tube as a variable, so that the pieces are read for any tube
  obtain ⟨R, hR₀⟩ : ∃ R, R = (Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere := ⟨_, rfl⟩
  revert π incl hψ hγ hR hπ hincl hpar heq
  rw [← hR₀]
  intro π incl hψ hγ hR hπ hincl hpar heq
  have hmer : ∀ i, incl ((R.twist fun _ => 1).pieceMeridian i) = μ i := fun i => by
    rw [hincl, Finset.sum_eq_single i (fun j _ hj => by rw [hπ, Pi.single_eq_of_ne hj, zero_zsmul])
      (fun h => absurd (Finset.mem_univ i) h), hπ, Pi.single_eq_same, one_zsmul]
  -- the structures
  let P := closedPiece (Manifold.Orientation.ofOther X.orientation)
  have : CompactSpace P.carrier := inferInstanceAs (CompactSpace X.carrier)
  have : ConnectedSpace P.carrier := hX
  obtain ⟨Ψ, hΨ⟩ := SmoothEulerStructure.exists_pullbackEquiv Φ
  obtain ⟨⟨ef, he, -⟩⟩ := InstantonFloer.Closed.nonempty_orientedFrame
    (Manifold.Orientation.ofOther X.orientation)
  obtain ⟨μc, hμc⟩ := exists_isFundamentalCycle_of_compactSpace
    (Manifold.Orientation.ofOther X.orientation) (n := 3) finrank_euclideanSpace_fin
  obtain ⟨T, hT⟩ := TriangulationB.exists_isOfClass_one (I := 𝓡∂ 3) (M := M)
  let cw := T.cwComplex
  have fin := T.finite_cwComplex
  obtain ⟨e₀, δ, m, hm, hcan, hcls⟩ :=
    SmoothEulerStructure.exists_torsor_halfSpace hT Φ he hμc hΨ
  have hδ : ∀ S q q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S w q →
      SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) (δ.symm 0) w q₀ →
        q = algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (δ S))) * q₀ := by
    intro S q q₀ hq hq₀
    refine SmoothEulerStructure.IsMaximalAbelianTorsion.eq_of_isCanonical_vadd (hcan S) ?_ hq hq₀
    have h := hcan (δ.symm 0)
    rwa [δ.apply_symm_apply, zero_vadd] at h
  obtain ⟨φ₀, hφ₀, b₀, v, hv, k, d, ν, hk, hkd, hfillφ⟩ :=
    hfill X Φ hΦ Ψ hΨ ef he μc hμc T e₀ δ m hcan hm hcls L τ ψ σ hg R hR₀ γ hτ hψ hγ π hπ incl
      fun i => (hmer i).trans (hμ i).symm
  -- the polynomial of the parallels as the Conway function
  have hpoly := B.exists_parallelSeries_conway hB hsolid hcentre hglue hpants hinv
    hexterior (R.twist fun _ => 1) hR (Link.IsotopicB.refl _) hfA
      φ₀ hφ₀ b₀ π hπ b₀.1 fun _ _ => rfl
  have hh : ∀ i, p.comp incl ((linkPiece (R.twist fun _ => 1) o3).classMap (integralH1.map
      ((linkPiece (R.twist fun _ => 1) o3).torus i)
      (integralH1.map torusAxisFst integralH1.circleGenerator))) ≠ 0 := fun i =>
    ne_of_eq_of_ne (hpar p i) (hpμ i)
  have hsurg := exists_hsurg_base o
    (fun q q₀ => hδ (SmoothEulerStructure.mk v hv) q q₀) π incl μ _ hh
    _ k d b₀.1 hkd hpoly (heq v hv k hk)
  simp only [← hmer] at hsurg
  have hpants' : ∀ (P : TorusManifold) (F : EndMatching P Pants.piece),
      (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
      ∀ (b : (Comparison.ofDegree fillSign glueSign).Base P) (φ : P.H →+ ℤ),
        φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
        ∃ (e : ℤ) (ε : ℤˣ), J.valueAlong ((Comparison.ofDegree fillSign glueSign).piece P b) φ =
          ⇑(single e (ε : ℤ) *
            (single (φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
            AddMonoidAlgebra ℤ ℤ).coeff := fun P F hF b φ hφ =>
    let ⟨e, ε, h, _⟩ := hpants P F hF b φ hφ
    ⟨e, ε, h⟩
  refine ⟨fun hb₂ => ?_, fun hb₁ => ?_⟩
  · exact isInvariant_iff_eq_coeff_of_surgeryMap hglue hpants' (P := P) rfl hΦ hΨ hψ γ hγ incl
      (fun i => (hmer i).trans (hμ i).symm) φ₀ hφ₀ b₀ δ w (δ.symm 0) hδ _ ν hfillφ
      hsurg hb₂ p
      fun i => ne_of_eq_of_ne (congrArg p (hmer i)) (hpμ i)
  · obtain ⟨ε, hε⟩ := isChamberInvariant_iff_eq_tExpansion_of_surgeryMap hglue hpants' (P := P) rfl
      hΦ hΨ hψ γ hγ incl (fun i => (hmer i).trans (hμ i).symm) φ₀ hφ₀ b₀ δ w (δ.symm 0) hδ _ ν
      hfillφ hsurg hb₁
    refine ⟨ε, fun t ht e => ?_⟩
    -- the class with the value one at `t`
    have hgen : ∀ x, ∃ j : ℤ, p x = j * p t := fun x => by
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1
        (ht ▸ AddSubgroup.mem_top (QuotientAddGroup.mk x))
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq] at hj
      refine ⟨j, ?_⟩
      have h := (isOfFinAddOrder_iff_eq_zero _).1 (p.isOfFinAddOrder hj)
      rw [map_add, map_neg, map_zsmul, smul_eq_mul] at h
      omega
    have hpt : p t ≠ 0 := fun h0 => hp (AddMonoidHom.ext fun x => by
      obtain ⟨j, hj⟩ := hgen x
      rw [hj, h0, mul_zero, AddMonoidHom.zero_apply])
    let φ := AddMonoidHom.mk' (fun x => p x / p t) fun x y => by
      rw [map_add]
      obtain ⟨j, hj⟩ := hgen x
      exact Int.add_ediv_of_dvd_left ⟨j, hj.trans (mul_comm _ _)⟩
    refine hε t ht φ (Int.ediv_self hpt) (fun i => ?_) e
    obtain ⟨j, hj⟩ := hgen (μ i)
    rw [hmer]
    show p (μ i) / p t ≠ 0
    rw [hj, Int.mul_ediv_cancel _ hpt]
    exact fun h => hpμ i (by rw [hj, h, zero_mul])

end SeibergWitten.MengTaubes

end
