import Canon.Other.Proofs.Lemmas.CharacterVariety.BoundaryCircleSlope
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.KnotExistence
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Isotopy
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.LiftedIdealPoint
import Canon.Other.Proofs.Lemmas.CharacterVariety.NewtonSide.Slope
import Canon.Other.Proofs.Lemmas.CharacterVariety.SL2Spectrum
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.BoundarySlope
import Canon.Other.Proofs.Lemmas.Knot.Tube.Comparison
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Retraction

/-!
# Sides of the Newton polygon on the boundary of a knot exterior

The boundary of the exterior of a tube is marked by the classes `torusBaseClass p q`. A side of
slope `p / q` gives an ideal point of a curve of representations of the exterior, lying over one
of characters, at which the peripheral elements of regular trace are the powers of the class of
`p μ + q λ` and some peripheral trace has a pole.
-/

noncomputable section

open Polynomial Topology
open scoped MatrixGroups

namespace Canon.CharacterVariety

/-- The class of `p μ + q λ` on the torus is primitive for coprime `p` and `q`. -/
theorem isPrimitiveClass_torusBaseClass {p q : ℤ} (h : IsCoprime p q) :
    IsPrimitiveClass (torusBaseClass p q) := by
  have key : ∀ (y : Torus) (hy : torusCurve p q 1 = y), IsPrimitiveClass
      (FundamentalGroup.mapOfEq (torusCurve p q) hy
        (FundamentalGroup.fromPath ⟦circlePath⟧)) := by
    rintro _ rfl
    have h1 : curveClass (torusCurve p q) ≠ 1 := fun e => by
      have hb : torusBaseClass p q = 1 := by
        have : ∀ (y : Torus) (hy : torusCurve p q 1 = y),
            FundamentalGroup.mapOfEq (torusCurve p q) hy
              (FundamentalGroup.fromPath ⟦circlePath⟧) = 1 := by
          rintro _ rfl
          rw [FundamentalGroup.mapOfEq_apply]
          exact (Path.Homotopic.Quotient.cast_rfl_rfl _).trans e
        exact this _ _
      obtain ⟨rfl, rfl⟩ := torusBaseClass_eq_one_iff.1 hb
      exact not_isCoprime_zero_zero h
    have := isPrimitiveClass_curveClass (Homeomorph.refl Torus) (torusCurve p q)
      (torusCurve_injective h) (Path.refl _) h1
    convert this using 1
    refine (MulEquiv.eq_symm_apply _).2 ?_
    refine (equivOfPath_refl _).trans ?_
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  exact key _ _

variable {τ : SolidTorus → SphereThree}

/-- The parametrisation of the boundary of the exterior of a tube by the torus. -/
theorem exists_boundaryHomeomorph (hτ : IsTube τ) :
    ∃ φ : Torus ≃ₜ manifoldBoundary 3 (knotExterior τ),
      ∀ t, (φ t : knotExterior τ) = hτ.isTubeFamily.boundaryTorus () t := by
  have hb : manifoldBoundary 3 (knotExterior τ) =
      Set.range (hτ.isTubeFamily.boundaryTorus ()) :=
    hτ.manifoldBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace
  have he : IsEmbedding (hτ.isTubeFamily.boundaryTorus ()) :=
    (hτ.continuous_boundaryTorus.isClosedEmbedding fun _ _ e =>
      SolidTorus.boundaryMap_injective
        (hτ.isEmbedding.injective (congrArg Subtype.val e))).isEmbedding
  exact ⟨he.toHomeomorph.trans (Homeomorph.setCongr hb.symm), fun _ => rfl⟩

/-- The inclusion of the boundary in the exterior. -/
abbrev exteriorBoundaryMap (τ : SolidTorus → SphereThree) :
    C(manifoldBoundary 3 (knotExterior τ), knotExterior τ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The torus carried to the boundary of the exterior, based at a given point of it. -/
theorem exists_torusMarking (hτ : IsTube τ)
    (φ : Torus ≃ₜ manifoldBoundary 3 (knotExterior τ))
    (hφ : ∀ t, (φ t : knotExterior τ) = hτ.isTubeFamily.boundaryTorus () t)
    (x₀ : manifoldBoundary 3 (knotExterior τ)) :
    ∃ (δ : Path (φ 1) x₀)
      (e : FundamentalGroup (knotExterior τ) (x₀ : knotExterior τ) ≃*
        FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1))),
      ∀ g, e (FundamentalGroup.map (exteriorBoundaryMap τ) x₀
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
          (FundamentalGroup.map (φ : C(Torus, manifoldBoundary 3 (knotExterior τ))) 1 g))) =
        FundamentalGroup.mapOfEq hτ.torusToCompl rfl g := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : PathConnectedSpace (manifoldBoundary 3 (knotExterior τ)) :=
    φ.surjective.pathConnectedSpace φ.continuous
  let δ := PathConnectedSpace.somePath (φ 1) x₀
  let k := knotExteriorToCompl τ
  have hk : k (φ 1 : knotExterior τ) = hτ.torusToCompl (1, 1) :=
    Subtype.ext (congrArg (fun z : knotExterior τ => (z : SphereThree)) (hφ 1))
  have hbij : Function.Bijective (FundamentalGroup.mapOfEq k hk) := by
    have : ∀ (z : ↥(tubeCore τ)ᶜ) (hz : k (φ 1 : knotExterior τ) = z),
        Function.Bijective (FundamentalGroup.mapOfEq k hz) := by
      rintro _ rfl
      have he : ⇑(FundamentalGroup.mapOfEq k (rfl : k (φ 1 : knotExterior τ) = _)) =
          ⇑(FundamentalGroup.map k (φ 1 : knotExterior τ)) := funext fun g =>
        (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
      rw [he]
      exact hτ.bijective_map_knotExteriorToCompl _
    exact this _ hk
  refine ⟨δ, (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (δ.map (exteriorBoundaryMap τ).continuous)).symm.trans (MulEquiv.ofBijective _ hbij),
    fun g => ?_⟩
  rw [MulEquiv.trans_apply, map_equivOfPath, MulEquiv.symm_apply_apply, MulEquiv.ofBijective_apply]
  refine Eq.trans (congrArg _ (fundamentalGroup_map_comp (exteriorBoundaryMap τ)
    (φ : C(Torus, manifoldBoundary 3 (knotExterior τ))) g).symm) ?_
  have hcomp : (k.comp ((exteriorBoundaryMap τ).comp
      (φ : C(Torus, manifoldBoundary 3 (knotExterior τ))))) = hτ.torusToCompl :=
    ContinuousMap.ext fun t =>
      Subtype.ext (congrArg (fun z : knotExterior τ => (z : SphereThree)) (hφ t))
  have hmap : FundamentalGroup.map ((exteriorBoundaryMap τ).comp
      (φ : C(Torus, manifoldBoundary 3 (knotExterior τ)))) 1 g =
      FundamentalGroup.mapOfEq ((exteriorBoundaryMap τ).comp
        (φ : C(Torus, manifoldBoundary 3 (knotExterior τ)))) rfl g :=
    ((FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm
  rw [hmap]
  exact (mapOfEq_comp k _ rfl hk (DFunLike.congr_fun hcomp 1) g).trans
    (mapOfEq_congr hcomp _ _ _)

/-- For a torus marked by an isomorphism `j` of fundamental groups in a finitely generated group,
and powers `s = ± 1` of the classes of meridian and longitude with an A-polynomial, a side gives an
ideal point over one of characters where the peripheral elements of regular trace are the powers
of the class of slope `p / q`. -/
theorem exists_isLift_of_marking {G : Type*} [Group G] [Group.FG G] {T : Type*} [TopologicalSpace T]
    {t₀ : T} (hT : Nonempty (T ≃ₜ Torus)) (ι : FundamentalGroup T t₀ →* G)
    (j : FundamentalGroup Torus 1 ≃* FundamentalGroup T t₀) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {A : ℂ[X][X]}
    (hA : IsAPolynomialOf (ι (j (torusBaseClass 1 0)) ^ s) (ι (j (torusBaseClass 0 1)) ^ s) A)
    {a b : ℤ × ℤ} (hab : IsNewtonSide (exponentSupport A) a b) :
    ∃ p q : ℤ, HasSlope a b p q ∧
      ∃ (Q : Ideal (representationRing G)) (_ : Q.IsPrime) (y : ValuationSubring Q.ResidueField)
        (P : Ideal (coordinateRing G)) (_ : P.IsPrime) (x : ValuationSubring P.ResidueField),
        IsLift P x Q y ∧ BassSerreTree.IsNontrivialAction y (tautologicalRepresentation Q) ∧
          (∃ g, ¬ IsRegularAt P x (regularTraceFunction _ (ι g))) ∧
          ∀ g, IsRegularAt P x (regularTraceFunction _ (ι g)) →
            ∃ n : ℤ, j (torusBaseClass p q) ^ n = g := by
  obtain ⟨p, q, hpq, hsl, Q, hQ, y, hy, hact, hreg, hpole⟩ :=
    exists_idealPoint_of_isNewtonSide hA hab
  obtain ⟨g, hg⟩ : ∃ g, (tautologicalRepresentation Q g).1.trace ∉ y :=
    hpole.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨P, hP, x, hlift⟩ := exists_isLift_of_trace_notMem hy hg
  have hclass : ∀ m n : ℤ, j (torusBaseClass 1 0) ^ m * j (torusBaseClass 0 1) ^ n =
      j (torusBaseClass m n) := fun m n => by
    rw [← map_zpow, ← map_zpow, ← map_mul, torusBaseClass_zpow, torusBaseClass_zpow,
      torusBaseClass_mul]
    simp
  have hpow : (ι (j (torusBaseClass 1 0)) ^ s) ^ p * (ι (j (torusBaseClass 0 1)) ^ s) ^ q =
      ι (j (torusBaseClass p q) ^ s) := by
    simp only [← map_zpow ι, ← map_mul, ← zpow_mul, hclass]
    rw [← map_zpow j, torusBaseClass_zpow]
  rw [hpow] at hreg
  have hregj : IsRegularAt P x (regularTraceFunction _ (ι (j (torusBaseClass p q)))) := by
    rw [hlift.isRegularAt_iff_trace_mem]
    rcases hs with rfl | rfl
    · rwa [zpow_one] at hreg
    · rwa [zpow_neg_one, map_inv, map_inv, trace_inv_eq] at hreg
  have hpole' : ∃ g, ¬ IsRegularAt P x (regularTraceFunction _ (ι g)) := by
    rcases hpole with h | h <;>
      [refine ⟨j (torusBaseClass 0 1) ^ s, fun h' => h ?_⟩;
        refine ⟨j (torusBaseClass 1 0) ^ s, fun h' => h ?_⟩] <;>
      · rw [← map_zpow ι]
        exact (hlift.isRegularAt_iff_trace_mem _).1 h'
  obtain ⟨c, -, -, -, hgen⟩ := exists_primitive_isRegularAt hT ι hlift.isIdealPoint hpole'
  have hprim : IsPrimitiveClass (j (torusBaseClass p q)) := by
    obtain ⟨h1, h2⟩ := isPrimitiveClass_torusBaseClass hpq
    refine ⟨fun h => h1 (j.map_eq_one_iff.1 h), fun b n hb => h2 (j.symm b) n ?_⟩
    rw [← map_zpow, hb, MulEquiv.symm_apply_apply]
  refine ⟨p, q, hsl, Q, hQ, y, P, hP, x, hlift, hact, hpole', fun g hg => ?_⟩
  obtain ⟨n, rfl⟩ := hgen g hg
  obtain ⟨m, hm⟩ := hgen _ hregj
  rcases hprim.2 c m hm with rfl | rfl
  · exact ⟨n, by rw [← hm, zpow_one]⟩
  · exact ⟨-n, by rw [← hm, zpow_neg_one, inv_zpow, zpow_neg, inv_inv]⟩

/-- A side of the Newton polygon of the A-polynomial gives, at each boundary point of the exterior,
an ideal point of representations over one of characters at which the peripheral elements of
regular trace are the powers of the class of slope `p / q`, and some peripheral trace has a
pole. -/
theorem exists_isLift_of_isNewtonSide (hτ : IsTube τ) (hor : IsOrientationPreservingTube τ)
    (hS : IsSeifertFramed τ) {A : ℂ[X][X]} (hA : IsKnotAPolynomial (tubeCore τ) A)
    {a b : ℤ × ℤ} (hab : IsNewtonSide (exponentSupport A) a b)
    (φ : Torus ≃ₜ manifoldBoundary 3 (knotExterior τ))
    (hφ : ∀ t, (φ t : knotExterior τ) = hτ.isTubeFamily.boundaryTorus () t)
    (x₀ : manifoldBoundary 3 (knotExterior τ)) :
    ∃ p q : ℤ, HasSlope a b p q ∧
      ∃ (Q : Ideal (representationRing
          (FundamentalGroup (knotExterior τ) (x₀ : knotExterior τ))))
        (_ : Q.IsPrime) (y : ValuationSubring Q.ResidueField)
        (P : Ideal (coordinateRing (FundamentalGroup (knotExterior τ) (x₀ : knotExterior τ))))
        (_ : P.IsPrime) (x : ValuationSubring P.ResidueField) (δ : Path (φ 1) x₀),
        IsLift P x Q y ∧ BassSerreTree.IsNontrivialAction y (tautologicalRepresentation Q) ∧
          (∃ g, ¬ IsRegularAt P x (regularTraceFunction _
            (FundamentalGroup.map (exteriorBoundaryMap τ) x₀ g))) ∧
          ∀ g, IsRegularAt P x (regularTraceFunction _
              (FundamentalGroup.map (exteriorBoundaryMap τ) x₀ g)) →
            ∃ n : ℤ, FundamentalGroup.fundamentalGroupMulEquivOfPath δ
              (FundamentalGroup.map (φ : C(Torus, manifoldBoundary 3 (knotExterior τ))) 1
                (torusBaseClass p q)) ^ n = g := by
  obtain ⟨δ, e, he⟩ := exists_torusMarking hτ φ hφ x₀
  obtain ⟨τ', hτ', hor', hS', hK, hA⟩ := hA
  obtain ⟨f, s, hs, hμ, hl⟩ := exists_mulEquiv_peripheral hτ hτ' hor hor' hS hS' hK
  set j : FundamentalGroup Torus 1 →*
      FundamentalGroup (manifoldBoundary 3 (knotExterior τ)) x₀ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom.comp
      (FundamentalGroup.map (φ : C(Torus, manifoldBoundary 3 (knotExterior τ))) 1) with hj
  set ι := FundamentalGroup.map (exteriorBoundaryMap τ) x₀
  have hμ' : e (ι (j (torusBaseClass 1 0))) = hτ.meridianClass :=
    (he _).trans (mapOfEq_torusBaseClass hτ.torusToCompl hτ.meridianLoop 1 0
      (fun z => by simp [IsTube.meridianLoop, torusCurve]) rfl)
  have hl' : e (ι (j (torusBaseClass 0 1))) = hτ.longitudeClass :=
    (he _).trans (mapOfEq_torusBaseClass hτ.torusToCompl hτ.longitudeLoop 0 1
      (fun z => by simp [IsTube.longitudeLoop, torusCurve]) rfl)
  have hA' :
      IsAPolynomialOf (ι (j (torusBaseClass 1 0)) ^ s) (ι (j (torusBaseClass 0 1)) ^ s) A := by
    rw [← hμ', ← map_zpow] at hμ
    rw [← hl', ← map_zpow] at hl
    unfold IsAPolynomialOf at hA ⊢
    rw [← eigenvalueSet_mulEquiv (e.trans f), MulEquiv.trans_apply, MulEquiv.trans_apply, hμ, hl]
    exact hA
  have : Group.FG (FundamentalGroup (knotExterior τ) (x₀ : knotExterior τ)) := by
    have := fg_fundamentalGroup_compl_tubeCore hτ (hτ.torusToCompl (1, 1))
    exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  let E : FundamentalGroup Torus 1 ≃*
      FundamentalGroup (manifoldBoundary 3 (knotExterior τ)) x₀ :=
    (MulEquiv.ofBijective _ (show Function.Bijective
      (FundamentalGroup.map (φ : C(Torus, manifoldBoundary 3 (knotExterior τ))) 1) from
        (FundamentalGroupoidFunctor.equivOfHomotopyEquiv φ.toHomotopyEquiv).fullyFaithfulFunctor
          |>.map_bijective _ _)).trans (FundamentalGroup.fundamentalGroupMulEquivOfPath δ)
  obtain ⟨p, q, hsl, Q, hQ, y, P, hP, x, hlift, hact, hpole, hgen⟩ :=
    exists_isLift_of_marking ⟨φ.symm⟩ ι E hs hA' hab
  exact ⟨p, q, hsl, Q, hQ, y, P, hP, x, δ, hlift, hact, hpole, hgen⟩

end Canon.CharacterVariety
