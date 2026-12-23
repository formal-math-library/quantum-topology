/-
The signed map of the finger move of the longitude.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.Diagram.Sanity
import Canon.Lemmas.Published5.CountedTriangle
import Canon.Lemmas.StatementNotions.SignedTriangleMap.OneRegion
import Canon.Lemmas.StatementNotions.SignedTriangleMap.SameTori
import Canon.Lemmas.StatementNotions.SignedTriangleMap.SignedSystems
import Canon.Models.StatementNotions.SignedTriangleMap.FingerPair
import Canon.Models.StatementNotions.SignedTriangleMap.FingerSign
import Canon.Models.StatementNotions.SignedTriangleMap.OneGenerator
import Canon.Models.StatementNotions.SignedTriangleMap.OneTriangle
import Canon.Models.StatementNotions.SignedTriangleMap.TopSystems

/-!
# The signed map of the finger move of the longitude

On the standard diagram of genus one of the three-sphere the longitude moves to its finger.  For
the complex structure and suitable systems of orientations the crossing next to the finger is a top
generator, and the one holomorphic triangle gives an isomorphism of the groups over the integers.
The circles do not separate the torus, so the same holds for all systems.

## Main results

* `StatementNotions.exists_isSignedUpperMap_finger`: the isomorphism.
-/

open scoped Manifold ContDiff Polynomial Real
open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle
open FloerTheory.CliffordMoves
open FarFloer.ContactIndependence
open StabilisationExample (baseSphere)

noncomputable section

namespace StatementNotions

/-- **Systems of the finger move of the longitude** for which the crossing next to the finger is a
top generator; the holomorphic triangles have signs. -/
theorem exists_systems_upper {σ : TripleData upperBase} (hσ : σ.third = finger) :
    ∃ (o : upperBase.Orientations)
      (oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
        (torus (range ∘ upperBase.upper)) (torus (range ∘ σ.third)))
      (oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
        (torus (range ∘ upperBase.lower)) (torus (range ∘ σ.third)))
      (hθ : thetaCorner ∈ torus (range ∘ upperBase.upper) ∩ torus (range ∘ σ.third))
      (τ : TriangleOrientation o oβ oγ (complexStructurePath upperBase.SymProduct)
        (complexStructurePath upperBase.SymProduct) (complexStructurePath upperBase.SymProduct)
        (triangleFamilies (range ∘ upperBase.lower) (range ∘ upperBase.upper) (range ∘ σ.third)
          σ.marked σ.nearDiagonal σ.metric (complexStructurePath upperBase.SymProduct)
          (complexStructurePath upperBase.SymProduct)
          (complexStructurePath upperBase.SymProduct)) ∅),
      IsIntegralTopGenerator _ _ upperBase.basepoint σ.marked oβ
        (complexStructurePath upperBase.SymProduct)
        (Finsupp.single (⟨thetaCorner, hθ⟩, ⟨0, self_mem_Iic⟩) 1) ∧
      IsTriangleFamily (range ∘ upperBase.lower) (range ∘ upperBase.upper) (range ∘ σ.third)
        σ.marked σ.nearDiagonal σ.metric (complexStructurePath upperBase.SymProduct)
        (complexStructurePath upperBase.SymProduct) (complexStructurePath upperBase.SymProduct) 1
        (fun _ => complexStructure upperBase.SymProduct) ∧
      (∀ J ∈ nearlySymmetricFor σ.nearDiagonal σ.metric, Orientation.IsTamedPath
        (torus (range ∘ upperBase.lower)) (torus (range ∘ σ.third)) J) ∧
      ∀ x y v (ψ : TriangleClass (torus (range ∘ upperBase.lower)) (torus (range ∘ upperBase.upper))
        (torus (range ∘ σ.third)) (x : ↥(torus (range ∘ upperBase.lower) ∩
          torus (range ∘ upperBase.upper))).1 (y : ↥(torus (range ∘ upperBase.upper) ∩
          torus (range ∘ σ.third))).1 (v : ↥(torus (range ∘ upperBase.lower) ∩
          torus (range ∘ σ.third))).1),
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin (upperBase.genus + 1 - 1) → ℂ)
          (fun _ => complexStructure upperBase.SymProduct) ψ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            τ.HasTriangleSign (fun _ => complexStructure upperBase.SymProduct) ψ u ε ∧
              τ.triangleSign (fun _ => complexStructure upperBase.SymProduct) ψ u = ε := by
  have hd : 0 < upperBase.genus + 1 - 1 := one_pos
  obtain ⟨Δ, h1, h2, h3⟩ := TriangleStepSanity.exists_multiAnalyticData hd σ
  let N := TriangleStepSanity.tripleDiagram hd σ
  obtain ⟨y, φ, O, P⟩ : ∃ (y : upperBase.SymProduct) (φ : Bool → WhitneyClass
      (torus (range ∘ N.curve 1)) (torus (range ∘ N.curve 2)) thetaCorner y) (O : _),
      IsBigonPair (range ∘ N.curve 1) (range ∘ N.curve 2) point fingerPoint φ O := by
    have h := exists_isBigonPair_finger
    rw [← hσ] at h
    exact h
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep (φ true)
  have hoff : ∀ q : AngleTorus, (∀ m, q ∉ ⋃ c, range (N.curve m c)) →
      q ∈ FarFloer.Signs.offTriple (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) :=
    fun q h => ⟨fun e => e.elim (h 0) (h 1), fun e => e.elim (h 1) (h 2)⟩
  have hw : ∀ m, fingerPoint ∉ ⋃ c, range (N.curve m c) := fun m => by
    refine mem_iUnion.not.2 (not_exists.2 fun k => ?_)
    match m with
    | 0 => exact (fingerPoint_notMem k).1
    | 1 => exact (fingerPoint_notMem k).2.1
    | 2 => exact (congrArg (fun γ : Fin 1 → Circle → AngleTorus => fingerPoint ∉ range (γ k))
        hσ).mpr (fingerPoint_notMem k).2.2
  rw [← h1, ← h2, ← h3]
  obtain ⟨o, oβ, oγ, h, hs⟩ := exists_systems_middle Δ (i := 0) (j := 1) (l := 2) (by decide)
    (by decide) (by decide) (hoff point (N.w_notMem 0)) (hoff _ hw) (𝒥ab := {J |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk upperBase.nearDiagonal upperBase.metric J})
    (𝒥ac := nearlySymmetricFor Δ.nearDiagonal Δ.metric) (fun _ h => upperBase.isTamedPath h)
    (fun _ => isTamedPath_of_mem Δ (by decide)) P hu.mem_inter.1 hu.mem_inter.2
  have hJ := complexStructurePath_mem_nearlySymmetricFor Δ 0
  obtain ⟨τ⟩ := h _ hJ _ hJ (complexStructurePath upperBase.SymProduct) ∅ subsingleton_empty
  have htop : ∀ γ : Fin 1 → Circle → AngleTorus, γ = finger →
      ∀ h : thetaCorner ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ γ),
        IsTopGenerator (range ∘ upperCircle) (range ∘ γ) point
          (complexStructurePath (SymmetricProductSpace AngleTorus 1))
          (Finsupp.single (⟨_, h⟩, ⟨0, self_mem_Iic⟩) 1) := by
    rintro _ rfl h
    exact isTopGenerator_finger h
  have hfam := isTriangleFamily_complexStructure Δ 0 1 2
  have hreg := isRegular_complexStructurePath (Δ := Δ) (i := 1) (j := 2) (by
    rw [show N.curve 2 = finger from hσ]
    exact isTransverseStripFamily_finger.1)
  exact ⟨o, oβ, oγ, hu.mem_inter.1, τ,
    P.isIntegralTopGenerator hreg hu.mem_inter.1 hu.mem_inter.2 hs (htop _ hσ hu.mem_inter.1),
    hfam, fun _ => isTamedPath_of_mem Δ (i := 0) (j := 2) (by decide),
    fun x y v ψ u hu => exists_hasTriangleSign_finger hσ Δ hJ hJ hJ hfam τ ⟨1, hfam⟩ hu⟩

/-- Two families of one circle each with the same set of circles are equal. -/
theorem eq_of_range_eq {α : Type*} {a b : Fin 1 → α} (h : range a = range b) : a = b :=
  funext fun i => by
    obtain ⟨j, hj⟩ := h ▸ mem_range_self (f := a) i
    rw [← hj, Subsingleton.elim i j]

/-- **The finger move of the longitude** has a signed map for all systems of orientations, an
isomorphism of groups that are not zero. -/
theorem exists_isSignedUpperMap_finger (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ σ : UpperTriangleStep (X := baseSphere) .hat s upperBase
        (complexStructurePath upperBase.SymProduct) upperImage
        (complexStructurePath upperImage.SymProduct),
      σ.third = finger ∧ ∀ (o : upperBase.Orientations) (o' : upperImage.Orientations),
        ∃ e : upperBase.integralHomology o (complexStructurePath upperBase.SymProduct) .hat
            (upperBase.spinGenerators s) →ₗ[ℤ[X]]
          upperImage.integralHomology o' (complexStructurePath upperImage.SymProduct) .hat
            (upperImage.spinGenerators s),
          IsSignedUpperMap σ o o' e ∧ Function.Bijective e ∧ e ≠ 0 := by
  obtain ⟨-, σ₀, -, x, y, hσ, -⟩ := TriangleStepSanity.exists_fingerStep .hat s
  obtain ⟨o, oβ, oγ, hθ, τ, htop, hfam, htame, hsign⟩ := exists_systems_upper hσ
  let σ : UpperTriangleStep (X := baseSphere) .hat s upperBase
      (complexStructurePath upperBase.SymProduct) upperImage
      (complexStructurePath upperImage.SymProduct) :=
    { toTripleData := σ₀.toTripleData
      surfaceEquiv := Homeomorph.refl _
      holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
      bodies_eq := ⟨rfl, rfl⟩
      inclusion_eq := ⟨rfl, rfl⟩
      lower_eq := ranges_upperImage.1
      upper_eq := by
        rw [hσ]
        exact ranges_upperImage.2
      isEquivalent := σ₀.isEquivalent
      isAdmissible := σ₀.isAdmissible
      output := complexStructurePath upperBase.SymProduct
      intertwines := DiagramImageSanity.intertwinesPaths_id _
      isNearlySymmetric := ⟨σ₀.isNearlySymmetric.1, σ₀.isNearlySymmetric.1⟩ }
  have hlow : range ∘ lowerCircle = range ∘ upperImage.lower := eq_of_range_eq ranges_upperImage.1
  have hup : range ∘ finger = range ∘ upperImage.upper := eq_of_range_eq ranges_upperImage.2
  obtain ⟨o', ho'⟩ := exists_isImageOrientation_id (D := upperImage) one_pos
    (Tα := torus (range ∘ upperBase.lower)) (Tβ := torus (range ∘ σ₀.third)) (congrArg torus hlow)
    (congrArg torus ((congrArg (range ∘ ·) hσ).trans hup)) σ₀.isNearlySymmetric.1 oγ
  have hv : ∀ y : upperImage.Generator, y.1 = vCorner := fun y =>
    eq_vCorner ⟨(congrArg torus hlow).ge y.2.1, (congrArg torus hup).ge y.2.2⟩
  let : Unique (upperBase.spinGenerators s) :=
    ⟨⟨x⟩, fun x' => Subtype.ext (Subtype.ext ((eq_xCorner x'.1.2).trans (eq_xCorner x.1.2).symm))⟩
  let : Unique (upperImage.spinGenerators s) :=
    ⟨⟨y⟩, fun y' => Subtype.ext (Subtype.ext ((hv y'.1).trans (hv y.1).symm))⟩
  have hoff : ∀ a b : Fin 1 → Circle → AngleTorus, offCurves (range ∘ a) (range ∘ b) =
      univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet b) := fun _ _ => compl_eq_univ_sdiff _
  have hc : IsPreconnected (offCurves (range ∘ upperBase.lower) (range ∘ upperBase.upper)) :=
    (hoff lowerCircle upperCircle).symm ▸ isPreconnected_compl_standard
  have hc' : IsPreconnected (offCurves (range ∘ upperImage.lower) (range ∘ upperImage.upper)) := by
    rw [← hlow, ← hup]
    exact (congrArg IsPreconnected (hoff lowerCircle finger)).mpr isPreconnected_compl_finger
  have hv' : vCorner ∈ torus (range ∘ upperBase.lower) ∩ torus (range ∘ σ₀.third) := by
    have := y.1.2
    rw [hv, ← hlow, ← hup, ← hσ] at this
    exact this
  have hx : x.1.1 = xCorner := eq_xCorner x.1.2
  have h1 : triangleLevelCount (range ∘ upperBase.lower) (range ∘ upperBase.upper)
      (range ∘ σ₀.third) upperBase.basepoint (fun _ => complexStructure upperBase.SymProduct) x.1.1
      thetaCorner vCorner 0 = 1 := by
    rw [hσ, hx]
    exact (triangleLevelCount_finger 0).trans (if_pos rfl)
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, -⟩ := exists_planeRegion
  have huniq : ∀ u, IsWhitneyTriangle (torus (range ∘ upperBase.lower))
      (torus (range ∘ upperBase.upper)) (torus (range ∘ σ₀.third)) x.1.1 thetaCorner vCorner u →
      IsHolomorphicDisk 𝓘(ℝ, Fin (upperBase.genus + 1 - 1) → ℂ) StandardDisk.smulI u →
        ∀ z, u z = single (AngleTorus.proj (Ψ z)) := by
    rw [hσ, hx]
    exact fun u => eq_of_holomorphic hR v0 v1 v2
  obtain ⟨ε, hε⟩ := exists_levelCount_eq τ (z := upperBase.basepoint)
    (K := fun _ => complexStructure upperBase.SymProduct) (x := x.1) (y := ⟨_, hθ⟩) (v := ⟨_, hv'⟩)
    h1 (fun _ _ u ⟨h, _, hs, he⟩ u' ⟨h', _, hs', he'⟩ => ContinuousMap.ext fun z =>
      (huniq u h ⟨hs, he⟩ z).trans (huniq u' h' ⟨hs', he'⟩ z).symm)
    fun ψ u hu => by
      obtain ⟨ε, hε, -, h⟩ := hsign _ _ _ ψ u hu
      rwa [← h] at hε
  obtain ⟨e, he, hb, h0⟩ := exists_bijective_of_unique
    (c := fun x y : upperBase.spinGenerators s => discCount (X := baseSphere) upperBase o
      (complexStructurePath upperBase.SymProduct) x.1 y.1)
    (c' := fun x y : upperImage.spinGenerators s => discCount (X := baseSphere) upperImage o'
      (complexStructurePath upperImage.SymProduct) x.1 y.1)
    (fun x y => discCount_eq_zero_of_isPreconnected (X := baseSphere) one_pos hc o _ x.1 y.1)
    (fun x y => discCount_eq_zero_of_isPreconnected (X := baseSphere) one_pos hc' o' _ x.1 y.1)
    (F := fun (x : upperBase.spinGenerators s) (y : upperImage.spinGenerators s) =>
      middleCoefficient τ upperBase.basepoint (fun _ => complexStructure upperBase.SymProduct)
        (Homeomorph.refl upperBase.Surface)
        (Finsupp.single (⟨thetaCorner, hθ⟩, ⟨0, self_mem_Iic⟩) 1) 1 x.1 y.1.1)
    (ε := ε) (by
      unfold middleCoefficient
      refine (finsum_eq_single _ ⟨_, hv'⟩ fun v hne => absurd (Subtype.ext (eq_vCorner ⟨v.2.1,
        (congrArg (fun c => torus (range ∘ c)) hσ).le v.2.2⟩)) hne).trans ?_
      refine (if_pos ((DiagramImageSanity.carries_id_iff _ _).2 (hv y.1))).trans ?_
      refine (one_mul _).trans ((Finsupp.sum_single_index (zero_mul _)).trans
        ((one_mul _).trans ?_))
      exact (hε _).trans (if_pos rfl))
  have : Subsingleton upperBase.Generator :=
    ⟨fun x x' => Subtype.ext ((eq_xCorner x.2).trans (eq_xCorner x'.2).symm)⟩
  have : Subsingleton upperImage.Generator := ⟨fun y y' => Subtype.ext ((hv y).trans (hv y').symm)⟩
  exact ⟨σ, hσ, IsSignedUpperMap.exists_bijective ⟨_, oβ, oγ, _, τ, _, .refl .., htop, ⟨1, hfam⟩,
    Published5.hasRegularTriangles_of_hasTriangleSign
      (FloerTheory.TriangleEdges.tripleData σ.toTripleData one_pos) (i := 0) (j := 1) (l := 2)
      (by decide) (by decide) (by decide) σ₀.isNearlySymmetric.1 σ₀.isNearlySymmetric.1
      σ₀.isNearlySymmetric.1 hfam τ fun x y v ψ u hu =>
      (hsign x y v ψ u hu).imp fun ε h => h.2.1,
    fun x => (DiagramImageSanity.carries_id_iff _ _).2 rfl, ho', he⟩ hb h0 one_pos hc one_pos hc'⟩

end StatementNotions

end
