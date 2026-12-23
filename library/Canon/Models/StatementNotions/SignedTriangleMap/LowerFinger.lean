/-
The signed map of the finger move of the meridian.
-/
import Canon.Models.StatementNotions.SignedTriangleMap.UpperFinger

/-!
# The signed map of the finger move of the meridian

On the standard diagram of genus one of the three-sphere the meridian moves to its finger.  For the
complex structure and suitable systems of orientations the crossing next to the finger is a top
generator, now in the first corner of the triangles, and the one holomorphic triangle gives an
isomorphism of the groups over the integers.  The circles do not separate the torus, so the same
holds for all systems.

## Main results

* `StatementNotions.exists_isSignedLowerMap_finger`: the isomorphism.
-/

open scoped Manifold ContDiff Polynomial Real
open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle
open FloerTheory.CliffordMoves
open FarFloer.ContactIndependence
open StabilisationExample (baseSphere)

noncomputable section

namespace StatementNotions

/-- **Systems of the finger move of the meridian** for which the crossing next to the finger is a
top generator; the holomorphic triangles have signs. -/
theorem exists_systems_lower {σ : TripleData lowerBase} (hσ : σ.third = finger') :
    ∃ (o : lowerBase.Orientations)
      (oα : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
        (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.lower)))
      (oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
        (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.upper)))
      (hθ : lowerThetaCorner ∈ torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.lower))
      (τ : TriangleOrientation oα o oγ (complexStructurePath lowerBase.SymProduct)
        (complexStructurePath lowerBase.SymProduct) (complexStructurePath lowerBase.SymProduct)
        (triangleFamilies (range ∘ σ.third) (range ∘ lowerBase.lower) (range ∘ lowerBase.upper)
          σ.marked σ.nearDiagonal σ.metric (complexStructurePath lowerBase.SymProduct)
          (complexStructurePath lowerBase.SymProduct) (complexStructurePath lowerBase.SymProduct))
        {q | ∃ k, (q, k) ∈ (Finsupp.single ((⟨lowerThetaCorner, hθ⟩ : ↥(torus (range ∘ σ.third) ∩
          torus (range ∘ lowerBase.lower))), (⟨0, self_mem_Iic⟩ : ↥(Iic (0 : ℤ))))
            (1 : ℤ)).support}),
      IsIntegralTopGenerator _ _ lowerBase.basepoint σ.marked oα
        (complexStructurePath lowerBase.SymProduct)
        (Finsupp.single (⟨lowerThetaCorner, hθ⟩, ⟨0, self_mem_Iic⟩) 1) ∧
      IsTriangleFamily (range ∘ σ.third) (range ∘ lowerBase.lower) (range ∘ lowerBase.upper)
        σ.marked σ.nearDiagonal σ.metric (complexStructurePath lowerBase.SymProduct)
        (complexStructurePath lowerBase.SymProduct) (complexStructurePath lowerBase.SymProduct) 1
        (fun _ => complexStructure lowerBase.SymProduct) ∧
      (∀ J ∈ nearlySymmetricFor σ.nearDiagonal σ.metric, Orientation.IsTamedPath
        (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.upper)) J) ∧
      ∀ x y v (ψ : TriangleClass (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.lower))
        (torus (range ∘ lowerBase.upper)) (x : ↥(torus (range ∘ σ.third) ∩
          torus (range ∘ lowerBase.lower))).1 (y : ↥(torus (range ∘ lowerBase.lower) ∩
          torus (range ∘ lowerBase.upper))).1 (v : ↥(torus (range ∘ σ.third) ∩
          torus (range ∘ lowerBase.upper))).1),
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin (lowerBase.genus + 1 - 1) → ℂ)
          (fun _ => complexStructure lowerBase.SymProduct) ψ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            τ.HasTriangleSign (fun _ => complexStructure lowerBase.SymProduct) ψ u ε ∧
              τ.triangleSign (fun _ => complexStructure lowerBase.SymProduct) ψ u = ε := by
  have hd : 0 < lowerBase.genus + 1 - 1 := one_pos
  obtain ⟨Δ, h1, h2, h3⟩ := TriangleStepSanity.exists_multiAnalyticData hd σ
  let N := TriangleStepSanity.tripleDiagram hd σ
  obtain ⟨y, φ, O, P⟩ : ∃ (y : lowerBase.SymProduct) (φ : Bool → WhitneyClass
      (torus (range ∘ N.curve 2)) (torus (range ∘ N.curve 0)) lowerThetaCorner y) (O : _),
      IsBigonPair (range ∘ N.curve 2) (range ∘ N.curve 0) (swap point) (swap fingerPoint) φ O := by
    have h := exists_isBigonPair_finger'
    rw [← hσ] at h
    exact h
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep (φ true)
  have hoff : ∀ q : AngleTorus, (∀ m, q ∉ ⋃ c, range (N.curve m c)) →
      q ∈ FarFloer.Signs.offTriple (range ∘ N.curve 2) (range ∘ N.curve 0) (range ∘ N.curve 1) :=
    fun q h => ⟨fun e => e.elim (h 2) (h 0), fun e => e.elim (h 0) (h 1)⟩
  have hs : ∀ c : Circle → AngleTorus, fingerPoint ∉ range c →
      swap fingerPoint ∉ range (swap ∘ c) :=
    fun c h => by
      rintro ⟨t, ht⟩
      exact h ⟨t, swap.injective ht⟩
  have hw : ∀ m, swap fingerPoint ∉ ⋃ c, range (N.curve m c) := fun m => by
    refine mem_iUnion.not.2 (not_exists.2 fun k => ?_)
    match m with
    | 0 => exact hs _ (fingerPoint_notMem k).2.1
    | 1 => exact hs _ (fingerPoint_notMem k).1
    | 2 => exact (congrArg (fun γ : Fin 1 → Circle → AngleTorus => swap fingerPoint ∉ range (γ k))
        hσ).mpr (hs _ (fingerPoint_notMem k).2.2)
  rw [← h1, ← h2, ← h3]
  obtain ⟨oα, o, oγ, h, hs⟩ := exists_systems_first Δ (i := 2) (j := 0) (l := 1) (by decide)
    (by decide) (by decide) (hoff (swap point) (N.w_notMem 0)) (hoff _ hw) (𝒥bc := {J |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk lowerBase.nearDiagonal lowerBase.metric J})
    (𝒥ac := nearlySymmetricFor Δ.nearDiagonal Δ.metric) (fun _ h => lowerBase.isTamedPath h)
    (fun _ => isTamedPath_of_mem Δ (by decide)) P hu.mem_inter.1 hu.mem_inter.2
  have hJ := complexStructurePath_mem_nearlySymmetricFor Δ 0
  obtain ⟨τ⟩ := h _ hJ _ hJ (complexStructurePath lowerBase.SymProduct) {q | ∃ k, (q, k) ∈
    (Finsupp.single ((⟨lowerThetaCorner, hu.mem_inter.1⟩ : N.Generator 2 0),
      (⟨0, self_mem_Iic⟩ : ↥(Iic (0 : ℤ)))) (1 : ℤ)).support} (by
        rintro q ⟨k, hk⟩ q' ⟨k', hk'⟩
        rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hk hk'
        exact congrArg Prod.fst (hk.trans hk'.symm))
  have htop : ∀ γ : Fin 1 → Circle → AngleTorus, γ = finger' →
      ∀ h : lowerThetaCorner ∈ torus (range ∘ γ) ∩ torus (range ∘ lowerCircle),
        IsTopGenerator (range ∘ γ) (range ∘ lowerCircle) (swap point)
          (complexStructurePath (SymmetricProductSpace AngleTorus 1))
          (Finsupp.single (⟨_, h⟩, ⟨0, self_mem_Iic⟩) 1) := by
    rintro _ rfl h
    exact isTopGenerator_finger' h
  have hfam := isTriangleFamily_complexStructure Δ 2 0 1
  have hreg := isRegular_complexStructurePath (Δ := Δ) (i := 2) (j := 0) (by
    rw [show N.curve 2 = finger' from hσ]
    exact isTransverseStripFamily_finger.2)
  exact ⟨o, oα, oγ, hu.mem_inter.1, τ,
    P.isIntegralTopGenerator hreg hu.mem_inter.1 hu.mem_inter.2 hs (htop _ hσ hu.mem_inter.1),
    hfam, fun _ => isTamedPath_of_mem Δ (i := 2) (j := 1) (by decide),
    fun x y v ψ u hu => exists_hasTriangleSign_finger' hσ Δ hJ hJ hJ hfam τ ⟨1, hfam⟩ hu⟩

/-- The finger of the meridian, the meridian and the longitude have one holomorphic triangle. -/
theorem eq_of_holomorphic_lower {γ : Fin 1 → Circle → AngleTorus} (hγ : γ = finger')
    {x y v : SymmetricProductSpace AngleTorus 1}
    (hy : y ∈ torus (range ∘ lowerCircle) ∩ torus (range ∘ upperCircle))
    (hv : v ∈ torus (range ∘ γ) ∩ torus (range ∘ upperCircle))
    {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (h : IsWhitneyTriangle (torus (range ∘ γ)) (torus (range ∘ lowerCircle))
      (torus (range ∘ upperCircle)) x y v u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI u)
    (h' : IsWhitneyTriangle (torus (range ∘ γ)) (torus (range ∘ lowerCircle))
      (torus (range ∘ upperCircle)) x y v u')
    (hu' : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI u') : u = u' := by
  subst hγ
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, -⟩ := exists_planeRegion
  refine ContinuousMap.ext fun z =>
    ((exists_eq_exchanged hy hv (ψ := Quot.mk _ ⟨u, h⟩) ⟨h, rfl, hu.1, hu.2⟩).2 hR v0 v1 v2 z).trans
    ((exists_eq_exchanged hy hv (ψ := Quot.mk _ ⟨u', h'⟩) ⟨h', rfl, hu'.1, hu'.2⟩).2 hR v0 v1 v2
      z).symm

/-- **The finger move of the meridian** has a signed map for all systems of orientations, an
isomorphism of groups that are not zero. -/
theorem exists_isSignedLowerMap_finger (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ σ : LowerTriangleStep (X := baseSphere) .hat s lowerBase
        (complexStructurePath lowerBase.SymProduct) lowerImage
        (complexStructurePath lowerImage.SymProduct),
      σ.third = finger' ∧ ∀ (o : lowerBase.Orientations) (o' : lowerImage.Orientations),
        ∃ e : lowerBase.integralHomology o (complexStructurePath lowerBase.SymProduct) .hat
            (lowerBase.spinGenerators s) →ₗ[ℤ[X]]
          lowerImage.integralHomology o' (complexStructurePath lowerImage.SymProduct) .hat
            (lowerImage.spinGenerators s),
          IsSignedLowerMap σ o o' e ∧ Function.Bijective e ∧ e ≠ 0 := by
  obtain ⟨-, σ₀, -, x, y, hσ, -⟩ := TriangleStepSanity.exists_fingerStep' .hat s
  obtain ⟨o, oα, oγ, hθ, τ, htop, hfam, htame, hsign⟩ := exists_systems_lower hσ
  let σ : LowerTriangleStep (X := baseSphere) .hat s lowerBase
      (complexStructurePath lowerBase.SymProduct) lowerImage
      (complexStructurePath lowerImage.SymProduct) :=
    { toTripleData := σ₀.toTripleData
      surfaceEquiv := Homeomorph.refl _
      holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
      bodies_eq := ⟨rfl, rfl⟩
      inclusion_eq := ⟨rfl, rfl⟩
      lower_eq := by
        rw [hσ]
        exact ranges_lowerImage.1
      upper_eq := ranges_lowerImage.2
      isEquivalent := σ₀.isEquivalent
      isAdmissible := σ₀.isAdmissible
      output := complexStructurePath lowerBase.SymProduct
      intertwines := DiagramImageSanity.intertwinesPaths_id _
      isNearlySymmetric := ⟨σ₀.isNearlySymmetric.1, σ₀.isNearlySymmetric.1⟩ }
  have hlow : range ∘ finger' = range ∘ lowerImage.lower := eq_of_range_eq ranges_lowerImage.1
  have hup : range ∘ upperCircle = range ∘ lowerImage.upper := eq_of_range_eq ranges_lowerImage.2
  obtain ⟨o', ho'⟩ := exists_isImageOrientation_id (D := lowerImage) one_pos
    (Tα := torus (range ∘ σ₀.third)) (Tβ := torus (range ∘ lowerBase.upper))
    (congrArg torus ((congrArg (range ∘ ·) hσ).trans hlow)) (congrArg torus hup)
    σ₀.isNearlySymmetric.1 oγ
  have hv : ∀ y : lowerImage.Generator, y.1 = lowerVCorner := fun y =>
    eq_lowerVCorner ⟨(congrArg torus hlow).ge y.2.1, (congrArg torus hup).ge y.2.2⟩
  let : Unique (lowerBase.spinGenerators s) :=
    ⟨⟨x⟩, fun x' => Subtype.ext (Subtype.ext ((eq_xCorner x'.1.2).trans (eq_xCorner x.1.2).symm))⟩
  let : Unique (lowerImage.spinGenerators s) :=
    ⟨⟨y⟩, fun y' => Subtype.ext (Subtype.ext ((hv y'.1).trans (hv y.1).symm))⟩
  have hoff : ∀ a b : Fin 1 → Circle → AngleTorus, offCurves (range ∘ a) (range ∘ b) =
      univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet b) := fun _ _ => compl_eq_univ_sdiff _
  have hc : IsPreconnected (offCurves (range ∘ lowerBase.lower) (range ∘ lowerBase.upper)) :=
    (hoff lowerCircle upperCircle).symm ▸ isPreconnected_compl_standard
  have hc' : IsPreconnected (offCurves (range ∘ lowerImage.lower) (range ∘ lowerImage.upper)) := by
    rw [← hlow, ← hup]
    exact (congrArg IsPreconnected (hoff finger' upperCircle)).mpr isPreconnected_compl_finger'
  have hv' : lowerVCorner ∈ torus (range ∘ σ₀.third) ∩ torus (range ∘ lowerBase.upper) := by
    have := y.1.2
    rw [hv, ← hlow, ← hup, ← hσ] at this
    exact this
  have hx : x.1.1 = xCorner := eq_xCorner x.1.2
  have h1 : triangleLevelCount (range ∘ σ₀.third) (range ∘ lowerBase.lower)
      (range ∘ lowerBase.upper) lowerBase.basepoint (fun _ => complexStructure lowerBase.SymProduct)
      lowerThetaCorner x.1.1 lowerVCorner 0 = 1 := by
    rw [hσ, hx]
    exact (triangleLevelCount_lowerFinger 0).trans (if_pos rfl)
  obtain ⟨ε, hε⟩ := exists_levelCount_eq τ (z := lowerBase.basepoint)
    (K := fun _ => complexStructure lowerBase.SymProduct) (x := ⟨_, hθ⟩) (y := x.1) (v := ⟨_, hv'⟩)
    h1 (fun _ _ u ⟨h, _, hs, he⟩ u' ⟨h', _, hs', he'⟩ =>
      eq_of_holomorphic_lower hσ x.1.2 hv' h ⟨hs, he⟩ h' ⟨hs', he'⟩)
    fun ψ u hu => by
      obtain ⟨ε, hε, -, h⟩ := hsign _ _ _ ψ u hu
      rwa [← h] at hε
  obtain ⟨e, he, hb, h0⟩ := exists_bijective_of_unique
    (c := fun x y : lowerBase.spinGenerators s => discCount (X := baseSphere) lowerBase o
      (complexStructurePath lowerBase.SymProduct) x.1 y.1)
    (c' := fun x y : lowerImage.spinGenerators s => discCount (X := baseSphere) lowerImage o'
      (complexStructurePath lowerImage.SymProduct) x.1 y.1)
    (fun x y => discCount_eq_zero_of_isPreconnected (X := baseSphere) one_pos hc o _ x.1 y.1)
    (fun x y => discCount_eq_zero_of_isPreconnected (X := baseSphere) one_pos hc' o' _ x.1 y.1)
    (F := fun (x : lowerBase.spinGenerators s) (y : lowerImage.spinGenerators s) =>
      firstCoefficient τ lowerBase.basepoint (fun _ => complexStructure lowerBase.SymProduct)
        (Homeomorph.refl lowerBase.Surface)
        (Finsupp.single (⟨lowerThetaCorner, hθ⟩, ⟨0, self_mem_Iic⟩) 1) 1 x.1 y.1.1)
    (ε := ε) (by
      unfold firstCoefficient
      refine (finsum_eq_single _ ⟨_, hv'⟩ fun v hne => absurd (Subtype.ext (eq_lowerVCorner
        ⟨(congrArg (fun c => torus (range ∘ c)) hσ).le v.2.1, v.2.2⟩)) hne).trans ?_
      refine (if_pos ((DiagramImageSanity.carries_id_iff _ _).2 (hv y.1))).trans ?_
      refine (one_mul _).trans ((Finsupp.sum_single_index (zero_mul _)).trans
        ((one_mul _).trans ?_))
      exact (hε _).trans (if_pos rfl))
  have : Subsingleton lowerBase.Generator :=
    ⟨fun x x' => Subtype.ext ((eq_xCorner x.2).trans (eq_xCorner x'.2).symm)⟩
  have : Subsingleton lowerImage.Generator := ⟨fun y y' => Subtype.ext ((hv y).trans (hv y').symm)⟩
  exact ⟨σ, hσ, IsSignedLowerMap.exists_bijective ⟨_, oα, oγ, _, τ, _, .refl .., htop, ⟨1, hfam⟩,
    Published5.hasRegularTriangles_of_hasTriangleSign
      (FloerTheory.TriangleEdges.tripleData σ.toTripleData one_pos) (i := 2) (j := 0) (l := 1)
      (by decide) (by decide) (by decide) σ₀.isNearlySymmetric.1 σ₀.isNearlySymmetric.1
      σ₀.isNearlySymmetric.1 hfam τ fun x y v ψ u hu =>
      (hsign x y v ψ u hu).imp fun ε h => h.2.1,
    fun x => (DiagramImageSanity.carries_id_iff _ _).2 rfl, ho', he⟩ hb h0 one_pos hc one_pos hc'⟩

end StatementNotions

end
