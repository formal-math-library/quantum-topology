/-
Framed links inside a marked 3-manifold as `N`-links, and the skein triple of the upright curl.
-/
import Canon.Skein.NLink
import Canon.Skein.TangleRelations
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.RibbonGrid

/-!
# A crossing of an `N`-link and its two smoothings

Let `(M, N)` be a marked 3-manifold.  A smooth injective orientation-preserving map into `M`
carries the framed links of its source to `N`-links without arcs
(`Skein.NLink.exists_carrier_eq_image`).  Around every interior point of `M` there is such a map
defined on the thickened plane (`Skein.MarkedThreeManifold.exists_thickenedPlane`), and the
images under such a map of the upright curl of the thickened plane and of its two smoothings are
three `N`-links which differ by the standard crossing of two vertical ribbons and its two
smoothings inside an oriented coordinate ball (`Skein.NLink.curl_triple`,
`Skein.NLink.exists_curl_triple`).  The pictures are written with the bands and the ball, so
that the statements can be used beneath the file which names such triples.
-/

open scoped Manifold ContDiff
open Set Function

namespace Skein

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {N : Set M}

/-- The image of a framed link under a smooth injective orientation-preserving map into a marked
3-manifold is an `N`-link: all its components are closed. -/
theorem NLink.exists_carrier_eq_image (S : MarkedThreeManifold M N) {E₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [IsManifold I₀ ∞ M₀] {o₀ : Manifold.Orientation I₀ M₀} {j : M₀ → M}
    (hj : ContMDiff I₀ (𝓡∂ 3) ∞ j) (hinj : Injective j) (ho : o₀.Preserves S.orientation j)
    (K : FramedLink I₀ M₀) : ∃ L : NLink S, L.carrier = j '' (K : Set M₀) := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  have hK' : (K : Set M₀) = bandSet b := hK
  refine ⟨⟨_, n, 0, fun i p => j (b i p), Fin.elim0,
    ⟨HalfPlaneBand.isBandSystem_elim0_right (hb.comp_of_preserves hj hinj ho),
      fun i => i.elim0⟩, ?_⟩, rfl⟩
  rw [HalfPlaneBand.bandSystemSet_elim0_right, hK']
  exact (bandSet_comp j b).symm

/-- Around every interior point of a marked 3-manifold there is a copy of the thickened plane: a
smooth injective orientation-preserving map of the thickened plane into the manifold. -/
theorem MarkedThreeManifold.exists_thickenedPlane (S : MarkedThreeManifold M N) {x : M}
    (hx : (𝓡∂ 3).IsInteriorPoint x) :
    ∃ j : EuclideanSpace ℝ (Fin 2) × ℝ → M, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ j ∧
      Injective j ∧
      (thickenedOrientation (Manifold.Orientation.euclidean 2)).Preserves S.orientation j := by
  obtain ⟨φ₀, hsm, hinj₀, hpres, -, -⟩ :=
    exists_contMDiff_injective_preserves S.orientation (by simp) hx Filter.univ_mem
  exact ⟨fun p => φ₀ (joinEuclidean p), hsm.comp contMDiff_joinEuclidean,
    hinj₀.comp injective_joinEuclidean,
    fun p => (hpres _).comp (preserves_joinEuclidean p) (hsm.mdifferentiable (by simp) _)
      (contMDiff_joinEuclidean.mdifferentiable (by simp) _)⟩

/-- **The upright curl and its two smoothings.**  Let `j` be a smooth injective
orientation-preserving map of the thickened plane into a marked 3-manifold, and let `L`, `LA`,
`LB` be `N`-links which are the images under `j` of the upright curl of the thickened plane, of
its `0`-smoothing and of its `∞`-smoothing.  Then there is an oriented coordinate ball `φ` such
that: inside the ball `L` is the standard crossing of two vertical ribbons, which are lengthwise
pieces of a band of `L`, and `LA`, `LB` are its `A`-smoothing and its `B`-smoothing; outside the
ball the three `N`-links coincide; and `L` does not meet the marking. -/
theorem NLink.curl_triple (S : MarkedThreeManifold M N)
    {j : EuclideanSpace ℝ (Fin 2) × ℝ → M} (hj : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ j)
    (hinj : Injective j)
    (ho : (thickenedOrientation (Manifold.Orientation.euclidean 2)).Preserves S.orientation j)
    {L LA LB : NLink S}
    (hL : L.carrier = j '' (RibbonCurl.curlLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ)))
    (hLA : LA.carrier = j '' (RibbonCurl.zeroLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ)))
    (hLB : LB.carrier = j '' (RibbonCurl.inftyLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ))) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall S.orientation φ ∧
      (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M),
        IsNLinkParam S c a ∧ L.carrier = bandSystemSet c a ∧
        (IsCrossStrip c φ overRibbon ∨ IsArcCrossStrip a φ overRibbon) ∧
        (IsCrossStrip c φ underRibbon ∨ IsArcCrossStrip a φ underRibbon)) ∧
      L.carrier ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) ∧
      LA.carrier ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall) ∧
      LB.carrier ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall) ∧
      L.carrier \ φ '' standardBall = LA.carrier \ φ '' standardBall ∧
      L.carrier \ φ '' standardBall = LB.carrier \ φ '' standardBall ∧ L.carrier ∩ N = ∅ := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hpar, hLc, hover, hunder⟩, e1, e2, e3, e4, e5, -, -⟩ :=
    RibbonCurl.curl_triple (∅ : Set (EuclideanSpace ℝ (Fin 2))) Unit
  have hm : m = 0 := by
    by_contra hm
    exact (hpar.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ 0 (by simp) 0 (by simp)).1
  subst hm
  have hball : ∀ B : Set (EuclideanSpace ℝ (Fin 3)), (fun q => j (φ q)) '' B = j '' (φ '' B) :=
    fun B => (image_image j φ B).symm
  have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ →
        IsCrossStrip (fun i p => j (c i p)) (fun q => j (φ q)) σ := by
    rintro σ (⟨i, t₀, k, e, hk, he, hst⟩ | ⟨i, -⟩)
    · exact ⟨i, t₀, k, e, hk, he, fun t ht s hs => congrArg j (hst t ht s hs)⟩
    · exact i.elim0
  refine ⟨fun q => j (φ q), hφ.comp hj hinj ho,
    ⟨n, 0, fun i p => j (c i p), Fin.elim0,
      ⟨HalfPlaneBand.isBandSystem_elim0_right (hpar.1.1.comp_of_preserves hj hinj ho),
        fun i => i.elim0⟩, ?_, Or.inl (hstrip _ hover), Or.inl (hstrip _ hunder)⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [HalfPlaneBand.bandSystemSet_elim0_right, hL, bandSet_comp j c]
    exact congrArg (image j) (hLc.trans (bandSystemSet_fin_zero_right c a))
  · rw [hL, hball, hball, ← image_inter hinj]
    exact congrArg (image j) e1
  · rw [hLA, hball, hball, ← image_inter hinj]
    exact congrArg (image j) e2
  · rw [hLB, hball, hball, ← image_inter hinj]
    exact congrArg (image j) e3
  · rw [hL, hLA, hball, ← image_sdiff hinj, ← image_sdiff hinj]
    exact congrArg (image j) e4
  · rw [hL, hLB, hball, ← image_sdiff hinj, ← image_sdiff hinj]
    exact congrArg (image j) e5
  · rw [hL, ← disjoint_iff_inter_eq_empty, Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ hN
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (isInteriorPoint_of_preserves hj ho BoundarylessManifold.isInteriorPoint)
      (S.subset_boundary hN)

/-- **A crossing and its two smoothings.**  Around every interior point of a marked 3-manifold
there are an oriented coordinate ball `φ` and three `N`-links `L`, `LA`, `LB` such that: inside
the ball `L` is the standard crossing of two vertical ribbons, which are lengthwise pieces of a
band of `L`, and `LA`, `LB` are its `A`-smoothing and its `B`-smoothing; outside the ball the
three `N`-links coincide; and `L` does not meet the marking.  They are the images of the upright
curl of the thickened plane and of its two smoothings. -/
theorem NLink.exists_curl_triple (S : MarkedThreeManifold M N) {x : M}
    (hx : (𝓡∂ 3).IsInteriorPoint x) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (L LA LB : NLink S), IsOrientedBall S.orientation φ ∧
      (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M),
        IsNLinkParam S c a ∧ L.carrier = bandSystemSet c a ∧
        (IsCrossStrip c φ overRibbon ∨ IsArcCrossStrip a φ overRibbon) ∧
        (IsCrossStrip c φ underRibbon ∨ IsArcCrossStrip a φ underRibbon)) ∧
      L.carrier ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) ∧
      LA.carrier ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall) ∧
      LB.carrier ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall) ∧
      L.carrier \ φ '' standardBall = LA.carrier \ φ '' standardBall ∧
      L.carrier \ φ '' standardBall = LB.carrier \ φ '' standardBall ∧ L.carrier ∩ N = ∅ := by
  obtain ⟨j, hj, hinj, ho⟩ := S.exists_thickenedPlane hx
  obtain ⟨L, hL⟩ := NLink.exists_carrier_eq_image S hj hinj ho RibbonCurl.curlLink
  obtain ⟨LA, hLA⟩ := NLink.exists_carrier_eq_image S hj hinj ho RibbonCurl.zeroLink
  obtain ⟨LB, hLB⟩ := NLink.exists_carrier_eq_image S hj hinj ho RibbonCurl.inftyLink
  obtain ⟨φ, h⟩ := NLink.curl_triple S hj hinj ho hL hLA hLB
  exact ⟨φ, L, LA, LB, h⟩

end Skein
