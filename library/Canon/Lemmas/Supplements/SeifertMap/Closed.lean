/-
Seifert maps in closed oriented 3-manifolds.
-/
import Canon.Lemmas.Supplements.SeifertMap.CircleMap
import Canon.Lemmas.Supplements.SeifertMap.StraightTube
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.TubeFlip
import Canon.Manifold3.OrientedSurgery

/-!
# Seifert maps in closed oriented 3-manifolds

Every Seifert surface of a knot in a closed oriented 3-manifold is the fibre over `1` of a smooth
map of the complement of the knot to the unit circle that is regular there and, in a positive tube
of radius `2`, a collapse of the angle of the disc coordinate.  This extends
`GaugeAnalysis.exists_seifertMap` from the 3-sphere, and the surface is given.

## Main results

* `Supplements.SeifertMap.exists_seifertMap`: the map.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold ComplexConjugate

noncomputable section

namespace Supplements.SeifertMap

open GaugeAnalysis (collapse)

/-- The differential of a complex function whose parts have independent differentials is onto. -/
theorem surjective_mfderiv {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {A : M → ℂ} {x : M}
    (hA : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) A x)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (A y).im) x ≠ 0) {a : TangentSpace (𝓡 3) x}
    (ha : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (A y).im) x a = 0)
    (ha' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (A y).re) x a ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) A x) := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) A x
  have him : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (A y).im) x = Complex.imCLM ∘L D :=
    ((Complex.imCLM.hasMFDerivAt (x := A x)).comp x hA.hasMFDerivAt).mfderiv
  have hre : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (A y).re) x = Complex.reCLM ∘L D :=
    ((Complex.reCLM.hasMFDerivAt (x := A x)).comp x hA.hasMFDerivAt).mfderiv
  rw [him] at hd ha
  rw [hre] at ha'
  obtain ⟨a, h1, h2⟩ : ∃ a, (D a).im = 0 ∧ (D a).re ≠ 0 := ⟨a, ha, ha'⟩
  obtain ⟨b, hb⟩ : ∃ b, (D b).im ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  intro z
  refine ⟨((z.re - z.im / (D b).im * (D b).re) / (D a).re) • a + (z.im / (D b).im) • b, ?_⟩
  change D _ = z
  rw [map_add, map_smul, map_smul]
  apply Complex.ext
  · simp
    field_simp
    ring
  · simp [h1]
    field_simp

/-- **Seifert maps**: for a Seifert surface of a knot in a closed oriented 3-manifold there are a
positive tube of the knot and a smooth map of its complement to the circle with the surface as
regular fibre over `1`, equal to a collapse of the angle in the tube of radius `2`. -/
theorem exists_seifertMap {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [T2Space M] (o : Manifold.Orientation (𝓡 3) M) {K : Knot.Link (𝓡 3) M 1} {F : Set M}
    (hF : Knot.IsSeifertSurface K F) :
    ∃ (T : Knot.Tube K) (δ : ℝ) (θ : M → ℂ), T.PreservesOrientation o ∧
      0 < δ ∧ δ ≤ 1 ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ ∧
      (∀ y ∉ K.carrier, ‖θ y‖ = 1) ∧ (∀ y ∉ K.carrier, θ y = 1 ↔ y ∈ F) ∧
      (∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) ∧
      ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = collapse δ (w / ‖w‖) := by
  have hKF : ∀ t, K 0 t ∈ K.carrier := fun t => mem_iUnion.2 ⟨0, t, rfl⟩
  obtain ⟨u, v, hu, hv, huv, hK, hN⟩ := exists_normalFunction o hF
  obtain ⟨N, hN, hFN, hNF⟩ := eventually_nhdsSet_iff_exists.1 hN
  let L := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => L (v x, u x) :=
    L.contMDiff.comp (hv.prodMk_space hu)
  obtain ⟨T, ε, hε, hTN, hT⟩ := exists_tube_of_normalFunction o K hA
    (fun t => by
      obtain ⟨h1, -, h2, -⟩ := huv _ (hF.carrier_subset (hKF t))
      exact Complex.ext (h2.2 (hKF t)) h1)
    (fun t => by
      obtain ⟨a, ha, ha'⟩ := hK _ (hKF t)
      exact surjective_mfderiv (hA.mdifferentiableAt (by simp))
        (huv _ (hF.carrier_subset (hKF t))).2.2.2 ha ha') hN
    (hF.carrier_subset.trans hFN)
  have hT' : ∀ t w, ∃ c : ℝ, 0 < c ∧ v (T 0 (t, w)) = c * w.re ∧ u (T 0 (t, w)) = c * w.im :=
    fun t w => ⟨ε / √(1 + ‖w‖ ^ 2), by positivity,
      (congrArg Complex.re (hT t w)).trans (Complex.re_ofReal_mul _ _),
      (congrArg Complex.im (hT t w)).trans (Complex.im_ofReal_mul _ _)⟩
  rcases T.preserves_or_preserves_neg 0 o Manifold3.stdOrientationRealComplex with ho | ho
  · obtain ⟨δ, θ, h⟩ := exists_circleMap hF.isCompact hu hv huv hN hFN hNF T hTN hT'
    exact ⟨T, δ, θ, fun i => by rwa [Subsingleton.elim i 0], h⟩
  · obtain ⟨δ, θ, h⟩ := exists_circleMap (u := -u) hF.isCompact hu.neg hv
      (fun x hx => by
        obtain ⟨h1, h2, h3, h4⟩ := huv x hx
        rw [mfderiv_neg]
        exact ⟨neg_eq_zero.2 h1, h2, h3, neg_ne_zero.2 h4⟩) hN hFN
      (fun x hx h => hNF x hx (neg_eq_zero.1 h)) T.conj (fun p => hTN _) fun t w => by
        obtain ⟨c, hc, h1, h2⟩ := hT' t (conj w)
        refine ⟨c, hc, ?_, ?_⟩
        · rw [Knot.Tube.conj_apply, h1, Complex.conj_re]
        · rw [Knot.Tube.conj_apply, Pi.neg_apply, h2, Complex.conj_im, mul_neg, neg_neg]
    exact ⟨T.conj, δ, θ, fun i => by
      rw [Subsingleton.elim i 0]
      exact T.preserves_comp_discConj 0 ho, h⟩

end Supplements.SeifertMap
