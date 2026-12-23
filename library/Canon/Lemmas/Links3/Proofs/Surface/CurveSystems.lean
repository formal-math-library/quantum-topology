import Canon.CyclicExpansion.Proofs.Existence.ColourRule
import Canon.Lemmas.Links3.Proofs.Surface.MaximalCutSystem
import Canon.Lemmas.Links3.Proofs.Surface.SmoothCurve
import Canon.Lemmas.WRT.BracketTools
import Canon.Published3.Surface.CurveSystem
import Canon.Published3.WRT.KirbyBracket

/-!
# Systems of smooth curves, their regions and their colourings

The systems of parametrised smooth curves on a surface have as their sets of points the curve
systems whose curves are smoothly embedded circles.  Their regions are the complementary regions,
and their colourings the height functions.  The quantum dimension of a colour is the value of the
bracket of the coloured unknot.

## Main results

* `Published3.Links.CurveSystems.exists_support_eq_iff`,
  `Published3.Links.CurveSystems.isCurveSystem_support`: the systems.
* `Published3.Links.CurveSystems.regions_eq`: the regions.
* `Published3.Links.CurveSystems.isColouring_iff`: the colourings.
* `Published3.Links.CurveSystems.quantumDim_eq`: the quantum dimensions.
-/

open Set Filter Topology
open scoped Manifold ContDiff LaurentPolynomial

namespace Published3.Links.CurveSystems

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- **Curve systems agree**: the sets of points of the systems of parametrised curves are the curve
systems whose curves are smoothly embedded circles. -/
theorem exists_support_eq_iff [IsManifold (𝓡 2) ∞ X] [T2Space X] (C : Set X) :
    (∃ D : Canon.CurveSystem X, D.support = C) ↔ ∃ (n : ℕ) (c : Fin n → Set X),
      (∀ i, ∃ γ : Circle → X, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ ∧ range γ = c i) ∧
        Pairwise (Function.onFun Disjoint c) ∧ C = ⋃ i, c i := by
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨D.numCurves, fun i => (D.curve i).range, fun i =>
      ⟨_, isSmoothEmbedding_circleOfCurve _, range_circleOfCurve _⟩, D.disjoint, rfl⟩
  · rintro ⟨n, c, hc, hd, rfl⟩
    choose γ hγ hr using hc
    have h : ∀ i, (Canon.SimpleClosedCurve.ofCircle (γ i) (hγ i)).range = c i := fun i => by
      rw [← range_circleOfCurve, circleOfCurve_ofCircle, hr]
    refine ⟨⟨n, fun i => Canon.SimpleClosedCurve.ofCircle (γ i) (hγ i), fun i j hij => ?_⟩,
      iUnion_congr h⟩
    show Disjoint _ _
    rw [h, h]
    exact hd hij

/-- The points of a system of parametrised curves are a curve system. -/
theorem isCurveSystem_support [T2Space X] (C : Canon.CurveSystem X) : IsCurveSystem C.support :=
  ⟨C.numCurves, fun i => (C.curve i).range, fun _ => SmoothDiagram.isSimpleClosedCurve_range _,
    C.disjoint, rfl⟩

/-- **The regions agree.** -/
theorem regions_eq (C : Canon.CurveSystem X) : C.regions = complementaryRegions C.support :=
  rfl

/-- The points of a system of curves form a closed set. -/
theorem isClosed_support [T2Space X] (C : Canon.CurveSystem X) : IsClosed C.support :=
  isClosed_iUnion_of_finite fun i => by
    obtain ⟨γ, hγ, h⟩ := SmoothDiagram.isSimpleClosedCurve_range (C.curve i)
    rw [← h]
    exact (isCompact_range hγ.continuous).isClosed

/-- A filter of integers is the principal filter of two neighbours when it contains them and meets
both. -/
theorem eq_principal_pair_iff (F : Filter ℤ) (a : ℤ) :
    F = 𝓟 {a, a + 1} ↔ (∀ᶠ n in F, n = a ∨ n = a + 1) ∧ (∃ᶠ n in F, n = a) ∧
      ∃ᶠ n in F, n = a + 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h, h1, h2⟩
    refine le_antisymm (le_principal_iff.2 h) fun s hs => mem_principal.2 ?_
    rintro n (rfl | rfl)
    · by_contra hn
      exact h1 (mem_of_superset hs fun m hm e => hn (e ▸ hm))
    · by_contra hn
      exact h2 (mem_of_superset hs fun m hm e => hn (e ▸ hm))

/-- **The colourings are the height functions.** -/
theorem isColouring_iff [T2Space X] (C : Canon.CurveSystem X) (σ : X → ℤ) :
    C.IsColouring σ ↔ IsHeightFunction C.support fun x => σ x := by
  have hopen := (isClosed_support C).isOpen_compl
  have h1 : IsLocallyConstant (fun x : ↥C.supportᶜ => σ x) ↔
      ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x := by
    rw [IsLocallyConstant.iff_eventually_eq]
    refine ⟨fun h x hx => ?_, fun h x => ?_⟩
    · have := h ⟨x, hx⟩
      rwa [← eventually_map (m := Subtype.val) (P := fun y => σ y = σ x), map_nhds_subtype_val,
        hopen.nhdsWithin_eq hx] at this
    · exact continuous_subtype_val.continuousAt.eventually (h x x.2)
  have h2 : ∀ x, Filter.map (fun y : ↥C.supportᶜ => σ y) (comap Subtype.val (𝓝 x)) =
      Filter.map σ (𝓝[C.supportᶜ] x) := fun x => by
    rw [← Function.comp_def σ, ← Filter.map_map, Filter.map_comap, Subtype.range_coe]
    rfl
  have h3 : IsHeightFunction C.support (fun x => σ x) ↔
      (∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x) ∧ ∀ x ∈ C.support, ∃ a : ℤ,
        (∀ᶠ y in 𝓝[C.supportᶜ] x, σ y = a ∨ σ y = a + 1) ∧
          (∃ᶠ y in 𝓝[C.supportᶜ] x, σ y = a) ∧ ∃ᶠ y in 𝓝[C.supportᶜ] x, σ y = a + 1 := by
    refine and_congr h1 (forall₂_congr fun x _ => exists_congr fun a => ?_)
    rw [h2, eq_principal_pair_iff, eventually_map, frequently_map, frequently_map]
  rw [h3]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **The quantum dimension** of the colour `i + 1` is the bracket of the unknot coloured by the
`i`-th Chebyshev polynomial, evaluated at the unit `A`. -/
theorem quantumDim_eq (A : ℂˣ) (i : ℕ) :
    Canon.quantumDim A (i + 1) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A (WRT.colouredUnknot i) := by
  have h : LinkPoly.roundCircle.numCrossings = 0 := rfl
  rw [WRT.colouredUnknot, LinkPoly.eval₂_multiBracket,
    LinkPoly.multiBracketAt_of_numCrossings_eq_zero _ _ h, Finset.prod_const, Finset.card_univ,
    Diagram.PD.card_component_of_numCrossings_eq_zero _ h, Polynomial.Chebyshev.map_S,
    Canon.quantumDim, add_sub_cancel_right, neg_add']
  exact (pow_one _).symm

end Published3.Links.CurveSystems
