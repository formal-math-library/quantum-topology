/-
The square of the first Chern class of a `Spin^c` structure is one number.
-/
import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.Invariance
import Canon.Lemmas.NegativeDefiniteFilling.CupSquare
import Canon.Lemmas.NegativeDefiniteFilling.RelativeRestriction

/-!
# The square of the first Chern class

For a compact oriented four-manifold in which rational classes have unique relative lifts, each
`Spin^c` structure has exactly one `c₁²`; for a negative definite one it is not positive.

## Main results

* `FloerAnalysis.existsUnique_isChernSquare`.
* `FloerAnalysis.existsUnique_isChernSquare_of_isBoundary`.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 4) X}

omit [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] in
/-- Every integral class has exactly one rational image. -/
theorem existsUnique_isRationalImage (c : relativeCohomology ℤ X ℤ (∅ : Set X) 2) :
    ∃! c', IsRationalImage c c' := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hψ : (fun σ => (φ.1 σ : ℚ)) ∈ relativeCocycles ℚ X ℚ (∅ : Set X) 2 := by
    refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim,
      mem_singularCocycles_iff.2 (funext fun σ => ?_)⟩
    have h := congrFun (mem_singularCocycles_iff.1 φ.2.2) σ
    simp only [singularCoboundary_apply_eq_sum, Pi.zero_apply] at h ⊢
    rw [← Int.cast_zero (R := ℚ), ← h]
    simp
  refine ⟨Submodule.Quotient.mk ⟨_, hψ⟩, ⟨φ, ⟨_, hψ⟩, fun σ => rfl, rfl, rfl⟩, ?_⟩
  rintro c' ⟨φ', ψ', hcast, hclass, rfl⟩
  obtain ⟨χ, -, hχ⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_mk_iff φ' φ).1 hclass)
  refine (relativeCohomology.mk_eq_mk_iff _ _).2 (mem_relativeCoboundaries_succ_iff.2
    ⟨fun σ => (χ σ : ℚ),
      mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim,
      funext fun σ => ?_⟩)
  rw [Pi.sub_apply, hcast σ]
  show _ = (φ'.1 σ : ℚ) - (φ.1 σ : ℚ)
  rw [← Int.cast_sub, ← Pi.sub_apply, ← congrFun hχ σ, singularCoboundary_apply_eq_sum,
    singularCoboundary_apply_eq_sum]
  simp

omit [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] in
/-- Pulling back commutes with taking rational images. -/
theorem IsRationalImage.map {Z : Type} [TopologicalSpace Z]
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} {c' : relativeCohomology ℚ X ℚ (∅ : Set X) 2}
    (h : IsRationalImage c c') (g : C(Z, X)) :
    IsRationalImage (relativeCohomology.map ℤ ℤ 2 g (mapsTo_empty _ _) c)
      (relativeCohomology.map ℚ ℚ 2 g (mapsTo_empty _ _) c') := by
  obtain ⟨φ, ψ, hcast, rfl, rfl⟩ := h
  exact ⟨relativeCocycleMap ℤ ℤ 2 g (mapsTo_empty _ _) φ,
    relativeCocycleMap ℚ ℚ 2 g (mapsTo_empty _ _) ψ, fun _ => hcast _, rfl, rfl⟩

/-- **`c₁(s)²` is one number** when relative lifts are unique. -/
theorem existsUnique_isChernSquare
    (hb : IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2)
    {z : singularChain X (2 + 2)} (hz : Manifold.IsFundamentalCycle oX z)
    (s : SpinCStructure oX) : ∃! q, IsChernSquare oX s q := by
  obtain ⟨S, rfl⟩ : ∃ S : AlmostComplexPair oX, S.spinC = s := Quot.exists_rep s
  obtain ⟨c, hc, huc⟩ := S.existsUnique_isChernClass
  obtain ⟨d, hd, hud⟩ := existsUnique_isRationalImage c
  obtain ⟨q, hq, huq⟩ := existsUnique_isCupSquare hb hz d
  refine ⟨q, ⟨S, c, d, rfl, hc, hd, hq⟩,
    fun q' ⟨S', c', d', hS', hc', hd', hq'⟩ => huq q' ?_⟩
  rw [huc c' ((AlmostComplexPair.isChernClass_iff_of_spinC_eq hS' c').1 hc')] at hd'
  rwa [hud d' hd'] at hq'

/-- The square of a Chern class of a negative definite four-manifold is not positive. -/
theorem IsChernSquare.nonpos (hX : IsNegativeDefinite oX) {s : SpinCStructure oX} {q : ℚ}
    (h : IsChernSquare oX s q) : q ≤ 0 := by
  obtain ⟨S, c, d, -, -, -, hq⟩ := h
  exact hq.nonpos hX

/-- For a negative definite filling of an oriented rational homology sphere relative lifts are
unique and `c₁(s)²` is one number: the cohomological clauses of the bound on the correction
term. -/
theorem existsUnique_isChernSquare_of_isBoundary {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {j : Y → X} (hj : o.IsBoundary j oX) (hX : IsNegativeDefinite oX) (s : SpinCStructure oX) :
    IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2 ∧ ∃! q, IsChernSquare oX s q := by
  obtain ⟨⟨z, hz⟩, -⟩ := hX
  exact ⟨isRelativeRestrictionBijective_boundary hY hj,
    existsUnique_isChernSquare (isRelativeRestrictionBijective_boundary hY hj) hz s⟩

end FloerAnalysis

end
