/-
The filtration of the skein algebra of a closed surface by intersection numbers.
-/
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.IntersectionFiltrationProduct
import Canon.Lemmas.Skein.IntersectionFiltrationTransfer
import Canon.Lemmas.Skein.PantsGradedBasis

/-!
# The filtration of the skein algebra of a closed surface

Let `𝒜` be a finite set of simple closed curves of a closed oriented surface which do not bound
discs, for instance a pants decomposition.  The terms of the filtration associated to `𝒜` are the
pieces of a filtration of the skein algebra, the degree of a simple diagram is the sum of its
intersection numbers with the members of `𝒜`, and the leading terms of the simple diagrams are a
basis of the graded algebra.

The surface may be charted over any model; the proofs are made over the half-plane.

## Main results

* `Skein.exists_algebraFiltration_of_isOfType`: the filtration of the algebra.
* `Skein.isLeast_sum_geometricIntersection`: the degree of a simple diagram.
* `Skein.exists_basis_pantsLt`: the basis of leading terms, over the half-plane.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace Skein

section HalfPlane

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)
  {𝒜 : Finset (Set F)} {g : ℕ} (hF : IsOfType F g 0 0)

include hF

/-- **The simple diagrams are a basis adapted to the filtration**: those whose intersection numbers
with the members of `𝒜` add up to at most `n` are a basis of the `n`-th term. -/
theorem exists_basis_intersectionFiltration_eq_span (h𝒜 : ∀ a ∈ 𝒜, IsSimpleClosedCurve a) :
    ∃ (b : Module.Basis (SmoothMulticurveClass F) R (SkeinModule (thickenedOrientation o) R A))
      (d : SmoothMulticurveClass F → ℕ), (∀ c, ∀ C ∈ c, b c = curveClass o R A C) ∧
        (∀ c, ∀ C ∈ c, ∑ a ∈ 𝒜, geometricIntersection C a = d c) ∧
        ∀ n, intersectionFiltration o R A 𝒜 n = Submodule.span R (b '' {c | d c ≤ n}) := by
  have := hF.compactSpace
  have := hF.boundarylessManifold (𝓡∂ 2)
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
  obtain ⟨d, hd⟩ := exists_sum_geometricIntersection_eq o h𝒜
  exact ⟨b, d, hb, hd, intersectionFiltration_eq_span o R A hb hd⟩

end HalfPlane

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) {𝒜 : Finset (Set F)} {g : ℕ}
  (hF : IsOfType F g 0 0)

include hF

/-- **The filtration of a closed surface is a filtration of the algebra.** -/
theorem exists_algebraFiltration_of_isOfType
    (h𝒜 : ∀ a ∈ 𝒜, IsSimpleClosedCurve a ∧ ¬ BoundsDisk a) :
    ∃ Fil : AlgebraFiltration R (SkeinModule (thickenedOrientation o) R A),
      ∀ n, Fil.piece n = intersectionFiltration o R A 𝒜 n := by
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ := exists_halfSpace_model o hF
  have := hF₀.t2Space
  have := hF₀.compactSpace
  have := hF₀.boundarylessManifold (𝓡∂ 2)
  have h𝒜₀ : ∀ a ∈ 𝒜.map ⟨image Φ, Φ.injective.image_injective⟩,
      IsSimpleClosedCurve a ∧ ¬ BoundsDisk a := fun a ha => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨(h𝒜 c hc).1.image Φ.toHomeomorph.isEmbedding,
      fun h => (h𝒜 c hc).2 ((boundsDisk_image_homeomorph Φ.toHomeomorph c).1 h)⟩
  obtain ⟨b, d, -, -, hn⟩ :=
    exists_basis_intersectionFiltration_eq_span o₀ R A hF₀ fun a ha => (h𝒜₀ a ha).1
  refine exists_algebraFiltration_of_mul_mem o R A 𝒜 (fun k l x y hx hy => ?_) fun x =>
    ⟨(b.repr (SkeinAlgebra.mapAlgEquiv Φ hΦ x)).support.sup d, ?_⟩
  all_goals rw [← mapAlgEquiv_mem_intersectionFiltration_iff Φ hΦ (hF.isInteriorPoint I)]
  · rw [map_mul]
    exact mul_mem_intersectionFiltration o₀ R A h𝒜₀
      ((mapAlgEquiv_mem_intersectionFiltration_iff Φ hΦ (hF.isInteriorPoint I) 𝒜).2 hx)
      ((mapAlgEquiv_mem_intersectionFiltration_iff Φ hΦ (hF.isInteriorPoint I) 𝒜).2 hy)
  · rw [hn]
    exact b.mem_span_image.2 fun c hc => Finset.le_sup (f := d) hc

/-- **The degree of a simple diagram** is the sum of its intersection numbers with the members of
`𝒜`.  The diagram is smooth: its vertical band is a framed link. -/
theorem isLeast_sum_geometricIntersection [Nontrivial R] (h𝒜 : ∀ a ∈ 𝒜, IsSimpleClosedCurve a)
    {α : Set F} (hα : IsMulticurve α) {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = α ×ˢ Icc (-1 : ℝ) 1) :
    ∃ n : ℕ, ∑ a ∈ 𝒜, geometricIntersection α a = n ∧
      IsLeast {m | curveClass o R A α ∈ intersectionFiltration o R A 𝒜 m} n := by
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ := exists_halfSpace_model o hF
  have := hF₀.t2Space
  obtain ⟨b, d, hb, hd, hn⟩ := exists_basis_intersectionFiltration_eq_span o₀ R A hF₀
    (𝒜 := 𝒜.map ⟨image Φ, Φ.injective.image_injective⟩) fun a ha => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 ha
      exact (h𝒜 c hc).image Φ.toHomeomorph.isEmbedding
  have hs : IsSmoothMulticurve (Φ '' α) := isSmoothMulticurve_of_coe_eq_prod_Icc
    (hα.image_homeomorph Φ.toHomeomorph) (L := L.map (Prod.map Φ id)) (by
      rw [FramedLink.coe_map_prodMap_id Φ.contMDiff Φ.injective hΦ, hL, prodMap_image_prod,
        image_id])
  have hm := (SmoothMulticurveClass.mem_mk_iff hs).2 ⟨hs, .refl _⟩
  refine ⟨d (.mk _ hs), (sum_map_geometricIntersection_image Φ.toHomeomorph 𝒜 α).symm.trans
    (hd _ _ hm), ?_⟩
  have key := isLeast_of_adapted o₀ R A _ b.linearIndependent (d := d)
    (fun c => (hn _).ge (Submodule.subset_span ⟨c, le_refl (d c), rfl⟩)) (fun n => (hn n).le)
    (.mk _ hs)
  rw [hb _ _ hm, ← SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint Φ hΦ
    (hF.isInteriorPoint I) α] at key
  simpa only [mapAlgEquiv_mem_intersectionFiltration_iff Φ hΦ (hF.isInteriorPoint I) 𝒜] using key

end Model

/-- **The leading terms of the simple diagrams are a basis** of the graded algebra of a closed
surface, for finitely many simple closed curves which do not bound discs. -/
theorem exists_basis_pantsLt {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ)
    {𝒜 : Finset (Set F)} {g : ℕ} (hF : IsOfType F g 0 0)
    (h𝒜 : ∀ a ∈ 𝒜, IsSimpleClosedCurve a ∧ ¬ BoundsDisk a) :
    ∃ b : Module.Basis (SmoothMulticurveClass F) R (PantsGraded o R A 𝒜),
      ∀ c, ∀ C ∈ c, b c = pantsLt o R A 𝒜 (curveClass o R A C) := by
  obtain ⟨b, d, hb, hd, hn⟩ :=
    exists_basis_intersectionFiltration_eq_span o R A hF fun a ha => (h𝒜 a ha).1
  obtain ⟨Fil, hFil⟩ := exists_algebraFiltration_of_isOfType o R A hF h𝒜
  have hmem : ∀ c, b c ∈ intersectionFiltration o R A 𝒜 (d c) := fun c =>
    (hn _).ge (Submodule.subset_span ⟨c, le_refl (d c), rfl⟩)
  refine ⟨.mk (linearIndependent_pantsLt_of_adapted o R A 𝒜 b.linearIndependent hmem
    (fun n => (hn n).le) Fil hFil) (span_range_pantsLt_eq_top_of_adapted o R A 𝒜
    b.linearIndependent hmem (fun n => (hn n).le) Fil hFil).symm.le, fun c C hC => ?_⟩
  rw [Module.Basis.mk_apply, hb c C hC]

end Skein
