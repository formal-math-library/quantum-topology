/-
A space obtained by attaching solid tori to a 3-manifold along boundary tori is a 3-manifold.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.Manifold3.DehnFillingHausdorff
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.BoundaryGluing
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactness.Lindelof

/-!
# Attaching solid tori to a 3-manifold gives a 3-manifold

Let `j : N → M` and `g i : D² × S¹ → M` be gluing maps in the sense of
`Manifold3.IsDehnFillingGluing`: they exhibit the space `M` as the space `N` with solid tori
attached along the subsets `T i` of `N`. If `N` is a topological 3-manifold and every `T i` lies
in its boundary, then `M` is a topological 3-manifold, and its boundary is what is left of the
boundary of `N`.

Away from the solid tori the map `j` is an open embedding of the open set `N ∖ ⋃ T i`, so charts
of `N` are charts of `M`. At a point of the `i`-th solid torus, the part of `M` that avoids the
other solid tori and the rest of the boundary of `N` is an open set covered by two closed pieces,
a copy of an open subset of `N` and the solid torus, glued along their whole boundaries; such a
space is locally Euclidean (`TopManifold.exists_chart_of_isClosed_union`).

## Main results

* `Manifold3.IsDehnFillingGluing.exists_chart_of_mem_range`: every point of an attached solid
  torus has a neighbourhood in `M` homeomorphic to an open subset of `ℝ³`.
* `Manifold3.IsDehnFillingGluing.isTopologicalManifold`: `M` is a 3-manifold.
* `Manifold3.IsDehnFillingGluing.boundary_eq`: the boundary of `M` is the image of the part of
  the boundary of `N` that lies off the tori `T i`.
* `Manifold3.IsDehnFillingGluing.boundary_eq_empty`: if the tori `T i` make up the whole boundary
  of `N`, then `M` has empty boundary.
* `Manifold3.IsDehnFilling.isTopologicalManifold_filling`,
  `Manifold3.IsDehnFilling.exists_boundary_eq`, `Manifold3.IsDehnFilling.boundary_eq_empty`: the
  same for the relation `Manifold3.IsDehnFilling`.
* `Manifold3.IsDehnFillingGluing.compactSpace`, `Manifold3.IsDehnFillingGluing.connectedSpace`:
  if `N` is compact, respectively connected, then so is `M`; for the relation
  `Manifold3.IsDehnFilling` these are `Manifold3.IsDehnFilling.compactSpace_filling` and
  `Manifold3.IsDehnFilling.connectedSpace_filling`.
* `TopManifold.IsTopologicalManifold.isClosed_boundary`: the boundary of a manifold is closed.
-/

open Set Metric Topology

namespace TopManifold

/-- The boundary of a manifold is a closed subset: the points with a neighbourhood homeomorphic
to an open subset of `ℝⁿ` form an open set. -/
theorem IsTopologicalManifold.isClosed_boundary {n : ℕ} [NeZero n] {X : Type*}
    [TopologicalSpace X] (h : IsTopologicalManifold n X) :
    IsClosed (TopManifold.boundary n X) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hΨ : ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source := by
    by_contra hno
    exact hx ((h.mem_boundary_iff x).2 hno)
  obtain ⟨Ψ, hΨ⟩ := hΨ
  filter_upwards [Ψ.open_source.mem_nhds hΨ] with y hy
  exact notMem_boundary_of_mem_source Ψ hy

end TopManifold

namespace Manifold3

variable {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  {j : N → M} {g : ι → closedBall (0 : ℂ) 1 × Circle → M} {T : ι → Set N} {c : ι → Circle → N}

/-- The set along which the `i`-th solid torus is attached is the preimage of that solid torus
under the inclusion of `N`. -/
theorem IsDehnFillingGluing.preimage_range (h : IsDehnFillingGluing j g T c) (i : ι) :
    j ⁻¹' range (g i) = T i := by
  obtain ⟨hj, -, -, -, hint, -, -⟩ := h
  ext n
  constructor
  · intro hn
    have h1 : j n ∈ range j ∩ range (g i) := ⟨mem_range_self n, hn⟩
    rw [hint i] at h1
    obtain ⟨m, hm, hmn⟩ := h1
    rwa [← hj.injective hmn]
  · intro hn
    have h1 : j n ∈ range j ∩ range (g i) := by
      rw [hint i]
      exact mem_image_of_mem j hn
    exact h1.2

/-- The sets along which the solid tori are attached are closed. -/
theorem IsDehnFillingGluing.isClosed_torus (h : IsDehnFillingGluing j g T c) (i : ι) :
    IsClosed (T i) := by
  rw [← h.preimage_range i]
  exact (h.2.1 i).isClosed_range.preimage h.1.continuous

/-- The sets along which distinct solid tori are attached are disjoint. -/
theorem IsDehnFillingGluing.disjoint_torus (h : IsDehnFillingGluing j g T c) {i k : ι}
    (hik : i ≠ k) : Disjoint (T i) (T k) := by
  rw [← h.preimage_range i, ← h.preimage_range k]
  exact (h.2.2.1 i k hik).preimage j

/-- A point of the `i`-th solid torus lies in the image of `N` exactly when it lies on the
boundary torus. -/
theorem IsDehnFillingGluing.apply_mem_range_iff_norm_eq_one (h : IsDehnFillingGluing j g T c)
    (i : ι) (p : closedBall (0 : ℂ) 1 × Circle) : g i p ∈ range j ↔ ‖(p.1 : ℂ)‖ = 1 := by
  obtain ⟨-, hg, -, -, hint, hbd, -⟩ := h
  constructor
  · intro hp
    have h1 : g i p ∈ range j ∩ range (g i) := ⟨hp, mem_range_self p⟩
    rw [hint i, ← hbd i] at h1
    obtain ⟨q, hq, hqp⟩ := h1
    rwa [← (hg i).injective hqp]
  · intro hp
    have h1 : g i p ∈ g i '' {x | ‖(x.1 : ℂ)‖ = 1} := mem_image_of_mem _ hp
    rw [hbd i, ← hint i] at h1
    exact h1.1

/-- The inclusion of `N` restricts to an open embedding of the complement of the tori `T i`,
whose image is the complement of the solid tori. -/
theorem IsDehnFillingGluing.isOpenEmbedding_compl (h : IsDehnFillingGluing j g T c) :
    IsOpenEmbedding (fun n : ((⋃ i, T i)ᶜ : Set N) => j n) ∧
      range (fun n : ((⋃ i, T i)ᶜ : Set N) => j n) = (⋃ i, range (g i))ᶜ := by
  have hr : range (fun n : ((⋃ i, T i)ᶜ : Set N) => j n) = (⋃ i, range (g i))ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨n, hn⟩, rfl⟩ hy
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact hn (mem_iUnion.2 ⟨i, (h.preimage_range i).subset hi⟩)
    · intro hy
      have hy' : y ∈ range j ∪ ⋃ i, range (g i) := h.2.2.2.1 ▸ mem_univ y
      rcases hy' with ⟨n, rfl⟩ | hy'
      · refine ⟨⟨n, fun hn => ?_⟩, rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 hn
        exact hy (mem_iUnion.2 ⟨i, (h.preimage_range i).superset hi⟩)
      · exact absurd hy' hy
  refine ⟨⟨h.1.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩, hr⟩
  rw [hr]
  exact (isClosed_iUnion_of_finite fun i => (h.2.1 i).isClosed_range).isOpen_compl

/-- Each torus `T i` is open in the boundary of `N`: some open subset of `N` meets the boundary
exactly in `T i`. By invariance of domain, an embedded torus in a surface is open. -/
theorem IsDehnFillingGluing.exists_isOpen_inter_boundary (h : IsDehnFillingGluing j g T c)
    (hT : ∀ i, T i ⊆ TopManifold.boundary 3 N) (i : ι) :
    ∃ O : Set N, IsOpen O ∧ O ∩ TopManifold.boundary 3 N = T i := by
  obtain ⟨φ, hφ, hinj, hrange⟩ := h.exists_torus i
  have hsub : ∀ p, φ p ∈ TopManifold.boundary 3 N := fun p =>
    hT i (hrange ▸ mem_range_self p)
  let ψ : Circle × Circle → TopManifold.boundary 3 N := fun p => ⟨φ p, hsub p⟩
  have hψ : Continuous ψ := hφ.subtype_mk _
  have hψi : Function.Injective ψ := fun p q hpq => hinj (congrArg Subtype.val hpq)
  have hopen : IsOpenMap ψ :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2)) rfl (ι := id) continuous_id Function.injective_id
      TopManifold.exists_chart_circle_prod_circle
      (fun q => TopManifold.exists_chart_boundary (n := 2) q) hψ hψi
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hopen.isOpen_range
  refine ⟨O, hO, ?_⟩
  ext n
  constructor
  · rintro ⟨hnO, hn⟩
    have h1 : (⟨n, hn⟩ : TopManifold.boundary 3 N) ∈ Subtype.val ⁻¹' O := hnO
    rw [hOeq] at h1
    obtain ⟨p, hp⟩ := h1
    rw [← hrange]
    exact ⟨p, congrArg Subtype.val hp⟩
  · intro hn
    rw [← hrange] at hn
    obtain ⟨p, rfl⟩ := hn
    have h1 : ψ p ∈ Subtype.val ⁻¹' O := hOeq ▸ mem_range_self p
    exact ⟨h1, hsub p⟩

/-- **The attached solid tori lie in the interior.** If solid tori are attached to a 3-manifold
`N` along subsets of its boundary, then every point of an attached solid torus has a
neighbourhood in the resulting space that is homeomorphic to an open subset of `ℝ³`. -/
theorem IsDehnFillingGluing.exists_chart_of_mem_range (h : IsDehnFillingGluing j g T c)
    (hN : TopManifold.IsTopologicalManifold 3 N) (hT : ∀ i, T i ⊆ TopManifold.boundary 3 N)
    (i : ι) {x : M} (hx : x ∈ range (g i)) :
    ∃ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Ψ.source := by
  obtain ⟨O, hO, hOT⟩ := h.exists_isOpen_inter_boundary hT i
  have hj := h.1
  have hg := h.2.1
  -- the rest of the boundary of `N` is closed
  let R : Set N := TopManifold.boundary 3 N \ T i
  have hRc : IsClosed R := by
    have hR' : R = TopManifold.boundary 3 N ∩ Oᶜ := by
      ext n
      constructor
      · rintro ⟨hn, hnT⟩
        exact ⟨hn, fun hnO => hnT (hOT ▸ (⟨hnO, hn⟩ : n ∈ O ∩ TopManifold.boundary 3 N))⟩
      · rintro ⟨hn, hnO⟩
        exact ⟨hn, fun hnT => hnO ((hOT ▸ hnT : n ∈ O ∩ TopManifold.boundary 3 N).1)⟩
    rw [hR']
    exact hN.isClosed_boundary.inter hO.isClosed_compl
  -- the open part of `M` that avoids the rest of the boundary and the other solid tori
  let W : Set M := ⋃ k : {k : ι // k ≠ i}, range (g k)
  have hWc : IsClosed W := isClosed_iUnion_of_finite fun k => (hg k).isClosed_range
  let X : Set M := (j '' R ∪ W)ᶜ
  have hXo : IsOpen X := ((hj.isClosedMap _ hRc).union hWc).isOpen_compl
  have hgX : ∀ p, g i p ∈ X := by
    rintro p (⟨n, hn, hnp⟩ | hp)
    · exact hn.2 ((h.preimage_range i).subset ⟨p, hnp.symm⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      exact Set.disjoint_left.mp (h.2.2.1 i k (Ne.symm k.2)) (mem_range_self p) hk
  have hjX : ∀ n, j n ∈ X ↔ n ∉ R := by
    intro n
    constructor
    · intro hn hnR
      exact hn (Or.inl (mem_image_of_mem j hnR))
    · rintro hn (⟨m, hm, hmn⟩ | hn')
      · exact hn (hj.injective hmn ▸ hm)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hn'
        have hnk : n ∈ T k := (h.preimage_range k).subset hk
        exact hn ⟨hT k hnk, fun hni => Set.disjoint_left.mp (h.disjoint_torus k.2) hnk hni⟩
  have hXcov : ∀ y ∈ X, y ∈ range j ∨ y ∈ range (g i) := by
    intro y hy
    have hy' : y ∈ range j ∪ ⋃ k, range (g k) := h.2.2.2.1 ▸ mem_univ y
    rcases hy' with hy' | hy'
    · exact Or.inl hy'
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy'
      by_cases hki : k = i
      · exact Or.inr (hki ▸ hk)
      · exact absurd (Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩)) hy
  -- the two closed pieces of `X`
  let A : Set X := Subtype.val ⁻¹' range j
  let B : Set X := Subtype.val ⁻¹' range (g i)
  have hA : IsClosed A := hj.isClosed_range.preimage continuous_subtype_val
  have hB : IsClosed B := (hg i).isClosed_range.preimage continuous_subtype_val
  have hAB : A ∪ B = univ := eq_univ_of_forall fun y => hXcov y y.2
  -- the first piece is a copy of an open subset of `N`
  let fA : (Rᶜ : Set N) → A := fun n => ⟨⟨j n, (hjX n).2 n.2⟩, mem_range_self (n : N)⟩
  have hfAc : Continuous fA :=
    ((hj.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hfAe : IsEmbedding fA := by
    refine IsEmbedding.of_comp hfAc
      (continuous_subtype_val.comp continuous_subtype_val :
        Continuous fun a : A => ((a : X) : M)) ?_
    exact hj.isEmbedding.comp IsEmbedding.subtypeVal
  have hfAs : Function.Surjective fA := by
    rintro ⟨⟨y, hyX⟩, n, hn⟩
    have hn' : j n = y := hn
    exact ⟨⟨n, (hjX n).1 (hn' ▸ hyX)⟩, Subtype.ext (Subtype.ext hn')⟩
  let eA : (Rᶜ : Set N) ≃ₜ A := hfAe.toHomeomorphOfSurjective hfAs
  have heA : ∀ n, ((eA n : X) : M) = j n := fun n => rfl
  -- the second piece is a copy of the solid torus
  let fB : closedBall (0 : ℂ) 1 × Circle → B := fun p => ⟨⟨g i p, hgX p⟩, mem_range_self p⟩
  have hfBc : Continuous fB := ((hg i).continuous.subtype_mk _).subtype_mk _
  have hfBe : IsEmbedding fB := by
    refine IsEmbedding.of_comp hfBc
      (continuous_subtype_val.comp continuous_subtype_val :
        Continuous fun b : B => ((b : X) : M)) ?_
    exact (hg i).isEmbedding
  have hfBs : Function.Surjective fB := by
    rintro ⟨⟨y, hyX⟩, p, hp⟩
    exact ⟨p, Subtype.ext (Subtype.ext hp)⟩
  let eB : closedBall (0 : ℂ) 1 × Circle ≃ₜ B := hfBe.toHomeomorphOfSurjective hfBs
  have heB : ∀ p, ((eB p : X) : M) = g i p := fun p => rfl
  -- both pieces are manifolds with boundary
  have mA : TopManifold.IsTopologicalManifold 3 A :=
    (hN.of_isOpen hRc.isOpen_compl).of_homeomorph eA
  have mB : TopManifold.IsTopologicalManifold 3 B :=
    TopManifold.isTopologicalManifold_solidTorus.of_homeomorph eB
  -- the boundary of each piece is its intersection with the other
  have bA : TopManifold.boundary 3 A = {a : A | (a : X) ∈ B} := by
    rw [← TopManifold.image_boundary eA, TopManifold.boundary_subtype_of_isOpen hRc.isOpen_compl]
    ext a
    obtain ⟨n, rfl⟩ := eA.surjective a
    rw [eA.injective.mem_set_image]
    change (n : N) ∈ TopManifold.boundary 3 N ↔ ((eA n : X) : M) ∈ range (g i)
    have hmem : j (n : N) ∈ range (g i) ↔ (n : N) ∈ T i := by
      rw [← h.preimage_range i]
      rfl
    rw [heA, hmem]
    constructor
    · intro hn
      by_contra hnT
      exact n.2 ⟨hn, hnT⟩
    · exact fun hn => hT i hn
  have bB : TopManifold.boundary 3 B = {b : B | (b : X) ∈ A} := by
    rw [← TopManifold.image_boundary eB, TopManifold.boundary_solidTorus]
    ext b
    obtain ⟨p, rfl⟩ := eB.surjective b
    rw [eB.injective.mem_set_image]
    change ‖(p.1 : ℂ)‖ = 1 ↔ ((eB p : X) : M) ∈ range j
    rw [heB, h.apply_mem_range_iff_norm_eq_one i p]
  obtain ⟨Ψ, hΨ⟩ := TopManifold.exists_chart_of_isClosed_union hA hB hAB
    mA.exists_halfSpace_chart mB.exists_halfSpace_chart bA bB ⟨x, by
      obtain ⟨p, rfl⟩ := hx
      exact hgX p⟩
  obtain ⟨Ψ', hΨ', -⟩ := TopManifold.exists_chart_of_isOpenEmbedding
    hXo.isOpenEmbedding_subtypeVal (S := univ) (T := univ) Ψ hΨ
    (by rw [preimage_univ, inter_univ, inter_univ, Ψ.image_source_eq_target])
  exact ⟨Ψ', hΨ'⟩

/-- Away from the attached solid tori, every point of the resulting space has a chart into the
closed half-space, carried over from `N` by the inclusion. -/
theorem IsDehnFillingGluing.exists_halfSpace_chart_of_notMem (h : IsDehnFillingGluing j g T c)
    (hN : TopManifold.IsTopologicalManifold 3 N) {x : M} (hx : x ∉ ⋃ i, range (g i)) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source := by
  obtain ⟨hemb, hrange⟩ := h.isOpenEmbedding_compl
  have hx' : x ∈ range (fun n : ((⋃ i, T i)ᶜ : Set N) => j n) := hrange ▸ hx
  obtain ⟨n, rfl⟩ := hx'
  have hU : IsOpen ((⋃ i, T i)ᶜ : Set N) :=
    (isClosed_iUnion_of_finite h.isClosed_torus).isOpen_compl
  obtain ⟨Φ, hΦ⟩ := (hN.of_isOpen hU).exists_halfSpace_chart n
  obtain ⟨Φ', hΦ', -⟩ := TopManifold.exists_chart_of_isOpenEmbedding hemb (S := univ)
    (T := univ) Φ hΦ (by rw [preimage_univ, inter_univ, inter_univ, Φ.image_source_eq_target])
  exact ⟨Φ', hΦ'⟩

/-- **A space obtained by attaching solid tori to a 3-manifold along tori in its boundary is a
3-manifold.** If `j : N → M` and `g i : D² × S¹ → M` are gluing maps that exhibit `M` as `N`
with solid tori attached along the sets `T i`, the space `N` is a topological 3-manifold and
every `T i` lies in its boundary, then `M` is a topological 3-manifold. -/
theorem IsDehnFillingGluing.isTopologicalManifold (h : IsDehnFillingGluing j g T c)
    (hN : TopManifold.IsTopologicalManifold 3 N) (hT : ∀ i, T i ⊆ TopManifold.boundary 3 N) :
    TopManifold.IsTopologicalManifold 3 M := by
  have := hN.t2Space
  have := hN.secondCountableTopology
  have hM2 : T2Space M := h.t2Space
  -- every point has a chart into the closed half-space
  have hchart : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source := by
    intro x
    by_cases hx : x ∈ ⋃ i, range (g i)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨Ψ, hΨ⟩ := h.exists_chart_of_mem_range hN hT i hi
      refine ⟨Ψ.trans (EuclideanHalfSpace.expChart 3), ?_⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hΨ, mem_univ _⟩
    · exact h.exists_halfSpace_chart_of_notMem hN hx
  -- the space is a finite union of images of second countable spaces, so countably many chart
  -- domains cover it
  have hM1 : SecondCountableTopology M := by
    have hL : IsLindelof (univ : Set M) := by
      rw [← h.2.2.2.1]
      exact (isLindelof_range h.1.continuous).union
        (isLindelof_iUnion fun i => isLindelof_range (h.2.1 i).continuous)
    have : SecondCountableTopology (EuclideanHalfSpace 3) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
    choose Φ hΦ using hchart
    obtain ⟨r, hr, hrcov⟩ := hL.elim_countable_subcover (fun x => (Φ x).source)
      (fun x => (Φ x).open_source) (fun x _ => mem_iUnion.2 ⟨x, hΦ x⟩)
    have : Countable r := hr.to_subtype
    have : ∀ x : r, SecondCountableTopology (Φ x).source :=
      fun x => (Φ x).toHomeomorphSourceTarget.secondCountableTopology
    refine TopologicalSpace.secondCountableTopology_of_countable_cover
      (U := fun x : r => (Φ x).source) (fun x => (Φ x).open_source) ?_
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, hxr, hy⟩ := mem_iUnion₂.1 (hrcov (mem_univ y))
    exact mem_iUnion.2 ⟨⟨x, hxr⟩, hy⟩
  exact TopManifold.isTopologicalManifold_of_forall_exists_chart hchart

/-- **The boundary of a space obtained by attaching solid tori.** If solid tori are attached to
a 3-manifold `N` along the sets `T i` in its boundary, then the boundary of the resulting space
is the image of what is left of the boundary of `N`: the boundary points of `N` off the tori
`T i`. -/
theorem IsDehnFillingGluing.boundary_eq (h : IsDehnFillingGluing j g T c)
    (hN : TopManifold.IsTopologicalManifold 3 N) (hT : ∀ i, T i ⊆ TopManifold.boundary 3 N) :
    TopManifold.boundary 3 M = j '' (TopManifold.boundary 3 N \ ⋃ i, T i) := by
  obtain ⟨hemb, hrange⟩ := h.isOpenEmbedding_compl
  have hU : IsOpen ((⋃ i, T i)ᶜ : Set N) :=
    (isClosed_iUnion_of_finite h.isClosed_torus).isOpen_compl
  ext x
  constructor
  · intro hx
    have hx1 : x ∉ ⋃ i, range (g i) := by
      intro hx1
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx1
      obtain ⟨Ψ, hΨ⟩ := h.exists_chart_of_mem_range hN hT i hi
      exact TopManifold.notMem_boundary_of_mem_source Ψ hΨ hx
    have hx' : x ∈ range (fun n : ((⋃ i, T i)ᶜ : Set N) => j n) := hrange ▸ hx1
    obtain ⟨n, rfl⟩ := hx'
    have h1 : n ∈ TopManifold.boundary 3 ((⋃ i, T i)ᶜ : Set N) :=
      (TopManifold.mem_boundary_iff_of_isOpenEmbedding hemb n).1 hx
    rw [TopManifold.boundary_subtype_of_isOpen hU] at h1
    exact ⟨n, ⟨h1, n.2⟩, rfl⟩
  · rintro ⟨n, ⟨hn, hnT⟩, rfl⟩
    have h1 : (⟨n, hnT⟩ : ((⋃ i, T i)ᶜ : Set N)) ∈
        TopManifold.boundary 3 ((⋃ i, T i)ᶜ : Set N) := by
      rw [TopManifold.boundary_subtype_of_isOpen hU]
      exact hn
    exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding hemb ⟨n, hnT⟩).2 h1

/-- If solid tori are attached to a 3-manifold along its whole boundary, the resulting 3-manifold
has empty boundary. -/
theorem IsDehnFillingGluing.boundary_eq_empty (h : IsDehnFillingGluing j g T c)
    (hN : TopManifold.IsTopologicalManifold 3 N)
    (hT : ⋃ i, T i = TopManifold.boundary 3 N) : TopManifold.boundary 3 M = ∅ := by
  rw [h.boundary_eq hN fun i => hT ▸ subset_iUnion T i, hT, Set.sdiff_self, image_empty]

/-- The solid torus `D² × S¹` is connected: the disc is convex and the circle is connected. -/
theorem connectedSpace_closedBall_prod_circle : ConnectedSpace (closedBall (0 : ℂ) 1 × Circle) := by
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  infer_instance

/-- Each set `T i` along which a solid torus is attached is nonempty: it is a copy of the
boundary torus of the solid torus. -/
theorem IsDehnFillingGluing.nonempty_torus (h : IsDehnFillingGluing j g T c) (i : ι) :
    (T i).Nonempty := by
  have h1 : (g i '' {x | ‖(x.1 : ℂ)‖ = 1}).Nonempty :=
    ⟨g i (solidTorusMeridian 1), mem_image_of_mem _ (Circle.norm_coe 1)⟩
  rw [h.2.2.2.2.2.1 i] at h1
  exact h1.of_image

/-- **Attaching solid tori to a compact space gives a compact space.** The resulting space is
the union of the image of `N` and of finitely many solid tori, all of them compact. -/
theorem IsDehnFillingGluing.compactSpace (h : IsDehnFillingGluing j g T c) [CompactSpace N] :
    CompactSpace M := by
  refine ⟨?_⟩
  rw [← h.2.2.2.1]
  exact (isCompact_range h.1.continuous).union
    (isCompact_iUnion fun i => isCompact_range (h.2.1 i).continuous)

/-- **Attaching solid tori to a connected space gives a connected space.** The image of `N` is
connected, and so is each solid torus, which meets the image of `N` in a copy of the nonempty
set `T i`. -/
theorem IsDehnFillingGluing.connectedSpace (h : IsDehnFillingGluing j g T c) [ConnectedSpace N] :
    ConnectedSpace M := by
  have := connectedSpace_closedBall_prod_circle
  obtain ⟨n₀⟩ := (inferInstance : Nonempty N)
  have hN : IsPreconnected (range j) := isPreconnected_range h.1.continuous
  have hpre : IsPreconnected (univ : Set M) := by
    refine isPreconnected_of_forall (j n₀) fun y _ => ?_
    have hy : y ∈ range j ∪ ⋃ i, range (g i) := h.2.2.2.1 ▸ mem_univ y
    rcases hy with hy | hy
    · exact ⟨range j, subset_univ _, mem_range_self n₀, hy, hN⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      obtain ⟨n, hn⟩ := h.nonempty_torus i
      have hmeet : (range j ∩ range (g i)).Nonempty :=
        ⟨j n, mem_range_self n, (h.preimage_range i).superset hn⟩
      exact ⟨range j ∪ range (g i), subset_univ _, Or.inl (mem_range_self n₀), Or.inr hi,
        hN.union' hmeet (isPreconnected_range (h.2.1 i).continuous)⟩
  have : PreconnectedSpace M := ⟨hpre⟩
  exact ⟨⟨j n₀⟩⟩

/-- **A Dehn filling of a 3-manifold is a 3-manifold.** -/
theorem IsDehnFilling.isTopologicalManifold_filling (h : IsDehnFilling N T c M) :
    TopManifold.IsTopologicalManifold 3 M := by
  obtain ⟨j, g, hg⟩ := h.exists_gluing
  exact hg.isTopologicalManifold h.isTopologicalManifold h.subset_boundary

/-- The boundary of a Dehn filling of `N` along the tori `T i` is a copy of the rest of the
boundary of `N`: some closed embedding of `N` into the filling carries the boundary points of `N`
off the tori `T i` onto the boundary of the filling. -/
theorem IsDehnFilling.exists_boundary_eq (h : IsDehnFilling N T c M) :
    ∃ j : N → M, IsClosedEmbedding j ∧
      TopManifold.boundary 3 M = j '' (TopManifold.boundary 3 N \ ⋃ i, T i) := by
  obtain ⟨j, g, hg⟩ := h.exists_gluing
  exact ⟨j, hg.1, hg.boundary_eq h.isTopologicalManifold h.subset_boundary⟩

/-- A Dehn filling of a 3-manifold along all of its boundary is a 3-manifold with empty
boundary. -/
theorem IsDehnFilling.boundary_eq_empty (h : IsDehnFilling N T c M)
    (hT : ⋃ i, T i = TopManifold.boundary 3 N) : TopManifold.boundary 3 M = ∅ := by
  obtain ⟨j, g, hg⟩ := h.exists_gluing
  exact hg.boundary_eq_empty h.isTopologicalManifold hT

/-- **A Dehn filling of a compact 3-manifold is compact.** -/
theorem IsDehnFilling.compactSpace_filling (h : IsDehnFilling N T c M) [CompactSpace N] :
    CompactSpace M := by
  obtain ⟨j, g, hg⟩ := h.exists_gluing
  exact hg.compactSpace

/-- **A Dehn filling of a connected 3-manifold is connected.** -/
theorem IsDehnFilling.connectedSpace_filling (h : IsDehnFilling N T c M) [ConnectedSpace N] :
    ConnectedSpace M := by
  obtain ⟨j, g, hg⟩ := h.exists_gluing
  exact hg.connectedSpace

end Manifold3
