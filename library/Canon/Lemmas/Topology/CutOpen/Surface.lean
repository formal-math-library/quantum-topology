/-
Surfaces cut open along graphs.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.HalfPlane
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.Lemmas.Topology.CutOpen.Graph
import Mathlib.Topology.Covering.Basic

/-!
# Surfaces cut open along graphs

A surface that is cut open along a graph is a surface with boundary, and the boundary is what lies
over the graph.  Over the open edges it is a covering, with one sheet on each side.

## Main results

* `Topology.IsGraphIn.isTopologicalManifold`: the surface cut open and its boundary.
* `Topology.IsGraphIn.isCoveringMapOn`: the boundary covers the open edges.
-/

open Set TopManifold

namespace Topology

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {Γ V : Set X} {π : P → X}

namespace IsGraphIn

/-- A point of the boundary line of the half plane. -/
private def onLine (u : ℝ) : {z : ℂ // 0 ≤ z.re} := ⟨u * Complex.I, by simp⟩

/-- The layers of a product with a finite space are open. -/
private theorem isOpenEmbedding_layer {F : Type*} [TopologicalSpace F] [DiscreteTopology F]
    {Z : Type*} [TopologicalSpace Z] (ζ : F) : IsOpenEmbedding fun z : Z => (ζ, z) := by
  refine ⟨isEmbedding_prodMkRight ζ, ?_⟩
  convert (isOpen_discrete {ζ}).preimage (continuous_fst : Continuous (Prod.fst : F × Z → F))
  ext q
  exact ⟨by rintro ⟨z, rfl⟩; rfl, fun hq => ⟨q.2, Prod.ext (Eq.symm hq) rfl⟩⟩

variable [T3Space P] (h : IsGraphIn Γ V) (hπ : IsCutOpen Γᶜ π) {p : P}

include h hπ

/-- Near a point of the graph the surface cut open is made of half planes, one for each sector. -/
private theorem exists_sectors (hp : π p ∈ Γ) : ∃ (F : Set Circle) (ψ : ℂ → X)
    (μ : F × {z : ℂ // 0 ≤ z.re} → ℂ) (f : F × {z : ℂ // 0 ≤ z.re} → P), F.Finite ∧
      IsOpenEmbedding ψ ∧ IsOpenEmbedding f ∧ p ∈ range f ∧ (∀ q, π (f q) = ψ (μ q)) ∧
      (∀ q, π (f q) ∈ Γ ↔ q.2.1.re = 0) ∧
      (π p ∉ V → ∀ ζ : F, ∃ ζ' : F, ζ.1 ≠ ζ' ∧ (∀ u, μ (ζ, onLine u) = bentLine ζ ζ' u) ∧
        ∀ z, ψ z ∈ Γ → z ∈ range (bentLine ζ.1 ζ'.1)) := by
  obtain ⟨F, ψ, hF, hψ, hψp, hψF, hne, hV, -⟩ := h.exists_chart (π p)
  replace hne := hne.1 hp
  obtain ⟨μ, hμ, hμ0, hμF⟩ := exists_isCutOpen_rays hF hne
  have hR (z : ℂ) : ψ z ∈ Γᶜ ↔ z ∈ {z : ℂ | ∀ ζ ∈ F, ∀ r : ℝ, 0 ≤ r → z ≠ r * ζ} := by
    rcases eq_or_ne z 0 with rfl | hz
    · obtain ⟨ζ, hζ⟩ := hne
      exact iff_of_false (fun h' => h' (hψp ▸ hp)) fun h' => h' ζ hζ 0 le_rfl (by simp)
    obtain ⟨ζ, r, hr, rfl⟩ := exists_ray hz
    rw [mem_compl_iff, hψF ζ r hr]
    exact ⟨fun h' ζ' hζ' r' hr' e => h' ((eq_and_eq_of_mul_circle_eq hr hr' e).2 ▸ hζ'),
      fun h' hζ => h' ζ hζ r hr.le rfl⟩
  have : Finite F := hF
  obtain ⟨f, hf, hfr, hfπ⟩ := hμ.exists_isOpenEmbedding hπ hψ hR
  have hfπ' (q) : π (f q) = ψ (μ q) := congrFun hfπ q
  have hline (ζ : F) : ∃ ζ' : F, (F ≠ {ζ.1} → ζ' ≠ ζ) ∧ ∀ r : ℝ, 0 ≤ r →
      μ (ζ, onLine (-r)) = r * (ζ : Circle) ∧ μ (ζ, onLine r) = r * (ζ' : Circle) := by
    obtain ⟨ζ', h1, h2⟩ := hμF ζ
    exact ⟨ζ', h1, fun r hr => ⟨by simpa [onLine] using (h2 r hr).1, (h2 r hr).2⟩⟩
  refine ⟨F, ψ, μ, f, hF, hψ, hf, hfr.ge ⟨0, hψp⟩, hfπ', fun q => ?_, fun hpV ζ => ?_⟩
  · rw [hfπ', ← not_iff_not, ← mem_compl_iff, hR]
    refine ⟨fun h' h0 => ?_, fun h' => hμ0 q (q.2.2.lt_of_ne' h')⟩
    obtain ⟨ζ', -, h2⟩ := hline q.1
    have hq (u : ℝ) (hu : q.2.1.im = u) : q = (q.1, onLine u) :=
      Prod.ext rfl (Subtype.ext (Complex.ext (by simp [onLine, h0]) (by simp [onLine, hu])))
    rcases le_total 0 q.2.1.im with h | h
    · exact h' ζ' ζ'.2 _ h ((congrArg μ (hq _ rfl)).trans (h2 _ h).2)
    · exact h' q.1 q.1.2 _ (neg_nonneg.2 h)
        ((congrArg μ (hq _ (neg_neg _).symm)).trans (h2 _ (neg_nonneg.2 h)).1)
  · obtain ⟨ζ', h1, h2⟩ := hline ζ
    have h3 := hV hp hpV
    have h4 : ζ' ≠ ζ := h1 fun e => by rw [e, ncard_singleton] at h3; omega
    have h5 : F = {ζ.1, ζ'.1} := (eq_of_subset_of_ncard_le (by simp [insert_subset_iff]) (by
      rw [h3, ncard_pair fun e => h4 (Subtype.ext e.symm)]) hF).symm
    refine ⟨ζ', fun e => h4 (Subtype.ext e.symm), fun u => ?_, fun z hz => ?_⟩
    · rcases le_total 0 u with hu | hu
      · rw [(h2 u hu).2, bentLine_of_nonneg hu]
      · have h6 := (h2 _ (neg_nonneg.2 hu)).1
        rwa [← bentLine_neg (ζ' := ζ'.1) (neg_nonneg.2 hu), neg_neg] at h6
    · rcases eq_or_ne z 0 with rfl | hz0
      · exact ⟨0, by simp [bentLine]⟩
      · obtain ⟨ξ, r, hr, rfl⟩ := exists_ray hz0
        exact (mul_mem_range_bentLine hr).2 (h5 ▸ (hψF ξ r hr).1 hz)

/-- Near the points off the graph the surface cut open is a plane. -/
private theorem exists_plane (hp : π p ∉ Γ) : ∃ f : ℂ → P, IsOpenEmbedding f ∧ p ∈ range f := by
  obtain ⟨F, ψ, hF, hψ, hψp, hψF, hne, -⟩ := h.exists_chart (π p)
  have hF' : F = ∅ := not_nonempty_iff_eq_empty.1 fun h' => hp (hne.2 h')
  have hid := range_id ▸ (IsClosedEmbedding.id (X := ℂ)).isCutOpen
  obtain ⟨f, hf, hfr, -⟩ := hid.exists_isOpenEmbedding hπ hψ fun z => by
    refine iff_of_true ?_ trivial
    rcases eq_or_ne z 0 with rfl | hz
    · exact hψp ▸ hp
    · obtain ⟨ζ, r, hr, rfl⟩ := exists_ray hz
      exact fun h' => (hF' ▸ (hψF ζ r hr).1 h' : ζ ∈ (∅ : Set Circle))
  exact ⟨f, hf, hfr.ge ⟨0, hψp⟩⟩

/-- **A surface cut open along a graph is a surface with boundary**, and the boundary is what lies
over the graph. -/
theorem isTopologicalManifold [CompactSpace P] :
    IsTopologicalManifold 2 P ∧ TopManifold.boundary 2 P = π ⁻¹' Γ := by
  have hH : IsTopologicalManifold 2 {z : ℂ // 0 ≤ z.re} :=
    isTopologicalManifold_halfSpace.of_homeomorph ComplementaryLemmas.TorusFrame.halfPlane.symm
  have hHb (z : {z : ℂ // 0 ≤ z.re}) :
      z ∈ TopManifold.boundary 2 {z : ℂ // 0 ≤ z.re} ↔ z.1.re = 0 := by
    rw [← preimage_boundary ComplementaryLemmas.TorusFrame.halfPlane, boundary_halfSpace]
    rfl
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hE : IsTopologicalManifold 2 (EuclideanSpace ℝ (Fin 2)) := .of_chartedSpace_euclideanSpace
  have hC : IsTopologicalManifold 2 ℂ := hE.of_homeomorph e.symm
  have hCb : TopManifold.boundary 2 ℂ = ∅ := by
    rw [← preimage_boundary e, boundary_eq_empty_of_chartedSpace, preimage_empty]
  constructor
  · refine isTopologicalManifold_of_compactSpace fun p => ?_
    by_cases hp : π p ∈ Γ
    · obtain ⟨F, ψ, μ, f, hF, -, hf, ⟨⟨ζ, z⟩, rfl⟩, -⟩ := h.exists_sectors hπ hp
      have : Finite F := hF
      exact hH.exists_halfSpace_chart_apply (hf.comp (isOpenEmbedding_layer ζ)) z
    · obtain ⟨f, hf, z, rfl⟩ := h.exists_plane hπ hp
      exact hC.exists_halfSpace_chart_apply hf z
  · ext p
    by_cases hp : π p ∈ Γ
    · obtain ⟨F, ψ, μ, f, hF, -, hf, ⟨⟨ζ, z⟩, rfl⟩, -, hΓ, -⟩ := h.exists_sectors hπ hp
      have : Finite F := hF
      refine iff_of_true ?_ hp
      exact (mem_boundary_iff_of_isOpenEmbedding (hf.comp (isOpenEmbedding_layer ζ)) z).2
        ((hHb z).2 ((hΓ _).1 hp))
    · obtain ⟨f, hf, z, rfl⟩ := h.exists_plane hπ hp
      refine iff_of_false (fun h' => ?_) hp
      exact (hCb.le ((mem_boundary_iff_of_isOpenEmbedding hf z).1 h') :)

/-- **Over the open edges the boundary is a covering.** -/
theorem isCoveringMapOn [CompactSpace P] [T2Space X] :
    IsCoveringMapOn (Γ.restrictPreimage π) ((↑) ⁻¹' V)ᶜ := by
  have hπc := hπ.isProperMap.continuous
  have : CompactSpace (π ⁻¹' Γ) := isCompact_iff_compactSpace.1 (h.isClosed.preimage hπc).isCompact
  refine .of_isLocalHomeomorphOn hπc.restrictPreimage ?_
  rintro ⟨p, hp⟩ hpV
  obtain ⟨F, ψ, μ, f, hF, hψ, hf, ⟨⟨ζ, z⟩, rfl⟩, hfπ, hΓ, hV⟩ := h.exists_sectors hπ hp
  have : Finite F := hF
  obtain ⟨ζ', hζ, hμ, hs⟩ := hV hpV ζ
  have hl : IsEmbedding onLine := Function.LeftInverse.isEmbedding (f := fun z => z.1.im)
    (fun u => by simp [onLine]) (by fun_prop) (by unfold onLine; fun_prop)
  have hm (u : ℝ) : π (f (ζ, onLine u)) ∈ Γ := (hΓ _).2 (by simp [onLine])
  let a (u : ℝ) : π ⁻¹' Γ := ⟨f (ζ, onLine u), hm u⟩
  have hf' : IsOpenEmbedding fun z => f (ζ, z) := hf.comp (isOpenEmbedding_layer ζ)
  have hac : Continuous a := by
    have := hl.continuous
    have := hf.continuous
    fun_prop
  have ha : IsOpenEmbedding a := by
    refine ⟨.of_comp hac continuous_subtype_val (hf'.isEmbedding.comp hl), ?_⟩
    convert hf'.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ π ⁻¹' Γ))) using 1
    ext ⟨p, hp⟩
    constructor
    · rintro ⟨u, e⟩
      exact ⟨onLine u, congrArg Subtype.val e⟩
    · rintro ⟨z, rfl⟩
      have hz : z.1.re = 0 := (hΓ _).1 hp
      exact ⟨z.1.im, Subtype.ext (congrArg (fun z => f (ζ, z))
        (Subtype.ext (Complex.ext (by simp [onLine, hz]) (by simp [onLine]))))⟩
  have hb : IsOpenEmbedding (Γ.restrictPreimage π ∘ a) := by
    have h1 : Subtype.val ∘ Γ.restrictPreimage π ∘ a = ψ ∘ bentLine ζ ζ' :=
      funext fun u => (hfπ _).trans (congrArg ψ (hμ u))
    refine ⟨.of_comp (hπc.restrictPreimage.comp hac) continuous_subtype_val
      (h1 ▸ hψ.isEmbedding.comp (isClosedEmbedding_bentLine hζ).isEmbedding), ?_⟩
    convert hψ.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ Γ))) using 1
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨u, e⟩
      exact ⟨_, (congrFun h1 u).symm.trans (congrArg Subtype.val e)⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨u, rfl⟩ := hs z hx
      exact ⟨u, Subtype.ext (congrFun h1 u)⟩
  have h1 := IsLocalHomeomorphOn.of_comp_right (s := univ) hb.isLocalHomeomorph.isLocalHomeomorphOn
    ha.isLocalHomeomorph.isLocalHomeomorphOn
  have hz : z.1.re = 0 := (hΓ _).1 hp
  exact h1 _ ⟨z.1.im, trivial, Subtype.ext (congrArg (fun z => f (ζ, z))
    (Subtype.ext (Complex.ext (by simp [onLine, hz]) (by simp [onLine]))))⟩

end IsGraphIn

end Topology
