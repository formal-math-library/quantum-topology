/-
Complements of open tubular neighbourhoods of links in closed 3-manifolds are exteriors.
-/
import Canon.Lemmas.Knot.OpenTube
import Canon.Lemmas.Manifold3.LinkTubeCores
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.SeifertVolume.ToroidalBoundary
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Closed
import Canon.Manifold3.Exterior
import Canon.Manifold3.ToroidalBoundary

/-!
# Exteriors by removing open tubes

Let `ν` be an open embedding of `n` copies of `S¹ × ℂ` into a closed 3-manifold `N`.  The cores
form a link, and `N` without the open unit tubes is the exterior of the link in the classical
sense: it is compact, its boundary is the `n` tori `‖w‖ = 1`, and its interior is homeomorphic to
the complement of the link.

## Main results

* `Manifold3.LinkTube.boundary_compl_tubes`
* `Manifold3.LinkTube.isExterior_compl_tubes`
* `Manifold3.IsExterior.compactSpace`, `isTopologicalManifold`, `hasToroidalBoundary` and
  `nonempty_interior_homeomorph`: what an exterior in a closed manifold is.
-/

open Set Metric Topology

namespace Manifold3.LinkTube

variable {N : Type*} [TopologicalSpace N] {n : ℕ} {ν : Fin n × (Circle × ℂ) → N}

variable [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The boundary of the complement of the open unit tubes is the union of the tori `‖w‖ = 1`. -/
theorem boundary_compl_tubes (hν : IsOpenEmbedding ν) :
    TopManifold.boundary 3 ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ =
      Subtype.val ⁻¹' (ν '' {p | ‖p.2.2‖ = 1}) := by
  classical
  ext y
  constructor
  · intro hy
    by_contra hne
    have hclosed : IsClosed (ν '' {p | ‖p.2.2‖ ≤ 1}) :=
      isClosed_image_tubes hν.continuous fun _ => 1
    have hy' : (y : N) ∈ (ν '' {p | ‖p.2.2‖ ≤ 1})ᶜ := fun ⟨p, hp, hpy⟩ =>
      (show ‖p.2.2‖ ≤ 1 from hp).lt_or_eq.elim (fun h => y.2 ⟨p, h, hpy⟩)
        fun h => hne ⟨p, h, hpy⟩
    have hint : (y : N) ∈ interior (range (Subtype.val : ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ → N)) := by
      rw [Subtype.range_coe]
      exact mem_interior.2 ⟨_, compl_subset_compl.2 (image_mono fun p hp =>
        show ‖p.2.2‖ ≤ 1 from le_of_lt hp), hclosed.isOpen_compl, hy'⟩
    have h := (TorusBoundary.mem_boundary_iff_of_isEmbedding (n := 3) IsEmbedding.subtypeVal
      hint).2 hy
    rw [TopManifold.boundary_eq_empty_of_chartedSpace] at h
    exact h
  · rintro ⟨⟨i, a, w⟩, hw, hy⟩
    have hw' : ‖w‖ = 1 := hw
    -- the open set that misses the other closed tubes
    let O : TopologicalSpace.Opens N := ⟨(ν '' {p | ‖p.2.2‖ ≤ if p.1 = i then -1 else 1})ᶜ,
      (isClosed_image_tubes hν.continuous fun j => if j = i then -1 else 1).isOpen_compl⟩
    have hg : ∀ p : Circle × ℂ, ν (i, p) ∈ O := by
      rintro p ⟨q, hq, hqp⟩
      obtain rfl := hν.injective hqp
      have : ‖p.2‖ ≤ -1 := by simpa using hq
      linarith [norm_nonneg p.2]
    let g : Circle × closedBall (0 : ℂ) 2 → O := fun p => ⟨ν (i, (p.1, (p.2 : ℂ))), hg _⟩
    have hge : IsEmbedding g :=
      IsEmbedding.of_comp
        (Continuous.subtype_mk (hν.continuous.comp (by fun_prop)) _) continuous_subtype_val
        ((isOpenEmbedding_slice hν i).isEmbedding.comp
          (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))
    have hmem : ∀ z : ↥(g '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ,
        ((z : O) : N) ∈ (ν '' {p | ‖p.2.2‖ < 1})ᶜ := by
      rintro ⟨⟨x, hx⟩, hz⟩ ⟨⟨j, p⟩, hp, hpx⟩
      have hp' : ‖p.2‖ < 1 := hp
      by_cases hj : j = i
      · subst hj
        exact hz ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (by linarith)⟩), hp', Subtype.ext hpx⟩
      · exact hx ⟨(j, p), by simpa [hj] using hp'.le, hpx⟩
    let f : ↥(g '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ → ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ :=
      fun z => ⟨((z : O) : N), hmem z⟩
    have hf : IsOpenEmbedding f := by
      have h2 : IsEmbedding (Subtype.val ∘ f) :=
        IsEmbedding.comp (g := (Subtype.val : O → N))
          (f := (Subtype.val : ↥(g '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ → O))
          IsEmbedding.subtypeVal IsEmbedding.subtypeVal
      refine ⟨IsEmbedding.of_comp (Continuous.subtype_mk (by fun_prop) _) continuous_subtype_val
        h2, ?_⟩
      have hr : range f = Subtype.val ⁻¹' (O : Set N) := by
        ext x
        constructor
        · rintro ⟨z, rfl⟩
          exact (z : O).2
        · intro hx
          refine ⟨⟨⟨x, hx⟩, ?_⟩, rfl⟩
          rintro ⟨p, hp, hpx⟩
          exact x.2 ⟨(i, (p.1, (p.2 : ℂ))), hp, congrArg Subtype.val hpx⟩
      rw [hr]
      exact O.isOpen.preimage continuous_subtype_val
    have hz : (⟨ν (i, (a, w)), hg _⟩ : O) ∈ (g '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ := by
      rintro ⟨p, hp, hpe⟩
      have h := congrArg (fun p : Fin n × (Circle × ℂ) => ‖p.2.2‖)
        (hν.injective (congrArg Subtype.val hpe))
      exact absurd (show ‖(p.2 : ℂ)‖ < 1 from hp) (by simp_all)
    have hb : (⟨_, hz⟩ : ↥(g '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ) ∈ TopManifold.boundary 3 _ := by
      rw [TubeExterior.boundary_exterior hge]
      exact ⟨(a, ⟨w, mem_closedBall_zero_iff.2 (by linarith)⟩), hw', rfl⟩
    have := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hf _).2 hb
    rwa [show f ⟨_, hz⟩ = y from Subtype.ext hy] at this

/-- The complement of the open unit tubes in a 3-manifold without boundary is a 3-manifold. -/
theorem isTopologicalManifold_compl_tubes [SecondCountableTopology N] (hν : IsOpenEmbedding ν) :
    TopManifold.IsTopologicalManifold 3 ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ := by
  have hclosed : IsClosed (ν '' {p | ‖p.2.2‖ ≤ 1}) :=
    isClosed_image_tubes hν.continuous fun _ => 1
  have hb := boundary_compl_tubes hν
  have hsub : (ν '' {p | ‖p.2.2‖ ≤ 1})ᶜ ⊆ (ν '' {p | ‖p.2.2‖ < 1})ᶜ :=
    compl_subset_compl.2 (image_mono fun p hp => show ‖p.2.2‖ ≤ 1 from le_of_lt hp)
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  by_cases hx : x ∈ TopManifold.boundary 3 ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ
  · exact Or.inr ⟨inferInstance, hx⟩
  · have hxW : (x : N) ∈ (ν '' {p | ‖p.2.2‖ ≤ 1})ᶜ := fun ⟨p, hp, hpx⟩ =>
      (show ‖p.2.2‖ ≤ 1 from hp).lt_or_eq.elim (fun h => x.2 ⟨p, h, hpx⟩)
        fun h => hx (hb ▸ ⟨p, h, hpx⟩)
    have : Nonempty ↥(ν '' {p | ‖p.2.2‖ ≤ 1})ᶜ := ⟨⟨x, hxW⟩⟩
    let U : TopologicalSpace.Opens N := ⟨_, hclosed.isOpen_compl⟩
    have hf : IsOpenEmbedding (inclusion hsub) :=
      IsOpenEmbedding.inclusion hsub (hclosed.isOpen_compl.preimage continuous_subtype_val)
    have : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(ν '' {p | ‖p.2.2‖ ≤ 1})ᶜ :=
      (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) U)
    let Φ := (hf.toOpenPartialHomeomorph (inclusion hsub)).symm.trans
      (chartAt (EuclideanSpace ℝ (Fin 3)) (⟨x, hxW⟩ : ↥(ν '' {p | ‖p.2.2‖ ≤ 1})ᶜ))
    refine Or.inl ⟨Φ, ?_⟩
    simp only [Φ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    have hx' : inclusion hsub ⟨x, hxW⟩ = x := rfl
    refine ⟨⟨⟨x, hxW⟩, trivial, hx'⟩, ?_⟩
    have hs : (hf.toOpenPartialHomeomorph (inclusion hsub)).symm x = ⟨x, hxW⟩ :=
      hf.toOpenPartialHomeomorph_left_inv (x := ⟨x, hxW⟩)
    rw [mem_preimage, hs]
    exact mem_chart_source _ _

/-- The boundary of the complement of the open unit tubes consists of one torus for each core. -/
theorem nonempty_homeomorph_boundary_compl_tubes (hν : IsOpenEmbedding ν) :
    Nonempty (↥(TopManifold.boundary 3 ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ) ≃ₜ
      Fin n × (Circle × Circle)) := by
  have hb := boundary_compl_tubes hν
  constructor
  have hbd : Subtype.val '' (TopManifold.boundary 3 ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ) =
      ν '' {p | ‖p.2.2‖ = 1} := by
    rw [hb]
    refine image_preimage_eq_of_subset ?_
    rw [Subtype.range_coe]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    rw [hν.injective hqp] at hq
    exact (show ‖p.2.2‖ < 1 from hq).ne hp
  refine (IsEmbedding.subtypeVal.homeomorphImage _).trans ((Homeomorph.setCongr hbd).trans
    ((hν.isEmbedding.homeomorphImage _).symm.trans ?_))
  exact
    { toFun := fun p => (p.1.1, (p.1.2.1, ⟨p.1.2.2, mem_sphere_zero_iff_norm.2 p.2⟩))
      invFun := fun p => ⟨(p.1, (p.2.1, (p.2.2 : ℂ))), p.2.2.norm_coe⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The boundary of the complement of the open unit tubes is a disjoint union of tori. -/
theorem hasToroidalBoundary_compl_tubes (hν : IsOpenEmbedding ν) :
    HasToroidalBoundary ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ :=
  ⟨n, nonempty_homeomorph_boundary_compl_tubes hν⟩

/-- The interior of the complement of the open unit tubes is homeomorphic to the complement of
the cores. -/
theorem nonempty_interior_homeomorph_compl_tubes (hν : IsOpenEmbedding ν) :
    Nonempty (↥(TopManifold.boundary 3 ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ)ᶜ ≃ₜ
      ↥(ν '' {p | p.2.2 = 0})ᶜ) := by
  have hb := boundary_compl_tubes hν
  have hsub : (ν '' {p | ‖p.2.2‖ ≤ 1})ᶜ ⊆ (ν '' {p | ‖p.2.2‖ < 1})ᶜ :=
    compl_subset_compl.2 (image_mono fun p hp => show ‖p.2.2‖ ≤ 1 from le_of_lt hp)
  obtain ⟨c⟩ := nonempty_homeomorph_compl_cores hν
  have hi : Subtype.val '' (TopManifold.boundary 3 ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ)ᶜ =
      (ν '' {p | ‖p.2.2‖ ≤ 1})ᶜ := by
    rw [hb]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ ⟨p, hp, hpy⟩
      exact (show ‖p.2.2‖ ≤ 1 from hp).lt_or_eq.elim (fun h => y.2 ⟨p, h, hpy⟩)
        fun h => hy ⟨p, h, hpy⟩
    · exact fun hx => ⟨⟨x, hsub hx⟩, fun ⟨p, hp, hpx⟩ => hx ⟨p, le_of_eq hp, hpx⟩, rfl⟩
  exact ⟨((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hi)).trans c.symm⟩

/-- **The classical exterior is an exterior.**  A 3-manifold without boundary, less the open unit
tubes of an open embedding of `n` copies of `S¹ × ℂ`, is an exterior of the link formed by the
cores. -/
theorem isExterior_compl_tubes [SecondCountableTopology N] (hν : IsOpenEmbedding ν) :
    IsExterior (ν '' {p | p.2.2 = 0}) ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ :=
  ⟨TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart fun x =>
      ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩,
    n, ν, hν, rfl, ⟨Homeomorph.refl _⟩⟩

end Manifold3.LinkTube

namespace Manifold3.IsExterior

open Set TopManifold

variable {N : Type*} [TopologicalSpace N] {L : Set N} {M : Type*} [TopologicalSpace M]

/-- An exterior in a compact space is compact. -/
theorem compactSpace [CompactSpace N] (h : IsExterior L M) : CompactSpace M := by
  obtain ⟨n, ν, hν, -, ⟨e⟩⟩ := h.exists_tubes
  have hopen : IsOpen (ν '' {p | ‖p.2.2‖ < 1}) :=
    hν.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have := isCompact_iff_compactSpace.1 hopen.isClosed_compl.isCompact
  exact e.symm.compactSpace

/-- A link is a disjoint union of finitely many closed simple curves. -/
theorem exists_link_homeomorph (h : IsExterior L M) :
    ∃ n : ℕ, Nonempty (↥L ≃ₜ Fin n × Circle) := by
  obtain ⟨n, ν, hν, rfl, -⟩ := h.exists_tubes
  exact ⟨n, ⟨(hν.isEmbedding.homeomorphImage _).symm.trans
    { toFun := fun p => (p.1.1, p.1.2.1)
      invFun := fun p => ⟨(p.1, (p.2, 0)), rfl⟩
      left_inv := fun ⟨⟨i, u, w⟩, hw⟩ => Subtype.ext (Prod.ext rfl (Prod.ext rfl (Eq.symm hw)))
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩⟩

/-- An exterior of a link in a closed 3-manifold is a 3-manifold with boundary. -/
theorem isTopologicalManifold (hN : IsClosedManifold 3 N) (h : IsExterior L M) :
    IsTopologicalManifold 3 M := by
  let := hN.chartedSpace
  have := hN.t2Space
  have := hN.secondCountableTopology
  obtain ⟨n, ν, hν, -, ⟨e⟩⟩ := h.exists_tubes
  exact (LinkTube.isTopologicalManifold_compl_tubes hν).of_homeomorph e.symm

/-- An exterior of a link in a closed 3-manifold has toroidal boundary. -/
theorem hasToroidalBoundary (hN : IsClosedManifold 3 N) (h : IsExterior L M) :
    HasToroidalBoundary M := by
  let := hN.chartedSpace
  have := hN.t2Space
  obtain ⟨n, ν, hν, -, ⟨e⟩⟩ := h.exists_tubes
  obtain ⟨k, ⟨f⟩⟩ := LinkTube.hasToroidalBoundary_compl_tubes hν
  exact ⟨k, ⟨((e.image (TopManifold.boundary 3 M)).trans
    (Homeomorph.setCongr (TopManifold.image_boundary e))).trans f⟩⟩

/-- The interior of an exterior of a link in a closed 3-manifold is homeomorphic to the complement
of the link. -/
theorem nonempty_interior_homeomorph (hN : IsClosedManifold 3 N) (h : IsExterior L M) :
    Nonempty (↥(TopManifold.boundary 3 M)ᶜ ≃ₜ ↥Lᶜ) := by
  let := hN.chartedSpace
  have := hN.t2Space
  obtain ⟨n, ν, hν, rfl, ⟨e⟩⟩ := h.exists_tubes
  exact (LinkTube.nonempty_interior_homeomorph_compl_tubes hν).map
    (e.subtype fun x => by
      rw [mem_compl_iff, mem_compl_iff, ← preimage_boundary (n := 3) e, mem_preimage]).trans

end Manifold3.IsExterior
