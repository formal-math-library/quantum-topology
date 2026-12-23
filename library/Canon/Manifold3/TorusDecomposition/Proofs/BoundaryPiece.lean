/-
The boundary components of a piece at the ends of the band.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.PieceManifold
import Canon.Manifold3.TorusDecomposition.Proofs.Setup

/-!
# The boundary of a piece at an end of the band

The component of the boundary of a piece at an end of the band over a compact set is a copy of a
component of that set at this end, so a rim of an annulus in it is a loop of that component pushed
to the end.

## Main results

* `NormalSurfaces.TorusUniqueness.mem_cutSet_end`
* `NormalSurfaces.TorusUniqueness.connectedComponentIn_boundary_piece`
* `NormalSurfaces.TorusUniqueness.exists_rim_eq_collar`
-/

noncomputable section

open Set Topology Function
open scoped Manifold unitInterval

namespace NormalSurfaces.TorusUniqueness

/-- The ends of the band are in the cut manifold. -/
theorem mem_cutSet_end {X : Type*} [TopologicalSpace X] {S : Set X} {c : ↥S × ℝ → X}
    (hc : IsOpenEmbedding c) (x : ↥S) {s : ℝ} (hs : s = 1 ∨ s = -1) : c (x, s) ∈ cutSet c := by
  rintro ⟨p, hp, he⟩
  rw [hc.injective he] at hp
  rcases hs with rfl | rfl <;> simp at hp

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M} (hS : IsCompact S) {c : ↥S × ℝ → M}
  (hc : IsOpenEmbedding c) (hint : range c ⊆ (𝓡∂ 3).interior M) {y : M}
  (x : ↥S) {s : ℝ} (hs : s = 1 ∨ s = -1) (hxy : c (x, s) ∈ connectedComponentIn (cutSet c) y)

include hS hc hint hs in
/-- A component of the boundary of a piece at an end of the band is a copy of a component of the
middle at this end. -/
theorem connectedComponentIn_boundary_piece :
    connectedComponentIn (Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) y))
        ⟨c (x, s), hxy⟩ =
      Subtype.val ⁻¹' (c '' {p | (p.1 : M) ∈ connectedComponentIn S x ∧ p.2 = s}) := by
  have hy : y ∈ cutSet c := connectedComponentIn_nonempty_iff.1 ⟨_, hxy⟩
  set P := connectedComponentIn (cutSet c) y
  set E := c '' {p : ↥S × ℝ | p.2 = 1 ∨ p.2 = -1}
  let j : ↥S → M := fun u => c (u, s)
  have hj : IsEmbedding j := hc.isEmbedding.comp (isEmbedding_prodMkLeft s)
  let C : Set ↥S := connectedComponent x
  have hC : ∀ u : ↥S, (u : M) ∈ connectedComponentIn S x ↔ u ∈ C := fun u => by
    rw [connectedComponentIn_eq_image x.2]
    exact Subtype.val_injective.mem_set_image
  have hset : c '' {p | (p.1 : M) ∈ connectedComponentIn S x ∧ p.2 = s} = j '' C := by
    ext z
    exact ⟨fun ⟨⟨u, t⟩, ⟨hu, (ht : t = s)⟩, hz⟩ => ⟨u, (hC u).1 hu, by rw [← hz, ht]⟩,
      fun ⟨u, hu, hz⟩ => ⟨(u, s), ⟨(hC u).2 hu, rfl⟩, hz⟩⟩
  have hbP : Canon.manifoldBoundary 3 ↥P = Subtype.val ⁻¹' (E ∪ (𝓡∂ 3).boundary M) :=
    manifoldBoundary_piece hS hc hy
  rw [hset]
  have hjE : range j ⊆ E := range_subset_iff.2 fun u => ⟨(u, s), hs, rfl⟩
  have hjP : j '' C ⊆ P := by
    rw [show P = connectedComponentIn (cutSet c) (c (x, s)) from connectedComponentIn_eq hxy]
    refine (isPreconnected_connectedComponent.image j hj.continuous.continuousOn)
      |>.subset_connectedComponentIn ⟨x, mem_connectedComponent, rfl⟩ ?_
    rintro _ ⟨u, -, rfl⟩
    exact mem_cutSet_end hc u hs
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · set K := connectedComponentIn (Canon.manifoldBoundary 3 ↥P) ⟨c (x, s), hxy⟩
    have hKc : IsPreconnected (Subtype.val '' K) :=
      isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
    have hxK : j x ∈ Subtype.val '' K :=
      ⟨_, mem_connectedComponentIn (hbP.superset (.inl (hjE (mem_range_self x)))), rfl⟩
    -- what is left of the ends and the boundary of the manifold is closed and misses this end
    have hK : Subtype.val '' K ⊆ range j := by
      let R : Set M := c '' {p | p.2 = -s} ∪ (𝓡∂ 3).boundary M
      have : CompactSpace S := isCompact_iff_compactSpace.1 hS
      have hR : IsClosed R := by
        refine IsClosed.union ?_ (Canon.manifoldBoundary_eq_boundary (n := 3) (M := M) ▸
          Canon.isClosed_manifoldBoundary)
        exact TorusFamily.isClosed_image_of_subset_band hc (isClosed_band hS hc)
          (isClosed_eq continuous_snd continuous_const)
          fun p (hp : p.2 = -s) => by rcases hs with rfl | rfl <;> simp [hp]
      have hcov : Subtype.val '' K ⊆ range j ∪ R := by
        rintro _ ⟨w, hw, rfl⟩
        rcases hbP.subset (connectedComponentIn_subset _ _ hw) with ⟨p, hp, hpw⟩ | hwb
        · by_cases hps : p.2 = s
          · exact .inl ⟨p.1, by rw [← hpw]; exact congrArg (fun t => c (p.1, t)) hps.symm⟩
          · refine .inr (.inl ⟨p, ?_, hpw⟩)
            show p.2 = -s
            rcases hp with hp | hp <;> rcases hs with rfl | rfl <;> simp_all
        · exact .inr (.inr hwb)
      intro w hw
      by_contra hwj
      obtain ⟨v, -, ⟨u, rfl⟩, hv⟩ := isPreconnected_closed_iff.1 hKc (range j) R
        (isCompact_range hj.continuous).isClosed hR hcov ⟨_, hxK, mem_range_self x⟩
        ⟨w, hw, (hcov hw).resolve_left hwj⟩
      rcases hv with ⟨q, (hq : q.2 = -s), hqe⟩ | hv
      · have := congrArg Prod.snd (hc.injective hqe)
        simp only [hq] at this
        rcases hs with rfl | rfl <;> norm_num at this
      · have h := hint (mem_range_self (u, s))
        rw [← ModelWithCorners.compl_boundary] at h
        exact h hv
    obtain ⟨u, hu⟩ := hK ⟨z, hz, rfl⟩
    refine ⟨u, ?_, hu⟩
    have hpre : IsPreconnected (j ⁻¹' (Subtype.val '' K)) :=
      hj.isInducing.isPreconnected_image.1 (by rwa [image_preimage_eq_of_subset hK])
    exact hpre.subset_connectedComponent hxK (show u ∈ j ⁻¹' _ from ⟨z, hz, hu.symm⟩)
  · obtain ⟨u, hu, huz⟩ := hz
    have hK : IsPreconnected (Subtype.val ⁻¹' (j '' C) : Set P) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 hjP]
        exact isPreconnected_connectedComponent.image j hj.continuous.continuousOn)
    exact hK.subset_connectedComponentIn ⟨x, mem_connectedComponent, rfl⟩
      (fun w ⟨v, _, hv⟩ => hbP.superset (.inl (hv ▸ hjE (mem_range_self v)))) ⟨u, hu, huz⟩

include hS hc hint hs in
/-- A rim of an essential annulus in the boundary component at an end of the band is a simple
loop of the middle pushed to that end. -/
theorem exists_rim_eq_collar (a : C(Circle × I, ↥(connectedComponentIn (cutSet c) y)))
    (ha : IsEssentialAnnulus a) {e : I} (he : e = 0 ∨ e = 1)
    (hae : a (1, e) ∈ connectedComponentIn
      (Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) y)) ⟨c (x, s), hxy⟩) :
    ∃ δ : C(Circle, ↥S), Injective δ ∧ (∀ z, (a (z, e) : M) = c (δ z, s)) ∧
      ∀ z, (δ z : M) ∈ connectedComponentIn S x := by
  obtain ⟨b, hb, hb0⟩ := ha.exists_collar
  have hrim : ∀ z, a (z, e) ∈ connectedComponentIn
      (Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) y)) ⟨c (x, s), hxy⟩ := by
    intro z
    rw [connectedComponentIn_eq hae]
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    refine (isPreconnected_range (f := fun z => a (z, e)) (by fun_prop)).subset_connectedComponentIn
      (mem_range_self (1 : Circle)) ?_ (mem_range_self z)
    rintro _ ⟨w, rfl⟩
    exact (ha.mem_boundary_iff (w, e)).2 he
  simp only [connectedComponentIn_boundary_piece hS hc hint x hs hxy] at hrim
  choose p hp hpe using hrim
  have hδ : Continuous fun z => (p z).1 :=
    continuous_fst.comp (hc.isEmbedding.continuous_iff.2
      ((continuous_subtype_val.comp (a.continuous.comp
        (continuous_id.prodMk continuous_const))).congr fun z => (hpe z).symm))
  have heq : ∀ z, (a (z, e) : M) = c ((p z).1, s) := fun z => by
    rw [← hpe z, ← (hp z).2]
  refine ⟨⟨_, hδ⟩, fun z w hzw => ?_, heq, fun z => (hp z).1⟩
  have hzw' : a (z, e) = a (w, e) := Subtype.ext
    ((heq z).trans ((congrArg (fun u => c (u, s)) hzw).trans (heq w).symm))
  rw [← hb0, ← hb0] at hzw'
  exact congrArg (fun q : (Circle × I) × ℝ => q.1.1) (hb.injective hzw')

end NormalSurfaces.TorusUniqueness
