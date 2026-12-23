import Canon.Other.Proofs.Lemmas.Manifold.FundamentalClassLocal

/-!
# The degree of a map that is a homeomorphism over an open set with one preimage

A map of closed connected oriented manifolds under which a point has one preimage, near which it
has a continuous section, carries fundamental classes to fundamental classes: its degree is
`± 1`, as the local class of the image is the image of the local class.

## Main results

* `Canon.IsFundamentalClass.map_of_section`
-/

noncomputable section

open Set Topology

namespace Canon

/-- A closed manifold has charts with values in Euclidean space everywhere. -/
theorem IsClosedTopologicalManifold.exists_chartedSpace {n : ℕ} {M : Type} [TopologicalSpace M]
    (h : IsClosedTopologicalManifold n M) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M) := by
  have hmem : ∀ x : M, x ∈ manifoldInterior n M := fun x => h.interior_eq_univ ▸ mem_univ x
  choose c hc using hmem
  exact ⟨{ atlas := range c, chartAt := c, mem_chart_source := hc,
           chart_mem_atlas := mem_range_self }⟩

/-- A map of closed connected manifolds under which the point `p x` has the one preimage `x`,
and which has a continuous section over a neighbourhood of `p x`, carries a fundamental class to
a fundamental class. -/
theorem IsFundamentalClass.map_of_section {m : ℕ} {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [ConnectedSpace X] [ConnectedSpace Y] {a : singularHomology (m + 1) X} {b : singularHomology (m + 1) Y}
    (ha : IsFundamentalClass (m + 1) X a) (hb : IsFundamentalClass (m + 1) Y b) (p : C(X, Y))
    {U : Set Y} (hU : IsOpen U) {x : X} (hx : p x ∈ U) (hfib : ∀ x', p x' = p x → x' = x)
    (g : C(U, X)) (hg : ∀ u, p (g u) = u) :
    IsFundamentalClass (m + 1) Y (singularHomologyMap (m + 1) p a) := by
  have := ha.1.t2Space
  have := hb.1.t2Space
  have := ha.1.compactSpace
  have := hb.1.compactSpace
  obtain ⟨_⟩ := ha.1.exists_chartedSpace
  obtain ⟨_⟩ := hb.1.exists_chartedSpace
  obtain ⟨z, rfl⟩ := cycleClass_surjective (X := X) (n := m) a
  obtain ⟨w, rfl⟩ := cycleClass_surjective (X := Y) (n := m) b
  have hcyc : ∀ {Z : Type} [TopologicalSpace Z] (v : singularCycles Z m) (A : Set Z),
      IsCycleAway A v.1 := fun {Z} _ v A => by
    rw [isCycleAway_succ, show singularBoundary Z m v.1 = 0 from v.2]
    exact zero_mem _
  have hz : pushChain p (m + 1) z.1 ∈ singularCycles Y m := by
    show singularBoundary Y m _ = 0
    rw [← pushChain_singularBoundary, show singularBoundary X m z.1 = 0 from z.2, map_zero]
  set pz : singularCycles Y m := ⟨_, hz⟩
  obtain ⟨k, hk⟩ := hb.bijective.2 (cycleClass Y m pz)
  suffices hu : IsUnit k by
    rw [singularHomologyMap_cycleClass p z hz]
    refine hb.1.isFundamentalClass ?_
    rw [← hk]
    rcases Int.isUnit_iff.1 hu with rfl | rfl
    · simpa using hb.bijective
    · simpa [Function.comp_def] using hb.bijective.comp (Equiv.neg ℤ).bijective
  obtain ⟨v, hv, hwv⟩ := exists_pushChain_isNullAway_sub (isClosed_singleton (x := p x))
    (hU.interior_eq.symm ▸ singleton_subset_iff.2 hx) (hcyc w {p x})
  have hgx : g ⟨p x, hx⟩ = x := hfib _ (hg _)
  have hgv : IsCycleAway {x} (pushChain g (m + 1) v) :=
    hv.pushChain g fun u hu he => hu (show (u : Y) = p x by rw [← hg u, show g u = x from he])
  obtain ⟨l, hl⟩ := ((ha.local_isomorphism x).1 _ hgv)
  have hl' : IsNullAway {p x} (pushChain (subtypeInclusion U) (m + 1) v - l • pz.1) := by
    have := hl.pushChain p (B := {p x}) fun x' hx' he => hx' (hfib x' he)
    rw [map_sub, map_zsmul, ← pushChain_comp,
      show p.comp g = subtypeInclusion U from ContinuousMap.ext hg] at this
    exact this
  have hk' : IsNullAway {p x} (pz.1 - k • w.1) := by
    obtain ⟨c, hc⟩ := (cycleClass_eq_zero_iff (pz - k • w)).1 (by
      rw [map_sub, map_zsmul]; exact sub_eq_zero.2 hk.symm)
    rw [show pz.1 - k • w.1 = singularBoundary Y (m + 1) c from hc.symm]
    exact isNullAway_boundary c
  have h1 : IsNullAway {p x} ((1 - l * k) • w.1) := by
    obtain ⟨c, hc⟩ := hk'
    have hlk : IsNullAway {p x} (l • (pz.1 - k • w.1)) := ⟨l • c, by
      rw [map_zsmul, ← zsmul_sub]; exact zsmul_mem hc l⟩
    have := (hwv.add hl').add hlk
    convert this using 1
    rw [sub_zsmul, one_zsmul, mul_zsmul, zsmul_sub]
    abel
  exact .of_mul_eq_one_right l (sub_eq_zero.1 ((hb.local_isomorphism (p x)).2 _ h1)).symm


end Canon

end
