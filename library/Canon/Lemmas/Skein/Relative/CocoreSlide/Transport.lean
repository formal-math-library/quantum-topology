/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.CocorePush.Equiv
import Canon.Lemmas.Skein.Relative.PlaneLift

/-!
# Transport of relative framed links by a diffeomorphism of the plane

Let `D` be a smooth embedding of the plane in a surface `F`, and let `H` be a diffeomorphism of
the plane which is the identity outside a disc of radius less than `1`.  Its lift
`Skein.Dent.planeLift D (fun p => H p.1)` to the thickened surface `F × [0, 1]` moves the points
over the image of the open unit disc horizontally and fixes all the other points.  It maps the
dented thickened surface `Skein.Dent.dented D` to itself, and the complement of the cocore over
`D w` to the complement of the cocore over `D (H w)`.  So it carries relative framed links of
the dented thickened surface to such links, and isotopies of bands in the complement of one
cocore to isotopies of bands in the complement of the other.

## Main results

* `Skein.Dent.isRegionPush_planeLift`: the lift is a push of regions (`Skein.IsRegionPush`) as
  soon as it maps one region into the other.
* `Skein.Dent.isRelLink_planeLift_image`: relative framed links of the dented thickened surface.
* `Skein.Dent.relBandIsotopic_planeLift_image`: isotopies of bands in the complement of a
  cocore.
* `Skein.Dent.planeLift_image_eq_self`: the subsets of the complement of the open cylinder are
  fixed.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace Dent

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {D : EuclideanSpace ℝ (Fin 2) → F}

/-! ### The lift on the dented thickened surface and on the cocores -/

/-- An injective map of the plane which is the identity outside a disc of radius less than `1`
maps the closed unit disc into itself. -/
theorem norm_apply_le_one {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hH : Injective H) {r : ℝ} (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 1) : ‖H z‖ ≤ 1 := by
  by_contra h
  have h1 : H (H z) = H z := hid _ (hr.le.trans (not_le.1 h).le)
  rw [hH h1] at h
  exact h hz

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- The lift of a map of the plane which is the identity outside a disc of radius less than `1`
fixes the points of the complement of the open cylinder. -/
theorem planeLift_eq_self_of_mem_outer (hD : Injective D)
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : r < 1)
    (hid : ∀ u, r ≤ ‖u‖ → H u = u) {x : F × unitInterval} (hx : x ∈ outer D) :
    planeLift D (fun p => H p.1) x = x := by
  by_cases hx1 : x.1 ∈ range D
  · obtain ⟨z, hz⟩ := hx1
    obtain ⟨x1, t⟩ := x
    obtain rfl : D z = x1 := hz
    have hz1 : 1 ≤ ‖z‖ := by
      by_contra h
      exact hx.1 (mem_image_of_mem D (mem_ball_zero_iff.2 (not_le.1 h)))
    exact planeLift_eq_self hD (hid z (hr.le.trans hz1))
  · exact planeLift_of_notMem _ hx1

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- The lift of an injective map of the plane which is the identity outside a disc of radius
less than `1` maps the dented thickened surface into itself. -/
theorem planeLift_mem_dented (hD : Injective D)
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH : Injective H) {r : ℝ}
    (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u) {x : F × unitInterval} (hx : x ∈ dented D) :
    planeLift D (fun p => H p.1) x ∈ dented D := by
  rcases hx with hx | hx
  · rw [planeLift_eq_self_of_mem_outer hD hr hid hx]
    exact Or.inl hx
  · obtain ⟨x1, t⟩ := x
    obtain ⟨⟨z, hz, rfl⟩, ht⟩ := hx
    rw [planeLift_apply hD]
    exact Or.inr ⟨mem_image_of_mem D (mem_closedBall_zero_iff.2
      (norm_apply_le_one hH hr hid (mem_closedBall_zero_iff.1 hz))), ht⟩

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- The lift of an injective map `H` of the plane maps the complement of the cocore over `D w`
into the complement of the cocore over `D (H w)`. -/
theorem planeLift_notMem_cocore (hD : Injective D)
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH : Injective H)
    (w : EuclideanSpace ℝ (Fin 2)) {x : F × unitInterval} (hx : x ∉ cocore D w) :
    planeLift D (fun p => H p.1) x ∉ cocore D (H w) := by
  intro hmem
  by_cases hx1 : x.1 ∈ range D
  · obtain ⟨z, hz⟩ := hx1
    obtain ⟨x1, t⟩ := x
    obtain rfl : D z = x1 := hz
    rw [planeLift_apply hD] at hmem
    have hzw : z = w := hH (hD hmem.1)
    exact hx ⟨by rw [hzw], hmem.2⟩
  · rw [planeLift_of_notMem _ hx1] at hmem
    exact hx1 ⟨H w, hmem.1.symm⟩

/-! ### The lift as a push of regions -/

/-- The lift of a smooth map of the plane which is the identity outside a disc is smooth. -/
theorem contMDiff_planeLift_of_eq_self [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH : ContDiff ℝ ∞ H) {r : ℝ}
    (hid : ∀ u, r ≤ ‖u‖ → H u = u) :
    ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ (planeLift D (fun p => H p.1)) := by
  have h1 := contMDiff_planeLift hJ hD (G := fun q => H q.2.1)
    (hH.comp (contDiff_fst.comp contDiff_snd))
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) fun _ z _ hz => hid z (by
      rw [mem_closedBall_zero_iff, not_le] at hz
      exact hz.le)
  exact h1.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)

/-- **The lift is a push of regions.**  The lift of a diffeomorphism of the plane which is the
identity outside a disc of radius less than `1` pushes every part of a region `N` into a region
`N'` as soon as it maps `N` into `N'`, for framed points on the boundary circle of the disc. -/
theorem isRegionPush_planeLift [T2Space F] [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {H H₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH : ContDiff ℝ ∞ H)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₁H : ∀ u, H₁ (H u) = u) (hHH₁ : ∀ u, H (H₁ u) = u) {r : ℝ}
    (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u) {k : ℕ} {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, (ξ i t).1 ∈ D '' Metric.sphere 0 1)
    {N N' C : Set (F × unitInterval)} (hmaps : ∀ x ∈ N, planeLift D (fun p => H p.1) x ∈ N') :
    IsRegionPush (J.prod (𝓡∂ 1)) N N' ξ C (planeLift D (fun p => H p.1)) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hid₁ : ∀ u, r ≤ ‖u‖ → H₁ u = u := fun u hu => by
    have h := hH₁H u
    rwa [hid u hu] at h
  refine ⟨contMDiff_planeLift_of_eq_self hJ hD hH hid,
    ⟨planeLift D (fun p => H₁ p.1), contMDiff_planeLift_of_eq_self hJ hD hH₁ hid₁,
      planeLift_planeLift hinj fun p => hH₁H p.1, planeLift_planeLift hinj fun p => hHH₁ p.1⟩,
    ⟨univ, isOpen_univ, subset_univ _, fun x hx => hmaps x hx.1⟩, fun i t ht => ?_⟩
  obtain ⟨z, hz, hzξ⟩ := hc i t ht
  have hξ : ξ i t = (D z, (ξ i t).2) := Prod.ext hzξ.symm rfl
  rw [hξ]
  exact planeLift_eq_self hinj (hid z (by
    rw [mem_sphere_zero_iff_norm.1 hz]
    exact hr.le))

/-! ### Transport of links and of isotopies of bands -/

/-- The lift of a diffeomorphism of the plane which is the identity outside a disc of radius
less than `1` carries parametrisations of relative framed links of the dented thickened surface
to such parametrisations. -/
theorem isRelLinkParam_planeLift [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {H H₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH : ContDiff ℝ ∞ H)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₁H : ∀ u, H₁ (H u) = u) (hHH₁ : ∀ u, H (H₁ u) = u) {r : ℝ}
    (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u) {k : ℕ} {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {n m : ℕ} {b : Fin n → ℝ × ℝ → F × unitInterval}
    {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a) :
    IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ
      (fun i q => planeLift D (fun p => H p.1) (b i q))
      (fun j q => planeLift D (fun p => H p.1) (a j q)) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hHinj : Injective H := LeftInverse.injective hH₁H
  exact h.regionPush
    (isRegionPush_planeLift hJ hD hH hH₁ hH₁H hHH₁ hr hid (fun i t ht => (hc i t ht).1)
      fun x hx => planeLift_mem_dented hinj hHinj hr hid hx)
    fun i t ht => circle_prod_subset_regionBoundary_dent hD.contMDiff.continuous hinj
      (hc i t ht).1 (by linarith [(hc i t ht).2])

/-- (T1) The lift of a diffeomorphism of the plane which is the identity outside a disc of
radius less than `1` carries relative framed links of the dented thickened surface to such
links. -/
theorem isRelLink_planeLift_image [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {H H₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH : ContDiff ℝ ∞ H)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₁H : ∀ u, H₁ (H u) = u) (hHH₁ : ∀ u, H (H₁ u) = u) {r : ℝ}
    (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u) {k : ℕ} {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {K : Set (F × unitInterval)} (hK : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D) ξ K) :
    Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D) ξ (planeLift D (fun p => H p.1) '' K) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hK
  exact ⟨n, m, _, _, isRelLinkParam_planeLift hJ hD hH hH₁ hH₁H hHH₁ hr hid hc hp,
    image_bandSet_union_arcSet _ b a⟩

/-- (T2) The lift of a diffeomorphism `H` of the plane which is the identity outside a disc of
radius less than `1` carries isotopies of bands in the complement of the cocore over `D w` to
isotopies of bands in the complement of the cocore over `D (H w)`. -/
theorem relBandIsotopic_planeLift_image [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {H H₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH : ContDiff ℝ ∞ H)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₁H : ∀ u, H₁ (H u) = u) (hHH₁ : ∀ u, H (H₁ u) = u) {r : ℝ}
    (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u) (w : EuclideanSpace ℝ (Fin 2)) {k : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {K L : Set (F × unitInterval)}
    (h : Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ cocore D w) ξ K L) :
    Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ cocore D (H w)) ξ
      (planeLift D (fun p => H p.1) '' K) (planeLift D (fun p => H p.1) '' L) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hHinj : Injective H := LeftInverse.injective hH₁H
  obtain ⟨C, -, -, -, -, hpush⟩ := h.exists_regionPush
  refine hpush _ _
    (isRegionPush_planeLift hJ hD hH hH₁ hH₁H hHH₁ hr hid (fun i t ht => (hc i t ht).1)
      fun x hx => ⟨planeLift_mem_dented hinj hHinj hr hid hx.1,
        planeLift_notMem_cocore hinj hHinj w hx.2⟩) fun i t ht => ?_
  refine (mem_regionBoundary_diff_iff (CocorePush.isClosed_cocore D (H w)) fun hmem => ?_).2
    (circle_prod_subset_regionBoundary_dent hD.contMDiff.continuous hinj (hc i t ht).1
      (by linarith [(hc i t ht).2]))
  have h1 : (3 / 4 : ℝ) ≤ ((ξ i t).2 : ℝ) := hmem.2
  linarith [(hc i t ht).2]

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- (T3) The lift of a map of the plane which is the identity outside a disc of radius less
than `1` fixes the subsets of the complement of the open cylinder. -/
theorem planeLift_image_eq_self (hD : Injective D)
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : r < 1)
    (hid : ∀ u, r ≤ ‖u‖ → H u = u) {L : Set (F × unitInterval)} (hL : L ⊆ outer D) :
    planeLift D (fun p => H p.1) '' L = L :=
  (image_congr fun _ hx => planeLift_eq_self_of_mem_outer hD hr hid (hL hx)).trans
    (image_id' L)

end Dent

end Skein
