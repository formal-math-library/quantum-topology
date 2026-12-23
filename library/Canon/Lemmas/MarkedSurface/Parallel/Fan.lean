/-
Two curve diagrams that meet only in marked points form a curve diagram.
-/
import Canon.Lemmas.MarkedSurface.Parallel.FanChart
import Canon.Lemmas.MarkedSurface.GeneralPosition.MarkedHalfPlanar
import Canon.Lemmas.MarkedSurface.PlanarLocal

/-!
# The union of two curve diagrams that meet in marked points

Two curve diagrams `K` and `L` of a Hausdorff space whose common points are marked form a curve
diagram `K ∪ L`.  Away from the common points the charts of `K` or of `L` serve, restricted to
the complement of the other diagram.  At a common marked point `p` the diagram `K` is a star in
one chart and `L` a star in another one, and the rays of `L` are added to the star of `K` one
at a time (`MarkedSurface.exists_chart_union_star`), in planar charts or in half-planar charts;
a point cannot have a planar chart and a half-planar one.

* `MarkedSurface.PlanarAt.union_of_star`, `MarkedSurface.HalfPlanarAt.union_of_star`: the union
  of two stars at a point that is an isolated common point.
* `MarkedSurface.IsCurveDiagram.union_of_inter_subset`: the union of two curve diagrams that
  meet only in marked points.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-! ### The union of two stars -/

/-- Let `X` and `L` be stars at `p` with unit directions `D` and `E`, in planar charts, and let
`p` be their only common point near `p`.  Then `X ∪ L` is a star at `p` in a planar chart, with
unit directions that contain those of `D`. -/
theorem PlanarAt.union_of_star {X L : Set S} {p : S} {D E : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hE : ∀ v ∈ E, ‖v‖ = 1) (hX : PlanarAt X p (star D)) (hL : PlanarAt L p (star E))
    {U : Set S} (hU : U ∈ 𝓝 p) (hXL : X ∩ L ∩ U ⊆ {p}) :
    ∃ D' : Finset ℂ, D ⊆ D' ∧ (∀ u ∈ D', ‖u‖ = 1) ∧ PlanarAt (X ∪ L) p (star D') := by
  obtain ⟨e, hpe, he0, hXe⟩ := hX
  obtain ⟨f, hpf, hf0, hLf⟩ := hL
  rw [image_inter_source_eq_iff] at hXe hLf
  obtain ⟨D', e', hDD', hD', hpe', he'0, hiff⟩ := exists_chart_union_star (T := ℂ) (c := id)
    isometry_id (ℓ := id) continuous_id (P := fun _ => True)
    (fun u hu => ⟨hD u hu, 1, one_pos, trivial⟩) hE (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => trivial) e f hpe hpf he0 hf0 hXe hLf hU hXL (fun _ _ _ _ => trivial)
    (fun D' hD' R Γ a hR hΓ ha hΓR hΓD _ => by
      obtain ⟨G, hG0, hG1, hGD, hGΓ⟩ :=
        exists_homeomorph_straighten (fun u hu => (hD' u hu).1) hR hΓ ha hΓR hΓD
      exact ⟨G, G, fun _ => rfl, hG0, hG1, hGD, hGΓ⟩)
  refine ⟨D', hDD', fun u hu => (hD' u hu).1, e'.restrOpen f.source f.open_source, ⟨hpe', hpf⟩,
    he'0, ?_⟩
  rw [image_inter_source_eq_iff]
  exact fun x hx => hiff x hx

/-- Let `X` and `L` be stars at `p` with unit directions `D` and `E` of the open upper
half-plane, in half-planar charts, and let `p` be their only common point near `p`.  Then
`X ∪ L` is a star at `p` in a half-planar chart, with unit directions of the open upper
half-plane that contain those of `D`. -/
theorem HalfPlanarAt.union_of_star {X L : Set S} {p : S} {D E : Finset ℂ}
    (hD : ∀ u ∈ D, ‖u‖ = 1) (hD' : ∀ u ∈ D, 0 < u.im) (hE : ∀ v ∈ E, ‖v‖ = 1)
    (hE' : ∀ v ∈ E, 0 < v.im) (hX : HalfPlanarAt X p (star D)) (hL : HalfPlanarAt L p (star E))
    {U : Set S} (hU : U ∈ 𝓝 p) (hXL : X ∩ L ∩ U ⊆ {p}) :
    ∃ D' : Finset ℂ, D ⊆ D' ∧ (∀ u ∈ D', ‖u‖ = 1) ∧ (∀ u ∈ D', 0 < u.im) ∧
      HalfPlanarAt (X ∪ L) p (star D') := by
  obtain ⟨e, hpe, he0, hXe⟩ := hX
  obtain ⟨f, hpf, hf0, hLf⟩ := hL
  rw [image_inter_source_eq_iff] at hXe hLf
  have him : ∀ {u : ℂ}, (∃ s : ℝ, 0 < s ∧ 0 < ((s : ℂ) * u).im) → 0 < u.im := by
    rintro u ⟨s, hs, h⟩
    rw [Complex.im_ofReal_mul] at h
    exact (mul_pos_iff_of_pos_left hs).1 h
  obtain ⟨D', e', hDD', hD'', hpe', he'0, hiff⟩ := exists_chart_union_star (T := halfPlane)
    (c := fun z : halfPlane => (z : ℂ)) isometry_subtype_coe (ℓ := halfPlaneFold)
    continuous_halfPlaneFold (P := fun z => 0 < z.im)
    (fun u hu => ⟨hD u hu, 1, one_pos, by
      rw [Complex.im_ofReal_mul, one_mul]
      exact hD' u hu⟩) hE
    (fun v hv s hs => coe_halfPlaneFold (by
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg hs (hE' v hv).le))
    (fun v hv s hs => by
      show 0 < ((s : ℂ) * v).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hs (hE' v hv))
    e f hpe hpf he0 hf0 hXe hLf hU hXL (fun e' x hx h => im_pos_of_charts e' f hx.1 hx.2 h)
    (fun D' hD' R Γ a hR hΓ ha hΓR hΓD hΓP => exists_homeomorph_straighten_halfPlane
      (fun u hu => (hD' u hu).1) (fun u hu => him (hD' u hu).2) hR hΓ ha hΓR hΓD hΓP)
  refine ⟨D', hDD', fun u hu => (hD'' u hu).1, fun u hu => him (hD'' u hu).2,
    e'.restrOpen f.source f.open_source, ⟨hpe', hpf⟩, he'0, ?_⟩
  rw [image_inter_source_eq_iff]
  exact fun x hx => hiff x hx

/-! ### The union of two curve diagrams -/

/-- **Two curve diagrams that meet only in marked points form a curve diagram.** -/
theorem IsCurveDiagram.union_of_inter_subset [T2Space S] {M K L : Set S}
    (hK : IsCurveDiagram M K) (hL : IsCurveDiagram M L) (h : K ∩ L ⊆ M) :
    IsCurveDiagram M (K ∪ L) := by
  have hKc : IsClosed K := hK.isCompact.isClosed
  have hLc : IsClosed L := hL.isCompact.isClosed
  have heqK : K ∩ Lᶜ = (K ∪ L) ∩ Lᶜ := by
    rw [union_inter_distrib_right, inter_compl_self, union_empty]
  have heqL : L ∩ Kᶜ = (K ∪ L) ∩ Kᶜ := by
    rw [union_inter_distrib_right, inter_compl_self, empty_union]
  refine ⟨hK.isCompact.union hL.isCompact, fun p hp hpM => ?_, fun p hp hpM => ?_, ?_⟩
  · -- a point that is not marked lies on one of the two diagrams only
    rcases hp with hpK | hpL
    · have hpL : p ∈ Lᶜ := fun hpL => hpM (h ⟨hpK, hpL⟩)
      exact (hK.unmarked p hpK hpM).imp (fun hP => hP.of_inter_eq hLc.isOpen_compl hpL heqK)
        fun hP => hP.of_inter_eq hLc.isOpen_compl hpL heqK
    · have hpK : p ∈ Kᶜ := fun hpK => hpM (h ⟨hpK, hpL⟩)
      exact (hL.unmarked p hpL hpM).imp (fun hP => hP.of_inter_eq hKc.isOpen_compl hpK heqL)
        fun hP => hP.of_inter_eq hKc.isOpen_compl hpK heqL
  · by_cases hpK : p ∈ K
    · by_cases hpL : p ∈ L
      · -- a common marked point: the star of `K` and the rays of `L`
        obtain ⟨D, hDne, hDu, hKp⟩ := hK.marked p hpK hpM
        obtain ⟨E, -, hEu, hLp⟩ := hL.marked p hpL hpM
        have hcl : IsClosed ((K ∩ M) \ {p}) := (hK.finite_marked.subset sdiff_subset).isClosed
        have hU : ((K ∩ M) \ {p})ᶜ ∈ 𝓝 p := hcl.isOpen_compl.mem_nhds fun hp' => hp'.2 rfl
        have hKLU : K ∩ L ∩ ((K ∩ M) \ {p})ᶜ ⊆ {p} := by
          rintro x ⟨hx, hxU⟩
          by_contra hxp
          exact hxU ⟨⟨hx.1, h hx⟩, hxp⟩
        rcases hKp with hKp | ⟨hDim, hKp⟩ <;> rcases hLp with hLp | ⟨hEim, hLp⟩
        · obtain ⟨D', hDD', hD'u, hP⟩ := hKp.union_of_star hDu hEu hLp hU hKLU
          exact ⟨D', hDne.mono hDD', hD'u, Or.inl hP⟩
        · exact absurd hKp (not_planarAt_of_halfPlanarAt hLp)
        · exact absurd hLp (not_planarAt_of_halfPlanarAt hKp)
        · obtain ⟨D', hDD', hD'u, hD'im, hP⟩ :=
            hKp.union_of_star hDu hDim hEu hEim hLp hU hKLU
          exact ⟨D', hDne.mono hDD', hD'u, Or.inr ⟨hD'im, hP⟩⟩
      · obtain ⟨D, hDne, hDu, hKp⟩ := hK.marked p hpK hpM
        exact ⟨D, hDne, hDu, hKp.imp (fun hP => hP.of_inter_eq hLc.isOpen_compl hpL heqK)
          fun hP => ⟨hP.1, hP.2.of_inter_eq hLc.isOpen_compl hpL heqK⟩⟩
    · have hpL : p ∈ L := hp.resolve_left hpK
      obtain ⟨E, hEne, hEu, hLp⟩ := hL.marked p hpL hpM
      exact ⟨E, hEne, hEu, hLp.imp (fun hP => hP.of_inter_eq hKc.isOpen_compl hpK heqL)
        fun hP => ⟨hP.1, hP.2.of_inter_eq hKc.isOpen_compl hpK heqL⟩⟩
  · rw [union_inter_distrib_right]
    exact hK.finite_marked.union hL.finite_marked

end MarkedSurface
