/-
A curve diagram of the closed disc has finitely many numberings.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Cross
import Canon.Lemmas.MarkedSurface.RoundCircle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Convex

/-!
# Finiteness of the set of numberings

A numbering of the complement of `K` vanishes on `K` and is constant on every preconnected set
that misses `K`.  If the space is compact and every point has a neighbourhood whose part off `K`
is covered by finitely many such sets, then finitely many such sets cover the whole complement
of `K`, and a numbering is determined by its values on them: the set of numberings is finite.

A curve diagram of the closed unit disc with marked points on the unit circle has this local
property.  Near a point off the diagram a small round disc misses the diagram.  In a chart at a
point of the diagram, the diagram is a union of lines through the origin (one line, the two axes
of a cross, or, in a half-plane chart at a marked point, the lines that carry the rays of a
star), and the lines cut a small disc into finitely many convex sectors, one for each choice of
a side of every line.

* `MarkedSurface.finite_setOf_forall_isNumberingAt`: the general statement.
* `MarkedSurface.exists_finite_convex_cover`: the sectors cut out of a convex set by finitely
  many lines through the origin.
* `MarkedSurface.finite_setOf_isNumbering`: a curve diagram of the closed unit disc has finitely
  many numberings.
-/

open Topology Filter Set Metric

namespace MarkedSurface

section General

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {M K : Set S}

/-- In a compact space, if every point has a neighbourhood whose part off `K` is covered by
finitely many preconnected sets that miss `K`, then the complement of `K` has finitely many
numberings: a numbering is determined by its sets of values on finitely many of these sets. -/
theorem finite_setOf_forall_isNumberingAt [CompactSpace S]
    (h : ∀ z : S, ∃ W ∈ 𝓝 z, ∃ G : Set (Set S), G.Finite ∧
      (∀ Q ∈ G, IsPreconnected Q ∧ Q ⊆ Kᶜ) ∧ W \ K ⊆ ⋃₀ G) :
    {χ : S → ZMod 3 | ∀ z, IsNumberingAt M K χ z}.Finite := by
  choose W hW G hfin hpre hcov using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover W fun z _ => hW z
  have hall : (⋃ z ∈ t, G z).Finite := t.finite_toSet.biUnion fun z _ => hfin z
  have := hall.to_subtype
  refine Set.Finite.of_injOn (f := fun χ (Q : ↥(⋃ z ∈ t, G z)) => χ '' (Q : Set S)) (t := univ)
    (fun _ _ => mem_univ _) ?_ finite_univ
  intro χ hχ χ' hχ' heq
  funext w
  by_cases hw : w ∈ K
  · rw [(hχ w).1 hw, (hχ' w).1 hw]
  · obtain ⟨z, hz, hwz⟩ : ∃ z ∈ t, w ∈ W z := by simpa using ht (mem_univ w)
    obtain ⟨Q, hQ, hwQ⟩ := hcov z ⟨hwz, hw⟩
    have hQall : Q ∈ ⋃ z ∈ t, G z := mem_biUnion hz hQ
    have hQeq : χ '' Q = χ' '' Q := congrFun heq ⟨Q, hQall⟩
    obtain ⟨w', hw'Q, hw'⟩ : χ w ∈ χ' '' Q := hQeq ▸ mem_image_of_mem χ hwQ
    rw [← hw']
    exact eq_of_isNumberingAt (hpre z Q hQ).1 (fun y hy => (hpre z Q hQ).2 hy) (fun y _ => hχ' y)
      hw'Q hwQ

/-- A finite cover by preconnected sets of the part off the model set `A` of an open set `V` in
the image of a chart, in which `K` is `A`, pulls back to such a cover of the part off `K` of a
neighbourhood of each point of the chart over `V`. -/
theorem exists_finite_preconnected_cover_of_chart (e : OpenPartialHomeomorph S T) {K : Set S}
    {A : Set T} {z : S} (hz : z ∈ e.source) (hK : ∀ w ∈ e.source, (w ∈ K ↔ e w ∈ A))
    {V : Set T} (hV : IsOpen V) (hVt : V ⊆ e.target) (hzV : e z ∈ V) {F : Set (Set T)}
    (hfin : F.Finite) (hpre : ∀ P ∈ F, IsPreconnected P ∧ P ⊆ V \ A) (hcov : V \ A ⊆ ⋃₀ F) :
    ∃ W ∈ 𝓝 z, ∃ G : Set (Set S), G.Finite ∧
      (∀ Q ∈ G, IsPreconnected Q ∧ Q ⊆ Kᶜ) ∧ W \ K ⊆ ⋃₀ G := by
  refine ⟨e.source ∩ e ⁻¹' V, (e.isOpen_inter_preimage hV).mem_nhds ⟨hz, hzV⟩,
    (fun P => e.symm '' P) '' F, hfin.image _, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    refine ⟨(hpre P hP).1.image _
      (e.continuousOn_symm.mono fun u hu => hVt ((hpre P hP).2 hu).1), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ huK
    have hut : u ∈ e.target := hVt ((hpre P hP).2 hu).1
    have huA := (hK _ (e.map_target hut)).1 huK
    rw [e.right_inv hut] at huA
    exact ((hpre P hP).2 hu).2 huA
  · rintro w ⟨⟨hws, hwV⟩, hwK⟩
    obtain ⟨P, hP, hwP⟩ := hcov ⟨hwV, fun h => hwK ((hK w hws).2 h)⟩
    exact ⟨e.symm '' P, ⟨P, hP, rfl⟩, e w, hwP, e.left_inv hws⟩

end General

/-! ### Sectors -/

/-- The subset of a subspace `X` of the plane that corresponds to a set `P` is preconnected if
`X ∩ P` is convex. -/
theorem isPreconnected_preimage_val {X P : Set ℂ} (h : Convex ℝ (X ∩ P)) :
    IsPreconnected (Subtype.val ⁻¹' P : Set X) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
  exact h.isPreconnected

/-- **Sectors.**  Finitely many lines through the origin, the line in the direction `d` being
`{u | d.re * u.im - d.im * u.re = 0}`, cut a convex set `C` into finitely many convex pieces:
the points of `C` on none of the lines are covered by finitely many convex subsets of `C` that
miss all the lines, one for each choice of a side of every line. -/
theorem exists_finite_convex_cover (dirs : Finset ℂ) {C : Set ℂ} (hC : Convex ℝ C) :
    ∃ F : Set (Set ℂ), F.Finite ∧
      (∀ P ∈ F, Convex ℝ P ∧ P ⊆ C ∧ ∀ u ∈ P, ∀ d ∈ dirs, d.re * u.im - d.im * u.re ≠ 0) ∧
      ∀ u ∈ C, (∀ d ∈ dirs, d.re * u.im - d.im * u.re ≠ 0) → u ∈ ⋃₀ F := by
  classical
  refine ⟨(fun s : Finset ℂ => C ∩ ⋂ d ∈ dirs,
      {u : ℂ | 0 < (if d ∈ s then (1 : ℝ) else -1) * (d.re * u.im - d.im * u.re)}) ''
      (dirs.powerset : Set (Finset ℂ)), (Finset.finite_toSet _).image _, ?_, fun u hu hne => ?_⟩
  · rintro _ ⟨s, -, rfl⟩
    refine ⟨hC.inter (convex_iInter₂ fun d _ => ?_), inter_subset_left, fun u hu d hd h0 => ?_⟩
    · have h := convex_setOf_lt_re_im (-((if d ∈ s then (1 : ℝ) else -1) * d.im))
        ((if d ∈ s then (1 : ℝ) else -1) * d.re) 0
      have heq : ∀ u : ℂ, (if d ∈ s then (1 : ℝ) else -1) * (d.re * u.im - d.im * u.re) =
          -((if d ∈ s then (1 : ℝ) else -1) * d.im) * u.re +
            (if d ∈ s then (1 : ℝ) else -1) * d.re * u.im := fun u => by ring
      simp only [heq]
      exact h
    · have h := mem_iInter₂.1 hu.2 d hd
      rw [mem_ofPred_eq, h0, mul_zero] at h
      exact lt_irrefl 0 h
  · refine ⟨_, ⟨dirs.filter fun d => 0 < d.re * u.im - d.im * u.re,
      Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), rfl⟩, hu,
      mem_iInter₂.2 fun d hd => ?_⟩
    rw [mem_ofPred_eq]
    by_cases hpos : 0 < d.re * u.im - d.im * u.re
    · rw [if_pos (Finset.mem_filter.2 ⟨hd, hpos⟩), one_mul]
      exact hpos
    · have hmem : d ∉ dirs.filter fun d => 0 < d.re * u.im - d.im * u.re := fun h =>
        hpos (Finset.mem_filter.1 h).2
      rw [if_neg hmem]
      have := lt_of_le_of_ne (not_lt.1 hpos) (hne d hd)
      linarith

/-- In a planar chart in which `K` is a union of finitely many lines through the origin, the
part off `K` of a neighbourhood of the point is covered by finitely many preconnected sets that
miss `K`: the sectors of a small disc in the chart. -/
theorem exists_finite_preconnected_cover_of_planarAt {S : Type*} [TopologicalSpace S]
    {K : Set S} {z : S} {A : Set ℂ} (dirs : Finset ℂ)
    (hA : ∀ u, u ∈ A ↔ ∃ d ∈ dirs, d.re * u.im - d.im * u.re = 0) (h : PlanarAt K z A) :
    ∃ W ∈ 𝓝 z, ∃ G : Set (Set S), G.Finite ∧
      (∀ Q ∈ G, IsPreconnected Q ∧ Q ⊆ Kᶜ) ∧ W \ K ⊆ ⋃₀ G := by
  obtain ⟨e, hz, hz0, hKe⟩ := h
  rw [image_inter_source_eq_iff] at hKe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e z) (e.map_source hz)
  obtain ⟨F, hfin, hP, hcov⟩ := exists_finite_convex_cover dirs (convex_ball (e z) ε)
  refine exists_finite_preconnected_cover_of_chart e hz hKe isOpen_ball hball
    (mem_ball_self hε) hfin (fun P hPmem => ⟨(hP P hPmem).1.isPreconnected, fun u hu =>
      ⟨(hP P hPmem).2.1 hu, fun huA => ?_⟩⟩) fun u hu => hcov u hu.1 fun d hd h0 =>
      hu.2 ((hA u).2 ⟨d, hd, h0⟩)
  obtain ⟨d, hd, h0⟩ := (hA u).1 huA
  exact (hP P hPmem).2.2 u hu d hd h0

/-- In a half-plane chart in which `K` is, within the closed upper half-plane, a union of
finitely many lines through the origin, the part off `K` of a neighbourhood of the point is
covered by finitely many preconnected sets that miss `K`: the sectors of a small half-disc in
the chart. -/
theorem exists_finite_preconnected_cover_of_halfPlanarAt {S : Type*} [TopologicalSpace S]
    {K : Set S} {z : S} {A : Set ℂ} (dirs : Finset ℂ)
    (hA : ∀ u : ℂ, 0 ≤ u.im → (u ∈ A ↔ ∃ d ∈ dirs, d.re * u.im - d.im * u.re = 0))
    (h : HalfPlanarAt K z A) :
    ∃ W ∈ 𝓝 z, ∃ G : Set (Set S), G.Finite ∧
      (∀ Q ∈ G, IsPreconnected Q ∧ Q ⊆ Kᶜ) ∧ W \ K ⊆ ⋃₀ G := by
  obtain ⟨e, hz, -, hKe⟩ := h
  rw [image_inter_source_eq_iff] at hKe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e z) (e.map_source hz)
  have hballeq : ball (e z) ε = Subtype.val ⁻¹' ball ((e z : halfPlane) : ℂ) ε := by
    ext u
    simp [Subtype.dist_eq]
  obtain ⟨F, hfin, hP, hcov⟩ :=
    exists_finite_convex_cover dirs (convex_ball ((e z : halfPlane) : ℂ) ε)
  refine exists_finite_preconnected_cover_of_chart e hz hKe isOpen_ball hball
    (mem_ball_self hε) (F := (fun P : Set ℂ => (Subtype.val ⁻¹' P : Set halfPlane)) '' F)
    (hfin.image _) ?_ fun u hu => ?_
  · rintro _ ⟨P, hPmem, rfl⟩
    refine ⟨isPreconnected_preimage_val ((convex_halfSpace_im_ge 0).inter (hP P hPmem).1),
      fun u hu => ⟨?_, fun huA => ?_⟩⟩
    · rw [hballeq]
      exact (hP P hPmem).2.1 hu
    · obtain ⟨d, hd, h0⟩ := (hA u u.2).1 huA
      exact (hP P hPmem).2.2 u hu d hd h0
  · have hu1 : (u : ℂ) ∈ ball ((e z : halfPlane) : ℂ) ε := by
      have := hu.1
      rwa [hballeq] at this
    obtain ⟨P, hPmem, huP⟩ := hcov u hu1 fun d hd h0 => hu.2 ((hA u u.2).2 ⟨d, hd, h0⟩)
    exact ⟨_, ⟨P, hPmem, rfl⟩, huP⟩

/-! ### The closed disc -/

/-- In the closed upper half-plane, a star of rays that point into the open upper half-plane is
the union of the lines that carry the rays. -/
theorem mem_star_iff_of_im_nonneg {dirs : Finset ℂ} (hd : ∀ d ∈ dirs, 0 < d.im) {u : ℂ}
    (hu : 0 ≤ u.im) : u ∈ star dirs ↔ ∃ d ∈ dirs, d.re * u.im - d.im * u.re = 0 := by
  constructor
  · rintro ⟨d, hdm, t, -, rfl⟩
    refine ⟨d, hdm, ?_⟩
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rintro ⟨d, hdm, h0⟩
    have hdpos := hd d hdm
    refine ⟨d, hdm, u.im / d.im, div_nonneg hu hdpos.le, ?_⟩
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp
      linarith
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp

/-- **Finiteness of the set of numberings.**  A curve diagram of the closed unit disc with
marked points on the unit circle has finitely many numberings. -/
theorem finite_setOf_isNumbering {M K : Set (closedBall (0 : ℂ) 1)}
    (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) (hK : IsCurveDiagram M K) (b : closedBall (0 : ℂ) 1) :
    {χ : closedBall (0 : ℂ) 1 → ZMod 3 | IsNumbering M K b χ}.Finite := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine (finite_setOf_forall_isNumberingAt (M := M) (K := K) fun z => ?_).subset
    fun χ hχ => hχ.2
  by_cases hz : z ∈ K
  · by_cases hzM : z ∈ M
    · obtain ⟨dirs, -, -, h | ⟨hpos, h⟩⟩ := hK.marked z hz hzM
      · obtain ⟨e, he, -⟩ := h
        exact absurd ⟨e, he⟩ (not_exists_chart_closedBall_of_norm_eq_one (hM z hzM))
      · exact exists_finite_preconnected_cover_of_halfPlanarAt dirs
          (fun u hu => mem_star_iff_of_im_nonneg hpos hu) h
    · rcases hK.unmarked z hz hzM with h | h
      · exact exists_finite_preconnected_cover_of_planarAt {1} (fun u => by simp) h
      · exact exists_finite_preconnected_cover_of_planarAt {1, Complex.I}
          (fun u => by simp [cross, or_comm]) h
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isCompact.isClosed.isOpen_compl z hz
    refine ⟨ball z ε, ball_mem_nhds z hε, {ball z ε}, finite_singleton _, ?_,
      fun w hw => ⟨ball z ε, rfl, hw.1⟩⟩
    rintro Q rfl
    refine ⟨?_, hball⟩
    have hballeq : ball z ε = Subtype.val ⁻¹' ball (z : ℂ) ε := by
      ext w
      simp [Subtype.dist_eq]
    rw [hballeq]
    exact isPreconnected_preimage_val ((convex_closedBall (0 : ℂ) 1).inter (convex_ball _ _))

end MarkedSurface
