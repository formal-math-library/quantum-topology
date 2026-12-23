/-
The unmarked part of a curve diagram without crossings is covered by finitely many open arcs.
-/
import Canon.Lemmas.MarkedSurface.OpenArcStar
import Canon.Lemmas.MarkedSurface.OpenArcHalfStar

/-!
# The cover of a curve diagram without crossings by open arcs

A curve diagram `K` without crossings is, away from its marked points, a one-dimensional
manifold: the set `K \ M` is covered by finitely many open arcs, images of open embeddings of
the real line. The marked points on `K` are limits of unmarked points of `K`.

## Main results

* `MarkedSurface.IsCurveDiagram.exists_finite_cover_isOpenEmbedding`: the finite cover by open
  arcs.
* `MarkedSurface.IsCurveDiagram.mem_closure_diff`: a marked point on a curve diagram is a limit
  of unmarked points of the diagram.
-/

open Topology

namespace MarkedSurface

section diagrams

variable {S : Type*} [TopologicalSpace S]

/-- Around every point of a curve diagram without crossings there is an open set in which the
unmarked part of the diagram is covered by finitely many open arcs of the unmarked part. -/
theorem IsCurveDiagram.exists_isOpenEmbedding_near [T2Space S] {M K : Set S}
    (hK : IsCurveDiagram M K) (hc : ∀ p, ¬ IsCrossing M K p) {p : S} (hp : p ∈ K) :
    ∃ (O : Set S) (F : Set (ℝ → ↥(K \ M))), IsOpen O ∧ p ∈ O ∧ F.Finite ∧
      (∀ φ ∈ F, IsOpenEmbedding φ) ∧
      ∀ x : ↥(K \ M), (x : S) ∈ O → ∃ φ ∈ F, x ∈ Set.range φ := by
  have hfin : ((K ∩ M) \ {p}).Finite := hK.finite_marked.subset fun _ hx => hx.1
  have hO₀ : IsOpen (((K ∩ M) \ {p})ᶜ) := hfin.isClosed.isOpen_compl
  have hpO₀ : p ∈ ((K ∩ M) \ {p})ᶜ := fun h => h.2 rfl
  have hsub : K ∩ M ∩ ((K ∩ M) \ {p})ᶜ ⊆ {p} := fun x hx =>
    by_contra fun hxp => hx.2 ⟨hx.1, hxp⟩
  by_cases hpM : p ∈ M
  · have hM : K ∩ M ∩ ((K ∩ M) \ {p})ᶜ = {p} :=
      hsub.antisymm fun x hx => by
        rw [Set.mem_singleton_iff.1 hx]
        exact ⟨⟨hp, hpM⟩, hpO₀⟩
    obtain ⟨dirs, -, hdirs, h | ⟨-, h⟩⟩ := hK.marked p hp hpM
    · exact PlanarAt.exists_isOpenEmbedding_of_star hdirs h ⟨_, hO₀, hpO₀, hM⟩
    · exact HalfPlanarAt.exists_isOpenEmbedding_of_star hdirs h ⟨_, hO₀, hpO₀, hM⟩
  · have hM : K ∩ M ∩ ((K ∩ M) \ {p})ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx =>
        hpM (Set.mem_singleton_iff.1 (hsub hx) ▸ hx.1.2)
    rcases hK.unmarked p hp hpM with h | h
    · exact PlanarAt.exists_isOpenEmbedding_of_line h ⟨_, hO₀, hpO₀, hM⟩
    · exact absurd ⟨hp, hpM, h⟩ (hc p)

/-- A curve diagram without crossings, with its marked points removed, is covered by
finitely many open arcs. -/
theorem IsCurveDiagram.exists_finite_cover_isOpenEmbedding [T2Space S] {M K : Set S}
    (hK : IsCurveDiagram M K) (hc : ∀ p, ¬ IsCrossing M K p) :
    ∃ F : Set (ℝ → ↥(K \ M)), F.Finite ∧ (∀ φ ∈ F, IsOpenEmbedding φ) ∧
      ⋃ φ ∈ F, Set.range φ = Set.univ := by
  choose O F hO hpO hFfin hFemb hFcov using
    fun (p : S) (hp : p ∈ K) => hK.exists_isOpenEmbedding_near hc hp
  obtain ⟨t, ht⟩ := hK.isCompact.elim_nhds_subcover' O
    fun p hp => (hO p hp).mem_nhds (hpO p hp)
  refine ⟨⋃ x ∈ t, F x x.2, t.finite_toSet.biUnion fun x _ => hFfin x x.2, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨x, hx, hφx⟩ := Set.mem_iUnion₂.1 hφ
    exact hFemb x x.2 φ hφx
  · refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht y.2.1)
    obtain ⟨φ, hφ, hyφ⟩ := hFcov x x.2 y hyx
    exact Set.mem_iUnion₂.2 ⟨φ, Set.mem_iUnion₂.2 ⟨x, hx, hφ⟩, hyφ⟩

/-- A point of a finite set of a `T1` space has an open neighbourhood that contains no other
point of the set. -/
private theorem exists_isOpen_inter_subset_singleton [T1Space S] {A : Set S} (hA : A.Finite)
    (m : S) : ∃ O : Set S, IsOpen O ∧ m ∈ O ∧ ∀ x ∈ A, x ∈ O → x = m := by
  refine ⟨(A \ {m})ᶜ, (hA.subset Set.sdiff_subset).isClosed.isOpen_compl, fun h => h.2 rfl,
    fun x hx hxO => ?_⟩
  by_contra hne
  exact hxO ⟨hx, hne⟩

/-- A point of `K` near a marked point `m`, in a neighbourhood which contains no other marked
point of `K`, and different from `m`, is an unmarked point of `K`. -/
private theorem mem_closure_diff_of_eventually {M K : Set S} {m : S} {x : ℝ → S}
    (hO : ∃ O : Set S, IsOpen O ∧ m ∈ O ∧ ∀ y ∈ K ∩ M, y ∈ O → y = m)
    (hx : Filter.Tendsto x (𝓝 0) (𝓝 m))
    (hK : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ K ∧ x t ≠ m) : m ∈ closure (K \ M) := by
  obtain ⟨O, hOo, hmO, hOm⟩ := hO
  rw [mem_closure_iff]
  intro W hW hmW
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), x t ∈ W ∩ O := hx ((hW.inter hOo).mem_nhds ⟨hmW, hmO⟩)
  obtain ⟨t, ⟨hxK, hxm⟩, hxW⟩ := (hK.and (h1.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨x t, hxW.1, hxK, fun hM => hxm (hOm _ ⟨hxK, hM⟩ hxW.2)⟩

/-- Every marked point on a curve diagram is a limit of unmarked points of the
diagram. -/
theorem IsCurveDiagram.mem_closure_diff [T2Space S] {M K : Set S} (hK : IsCurveDiagram M K)
    {m : S} (hm : m ∈ K ∩ M) : m ∈ closure (K \ M) := by
  obtain ⟨dirs, ⟨u, hu⟩, hdirs, hcase⟩ := hK.marked m hm.1 hm.2
  have hu0 : u ≠ 0 := fun h => by simpa [h] using hdirs u hu
  have hO := exists_isOpen_inter_subset_singleton hK.finite_marked m
  rcases hcase with ⟨e, hme, hem, heK⟩ | ⟨hpos, e, hme, hem, heK⟩
  · -- a planar chart: the points `e.symm (t * u)`
    have hz : Continuous fun t : ℝ => (t : ℂ) * u := by fun_prop
    have hsymm : ContinuousAt e.symm ((0 : ℝ) * u) := by
      rw [Complex.ofReal_zero, zero_mul, ← hem]
      exact e.continuousAt_symm (e.map_source hme)
    have hx : Filter.Tendsto (fun t : ℝ => e.symm ((t : ℂ) * u)) (𝓝 0) (𝓝 m) := by
      have h1 := hsymm.comp (f := fun t : ℝ => (t : ℂ) * u) hz.continuousAt
      have h2 : e.symm (((0 : ℝ) : ℂ) * u) = m := by
        rw [Complex.ofReal_zero, zero_mul, ← hem, e.left_inv hme]
      simpa only [ContinuousAt, Function.comp_def, h2] using h1
    have htar : ∀ᶠ t : ℝ in 𝓝 0, ((t : ℝ) : ℂ) * u ∈ e.target := by
      refine hz.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ?_)
      rw [Complex.ofReal_zero, zero_mul, ← hem]
      exact e.map_source hme
    refine mem_closure_diff_of_eventually hO hx ?_
    filter_upwards [htar.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    have hstar : (t : ℂ) * u ∈ star dirs ∩ e.target := ⟨⟨u, hu, t, ht0'.le, rfl⟩, ht⟩
    rw [← heK] at hstar
    obtain ⟨k, ⟨hkK, hks⟩, hk⟩ := hstar
    have hk' : e.symm ((t : ℂ) * u) = k := by rw [← hk, e.left_inv hks]
    refine ⟨hk' ▸ hkK, fun h => ?_⟩
    have : (t : ℂ) * u = 0 := by rw [← hem, ← h, e.right_inv ht]
    rcases mul_eq_zero.1 this with h' | h'
    · exact ht0'.ne' (Complex.ofReal_eq_zero.1 h')
    · exact hu0 h'
  · -- a half-planar chart: the points `e.symm (|t| * u)`
    have hmem : ∀ t : ℝ, ((|t| : ℝ) : ℂ) * u ∈ halfPlane := fun t => by
      show 0 ≤ (((|t| : ℝ) : ℂ) * u).im
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg (abs_nonneg t) (hpos u hu).le
    set z : ℝ → halfPlane := fun t => ⟨((|t| : ℝ) : ℂ) * u, hmem t⟩ with hzdef
    have hz : Continuous z := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    have hz0 : z 0 = e m := Subtype.ext (by simp [hzdef, hem])
    have hsymm : ContinuousAt e.symm (z 0) := by
      rw [hz0]
      exact e.continuousAt_symm (e.map_source hme)
    have hx : Filter.Tendsto (fun t : ℝ => e.symm (z t)) (𝓝 0) (𝓝 m) := by
      have h1 := hsymm.comp (f := z) hz.continuousAt
      have h2 : e.symm (z 0) = m := by rw [hz0, e.left_inv hme]
      simpa only [ContinuousAt, Function.comp_def, h2] using h1
    have htar : ∀ᶠ t : ℝ in 𝓝 0, z t ∈ e.target := by
      refine hz.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ?_)
      rw [hz0]
      exact e.map_source hme
    refine mem_closure_diff_of_eventually hO hx ?_
    filter_upwards [htar.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    have hstar : z t ∈ (fun w : halfPlane => (w : ℂ)) ⁻¹' star dirs ∩ e.target :=
      ⟨⟨u, hu, |t|, abs_nonneg t, rfl⟩, ht⟩
    rw [← heK] at hstar
    obtain ⟨k, ⟨hkK, hks⟩, hk⟩ := hstar
    have hk' : e.symm (z t) = k := by rw [← hk, e.left_inv hks]
    refine ⟨hk' ▸ hkK, fun h => ?_⟩
    have h0 : (z t : ℂ) = 0 := by rw [← hem, ← h, e.right_inv ht]
    have : ((|t| : ℝ) : ℂ) * u = 0 := h0
    rcases mul_eq_zero.1 this with h' | h'
    · exact ht0'.ne' (abs_eq_zero.1 (Complex.ofReal_eq_zero.1 h'))
    · exact hu0 h'

end diagrams

end MarkedSurface
