/-
Irreducible curve diagrams on a marked surface in the two parts of the library.
-/
import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Bridge.Proofs.MarkedSkein.Relations
import Canon.Lemmas.MarkedSurface.Basis.SubIrreducible
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Smoothing

/-!
# Irreducible diagrams

`Canon.MarkedSurface.CurveDiagram.IsIrreducible` speaks of a family of smooth parametrised curves,
`MarkedSurface.IsIrreducible` of a set of points.  A family of curves is irreducible exactly when
the set of its points is.

## Main results

* `Published3.Links.diagram_isIrreducible_iff`: the two notions agree.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {D : CurveDiagram S}

/-- The unit circle without the point `p` is connected, and `p` lies in its closure. -/
theorem exists_isPreconnected_circle_diff {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ A : Set (closedBall (0 : ℂ) 1), IsPreconnected A ∧
      (∀ z : closedBall (0 : ℂ) 1, z ∈ A ↔ ‖(z : ℂ)‖ = 1 ∧ (z : ℂ) ≠ p) ∧
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ⊆ closure A := by
  have h0 : -p ≠ 0 := neg_ne_zero.2 (norm_ne_zero_iff.1 (hp ▸ one_ne_zero))
  have hn : ∀ θ : ℝ, ‖-p * Complex.exp (θ * Complex.I)‖ = 1 := fun θ => by
    rw [norm_mul, norm_neg, hp, Complex.norm_exp_ofReal_mul_I, one_mul]
  let g : ℝ → closedBall (0 : ℂ) 1 := fun θ =>
    ⟨-p * Complex.exp (θ * Complex.I), mem_closedBall_zero_iff.2 (hn θ).le⟩
  have hgc : Continuous g := Continuous.subtype_mk (by fun_prop) _
  have hmem : ∀ z : closedBall (0 : ℂ) 1, z ∈ g '' Ioo (-Real.pi) Real.pi ↔
      ‖(z : ℂ)‖ = 1 ∧ (z : ℂ) ≠ p := fun z => by
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨hn θ, fun h => hθ.2.ne ?_⟩
      have h1 : Complex.exp (θ * Complex.I) = -1 :=
        mul_left_cancel₀ h0 (h.trans (by ring))
      have h3 := congrArg Complex.arg h1
      rwa [Complex.arg_exp_mul_I, Complex.arg_neg_one,
        (toIocMod_eq_self Real.two_pi_pos).2 ⟨hθ.1, by linarith [hθ.2]⟩] at h3
    · rintro ⟨hz, hzp⟩
      have hzw : (z : ℂ) = -p * (z / -p) := (mul_div_cancel₀ _ h0).symm
      have hexp := Complex.norm_mul_exp_arg_mul_I ((z : ℂ) / -p)
      rw [norm_div, norm_neg, hz, hp, div_one, Complex.ofReal_one, one_mul] at hexp
      refine ⟨Complex.arg (z / -p), ⟨Complex.neg_pi_lt_arg _,
        lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hzp ?_⟩, Subtype.ext ?_⟩
      · rw [h, Complex.exp_pi_mul_I] at hexp
        rw [hzw, ← hexp]
        ring
      · exact (congrArg (-p * ·) hexp).trans hzw.symm
  refine ⟨_, isPreconnected_Ioo.image g hgc.continuousOn, hmem, fun z hz => ?_⟩
  by_cases hzp : (z : ℂ) = p
  · refine image_closure_subset_closure_image hgc ⟨Real.pi, ?_, Subtype.ext ?_⟩
    · rw [closure_Ioo (by linarith [Real.pi_pos])]
      exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    · simp [g, Complex.exp_pi_mul_I, hzp]
  · exact subset_closure ((hmem z).2 ⟨hz, hzp⟩)

/-- A connected set of unmarked points of a crossingless diagram lies on one of its curves. -/
theorem exists_subset_component (hD : D.IsCrossingless) {A : Set S.carrier}
    (hA : IsPreconnected A) (hne : A.Nonempty) (hAD : A ⊆ D.image)
    (hAM : Disjoint A (S.marked : Set S.carrier)) : ∃ i, A ⊆ D.component i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hAD hx)
  have hcl : IsClosed (⋃ j ∈ {j | j ≠ i}, D.component j) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => (CurveDiagram.isCompact_component j).isClosed
  have hcov : A ⊆ D.component i ∪ ⋃ j ∈ {j | j ≠ i}, D.component j := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hAD hz)
    by_cases e : j = i
    · exact .inl (e ▸ hj)
    · exact .inr (mem_iUnion₂.2 ⟨j, e, hj⟩)
  have hdis : A ∩ (D.component i ∩ ⋃ j ∈ {j | j ≠ i}, D.component j) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz.2.2
    exact disjoint_left.1 hAM hz.1 (hD.component_inter_subset (Ne.symm hj) ⟨hz.2.1, hzj⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hA _ _
    (CurveDiagram.isCompact_component i).isClosed hcl hcov hdis with h | h
  · exact ⟨i, h⟩
  · exact (hdis.subset ⟨hx, hi, h hx⟩).elim

/-- An irreducible diagram contains no circle that bounds a disc with at most one marked point. -/
theorem not_image_circle_subset (hD : D.IsIrreducible) {f : closedBall (0 : ℂ) 1 → S.carrier}
    (hf : IsEmbedding f) (hfM : (range f ∩ (S.marked : Set S.carrier)).Subsingleton) :
    ¬ f '' {z | ‖(z : ℂ)‖ = 1} ⊆ D.image := fun hsub => by
  have hclosed : ∀ i, IsClosed (D.component i) := fun i =>
    (CurveDiagram.isCompact_component i).isClosed
  -- the circle lies on one curve
  obtain ⟨p, hp, hpM⟩ : ∃ p : ℂ, ‖p‖ = 1 ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → f z ∈ S.marked → (z : ℂ) = p := by
    by_cases h : ∃ p : closedBall (0 : ℂ) 1, ‖(p : ℂ)‖ = 1 ∧ f p ∈ S.marked
    · obtain ⟨p, hp, hpM⟩ := h
      exact ⟨p, hp, fun z _ hzM => congrArg Subtype.val
        (hf.injective (hfM ⟨mem_range_self z, hzM⟩ ⟨mem_range_self p, hpM⟩))⟩
    · exact ⟨1, norm_one, fun z hz hzM => absurd ⟨z, hz, hzM⟩ h⟩
  obtain ⟨A, hA, hAmem, hAcl⟩ := exists_isPreconnected_circle_diff hp
  obtain ⟨i, hi⟩ : ∃ i, f '' A ⊆ D.component i := by
    refine exists_subset_component hD.1 (hA.image f hf.continuous.continuousOn) ?_
      ((image_mono fun z hz => ((hAmem z).1 hz).1).trans hsub) ?_
    · refine Nonempty.image f ⟨⟨-p, by simp [hp]⟩, (hAmem _).2 ⟨by simpa using hp, fun h => ?_⟩⟩
      have : p = 0 := self_eq_neg.1 h.symm
      rw [this, norm_zero] at hp
      exact zero_ne_one hp
    · rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hzM
      exact ((hAmem z).1 hz).2 (hpM z ((hAmem z).1 hz).1 hzM)
  obtain ⟨hC, -⟩ := hD.1.circle_eq_component i hf
    (((image_mono hAcl).trans (image_closure_subset_closure_image hf.continuous)).trans
      (closure_minimal hi (hclosed i)))
  refine hD.2 i ⟨f, hf, hC, ?_⟩
  have hfin : (f '' {z | ‖(z : ℂ)‖ < 1} ∩ (S.marked : Set S.carrier)).Finite :=
    S.marked.finite_toSet.inter_of_right _
  have hsubr : f '' {z | ‖(z : ℂ)‖ < 1} ∩ (S.marked : Set S.carrier) ⊆
      range f ∩ (S.marked : Set S.carrier) := inter_subset_inter_left _ (image_subset_range _ _)
  cases hai : D.isArc i
  · exact ncard_le_one_iff_subsingleton.2 (hfM.anti hsubr)
  · -- the marked end of the arc lies on the circle
    obtain ⟨h1, h2⟩ := CurveDiagram.start_mem i hai
    rw [← hC] at h1
    obtain ⟨w, hw, hwe⟩ := h1
    refine ((ncard_eq_zero hfin).2 (eq_empty_of_forall_notMem ?_)).le
    rintro _ ⟨⟨z, hz, rfl⟩, hzM⟩
    have := hf.injective (hfM ⟨mem_range_self z, hzM⟩ ⟨mem_range_self w, hwe ▸ h2⟩)
    exact (this ▸ hz : ‖(w : ℂ)‖ < 1).ne hw

/-- **Irreducible diagrams.** A smooth curve diagram is irreducible in the sense of
`Canon.MarkedSurface.CurveDiagram.IsIrreducible` exactly when the set of its points is an
irreducible diagram of the marked surface in the official sense. -/
theorem diagram_isIrreducible_iff (D : CurveDiagram S) :
    D.IsIrreducible ↔ _root_.MarkedSurface.IsIrreducible (S.marked : Set S.carrier) D.image := by
  constructor
  · intro hD
    refine ⟨D.isCurveDiagram_image, fun x hx hxM =>
      (D.planarAt_line_or_cross hx hxM).resolve_right fun h => h.1 hD.1, ?_, ?_, ?_⟩
    · rintro K' ⟨B, C, ⟨f, hf, rfl, rfl⟩, hK, -, hBM, -⟩
      exact not_image_circle_subset hD hf (hBM ▸ subsingleton_empty) (hK ▸ subset_union_right)
    · rintro K' p ⟨B, C, ⟨f, hf, rfl, rfl⟩, hK, -, hBM, -⟩
      exact not_image_circle_subset hD hf (hBM ▸ subsingleton_singleton) (hK ▸ subset_union_right)
    · rintro ⟨B, C, K', p, ⟨f, hf, rfl, rfl⟩, -, hK, -, hBM, -⟩
      exact not_image_circle_subset hD hf (hBM ▸ subsingleton_singleton) (hK ▸ subset_union_right)
  · intro hK
    have hD : D.IsCrossingless := by
      rw [← CurveDiagram.crossingPoints_eq_empty_iff, eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨φ, DA, DB, h, rfl, -⟩ := CurveDiagram.exists_isResolution hx Filter.univ_mem
      obtain ⟨e, h0, h1, -, -, h2, -⟩ := h.image_isResolution
      have hmem : φ 0 ∈ D.image := by
        obtain ⟨i, -, s, hs, -, -, hsx, -⟩ := hx
        exact mem_iUnion.2 ⟨i, s, innerDomain_subset _ hs, hsx⟩
      exact (hK.2.1 _ hmem (h.1.2.2 0).2.1).not_cross ⟨e, h0, h1, h2⟩
    have : SecondCountableTopology (EuclideanHalfSpace 2) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    have : SecondCountableTopology S.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
    have hSM : _root_.MarkedSurface.IsMarkedSurface (𝓡∂ 2) S.carrier (S.marked : Set S.carrier) :=
      ⟨finrank_euclideanSpace_fin, S.marked.finite_toSet⟩
    refine ⟨hD, fun i => ?_⟩
    have hs : (D.single i).IsCrossingless := fun a b s hs t ht e =>
      ⟨Subsingleton.elim (α := Fin 1) a b, (hD i i s hs t ht e).2⟩
    have hi : (D.single i).image = D.component i := CurveDiagram.single_image i
    refine (CurveDiagram.isIrreducible_of_image rfl hs ?_).2 (0 : Fin 1)
    refine hK.of_subset hSM (D.single i).isCurveDiagram_image (hi ▸ subset_iUnion _ i)
      ⟨(⋃ j ∈ {j | j ≠ i}, D.component j)ᶜ, ((Set.toFinite _).isClosed_biUnion fun j _ =>
        (CurveDiagram.isCompact_component j).isClosed).isOpen_compl, ?_⟩
    rw [hi]
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · rintro ⟨hx, hxM⟩
      exact ⟨⟨mem_iUnion.2 ⟨i, hx⟩, hxM⟩, fun j hj hxj =>
        hxM (hD.component_inter_subset (Ne.symm hj) ⟨hx, hxj⟩)⟩
    · rintro ⟨⟨hx, hxM⟩, h⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      by_cases e : j = i
      · exact ⟨e ▸ hj, hxM⟩
      · exact absurd hj (h j e)

end Published3.Links
