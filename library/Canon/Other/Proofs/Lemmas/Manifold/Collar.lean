import Canon.Other.Proofs.Lemmas.Manifold.Collar.Push
import Mathlib.Topology.PartitionOfUnity

/-!
# Collars of compact parts of the boundary

Adding up elementary pushes, the manifold is carried by a homeomorphism of the manifold with an
attached collar onto the manifold with the collar up to any height of compact support. Pulled
back, the attached collar becomes a collar inside the manifold: Brown's collaring theorem along
every compact part of the boundary of a topological manifold.

## Main results

* `Canon.OpenCollarExtension.exists_push`: the manifold pushed out to a height;
* `Canon.IsTopologicalManifoldWithBoundary.exists_collar`: the collar of a compact part of the
  boundary.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- A topological manifold with boundary is locally compact. -/
theorem IsTopologicalManifoldWithBoundary.locallyCompactSpace
    (h : IsTopologicalManifoldWithBoundary n M) : LocallyCompactSpace M := by
  have : LocallyCompactSpace (EuclideanHalfSpace n) :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0)
      ).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : ChartedSpace (EuclideanHalfSpace n) M :=
    { atlas := range fun x ↦ (h.exists_chart x).choose
      chartAt := fun x ↦ (h.exists_chart x).choose
      mem_chart_source := fun x ↦ (h.exists_chart x).choose_spec
      chart_mem_atlas := fun x ↦ ⟨x, rfl⟩ }
  exact ChartedSpace.locallyCompactSpace (EuclideanHalfSpace n) M

namespace OpenCollarExtension

/-- **The manifold pushed out along the attached collar**: for a height `f ≥ 0` with compact
support a homeomorphism of the extension, supported in a compact set, carries the manifold onto the
manifold with the collar up to height `f` and each boundary point to that height above it. -/
theorem exists_push (h : IsTopologicalManifoldWithBoundary n M) {f : M → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hfc : HasCompactSupport f) :
    ∃ Ψ : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M,
      (∃ K, IsCompact K ∧ ∀ z ∉ K, Ψ z = z) ∧
        (∀ x ∈ manifoldBoundary n M, (Ψ (incl n M x)).1 = (x, f x)) ∧
        Ψ '' range (incl n M) = below n f := by
  classical
  have := h.t2Space
  have := h.locallyCompactSpace
  choose e he using h.exists_chart
  obtain ⟨t, ht⟩ := hfc.isCompact.elim_finite_subcover (fun x ↦ (e x).source)
    (fun x ↦ (e x).open_source) fun x _ ↦ mem_iUnion.2 ⟨x, he x⟩
  obtain ⟨g, hgs, hgsum, hg01, hgc⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun i : Fin t.card ↦ (e (t.equivFin.symm i : M)).source)
    (fun i ↦ (e _).open_source) hfc.isCompact (ht.trans fun x hx ↦ by
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      exact ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩)
  have hsum : ∀ x, ∑ i, f x * g i x = f x := fun x ↦ by
    by_cases hx : x ∈ tsupport f
    · have := hgsum hx
      simp only [Finset.sum_apply, Pi.one_apply] at this
      rw [← Finset.mul_sum, this, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  suffices key : ∀ s : Finset (Fin t.card),
      ∃ Ψ : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M,
        (∃ K, IsCompact K ∧ ∀ z ∉ K, Ψ z = z) ∧
          (∀ x ∈ manifoldBoundary n M, (Ψ (incl n M x)).1 = (x, ∑ i ∈ s, f x * g i x)) ∧
          ∀ z, Ψ z ∈ below n (fun x ↦ ∑ i ∈ s, f x * g i x) ↔ z ∈ range (incl n M) by
    obtain ⟨Ψ, hK, hb, hr⟩ := key Finset.univ
    simp only [hsum] at hb hr
    refine ⟨Ψ, hK, hb, Set.ext fun z ↦ ?_⟩
    obtain ⟨w, rfl⟩ := Ψ.surjective z
    rw [Ψ.injective.mem_set_image, ← hr]
  intro s
  induction s using Finset.induction with
  | empty =>
    refine ⟨Homeomorph.refl _, ⟨∅, isCompact_empty, fun _ _ ↦ rfl⟩, fun x _ ↦ ?_, fun z ↦ ?_⟩
    · simp [incl]
    · simp [range_incl]
  | insert i s his ih =>
    obtain ⟨Ψ, ⟨K, hK, hΨK⟩, hb, hr⟩ := ih
    obtain ⟨Φ, ⟨L, hL, hΦL⟩, hΦb, hΦr⟩ := exists_push_step h
      (σ := fun x ↦ ∑ j ∈ s, f x * g j x) (τ := fun x ↦ f x * g i x)
      (continuous_finsetSum s fun j _ ↦ hf.mul (g j).continuous)
      (fun x ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hf0 x) (hg01 j x).1)
      (hf.mul (g i).continuous) (fun x ↦ mul_nonneg (hf0 x) (hg01 i x).1)
      (hfc.mul_right) ((tsupport_mul_subset_right).trans (hgs i))
    refine ⟨Ψ.trans Φ, ⟨K ∪ L, hK.union hL, fun z hz ↦ ?_⟩, fun x hx ↦ ?_, fun z ↦ ?_⟩
    · rw [Homeomorph.trans_apply, hΨK z fun h' ↦ hz (Or.inl h'),
        hΦL z fun h' ↦ hz (Or.inr h')]
    · have hx' := hb x hx
      rw [Homeomorph.trans_apply, hΦb _ (by rwa [hx']) (by rw [hx']), hx',
        Finset.sum_insert his, add_comm]
    · rw [← hr, Homeomorph.trans_apply, ← hΦr]
      simp only [below, Finset.sum_insert his, add_comm (f _ * g i _)]

end OpenCollarExtension

open OpenCollarExtension in
/-- **Collar of a compact part of the boundary.** For every compact set of a topological manifold an
open set `U` of the boundary containing its boundary points has an open collar in the manifold, the
identity at its foot, which meets the boundary only there and lies in a compact set. -/
theorem IsTopologicalManifoldWithBoundary.exists_collar (h : IsTopologicalManifoldWithBoundary n M)
    {C : Set M} (hC : IsCompact C) :
    ∃ (U : Set (manifoldBoundary n M)) (c : U × Ico (0 : ℝ) 1 → M),
      IsOpen U ∧ (∀ x : manifoldBoundary n M, (x : M) ∈ C → x ∈ U) ∧ IsOpenEmbedding c ∧
        (∀ x : U, c (x, ⟨0, by simp⟩) = x.1.1) ∧
        (∀ q, c q ∈ manifoldBoundary n M → (q.2 : ℝ) = 0) ∧
        ∃ K : Set M, IsCompact K ∧ range c ⊆ K := by
  have := h.t2Space
  have := h.locallyCompactSpace
  obtain ⟨k, hk, hCk⟩ := exists_compact_superset hC
  obtain ⟨f, hf1, -, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hk isClosed_empty
    (disjoint_empty k)
  obtain ⟨Ψ, ⟨K, hK, hΨK⟩, hΨb, hΨr⟩ := exists_push h f.continuous (fun x ↦ (hf01 x).1) hfc
  let U : Set (manifoldBoundary n M) := Subtype.val ⁻¹' interior k
  have hlift : ∀ q : U × Ico (0 : ℝ) 1,
      q.1.1.1 ∈ manifoldBoundary n M ∧ 0 ≤ 1 - (q.2 : ℝ) := fun q ↦
    ⟨q.1.1.2, by linarith [q.2.2.2]⟩
  let up : U × Ico (0 : ℝ) 1 → OpenCollarExtension n M := fun q ↦
    ⟨(q.1.1.1, 1 - (q.2 : ℝ)), Or.inr (hlift q)⟩
  have hup : Continuous up := by fun_prop
  -- the attached collar up to height one is open below the height
  have hupr : range up = below n f ∩ {z | z.1.1 ∈ interior k ∧ 0 < z.1.2} := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨?_, q.1.2, sub_pos.2 q.2.2.2⟩
      show 1 - (q.2 : ℝ) ≤ f q.1.1.1
      rw [hf1 (interior_subset (show q.1.1.1 ∈ interior k from q.1.2)), Pi.one_apply]
      linarith [q.2.2.1]
    · rintro ⟨hzf, hzk, hzt⟩
      rcases z.2 with h0 | ⟨hb, -⟩
      · exact absurd h0 hzt.ne'
      · have hz1 : z.1.2 ≤ 1 := by
          refine le_trans (show z.1.2 ≤ f z.1.1 from hzf) (le_of_eq ?_)
          exact hf1 (interior_subset hzk)
        refine ⟨(⟨⟨z.1.1, hb⟩, hzk⟩, ⟨1 - z.1.2, by linarith, by linarith⟩), ?_⟩
        exact Subtype.ext (Prod.ext rfl (by simp [up]))
  have hupe : IsEmbedding up := by
    refine IsEmbedding.of_comp hup continuous_subtype_val ?_
    exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).prodMap
      ((Homeomorph.subLeft (1 : ℝ)).isEmbedding.comp IsEmbedding.subtypeVal)
  have hincl : ∀ q, ∃ x, incl n M x = Ψ.symm (up q) := fun q ↦ by
    obtain ⟨w, ⟨x, rfl⟩, hw⟩ := hΨr.symm.subset (hupr.subset ⟨q, rfl⟩).1
    exact ⟨x, by rw [← hw, Ψ.symm_apply_apply]⟩
  choose c hc using hincl
  have hie : IsEmbedding (incl n M) :=
    IsEmbedding.of_leftInverse (f := fun z : OpenCollarExtension n M ↦ z.1.1) (fun _ ↦ rfl)
      (continuous_fst.comp continuous_subtype_val) (incl n M).continuous
  have hce : IsEmbedding c := by
    refine (IsEmbedding.of_comp_iff hie).1 ?_
    rw [show incl n M ∘ c = Ψ.symm ∘ up from funext hc]
    exact Ψ.symm.isEmbedding.comp hupe
  have hcr : range c = (fun x ↦ Ψ (incl n M x)) ⁻¹' {z | z.1.1 ∈ interior k ∧ 0 < z.1.2} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      simp only [mem_preimage, hc, Homeomorph.apply_symm_apply]
      exact (hupr.subset ⟨q, rfl⟩).2
    · intro hx
      obtain ⟨q, hq⟩ := hupr.superset ⟨hΨr.subset (mem_image_of_mem Ψ ⟨x, rfl⟩), hx⟩
      exact ⟨q, hie.injective (by rw [hc, hq, Ψ.symm_apply_apply])⟩
  refine ⟨U, c, isOpen_interior.preimage continuous_subtype_val, fun x hx ↦ hCk hx,
    ⟨hce, ?_⟩, fun x ↦ hie.injective ?_, fun q hq ↦ ?_, ?_⟩
  · rw [hcr]
    exact ((isOpen_interior.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))).preimage
      (Ψ.continuous.comp (incl n M).continuous)
  · rw [hc, ← Ψ.injective.eq_iff, Ψ.apply_symm_apply]
    refine Subtype.ext ?_
    rw [hΨb _ x.1.2, hf1 (interior_subset (show x.1.1 ∈ interior k from x.2))]
    simp [up]
  · have := hΨb _ hq
    rw [hc, Ψ.apply_symm_apply] at this
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    have h1' : q.1.1.1 = c q := h1
    have hk1 : f (c q) = 1 := hf1 (interior_subset (h1' ▸ q.1.2))
    have : 1 - (q.2 : ℝ) = f (c q) := h2
    linarith
  · refine ⟨(fun z : OpenCollarExtension n M ↦ z.1.1) '' (K ∪ range fun x : k ↦ incl n M x), ?_, ?_⟩
    · have := isCompact_iff_compactSpace.1 hk
      exact ((hK.union (isCompact_range ((incl n M).continuous.comp continuous_subtype_val))).image
        (continuous_fst.comp continuous_subtype_val))
    · rintro - ⟨q, rfl⟩
      refine ⟨incl n M (c q), ?_, rfl⟩
      by_cases hK' : incl n M (c q) ∈ K
      · exact Or.inl hK'
      · refine Or.inr ⟨⟨c q, ?_⟩, rfl⟩
        have := hΨK _ hK'
        rw [hc, Ψ.apply_symm_apply] at this
        have h1 : q.1.1.1 = c q := by
          have h' := congrArg (fun z : OpenCollarExtension n M ↦ z.1.1) (this.trans (hc q).symm)
          exact h'
        exact h1 ▸ interior_subset q.1.2

end Canon

end
