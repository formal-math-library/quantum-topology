import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Invariance of domain in manifolds with boundary

An injective continuous image of an open subset of `ℝⁿ` in an `n`-manifold with boundary is open
and lies in the interior; an injective continuous map of `n`-manifolds with boundary that takes
boundary points to boundary points is open. In a space with charts in `ℝⁿ` an injective continuous
image of an open part of any `n`-dimensional space is open.
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {n : ℕ} [NeZero n] {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- An injective continuous image of an open subset of `ℝⁿ` in an `n`-manifold with boundary is
open and consists of interior points. -/
theorem isOpen_image_and_subset_manifoldInterior (hM : IsTopologicalManifoldWithBoundary n M)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → M}
    (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsOpen (f '' U) ∧ f '' U ⊆ manifoldInterior n M := by
  refine forall_and.1 (fun y => forall_and.1 fun hy => ?_) |> fun h =>
    ⟨isOpen_iff_mem_nhds.2 h.1, h.2⟩
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨e, he⟩ := hM.exists_chart (f x)
  set V := U ∩ f ⁻¹' e.source
  have hV : IsOpen V := hf.isOpen_inter_preimage hU e.open_source
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => (e (f v)).val
  have hφ : ContinuousOn φ V := continuous_subtype_val.comp_continuousOn
    (e.continuousOn.comp (hf.mono inter_subset_left) fun v hv => hv.2)
  have hφi : InjOn φ V := fun a ha b hb h =>
    hinj ha.1 hb.1 (e.injOn ha.2 hb.2 (Subtype.ext h))
  have hopen := isOpen_image_of_continuousOn_injOn hV hφ hφi
  have hsub : φ '' V ⊆ interior {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} :=
    interior_maximal (by rintro _ ⟨v, -, rfl⟩; exact (e (f v)).2) hopen
  rw [interior_halfSpace] at hsub
  refine ⟨?_, ?_⟩
  · have hq : φ x ∈ φ '' V := mem_image_of_mem φ ⟨hx, he⟩
    have hW : IsOpen (e.source ∩ e ⁻¹' (Subtype.val ⁻¹' (φ '' V))) :=
      e.isOpen_inter_preimage (hopen.preimage continuous_subtype_val)
    refine mem_of_superset (hW.mem_nhds ⟨he, hq⟩) ?_
    rintro y ⟨hy, v, hv, hvy⟩
    exact ⟨v, hv.1, e.injOn hv.2 hy (Subtype.ext hvy)⟩
  · exact (OpenPartialHomeomorph.mem_manifoldInterior_iff e he).2
      (mem_manifoldInterior_of_pos (hsub (mem_image_of_mem φ ⟨hx, he⟩)))

omit [NeZero n] in
/-- An injective continuous image of an open part of an `n`-dimensional space in a space with charts
in `ℝⁿ` is open. -/
theorem isOpen_image_of_injOn_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hn : Module.finrank ℝ V = n) {U : Set V} (hU : IsOpen U) {f : V → M} (hf : ContinuousOn f U)
    (hinj : InjOn f U) : IsOpen (f '' U) := by
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  set c := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  set W := U ∩ f ⁻¹' c.source
  have hW : IsOpen W := hf.isOpen_inter_preimage hU c.open_source
  have hopen : IsOpen ((fun v => c (f (L v))) '' (L ⁻¹' W)) :=
    isOpen_image_of_continuousOn_injOn (hW.preimage L.continuous)
      ((c.continuousOn.comp (hf.mono inter_subset_left) fun v hv => hv.2).comp
        L.continuous.continuousOn fun v hv => hv)
      fun a ha b hb hab => L.injective (hinj ha.1 hb.1 (c.injOn ha.2 hb.2 hab))
  refine mem_of_superset ((c.isOpen_inter_preimage hopen).mem_nhds
    ⟨mem_chart_source _ _, L.symm x, ?_, by simp⟩) ?_
  · show L (L.symm x) ∈ W
    rw [L.apply_symm_apply]
    exact ⟨hx, mem_chart_source _ _⟩
  · rintro y ⟨hy, v, hv, hvy⟩
    exact ⟨L v, hv.1, c.injOn hv.2 hy hvy⟩

/-- A continuous injective map between spaces that are everywhere locally Euclidean of dimension
`n` is open. -/
theorem isOpenMap_of_injective_interior (hX : ∀ x : X, x ∈ manifoldInterior n X)
    (hM : ∀ y : M, y ∈ manifoldInterior n M) {g : X → M} (hg : Continuous g)
    (hinj : Function.Injective g) : IsOpenMap g := by
  refine IsOpenMap.of_nhds_le fun x s hs => ?_
  rw [mem_map] at hs
  obtain ⟨d, hd⟩ := hX x
  obtain ⟨e, he⟩ := hM (g x)
  set S := interior (g ⁻¹' s) ∩ g ⁻¹' e.source with hS
  set V := d.target ∩ d.symm ⁻¹' S
  have hV : IsOpen V :=
    d.isOpen_inter_preimage_symm (isOpen_interior.inter (e.open_source.preimage hg))
  have hc : ContinuousOn (fun v => e (g (d.symm v))) V := e.continuousOn.comp
    (hg.comp_continuousOn (d.continuousOn_symm.mono inter_subset_left)) fun v hv => hv.2.2
  have hW : IsOpen (e.source ∩ e ⁻¹' ((fun v => e (g (d.symm v))) '' V)) :=
    e.isOpen_inter_preimage (isOpen_image_of_continuousOn_injOn hV hc fun u hu v hv h =>
      d.symm.injOn hu.1 hv.1 (hinj (e.injOn hu.2.2 hv.2.2 h)))
  refine mem_of_superset (hW.mem_nhds ⟨he, d x, ⟨d.map_source hd, ?_⟩, ?_⟩) ?_
  · rw [mem_preimage, d.left_inv hd]
    exact ⟨mem_interior_iff_mem_nhds.2 hs, he⟩
  · simp only [d.left_inv hd]
  · rintro y ⟨hy, v, hv, hvy⟩
    rw [show y = g (d.symm v) from e.injOn hy hv.2.2 hvy.symm]
    exact interior_subset (s := g ⁻¹' s) hv.2.1

/-- An injective continuous map between `n`-manifolds with boundary which takes boundary points to
boundary points is open. -/
theorem isOpenMap_of_injective_boundary (hX : IsTopologicalManifoldWithBoundary n X)
    (hM : IsTopologicalManifoldWithBoundary n M) {g : X → M} (hg : Continuous g)
    (hinj : Function.Injective g)
    (hbd : ∀ x ∈ manifoldBoundary n X, g x ∈ manifoldBoundary n M) : IsOpenMap g := by
  refine IsOpenMap.of_nhds_le fun x s hs => ?_
  rw [mem_map] at hs
  obtain ⟨d, hd⟩ := hX.exists_chart x
  obtain ⟨e, he⟩ := hM.exists_chart (g x)
  let a : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  let P : EuclideanSpace ℝ (Fin n) → EuclideanHalfSpace n :=
    fun v => ⟨v + (|v 0| - v 0) • a, by simp [a]⟩
  let R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => v - (2 * v 0) • a
  have hP : Continuous P := by fun_prop
  have hR : Continuous R := by fun_prop
  have hP0 : ∀ v, (P v).val 0 = |v 0| := fun v => by simp [P, a]
  have hPpos : ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ v 0 → (P v).val = v := fun v hv => by
    simp [P, abs_of_nonneg hv]
  have hR0 : ∀ v, (R v) 0 = -v 0 := fun v => by simp [R, a]; ring
  have hRR : ∀ v, R (R v) = v := fun v => by
    simp only [R, hR0 v]
    module
  set N := d.target ∩ d.symm ⁻¹' (interior (g ⁻¹' s) ∩ g ⁻¹' e.source) with hN
  have hNo : IsOpen N := d.isOpen_inter_preimage_symm
    (isOpen_interior.inter (e.open_source.preimage hg))
  set Ω := P ⁻¹' N with hΩ
  have hΩo : IsOpen Ω := hNo.preimage hP
  let k : EuclideanSpace ℝ (Fin n) → M := fun v => g (d.symm (P v))
  let q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => (e (k v)).val
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun v => if 0 ≤ v 0 then q v else R (q v)
  have hk : ContinuousOn k Ω := hg.comp_continuousOn
    (d.continuousOn_symm.comp hP.continuousOn fun v hv => hv.1)
  have hq : ContinuousOn q Ω := continuous_subtype_val.comp_continuousOn
    (e.continuousOn.comp hk fun v hv => hv.2.2)
  have hPinj : ∀ {v w}, v ∈ Ω → w ∈ Ω → q v = q w → P v = P w := fun hv hw h =>
    d.symm.injOn hv.1 hw.1 (hinj (e.injOn hv.2.2 hw.2.2 (Subtype.ext h)))
  have hside : ∀ {v w}, P v = P w → (0 ≤ v 0 ↔ 0 ≤ w 0) → v = w := by
    intro v w h hvw
    have h0 : |v 0| = |w 0| := by rw [← hP0, ← hP0, h]
    have hvw0 : v 0 = w 0 := by
      rcases le_or_gt 0 (v 0) with hv | hv
      · rwa [abs_of_nonneg hv, abs_of_nonneg (hvw.1 hv)] at h0
      · have hw : w 0 < 0 := lt_of_not_ge fun hw => absurd (hvw.2 hw) (not_le.2 hv)
        rwa [abs_of_neg hv, abs_of_neg hw, neg_inj] at h0
    have := congrArg Subtype.val h
    simpa [P, h0, hvw0] using this
  have hzero : ∀ v ∈ Ω, (q v 0 = 0 ↔ v 0 = 0) := fun v hv => by
    have hb : k v ∈ manifoldBoundary n M ↔ q v 0 = 0 :=
      (OpenPartialHomeomorph.mem_manifoldBoundary_iff e hv.2.2).trans
        mem_manifoldBoundary_halfSpace_iff
    refine ⟨fun h0 => by_contra fun hv0 => hb.2 h0 ?_, fun h0 => hb.1 (hbd _ ?_)⟩
    · set U := P ⁻¹' N ∩ {w | 0 < w 0}
      have hU : IsOpen U := hΩo.inter (isOpen_lt continuous_const (by fun_prop))
      have hv' : (P v).val ∈ U := by
        have h := hP0 v
        refine ⟨?_, show 0 < (P v).val 0 by rw [h]; exact abs_pos.2 hv0⟩
        show P (P v).val ∈ N
        rw [show P (P v).val = P v from Subtype.ext (hPpos _ (P v).2)]
        exact hv
      have := (isOpen_image_and_subset_manifoldInterior hM hU (hk.mono inter_subset_left)
        fun w hw w' hw' h => hside (d.symm.injOn hw.1.1 hw'.1.1 (hinj h))
          ⟨fun _ => le_of_lt hw'.2, fun _ => le_of_lt hw.2⟩).2 (mem_image_of_mem k hv')
      rwa [show k (P v).val = k v from
        congrArg (fun z => g (d.symm z)) (Subtype.ext (hPpos _ (P v).2))] at this
    · refine (OpenPartialHomeomorph.mem_manifoldBoundary_iff d (d.map_target hv.1)).2
        (mem_manifoldBoundary_halfSpace_iff.2 ?_)
      rw [d.right_inv hv.1, hP0, h0, abs_zero]
  have hsign : ∀ v ∈ Ω, (0 ≤ F v 0 ↔ 0 ≤ v 0) := fun v hv => by
    simp only [F]
    split_ifs with h
    · simpa [h] using (e (k v)).2
    · refine iff_of_false ?_ h
      rw [hR0, not_le, neg_lt_zero]
      exact lt_of_le_of_ne (e (k v)).2 fun h0 => h ((hzero v hv).1 h0.symm).ge
  have hFi : InjOn F Ω := fun v hv w hw h => by
    have hvw : 0 ≤ v 0 ↔ 0 ≤ w 0 := by rw [← hsign v hv, ← hsign w hw, h]
    refine hside (hPinj hv hw ?_) hvw
    simp only [F, hvw] at h
    split_ifs at h
    · exact h
    · simpa [hRR] using congrArg R h
  have hFc : ContinuousOn F Ω := by
    refine ContinuousOn.if ?_ (hq.mono inter_subset_left)
      (hR.comp_continuousOn (hq.mono inter_subset_left))
    intro v hv
    have hv0 : v 0 = 0 := by
      have := frontier_le_subset_eq (continuous_const : Continuous fun _ => (0 : ℝ))
        (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin n) => w 0) hv.2
      exact (show (0 : ℝ) = v 0 from this).symm
    simp [R, (hzero v hv.1).2 hv0]
  have hopen := isOpen_image_of_continuousOn_injOn hΩo hFc hFi
  have hx : (d x).val ∈ Ω ∧ F (d x).val = (e (g x)).val := by
    have h : P (d x).val = d x := Subtype.ext (hPpos _ (d x).2)
    refine ⟨?_, by simp [F, q, k, h, (d x).2, d.left_inv hd]⟩
    show P (d x).val ∈ N
    rw [h]
    refine ⟨d.map_source hd, ?_⟩
    rw [mem_preimage, d.left_inv hd]
    exact ⟨mem_interior_iff_mem_nhds.2 hs, he⟩
  have hW : IsOpen (e.source ∩ e ⁻¹' (Subtype.val ⁻¹' (F '' Ω))) :=
    e.isOpen_inter_preimage (hopen.preimage continuous_subtype_val)
  refine mem_of_superset (hW.mem_nhds ⟨he, _, hx.1, hx.2⟩) ?_
  rintro y ⟨hy, v, hv, hvy⟩
  have hv0 : 0 ≤ v 0 := (hsign v hv).1 (by rw [hvy]; exact (e y).2)
  rw [show y = k v from e.injOn hy hv.2.2 (Subtype.ext (by simpa [F, hv0, q] using hvy.symm))]
  exact interior_subset (s := g ⁻¹' s) hv.2.1

end Canon
