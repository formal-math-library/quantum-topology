import Canon.Lemmas.Links3.PointConfiguration.Triangulation
import Canon.Lemmas.Links3.Proofs.ThreeDIndex.ConeFlips
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Chain

/-!
# Flips between triangulated cones

The proofs on the 3D index pass between triangulations of the cone over a polyhedron by flips.  The
cone is triangulated exactly when the points where its rays meet a hyperplane off the origin are,
and the flips are the official ones of these points.

## Main results

* `Published3.Links.ConeFlip.isTriangulation_iff`: triangulations of the cone and of the points.
* `Published3.Links.ConeFlip.isFlipStep_iff`: the flips.
-/

open Finset SpineCalculus.Filling SpineCalculus.CellFlips

namespace Published3.Links.ConeFlip

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] {w : ι → V} {h : V →ₗ[ℝ] ℝ} {A s : Finset ι}

/-- The convex hull of the points is the part of the cone in the hyperplane. -/
theorem mem_convexHull_iff (hpos : ∀ i ∈ A, 0 < h (w i)) {x : V} :
    x ∈ convexHull ℝ ((fun i => (h (w i))⁻¹ • w i) '' (A : Set ι)) ↔ InCone w A x ∧ h x = 1 := by
  constructor
  · intro hx
    refine convexHull_min (t := {x | InCone w A x ∧ h x = 1}) ?_ (fun x hx y hy a b ha hb hab =>
      ⟨(hx.1.smul ha).add (hy.1.smul hb), by simp [hx.2, hy.2, hab]⟩) hx
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨(InCone.vertex hi).smul (inv_nonneg.2 (hpos i hi).le), by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hpos i hi).ne']⟩
  · rintro ⟨⟨c, hc, rfl⟩, hx⟩
    have e : Finsupp.linearCombination ℝ w c =
        ∑ i ∈ A, (c i * h (w i)) • (h (w i))⁻¹ • w i := by
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset c hc.support_subset _ fun i _ => zero_smul ℝ (w i)]
      exact sum_congr rfl fun i hi => by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos i hi).ne', mul_one]
    rw [map_linearCombination_eq_sum h hc.support_subset] at hx
    rw [e]
    exact (convex_convexHull ℝ _).sum_mem
      (fun i hi => mul_nonneg (hc.nonneg i) (hpos i hi).le) hx
      fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩

/-- The linear form is positive on the points of the cone other than the apex. -/
theorem pos_of_inCone (hpos : ∀ i ∈ A, 0 < h (w i)) {z : V} (hz : InCone w A z) (h0 : z ≠ 0) :
    0 < h z := by
  obtain ⟨c, hc, rfl⟩ := hz
  rw [map_linearCombination_eq_sum h hc.support_subset]
  refine (sum_nonneg fun i hi => mul_nonneg (hc.nonneg i) (hpos i hi).le).lt_of_ne' fun e => h0 ?_
  have e' := (sum_eq_zero_iff_of_nonneg fun i hi =>
    mul_nonneg (hc.nonneg i) (hpos i hi).le).1 e
  have : c = 0 := Finsupp.ext fun i => by
    by_cases hi : i ∈ A
    · exact (mul_eq_zero.1 (e' i hi)).resolve_right (hpos i hi).ne'
    · exact hc.eq_zero hi
  rw [this, map_zero]

/-- The points of a set span the part of the linear span in the hyperplane. -/
theorem mem_affineSpan_iff (hpos : ∀ i ∈ A, 0 < h (w i)) {x : V} :
    x ∈ affineSpan ℝ ((fun i => (h (w i))⁻¹ • w i) '' (A : Set ι)) ↔
      x ∈ Submodule.span ℝ (w '' (A : Set ι)) ∧ h x = 1 := by
  constructor
  · refine fun hx => ⟨Submodule.span_le.2 ?_ (affineSpan_subset_span hx), ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · refine AffineMap.eqOn_affineSpan (f := h.toAffineMap) (g := AffineMap.const ℝ V 1) ?_ hx
      rintro _ ⟨i, hi, rfl⟩
      simp [(hpos i hi).ne']
  · rintro ⟨hx, h1⟩
    obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 hx
    have hc' : c.support ⊆ A := coe_subset.1 ((Finsupp.mem_supported ℝ c).1 hc)
    rw [map_linearCombination_eq_sum h hc'] at h1
    have e := affineCombination_mem_affineSpan_image h1
      (s' := (A : Set ι)) (fun i hi hi' => absurd hi hi') fun i => (h (w i))⁻¹ • w i
    rw [affineCombination_eq_linear_combination _ _ _ h1] at e
    convert e using 1
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset c hc' _ fun i _ => zero_smul ℝ (w i)]
    exact sum_congr rfl fun i hi => by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos i hi).ne', mul_one]

/-- Weights on linearly independent vectors are determined by their point. -/
theorem eq_of_isWeights (hs : LinearIndepOn ℝ w (s : Set ι)) {c d : ι →₀ ℝ} (hc : IsWeights s c)
    (hd : IsWeights s d)
    (e : Finsupp.linearCombination ℝ w c = Finsupp.linearCombination ℝ w d) : c = d :=
  linearIndepOn_iffₛ.1 hs c ((Finsupp.mem_supported ℝ c).2 (coe_subset.2 hc.support_subset)) d
    ((Finsupp.mem_supported ℝ d).2 (coe_subset.2 hd.support_subset)) e

variable [DecidableEq ι] {T T' : Finset (Finset ι)}

/-- **Triangulations.** The simplices of a triangulation of the cone are those of a triangulation of
the points where the rays meet the hyperplane. -/
theorem isTriangulation_iff (hA : A.Nonempty) (hpos : ∀ i ∈ A, 0 < h (w i)) :
    PointConfiguration.IsTriangulation (fun i => (h (w i))⁻¹ • w i) (A : Set ι)
      ((↑) '' (T : Set (Finset ι))) ↔ IsConeTriangulation w A T := by
  rw [PointConfiguration.isTriangulation_iff]
  simp only [Set.forall_mem_image, Set.biUnion_image, mem_coe, coe_subset, ← coe_inter]
  constructor
  · rintro ⟨h1, hcov, hface⟩
    have hpos' {s : Finset ι} (hs : s ∈ T) : ∀ i ∈ s, 0 < h (w i) := fun i hi =>
      hpos i ((h1 hs).1 hi)
    have hli (s : Finset ι) (hs : s ∈ T) : LinearIndepOn ℝ w (s : Set ι) :=
      (affineIndependent_iff (v := fun i : (s : Set ι) => w i) fun i => hpos' hs i i.2).1
        (h1 hs).2.1
    refine ⟨fun s hs => (h1 hs).1, hli, fun s hs => ?_, fun z hz => ?_,
      fun s hs s' hs' c c' hc hc' e => ?_⟩
    · refine le_antisymm (Submodule.span_mono (Set.image_mono (coe_subset.2 (h1 hs).1)))
        (Submodule.span_le.2 ?_)
      rintro _ ⟨i, hi, rfl⟩
      have h2 := subset_affineSpan ℝ _ (Set.mem_image_of_mem (fun i => (h (w i))⁻¹ • w i) hi)
      rw [← (h1 hs).2.2] at h2
      simpa [smul_smul, (hpos i hi).ne'] using
        Submodule.smul_mem _ (h (w i)) ((mem_affineSpan_iff (hpos' hs)).1 h2).1
    · by_cases h0 : z = 0
      · obtain ⟨i, hi⟩ := hA
        obtain ⟨s, hs, -⟩ := Set.mem_iUnion₂.1 (hcov (subset_convexHull ℝ _ ⟨i, hi, rfl⟩))
        exact ⟨s, hs, h0 ▸ InCone.zero⟩
      · have hz' := pos_of_inCone hpos hz h0
        obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.1 (hcov
          ((mem_convexHull_iff hpos (x := (h z)⁻¹ • z)).2 ⟨hz.smul (inv_nonneg.2 hz'.le), by
            rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz'.ne']⟩))
        have h2 := ((mem_convexHull_iff (hpos' hs)).1 hx).1.smul hz'.le
        rw [smul_smul, mul_inv_cancel₀ hz'.ne', one_smul] at h2
        exact ⟨s, hs, h2⟩
    · have hzero {s : Finset ι} : IsWeights s (0 : ι →₀ ℝ) := ⟨fun _ => le_rfl, by simp⟩
      by_cases h0 : Finsupp.linearCombination ℝ w c = 0
      · rw [eq_of_isWeights (hli s hs) hc hzero (by rw [h0, map_zero]),
          eq_of_isWeights (hli s' hs') hc' hzero (by rw [← e, h0, map_zero])]
      · have hz := pos_of_inCone (hpos' hs) ⟨c, hc, rfl⟩ h0
        have h2 := inv_mul_cancel₀ hz.ne'
        rw [← smul_eq_mul, ← map_smul] at h2
        have hx := hface hs hs' ⟨(mem_convexHull_iff (hpos' hs)).2
            ⟨InCone.smul ⟨c, hc, rfl⟩ (inv_nonneg.2 hz.le), h2⟩,
          (mem_convexHull_iff (hpos' hs')).2
            ⟨InCone.smul ⟨c', hc', e.symm⟩ (inv_nonneg.2 hz.le), h2⟩⟩
        obtain ⟨d, hd, hd'⟩ := ((mem_convexHull_iff fun i hi =>
          hpos' hs i (inter_subset_left hi)).1 hx).1.smul hz.le
        rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul] at hd'
        rw [eq_of_isWeights (hli s hs) hc (hd.mono inter_subset_left) hd'.symm,
          eq_of_isWeights (hli s' hs') hc' (hd.mono inter_subset_right) (e.symm.trans hd'.symm)]
  · intro H
    have hpos' {s : Finset ι} (hs : s ∈ T) : ∀ i ∈ s, 0 < h (w i) := fun i hi =>
      hpos i (H.subset s hs hi)
    refine ⟨fun s hs => ⟨H.subset s hs, ?_, SetLike.ext fun x => ?_⟩, fun x hx => ?_,
      fun s hs s' hs' x hx => ?_⟩
    · exact (affineIndependent_iff (v := fun i : (s : Set ι) => w i) fun i => hpos' hs i i.2).2
        (H.indep s hs)
    · rw [mem_affineSpan_iff (hpos' hs), mem_affineSpan_iff hpos, H.span_eq s hs]
    · obtain ⟨hx, h1⟩ := (mem_convexHull_iff hpos).1 hx
      obtain ⟨s, hs, hxs⟩ := H.cover x hx
      exact Set.mem_iUnion₂.2 ⟨s, hs, (mem_convexHull_iff (hpos' hs)).2 ⟨hxs, h1⟩⟩
    · obtain ⟨⟨c, hc, rfl⟩, h1⟩ := (mem_convexHull_iff (hpos' hs)).1 hx.1
      obtain ⟨⟨c', hc', e⟩, -⟩ := (mem_convexHull_iff (hpos' hs')).1 hx.2
      obtain rfl := H.unique s hs s' hs' c c' hc hc' e.symm
      exact (mem_convexHull_iff fun i hi => hpos' hs i (inter_subset_left hi)).2
        ⟨⟨c, ⟨hc.nonneg, subset_inter hc.support_subset hc'.support_subset⟩, rfl⟩, h1⟩

/-- **Flips.** Triangulations of the cone over a polyhedron in space are connected by a flip exactly
when the triangulations of the points where its rays meet the hyperplane are. -/
theorem isFlipStep_iff (h4 : Module.finrank ℝ (Submodule.span ℝ (w '' (A : Set ι))) = 4)
    (hpos : ∀ i ∈ A, 0 < h (w i)) :
    PointConfiguration.IsFlipStep (fun i => (h (w i))⁻¹ • w i) (A : Set ι)
        ((↑) '' (T : Set (Finset ι))) ((↑) '' (T' : Set (Finset ι))) ↔
      IsConeTriangulation w A T ∧ IsConeTriangulation w A T' ∧ IsCellStep w A T T' := by
  have hA : A.Nonempty := by
    refine nonempty_iff_ne_empty.2 ?_
    rintro rfl
    rw [coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot] at h4
    exact absurd h4 (by norm_num)
  rw [PointConfiguration.IsFlipStep, isTriangulation_iff hA hpos, isTriangulation_iff hA hpos]
  refine and_congr_right fun hT => and_congr_right fun hT' => ?_
  rw [IsCellStep, isTwoThree_iff hT h4 hpos, isTwoThree_iff hT' h4 hpos,
    exists_isTwoTwo_iff hT h4 hpos]

end Published3.Links.ConeFlip
