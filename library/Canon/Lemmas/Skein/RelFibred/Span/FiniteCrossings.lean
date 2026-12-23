/-
The shadows of the centre lines of a clean relative band germ have finitely many crossings.
-/
import Canon.Lemmas.Skein.RelFibred.Span.GoodParam
import Canon.Lemmas.Skein.RelFibred.Strands
import Canon.Lemmas.Skein.RelFibred.ThinClean

/-!
# Finitely many crossings

Let `p : W → F` be smoothly fibred with a section `s` over a surface with boundary, let the
framed points be in standard position, and let a relative band germ be clean over the zone of
its collars and have regular shadows.  Then the shadows of its centre lines have only finitely
many crossings: the double points are isolated at the parameters in the interior of the
windows, and over the zone, which is a neighbourhood of the shadows of the ends of the arcs,
there is no double point.

## Main results

* `Skein.RelFibred.IsStandardEnds.zone_mem_nhds`: the zone is a neighbourhood of the points of
  the surface under the collars of smaller depth.
* `Skein.RelFibred.IsRelBandGerm.finite_doublePairs`: two centre lines have finitely many pairs
  of parameters in the unit interval which are different parameter points with the same shadow.
* `Skein.RelFibred.IsRelBandGerm.finite_shadowCrossings`: the shadow of the centre lines has
  finitely many crossings.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

omit [TopologicalSpace W] [T2Space F] in
/-- The zone of size `δ` is a neighbourhood of the points of the surface with coordinates
`(σ, t)`, `σ < δ` and `|t| < 1`, in a chart of framed points in standard position. -/
theorem IsStandardEnds.zone_mem_nhds (hst : IsStandardEnds s ξ χ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (i : Fin k) {σ t : ℝ} (hσ : σ < δ) (ht : |t| < 1) :
    zone χ δ ∈ 𝓝 ((χ i).symm (halfPoint σ t)) := by
  have hopen : IsOpen {z : EuclideanHalfSpace 2 | z.1 0 < δ ∧ |z.1 1| < 1} := by
    have h0 : Continuous fun z : EuclideanHalfSpace 2 => z.1 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h1 : Continuous fun z : EuclideanHalfSpace 2 => |z.1 1| :=
      continuous_abs.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        continuous_subtype_val)
    exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)
  have hsub : {z : EuclideanHalfSpace 2 | z.1 0 < δ ∧ |z.1 1| < 1} ⊆ (χ i).target := by
    intro z hz
    rw [← halfPoint_eta z]
    exact hst.halfPoint_mem_target_of_le i (hz.1.le.trans hδ') (by linarith [hz.2])
  refine Filter.mem_of_superset (((χ i).isOpen_image_symm_of_subset_target hopen hsub).mem_nhds
    ⟨halfPoint σ t, ⟨?_, ?_⟩, rfl⟩) ?_
  · rw [halfPoint_val_zero]
    exact max_lt hσ hδ
  · rw [halfPoint_val_one]
    exact ht
  · have hle : {z : EuclideanHalfSpace 2 | z.1 0 < δ ∧ |z.1 1| < 1} ⊆
        {z | z.1 0 ≤ δ ∧ |z.1 1| ≤ 1} := fun z hz => ⟨hz.1.le, hz.2.le⟩
    exact (image_mono hle).trans (subset_iUnion (fun i =>
      (χ i).symm '' {z : EuclideanHalfSpace 2 | z.1 0 ≤ δ ∧ |z.1 1| ≤ 1}) i)

namespace IsRelBandGerm

/-- **The double points of the shadows are finite in number.**  Two centre lines of a clean
relative band germ with ends in standard position and regular shadows have only finitely many
pairs of parameters in the unit interval which are different parameter points with the same
shadow. -/
theorem finite_doublePairs (hba : IsRelBandGerm I s χ δ b a) (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hclean : IsClean p s χ δ b a)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (y y' : Fin (n + m)) :
    {w : ℝ × ℝ | w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      p (relGerm b a y (w.1, 0)) = p (relGerm b a y' (w.2, 0)) ∧
      ¬ SameParam (relPer n m) y y' w.1 w.2}.Finite := by
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  have hδ := hba.isCollared.1
  have hδ' := hba.isCollared.2.1
  by_contra hinf
  obtain ⟨w₀, -, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_Icc.prod isCompact_Icc) fun w hw => hw.1
  rw [accPt_iff_frequently] at hacc
  have hcy : ContinuousOn (fun w : ℝ × ℝ => p (relGerm b a y (w.1, 0)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (hpc.comp_continuousOn ((hba.continuousOn_core y).mono (Icc_subset_window _ _))).comp
      continuousOn_fst fun w hw => hw.1
  have hcy' : ContinuousOn (fun w : ℝ × ℝ => p (relGerm b a y' (w.2, 0)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (hpc.comp_continuousOn ((hba.continuousOn_core y').mono (Icc_subset_window _ _))).comp
      continuousOn_snd fun w hw => hw.2
  have hlim : w₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
      (fun w : ℝ × ℝ => (p (relGerm b a y (w.1, 0)), p (relGerm b a y' (w.2, 0)))) ⁻¹'
        diagonal F :=
    Filter.Frequently.mem_of_closed (hacc.mono fun w hw => ⟨hw.2.1, hw.2.2.1⟩)
      ((hcy.prodMk hcy').preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
        isClosed_diagonal)
  obtain ⟨hw01, hweq'⟩ := hlim
  have hweq : p (relGerm b a y (w₀.1, 0)) = p (relGerm b a y' (w₀.2, 0)) := hweq'
  have hmem := Icc_subset_window (relPer n m) y hw01.1
  have hmem' := Icc_subset_window (relPer n m) y' hw01.2
  by_cases hn : window (relPer n m) y ∈ 𝓝 w₀.1
  · -- an interior parameter: the double points are isolated
    obtain ⟨e, ψ, hψ, hs⟩ := hp.1 _ (hba.isInteriorPoint_relGerm hn)
    obtain ⟨w, ⟨hwne, hwD⟩, hw⟩ := (hacc.and_eventually (hba.eventually_eq_of_proj_eq hψ hreg hn
      (hba.window_mem_nhds_of_mem_source hps hst hψ hmem' (hweq ▸ hs)) hs hweq)).exists
    exact hwne (hw hwD.2.1 hwD.2.2)
  · -- an end of an arc: over the zone there are no double points
    obtain ⟨i, hi, -⟩ := hba.exists_collar_of_window_notMem_nhds hmem hn
    have hz : zone χ δ ∈ 𝓝 (p (relGerm b a y (w₀.1, 0))) := by
      rw [hi, proj_collarBand hps.proj_section]
      exact hst.zone_mem_nhds hδ (by linarith) i hδ (by simp)
    have hev : ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] w₀,
        p (relGerm b a y (w.1, 0)) ∈ zone χ δ := (hcy w₀ hw01).eventually hz
    have hfr : ∃ᶠ w in 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] w₀,
        w ∈ {w : ℝ × ℝ | w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
          p (relGerm b a y (w.1, 0)) = p (relGerm b a y' (w.2, 0)) ∧
          ¬ SameParam (relPer n m) y y' w.1 w.2} :=
      frequently_nhdsWithin_iff.2 (hacc.mono fun w hw => ⟨hw.2, hw.2.1⟩)
    obtain ⟨w, hwD, hwz⟩ := (hfr.and_eventually hev).exists
    have h1 := Icc_subset_window (relPer n m) y hwD.1.1
    have h2 := Icc_subset_window (relPer n m) y' hwD.1.2
    refine hwD.2.2 (hba.sameParam h1 h2 ?_)
    rw [hclean.eq_section_of_mem_zone hps.proj_section h1 hwz,
      hclean.eq_section_of_mem_zone hps.proj_section h2 (hwD.2.1 ▸ hwz), hwD.2.1]

/-- **The shadows of the centre lines have finitely many crossings.**  The shadow of the
centre lines of a clean relative band germ with ends in standard position and regular shadows
has only finitely many points under two different points of the centre lines. -/
theorem finite_shadowCrossings (hba : IsRelBandGerm I s χ δ b a) (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hclean : IsClean p s χ δ b a)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ) :
    (shadowCrossings p (relCoreSet b a)).Finite := by
  -- every point of a centre line has a parameter in the unit interval
  have hpar : ∀ x ∈ relCoreSet b a, ∃ y, ∃ σ ∈ Icc (0 : ℝ) 1, relGerm b a y (σ, 0) = x := by
    intro x hx
    obtain ⟨y, σ, hσ, rfl⟩ := mem_relCoreSet_iff.1 hx
    obtain ⟨σ₀, hσ₀, hsame⟩ := exists_mem_Icc_sameParam (relPer n m) y hσ
    have h1 := hba.relGerm_add_of_sameParam hsame 0 0
    simp only [add_zero] at h1
    exact ⟨y, σ₀, hσ₀, h1.symm⟩
  refine (finite_iUnion fun y => finite_iUnion fun y' =>
    (hba.finite_doublePairs hp hps hst hclean hreg y y').image
      fun w : ℝ × ℝ => p (relGerm b a y (w.1, 0))).subset ?_
  rintro z ⟨x, hx, x', hx', hne, rfl, hxx⟩
  obtain ⟨y, σ, hσ, rfl⟩ := hpar x hx
  obtain ⟨y', σ', hσ', rfl⟩ := hpar x' hx'
  refine mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨y', (σ, σ'), ⟨⟨hσ, hσ'⟩, hxx.symm, fun hsame => hne ?_⟩,
    rfl⟩⟩
  have h1 := hba.relGerm_add_of_sameParam hsame 0 0
  simp only [add_zero] at h1
  exact h1.symm

end IsRelBandGerm

end Skein.RelFibred
