/-
A bounded family of metrics gives bounded ambient data with values in a compact set of positive
definite matrices.
-/
import Canon.Lemmas.RicciFlow.Setting
import Canon.Lemmas.RicciFlow.Ambient.Forms
import Canon.Lemmas.Riemannian.FlowLimit.Bootstrap
import Canon.Lemmas.Parabolic.Torus.Integral

/-!
# Bounds for the ambient data of a bounded family of metrics

* `Riemannian.BoundedSmoothOn`: a family of maps with all derivatives bounded on compact subsets
  of an open set, and its stability under products and composition with a fixed map.
* `Riemannian.Ambient.exists_sobTuple_ext_encode_le`: the periodic extensions of the matrix fields
  of a bounded family of metrics are bounded in every Sobolev sum.
* `Riemannian.Ambient.exists_compact_range_encode`: their values on `M` lie in one compact set of
  positive definite matrices.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

section BoundedSmooth

variable {κ : Type*} {E E' V W X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set E} {F : κ → E → V}

/-- A family of maps that are smooth on an open set, with the derivatives of each order bounded on
each compact subset independently of the member of the family. -/
structure BoundedSmoothOn (O : Set E) (F : κ → E → V) : Prop where
  isOpen : IsOpen O
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (F i) O
  exists_le : ∀ K, IsCompact K → K ⊆ O → ∀ k : ℕ, ∃ B, ∀ i, ∀ y ∈ K,
    ‖iteratedFDeriv ℝ k (F i) y‖ ≤ B

/-- One bound for all derivatives up to a given order. -/
theorem BoundedSmoothOn.exists_le_all (hF : BoundedSmoothOn O F) {K : Set E} (hK : IsCompact K)
    (hKO : K ⊆ O) (k : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ i, ∀ y ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (F i) y‖ ≤ B := by
  choose B hB using fun j => hF.exists_le K hK hKO j
  refine ⟨1 + ∑ j ∈ Finset.range (k + 1), |B j|,
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _), fun i y hy j hj => ?_⟩
  have h1 : |B j| ≤ ∑ j ∈ Finset.range (k + 1), |B j| :=
    Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range_succ_iff.2 hj)
  linarith [hB j i y hy, le_abs_self (B j)]

/-- A fixed smooth map, as a constant family. -/
theorem BoundedSmoothOn.const (hO : IsOpen O) {f : E → V} (hf : ContDiffOn ℝ ∞ f O) :
    BoundedSmoothOn O (fun _ : κ => f) where
  isOpen := hO
  contDiffOn _ := hf
  exists_le K hK hKO k := by
    have hc : ContinuousOn (iteratedFDeriv ℝ k f) K :=
      ((hf.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.2 le_top) hO.uniqueDiffOn).congr
        fun y hy => (iteratedFDerivWithin_of_isOpen k hO hy).symm).mono hKO
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨B, fun _ => hB⟩

/-- Equal maps on the open set. -/
theorem BoundedSmoothOn.congr (hF : BoundedSmoothOn O F) {G : κ → E → V}
    (h : ∀ i, EqOn (G i) (F i) O) : BoundedSmoothOn O G where
  isOpen := hF.isOpen
  contDiffOn i := (hF.contDiffOn i).congr (h i)
  exists_le K hK hKO k := by
    obtain ⟨B, hB⟩ := hF.exists_le K hK hKO k
    refine ⟨B, fun i y hy => ?_⟩
    rw [(((h i).eventuallyEq_of_mem (hF.isOpen.mem_nhds (hKO hy))).iteratedFDeriv ℝ k).eq_of_nhds]
    exact hB i y hy

/-- A sum of two families. -/
theorem BoundedSmoothOn.add (hF : BoundedSmoothOn O F) {G : κ → E → V}
    (hG : BoundedSmoothOn O G) : BoundedSmoothOn O (fun i y => F i y + G i y) where
  isOpen := hF.isOpen
  contDiffOn i := (hF.contDiffOn i).add (hG.contDiffOn i)
  exists_le K hK hKO k := by
    obtain ⟨B, hB⟩ := hF.exists_le K hK hKO k
    obtain ⟨C, hC⟩ := hG.exists_le K hK hKO k
    refine ⟨B + C, fun i y hy => ?_⟩
    have h1 := ((hF.contDiffOn i).contDiffAt (hF.isOpen.mem_nhds (hKO hy))).of_le
      (WithTop.coe_le_coe.2 (le_top (a := (k : ℕ∞))))
    have h2 := ((hG.contDiffOn i).contDiffAt (hF.isOpen.mem_nhds (hKO hy))).of_le
      (WithTop.coe_le_coe.2 (le_top (a := (k : ℕ∞))))
    rw [show (fun z => F i z + G i z) = F i + G i from rfl, iteratedFDeriv_add_apply h1 h2]
    exact (norm_add_le _ _).trans (add_le_add (hB i y hy) (hC i y hy))

/-- A bilinear expression in two families. -/
theorem BoundedSmoothOn.bilin (hF : BoundedSmoothOn O F) {G : κ → E → W}
    (hG : BoundedSmoothOn O G) (B : V →L[ℝ] W →L[ℝ] X) :
    BoundedSmoothOn O (fun i y => B (F i y) (G i y)) where
  isOpen := hF.isOpen
  contDiffOn i := (B.contDiff.comp_contDiffOn (hF.contDiffOn i)).clm_apply (hG.contDiffOn i)
  exists_le K hK hKO k := by
    obtain ⟨a, -, ha⟩ := hF.exists_le_all hK hKO k
    obtain ⟨b, -, hb⟩ := hG.exists_le_all hK hKO k
    exact ⟨‖B‖ * 2 ^ k * (a * b), fun i y hy =>
      SmoothLimit.norm_iteratedFDeriv_bilin_le hF.isOpen B (hF.contDiffOn i) (hG.contDiffOn i)
        (hKO hy) (ha i y hy) (hb i y hy)⟩

/-- The composition with a fixed smooth map. -/
theorem BoundedSmoothOn.comp (hF : BoundedSmoothOn O F) {O' : Set E'} (hO' : IsOpen O')
    {φ : E' → E} (hφ : ContDiffOn ℝ ∞ φ O') (hmaps : MapsTo φ O' O) :
    BoundedSmoothOn O' (fun i => F i ∘ φ) where
  isOpen := hO'
  contDiffOn i := (hF.contDiffOn i).comp hφ hmaps
  exists_le K hK hKO k := by
    obtain ⟨C, -, hC⟩ := hF.exists_le_all (hK.image_of_continuousOn (hφ.continuousOn.mono hKO))
      ((image_mono hKO).trans (mapsTo_iff_image_subset.1 hmaps)) k
    obtain ⟨D, hD1, hD⟩ :=
      (BoundedSmoothOn.const (κ := Unit) hO' hφ).exists_le_all hK hKO k
    refine ⟨k.factorial * C * D ^ k, fun i y hy => ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen k hO' (hKO hy)]
    refine norm_iteratedFDerivWithin_comp_le (hF.contDiffOn i) hφ
      (WithTop.coe_le_coe.2 le_top) hF.isOpen.uniqueDiffOn hO'.uniqueDiffOn hmaps (hKO hy)
      (fun j hj => ?_) fun j h1 hj => ?_
    · rw [iteratedFDerivWithin_of_isOpen j hF.isOpen (hmaps (hKO hy))]
      exact hC i _ (mem_image_of_mem φ hy) j hj
    · rw [iteratedFDerivWithin_of_isOpen j hO' (hKO hy)]
      exact (hD () y hy j hj).trans (le_self_pow₀ hD1 (by omega))

/-- A finite sum of families. -/
theorem BoundedSmoothOn.sum {ι : Type*} (s : Finset ι) {G : ι → κ → E → V} (hO : IsOpen O)
    (hG : ∀ j ∈ s, BoundedSmoothOn O (G j)) :
    BoundedSmoothOn O (fun i y => ∑ j ∈ s, G j i y) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using BoundedSmoothOn.const (κ := κ) hO (contDiffOn_const (c := (0 : V)))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hG a (Finset.mem_insert_self a s)).add
      (ih fun j hj => hG j (Finset.mem_insert_of_mem hj))

end BoundedSmooth

/-- An iterated partial derivative is bounded by the derivative of that order. -/
theorem norm_iteratedFDeriv_pdl_le {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (l : List (Fin d)) (w : Fin d → ℝ) :
    ∀ k, ‖iteratedFDeriv ℝ k (Parabolic.pdl l f) w‖ ≤ ‖iteratedFDeriv ℝ (k + l.length) f w‖ := by
  induction l with
  | nil => intro k; simp
  | cons i l ih =>
    intro k
    have hl := Parabolic.contDiff_pdl hf l
    have h1 : ‖iteratedFDeriv ℝ k (Parabolic.pdl (i :: l) f) w‖ ≤
        ‖(Pi.single i 1 : Fin d → ℝ)‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ (Parabolic.pdl l f)) w‖ :=
      norm_iteratedFDeriv_clm_apply_const (hl.fderiv_right (m := ∞) (by simp)).contDiffAt
        (WithTop.coe_le_coe.2 le_top)
    refine h1.trans ?_
    rw [Pi.norm_single, norm_one, one_mul, norm_iteratedFDeriv_fderiv, List.length_cons]
    exact (ih (k + 1)).trans (by rw [Nat.add_right_comm, ← Nat.add_assoc])

namespace Ambient

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (A : Ambient n d M)
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  {G : Set (ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))}

/-- The matrices of a bounded family, read in a chart, have bounded derivatives. -/
theorem boundedSmoothOn_encode_chart (hG : IsBoundedFamily G)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (a b : Fin d) :
    BoundedSmoothOn e.target (fun (g : G) y => A.encode g.1 (e.symm y) a b) := by
  have h0 : BoundedSmoothOn e.target (fun (g : G) y => chartMetric g.1.inner e y) :=
    { isOpen := e.open_target
      contDiffOn := fun g => contDiffOn_chartMetric g.1 he
      exists_le := fun K hK hKe k => by
        obtain ⟨B, hB⟩ := hG.deriv_le e he K hK hKe k
        exact ⟨B, fun g => hB g.1 g.2⟩ }
  have h1 := h0.bilin (BoundedSmoothOn.const (κ := G) e.open_target (A.contDiffOn_lift he a))
    (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
  have h2 := h1.bilin (BoundedSmoothOn.const (κ := G) e.open_target (A.contDiffOn_lift he b))
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
  have hP : ∀ c p, ContDiffOn ℝ ∞ (fun z => A.projField c (A.coord e z) p) e.target := fun c p =>
    (contDiff_pi.1 (A.contDiff_projField c) p).comp_contDiffOn (A.contDiffOn_coord he)
  refine (h2.add (BoundedSmoothOn.const (κ := G) e.open_target
    (ContDiffOn.sum (s := Finset.univ) fun p _ =>
      (contDiffOn_const (c := if a = p then (1 : ℝ) else 0).sub (hP a p)).mul
        (contDiffOn_const (c := if b = p then (1 : ℝ) else 0).sub (hP b p))))).congr
    fun g y hy => ?_
  simpa using A.encode_symm_apply g.1 he hy a b

omit [IsManifold (𝓡 n) ∞ M] in
/-- The support of the cut-off is compact. -/
theorem isCompact_tsupport_cutoff : IsCompact (tsupport A.cutoff) :=
  Parabolic.isCompact_cube.of_isClosed_subset (isClosed_tsupport _)
    ((A.tsupport_cutoff.trans A.nhd_subset).trans Parabolic.openCube_subset_cube)

/-- The cut-off matrix fields of a bounded family have each derivative bounded everywhere. -/
theorem exists_iteratedFDeriv_cutoff_encode_le (hG : IsBoundedFamily G) (a b : Fin d) (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ g ∈ G, ∀ z,
      ‖iteratedFDeriv ℝ k (fun z => A.cutoff z * A.encode g (A.retr z) a b) z‖ ≤ B := by
  set F : G → (Fin d → ℝ) → ℝ := fun g z => A.cutoff z * A.encode g.1 (A.retr z) a b with hF
  have hloc : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
      BoundedSmoothOn (A.nhd ∩ A.retr ⁻¹' e.source) F := by
    intro e he
    refine ((BoundedSmoothOn.const (κ := G) (A.isOpen_retrDomain e)
      A.contDiff_cutoff.contDiffOn).bilin ((A.boundedSmoothOn_encode_chart hG he a b).comp
        (A.isOpen_retrDomain e) (A.contDiffOn_retrCoord he)
        fun z hz => e.map_source hz.2) (ContinuousLinearMap.mul ℝ ℝ)).congr fun g z hz => ?_
    simp [hF, retrCoord, e.left_inv hz.2]
  have hS : ∃ B, ∀ g : G, ∀ z ∈ tsupport A.cutoff, ‖iteratedFDeriv ℝ k (F g) z‖ ≤ B := by
    refine A.isCompact_tsupport_cutoff.induction_on
      (p := fun s => ∃ B, ∀ g : G, ∀ z ∈ s, ‖iteratedFDeriv ℝ k (F g) z‖ ≤ B)
      ⟨0, fun g z hz => absurd hz (notMem_empty z)⟩
      (fun s t hst ⟨B, hB⟩ => ⟨B, fun g z hz => hB g z (hst hz)⟩)
      (fun s t ⟨B, hB⟩ ⟨C, hC⟩ => ⟨max B C, fun g z hz => hz.elim
        (fun h => (hB g z h).trans (le_max_left _ _))
        (fun h => (hC g z h).trans (le_max_right _ _))⟩) fun z hz => ?_
    have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (A.retr z)
    obtain ⟨K, hK, hzK, hKO⟩ := exists_compact_subset (A.isOpen_retrDomain _)
      (x := z) ⟨A.tsupport_cutoff hz, mem_chart_source (EuclideanSpace ℝ (Fin n)) (A.retr z)⟩
    obtain ⟨B, hB⟩ := (hloc _ hc).exists_le K hK hKO k
    exact ⟨interior K, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hzK), B,
      fun g w hw => hB g w (interior_subset hw)⟩
  obtain ⟨B, hB⟩ := hS
  refine ⟨max B 0, le_max_right _ _, fun g hg z => ?_⟩
  by_cases hz : z ∈ tsupport A.cutoff
  · exact (hB ⟨g, hg⟩ z hz).trans (le_max_left _ _)
  · have h0 : (fun z => A.cutoff z * A.encode g (A.retr z) a b) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
      simp [hw]
    rw [(h0.iteratedFDeriv ℝ k).eq_of_nhds]
    simp

/-- The periodic extensions of the matrix fields of a bounded family are bounded in the Sobolev
sum of each order. -/
theorem exists_sob_ext_encode_le (hG : IsBoundedFamily G) (a b : Fin d) (k : ℕ) :
    ∃ R, 0 ≤ R ∧ ∀ g ∈ G, Parabolic.sob k (A.ext fun x => A.encode g x a b) ≤ R := by
  choose B hB0 hB using fun j => A.exists_iteratedFDeriv_cutoff_encode_le hG a b j
  set S : ℝ := ∑ j ∈ Finset.range (k + 1), B j with hS
  refine ⟨((d : ℝ) + 1) ^ k * S ^ 2, by positivity, fun g hg => ?_⟩
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun x => A.encode g x a b :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) b).contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) a).contDiff).comp_contMDiff
      (A.contMDiff_encode g)
  set f : (Fin d → ℝ) → ℝ := fun z => A.cutoff z * A.encode g (A.retr z) a b with hf
  have hfs : ContDiff ℝ ∞ f :=
    A.contDiff_cutoff_mul (contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn A.contMDiffOn_retr))
  have hft : tsupport f ⊆ Parabolic.openCube d :=
    tsupport_mul_subset_left.trans (A.tsupport_cutoff.trans A.nhd_subset)
  refine Parabolic.sob_le_of_abs_pdl_le k (A.contDiff_ext hu) fun l hl z _ => ?_
  change |Parabolic.pdl l (Parabolic.periodize f) z| ≤ S
  rw [Parabolic.pdl_periodize hft]
  have h1 := (norm_iteratedFDeriv_pdl_le hfs l (fun i => Int.fract (z i)) 0).trans
    (hB (0 + l.length) g hg fun i => Int.fract (z i))
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add] at h1
  exact h1.trans (Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_range_succ_iff.2 hl))

/-- **The periodic extensions of the matrix fields of a bounded family of metrics are bounded in
every Sobolev sum.** -/
theorem exists_sobTuple_ext_encode_le (hG : IsBoundedFamily G) (k : ℕ) :
    ∃ R, ∀ g ∈ G, Parabolic.sobTuple k (fun i : Fin (d * d) => A.ext fun x =>
      A.encode g x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) ≤ R := by
  choose R hR0 hR using fun i : Fin (d * d) =>
    A.exists_sob_ext_encode_le hG (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 k
  exact ⟨∑ i, R i, fun g hg => Finset.sum_le_sum fun i _ => hR i g hg⟩

/-- The quadratic form of the matrices of a metric in a chart: the metric on the combination of
the lifts plus the square of the normal part. -/
theorem sum_encode_symm_mul (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ e.target) (ξ : Fin d → ℝ) :
    ∑ a, ∑ b, A.encode g (e.symm y) a b * (ξ a * ξ b) =
      chartMetric g.inner e y (∑ a, ξ a • A.lift e y a) (∑ a, ξ a • A.lift e y a) +
        ∑ p, (ξ p - ∑ a, ξ a * A.projField a (A.coord e y) p) ^ 2 := by
  have hq : ∀ p, ξ p - ∑ a, ξ a * A.projField a (A.coord e y) p =
      ∑ a, ξ a * ((if a = p then (1 : ℝ) else 0) - A.projField a (A.coord e y) p) := fun p => by
    simp [mul_sub, Finset.sum_sub_distrib]
  simp only [A.encode_symm_apply g he hy, add_mul, Finset.sum_add_distrib, hq, sq]
  congr 1
  · simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · simp only [Finset.sum_mul_sum]
    calc _ = ∑ a, ∑ b, ∑ p, ξ a * ((if a = p then 1 else 0) - A.projField a (A.coord e y) p) *
            (ξ b * ((if b = p then 1 else 0) - A.projField b (A.coord e y) p)) := by
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun p _ => by ring
      _ = _ := (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

/-- The matrices of a bounded family of metrics are uniformly positive definite. -/
theorem exists_pos_le_sum_encode [CompactSpace M] (hG : IsBoundedFamily G) :
    ∃ δ > 0, ∀ g ∈ G, ∀ x, ∀ ξ ∈ Metric.sphere (0 : Fin d → ℝ) 1,
      δ ≤ ∑ a, ∑ b, A.encode g x a b * (ξ a * ξ b) := by
  suffices h : ∃ δ > 0, ∀ g ∈ G, ∀ x ∈ (univ : Set M), ∀ ξ ∈ Metric.sphere (0 : Fin d → ℝ) 1,
      δ ≤ ∑ a, ∑ b, A.encode g x a b * (ξ a * ξ b) by
    obtain ⟨δ, hδ, h⟩ := h
    exact ⟨δ, hδ, fun g hg x => h g hg x (mem_univ x)⟩
  refine isCompact_univ.induction_on
    (p := fun s => ∃ δ > 0, ∀ g ∈ G, ∀ x ∈ s, ∀ ξ ∈ Metric.sphere (0 : Fin d → ℝ) 1,
      δ ≤ ∑ a, ∑ b, A.encode g x a b * (ξ a * ξ b))
    ⟨1, one_pos, fun g _ x hx => absurd hx (notMem_empty x)⟩
    (fun s t hst ⟨δ, hδ, h⟩ => ⟨δ, hδ, fun g hg x hx => h g hg x (hst hx)⟩)
    (fun s t ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ => ⟨min δ δ', lt_min hδ hδ', fun g hg x hx ξ hξ =>
      hx.elim (fun hx => (min_le_left _ _).trans (h g hg x hx ξ hξ))
        (fun hx => (min_le_right _ _).trans (h' g hg x hx ξ hξ))⟩) fun x _ => ?_
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x with he_def
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hx : x ∈ e.source := mem_chart_source _ x
  obtain ⟨K, hK, hxK, hKe⟩ := exists_compact_subset e.open_target (e.map_source hx)
  obtain ⟨ε, hε, hpos⟩ := hG.pos e he K hK hKe
  set Q : EuclideanSpace ℝ (Fin n) × (Fin d → ℝ) → ℝ := fun z =>
    ‖∑ a, z.2 a • A.lift e z.1 a‖ ^ 2 +
      ∑ p, (z.2 p - ∑ a, z.2 a * A.projField a (A.coord e z.1) p) ^ 2 with hQ
  set S := K ×ˢ Metric.sphere (0 : Fin d → ℝ) 1
  have hQc : ContinuousOn Q S := by
    have hfst : MapsTo Prod.fst S e.target := fun z hz => hKe hz.1
    have hξ : ∀ a, ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × (Fin d → ℝ) => z.2 a) S :=
      fun a => ((continuous_apply a).comp continuous_snd).continuousOn
    refine ((continuousOn_finsetSum _ fun a _ => (hξ a).smul
      ((A.contDiffOn_lift he a).continuousOn.comp continuous_fst.continuousOn hfst)).norm.pow 2).add
      (continuousOn_finsetSum _ fun p _ => ((hξ p).sub (continuousOn_finsetSum _ fun a _ =>
        (hξ a).mul (((continuous_apply p).comp (A.contDiff_projField a).continuous).comp_continuousOn
          ((A.contDiffOn_coord he).continuousOn.comp continuous_fst.continuousOn hfst)))).pow 2)
  have hQpos : ∀ z ∈ S, 0 < Q z := by
    rintro ⟨y, ξ⟩ ⟨hy, hξ⟩
    rcases eq_or_ne (∑ a, ξ a • A.lift e y a) 0 with h0 | h0
    · have hz : ∀ p, ∑ a, ξ a * A.projField a (A.coord e y) p = 0 := fun p => by
        have h1 : ∑ a, ξ a * A.projField a (A.coord e y) p =
            fderiv ℝ (A.coord e) y (∑ a, ξ a • A.lift e y a) p := by
          simp [A.projField_coord he (hKe hy), map_sum, map_smul]
        rw [h1, h0]
        simp
      obtain ⟨p, hp⟩ := Function.ne_iff.1 (ne_zero_of_mem_unit_sphere ⟨ξ, hξ⟩)
      simp only [hQ, h0, norm_zero, hz, sub_zero]
      refine add_pos_of_nonneg_of_pos (sq_nonneg _) (Finset.sum_pos'
        (fun q _ => sq_nonneg _) ⟨p, Finset.mem_univ p, ?_⟩)
      exact sq_pos_of_ne_zero hp
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 h0) 2)
        (Finset.sum_nonneg fun p _ => sq_nonneg _)
  obtain ⟨μ, hμ, hμQ⟩ := (hK.prod (isCompact_sphere 0 1)).exists_forall_le' hQc hQpos
  refine ⟨e.source ∩ e ⁻¹' interior K, mem_nhdsWithin_of_mem_nhds
    ((e.isOpen_inter_preimage isOpen_interior).mem_nhds ⟨hx, hxK⟩),
    min ε 1 * μ, mul_pos (lt_min hε one_pos) hμ, fun g hg w hw ξ hξ => ?_⟩
  have hy : e w ∈ K := interior_subset hw.2
  have key := A.sum_encode_symm_mul g he (hKe hy) ξ
  rw [e.left_inv hw.1] at key
  rw [key]
  calc min ε 1 * μ ≤ min ε 1 * Q (e w, ξ) :=
        mul_le_mul_of_nonneg_left (hμQ _ ⟨hy, hξ⟩) (lt_min hε one_pos).le
    _ ≤ ε * ‖∑ a, ξ a • A.lift e (e w) a‖ ^ 2 +
          1 * ∑ p, (ξ p - ∑ a, ξ a * A.projField a (A.coord e (e w)) p) ^ 2 := by
        rw [hQ, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Finset.sum_nonneg fun p _ => sq_nonneg _))
    _ ≤ _ := by
        rw [one_mul]
        gcongr
        exact hpos g hg (e w) hy _

/-- **The matrices of a bounded family of metrics lie in a compact set of positive definite
matrices.** -/
theorem exists_compact_range_encode [CompactSpace M] (hG : IsBoundedFamily G) :
    ∃ K : Set (Fin d → Fin d → ℝ), IsCompact K ∧ K ⊆ {U | IsPosForm U} ∧
      ∀ g ∈ G, ∀ x, A.encode g x ∈ K := by
  obtain ⟨δ, hδ, hpos⟩ := A.exists_pos_le_sum_encode hG
  choose B hB0 hB using fun p : Fin d × Fin d =>
    A.exists_iteratedFDeriv_cutoff_encode_le hG p.1 p.2 0
  have hR : 0 ≤ ∑ p, B p := Finset.sum_nonneg fun p _ => hB0 p
  refine ⟨Metric.closedBall 0 (∑ p, B p) ∩
    {U | ∀ ξ ∈ Metric.sphere (0 : Fin d → ℝ) 1, δ ≤ ∑ a, ∑ b, U a b * (ξ a * ξ b)},
    (isCompact_closedBall _ _).inter_right ?_, fun U hU ξ hξ => ?_,
    fun g hg x => ⟨?_, hpos g hg x⟩⟩
  · simp only [ofPred_forall]
    exact isClosed_biInter fun ξ _ => isClosed_le continuous_const (by fun_prop)
  · have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have h1 := hU.2 (‖ξ‖⁻¹ • ξ) (by simp [norm_smul, hn.ne'])
    have h2 : ∑ a, ∑ b, U a b * ((‖ξ‖⁻¹ • ξ) a * (‖ξ‖⁻¹ • ξ) b) =
        ‖ξ‖⁻¹ * ‖ξ‖⁻¹ * ∑ a, ∑ b, U a b * (ξ a * ξ b) := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h2] at h1
    exact pos_of_mul_pos_right (hδ.trans_le h1) (by positivity)
  · rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hR).2 fun a => (pi_norm_le_iff_of_nonneg hR).2 fun b => ?_
    have h := hB (a, b) g hg (A.emb x)
    rw [norm_iteratedFDeriv_zero, A.cutoff_emb, A.retr_emb, one_mul] at h
    exact h.trans (Finset.single_le_sum (f := B) (fun p _ => hB0 p) (Finset.mem_univ (a, b)))

/-- The two bounds together, as needed by the existence theorem for a bounded family. -/
theorem exists_bounds_encode [CompactSpace M] (hG : IsBoundedFamily G) (k : ℕ) :
    ∃ (R : ℝ) (K : Set (Fin d → Fin d → ℝ)), IsCompact K ∧ K ⊆ {U | IsPosForm U} ∧
      ∀ g ∈ G, (∀ x, A.encode g x ∈ K) ∧
        Parabolic.sobTuple k (fun i : Fin (d * d) => A.ext fun x =>
          A.encode g x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) ≤ R := by
  obtain ⟨R, hR⟩ := A.exists_sobTuple_ext_encode_le hG k
  obtain ⟨K, hK, hKp, hKm⟩ := A.exists_compact_range_encode hG
  exact ⟨R, K, hK, hKp, fun g hg => ⟨hKm g hg, hR g hg⟩⟩

end Ambient

end Riemannian
