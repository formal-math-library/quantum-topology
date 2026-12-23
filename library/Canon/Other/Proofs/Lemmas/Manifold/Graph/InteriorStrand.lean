import Canon.Other.Proofs.Lemmas.Manifold.Graph.StrandChart
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence

/-!
# Framed copies of space about interior points of strands

A short piece of a strand inside an open copy of a manifold without boundary is, read there, a
graph with one arc. So about every point of a strand in the interior of a manifold with any model
with corners there is a copy of space that meets the graph in a line alone, with the strand and
its framing straight.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_strandBox_preimage`
* `Canon.EmbeddedRibbonGraph.exists_isMeridianLoop_of_mem_interior`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  (T : EmbeddedRibbonGraph κ Coupon I F)
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  {ι : X → F}

omit [T2Space F] in
/-- A strand is injective on intervals of inner parameters shorter than one. -/
lemma curve_injOn_of_dist_lt {e : T.Strand} {u u' : ℝ} (hu : u ∈ T.domain e)
    (hu' : u' ∈ T.domain e) (hd : |u - u'| < 1) (h : T.curve e u = T.curve e u') : u = u' := by
  rcases e with i | i
  · obtain ⟨-, k, hk⟩ := T.isFramedLinkBand.injective i i u u' h
    have : |(k : ℝ)| < 1 := by rwa [hk, sub_add_cancel_left, abs_neg] at hd
    have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    simpa [this] using hk.symm
  · exact congrArg Prod.snd (T.injOn_edge (x₁ := (i, u)) (x₂ := (i, u')) hu hu' h)

/-- About an inner point of a strand in an open copy of a three-manifold without boundary there is
a copy of space there whose image meets the graph in the line `x₀ = 1, x₁ = 0` alone, run upwards
by the strand, on which the first coordinate points against the framing, with unit factor. -/
theorem exists_strandBox_preimage (hι : IsLocalDiffeomorph (𝓡 3) I ∞ ι) (he : IsOpenEmbedding ι)
    (o : ManifoldOrientation (𝓡 3) X) {e : T.Strand} {t₀ : ℝ} (ht : t₀ ∈ interior (T.domain e))
    (hmem : T.curve e t₀ ∈ range ι) :
    ∃ (φ : E3 → X) (s : ℝ → ℝ), (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧ Injective φ ∧
      IsOrientationPreserving (standardOrientation 3) o φ ∧
      (∀ x, ι (φ x) ∈ T.image ↔ x 0 = 1 ∧ x 1 = 0) ∧ StrictMono s ∧ Continuous s ∧ s 1 = t₀ ∧
      ∀ z, s z ∈ interior (T.domain e) ∧ ι (φ !₂[1, 0, z]) = T.curve e (s z) ∧
        differential (𝓡 3) I (ι ∘ φ) !₂[1, 0, z] !₂[-1, 0, 0] = (T.band e (s z)).2 ∧
        ∃ a : ℝ, 0 < a ∧ T.velocity e (s z) =
          a • differential (𝓡 3) I (ι ∘ φ) !₂[1, 0, z] !₂[0, 0, 1] := by
  have : IsManifold I 1 F := IsManifold.of_le (n := ∞) (by simp)
  have : Nonempty X := ⟨hmem.choose⟩
  have hcurve : ∀ u ∈ interior (T.domain e), ContMDiffAt 𝓘(ℝ) I ∞ (T.curve e) u := fun u hu =>
    (Bundle.contMDiff_proj (IB := I) (TangentSpace I : F → Type _)).contMDiffAt.comp u
      ((T.contMDiffOn_band e).contMDiffAt (mem_interior_iff_mem_nhds.1 hu))
  -- a short interval of parameters in the copy
  obtain ⟨δ, hδ, hδ4, hδD⟩ : ∃ δ > 0, δ ≤ 1 / 4 ∧ ∀ u, |u - t₀| ≤ δ →
      u ∈ interior (T.domain e) ∧ T.curve e u ∈ range ι := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_interior.mem_nhds ht)
      ((hcurve t₀ ht).continuousAt.preimage_mem_nhds (he.isOpen_range.mem_nhds hmem)))
    refine ⟨min (r / 2) (1 / 4), lt_min (half_pos hr) (by norm_num), min_le_right _ _,
      fun u hu => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    linarith [hu.trans (min_le_left (r / 2) (1 / 4))]
  set A : ℝ → ℝ := fun u => t₀ - δ + 2 * δ * u with hA
  have hAD : ∀ u ∈ Icc (0 : ℝ) 1,
      A u ∈ interior (T.domain e) ∧ T.curve e (A u) ∈ range ι := fun u hu =>
    hδD _ (abs_le.2 ⟨by nlinarith [hu.1, hA], by nlinarith [hu.2, hA]⟩)
  -- the inverse of the copy
  set J : F → X := invFun ι with hJ
  have hJι : ∀ x, J (ι x) = x := leftInverse_invFun he.injective
  have hιJ : ∀ y ∈ range ι, ι (J y) = y := fun y hy => invFun_eq hy
  have hJs : ContMDiffOn I (𝓡 3) ∞ J (range ι) := by
    rintro _ ⟨x, rfl⟩
    refine ((hι x).localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(hι x).localInverse.open_source.mem_nhds (hι x).localInverse_mem_source]
      with y hy
    conv_lhs => rw [← (hι x).localInverse_right_inv hy]
    exact hJι _
  have hJd : ∀ y ∈ range ι, MDifferentiableAt I (𝓡 3) J y := fun y hy =>
    (hJs.contMDiffAt (he.isOpen_range.mem_nhds hy)).mdifferentiableAt (by simp)
  have hback : ∀ y ∈ range ι, ∀ w, differential (𝓡 3) I ι (J y)
      (differential I (𝓡 3) J y w) = w := fun y hy w => by
    have h := mfderiv_comp y (hι.mdifferentiable (by simp) (J y)) (hJd y hy)
    rw [(Filter.eventuallyEq_of_mem (he.isOpen_range.mem_nhds hy) hιJ : ι ∘ J =ᶠ[𝓝 y] id)
      |>.mfderiv_eq, mfderiv_id] at h
    exact (DFunLike.congr_fun h w).symm
  -- the piece as an arc of the copy
  let B : ℝ → TangentBundle (𝓡 3) X := fun u => tangentMap I (𝓡 3) J (T.band e (A u))
  have hAs : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hBs : ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ B (Icc 0 1) := by
    intro u hu
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hT : ContMDiffAt I.tangent (𝓡 3).tangent ∞ (tangentMap I (𝓡 3) J) (T.band e (A u)) := by
      have hR : IsOpen (Bundle.TotalSpace.proj ⁻¹' range ι : Set (TangentBundle I F)) :=
        he.isOpen_range.preimage (Bundle.contMDiff_proj (n := ∞) (IB := I)
          (TangentSpace I : F → Type _)).continuous
      refine ((hJs.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
        he.isOpen_range.uniqueMDiffOn).congr ?_).contMDiffAt (hR.mem_nhds (hAD u hu).2)
      intro q hq
      exact (tangentMapWithin_eq_tangentMap (he.isOpen_range.uniqueMDiffOn q.proj hq)
        (hJd _ hq)).symm
    exact hT.comp u (((T.contMDiffOn_band e).contMDiffAt
      (mem_interior_iff_mem_nhds.1 (hAD u hu).1)).comp u hAs.contMDiff.contMDiffAt)
  have hvel : ∀ u ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (B u).proj) (Icc 0 1) u (1 : ℝ) : E3) =
        (2 * δ) • differential I (𝓡 3) J (T.curve e (A u)) (T.velocity e (A u)) := fun u hu => by
    have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) A u ((2 * δ) • ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.2
        ((((hasFDerivAt_id (𝕜 := ℝ) u).const_mul (2 * δ)).const_add (t₀ - δ)))
    have hv : HasMFDerivAt 𝓘(ℝ) I (T.curve e) (A u)
        (mfderiv 𝓘(ℝ) I (T.curve e) (A u)) :=
      ((hcurve _ (hAD u hu).1).mdifferentiableAt (by simp)).hasMFDerivAt
    have h := ((hJd _ (hAD u hu).2).hasMFDerivAt.comp u (hv.comp u hd)).hasMFDerivWithinAt
      (s := Icc (0 : ℝ) 1)
    refine (DFunLike.congr_fun (h.mfderivWithin (uniqueDiffOn_Icc one_pos u hu).uniqueMDiffWithinAt)
      (1 : ℝ)).trans ?_
    show differential I (𝓡 3) J (T.curve e (A u))
      (mfderiv 𝓘(ℝ) I (T.curve e) (A u) ((2 * δ) • (1 : ℝ))) = _
    rw [show T.velocity e (A u) = mfderivWithin 𝓘(ℝ) I (T.curve e) (T.domain e) (A u) (1 : ℝ)
      from rfl, mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hAD u hu).1)]
    exact (congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)
  let T' : EmbeddedRibbonGraph κ Coupon (𝓡 3) X :=
    { numLoops := 0
      numEdges := 1
      numCoupons := 0
      numEnds := 2
      loop := Fin.elim0
      edge := fun _ => B
      coupon := Fin.elim0
      loopColour := Fin.elim0
      edgeColour := fun _ => T.strandColour e
      label := Fin.elim0
      endpoint := finProdFinEquiv.trans (Equiv.emptySum _ _).symm
      isFramedLinkBand :=
        { smooth := Fin.rec0
          periodic := Fin.rec0
          independent := Fin.rec0
          injective := fun i => i.elim0 }
      smooth_edge := fun _ => hBs
      independent_edge := fun _ u hu => by
        rw [hvel u hu]
        show LinearIndependent ℝ (M := E3) ![(2 * δ) • differential I (𝓡 3) J (T.curve e (A u))
          (T.velocity e (A u)), differential I (𝓡 3) J (T.curve e (A u)) (T.band e (A u)).2]
        refine LinearIndependent.pair_iff.2 fun a b hab => ?_
        have h0 := congrArg (differential (𝓡 3) I ι (J (T.curve e (A u)))) hab
        simp only [map_add, map_smul, map_zero, hback _ (hAD u hu).2, smul_smul] at h0
        have h1 := LinearIndependent.pair_iff.1
          (T.linearIndependent_band e (interior_subset (hAD u hu).1)) (a * (2 * δ)) b
          ((congrArg (fun w : E => (a * (2 * δ)) • T.velocity e (A u) + b • w)
            (hback _ (hAD u hu).2 _)).symm.trans h0)
        exact ⟨by simpa [hδ.ne'] using h1.1, h1.2⟩
      smooth_coupon := fun i => i.elim0
      immersed_coupon := fun i => i.elim0
      injOn_edge := by
        rintro ⟨i, u⟩ hu ⟨j, u'⟩ hu' h
        obtain rfl : i = j := Subsingleton.elim _ _
        have h' : T.curve e (A u) = T.curve e (A u') := by
          rw [← hιJ _ (hAD u hu).2, ← hιJ _ (hAD u' hu').2]
          exact congrArg ι h
        have := T.curve_injOn_of_dist_lt (interior_subset (hAD u hu).1)
          (interior_subset (hAD u' hu').1) (abs_lt.2 ⟨by nlinarith [hu.1, hu'.2, hA],
            by nlinarith [hu.2, hu'.1, hA]⟩) h'
        simp only [hA] at this
        exact Prod.ext rfl (by simpa [hδ.ne'] using this)
      injOn_coupon := fun p => p.1.elim0
      loop_ne_edge := fun i => i.elim0
      loop_notMem_coupon := fun i => i.elim0
      edge_notMem_coupon := fun _ _ _ c => c.elim0
      end_notMem_coupon := fun _ _ _ _ c => c.elim0
      attached := fun _ _ c => c.elim0 }
  have hhalf : A (1 / 2) = t₀ := by simp only [hA]; ring
  have hclosed : IsClosed (T.image \ T.curve e '' Ioo (t₀ - δ) (t₀ + δ)) :=
    T.isClosed_image_diff (fun t ht' => (hδD t (abs_le.2 ⟨by linarith [ht'.1],
      by linarith [ht'.2]⟩)).1) (by linarith)
  have hU : ι ⁻¹' (T.image \ T.curve e '' Ioo (t₀ - δ) (t₀ + δ))ᶜ ∈
      𝓝 (T'.curve (.inr 0) (1 / 2)) := by
    refine (hclosed.isOpen_compl.preimage he.continuous).mem_nhds fun h => h.2 ?_
    refine ⟨A (1 / 2), by rw [hhalf]; constructor <;> linarith, ?_⟩
    show _ = ι (J (T.curve e (A (1 / 2))))
    rw [hιJ _ (hAD _ ⟨by norm_num, by norm_num⟩).2]
  obtain ⟨φ, σ, hloc, hinj, hor, hrange, himg, hσm, hσc, hσ1, hσ⟩ :=
    T'.exists_strandBox o (e := .inr 0) (t₀ := 1 / 2)
      (show (1 / 2 : ℝ) ∈ interior (Icc (0 : ℝ) 1) by rw [interior_Icc]; norm_num) hU
  have hσI : ∀ z, σ z ∈ Icc (0 : ℝ) 1 := fun z => interior_subset (hσ z).1
  refine ⟨φ, fun z => A (σ z), hloc, hinj, hor, fun x => ⟨fun hx => ?_, fun hx => ?_⟩,
    fun z z' h => by simp only [hA]; nlinarith [hσm h], hAs.continuous.comp hσc,
    by show A (σ 1) = t₀; rw [hσ1, hhalf], fun z => ?_⟩
  · refine (himg x).1 (.inl (mem_iUnion.2 ⟨.inr 0, ?_⟩))
    obtain ⟨u, hu, hue⟩ := not_not.1 fun h => hrange (mem_range_self x) ⟨hx, h⟩
    refine ⟨(u - (t₀ - δ)) / (2 * δ), ⟨div_nonneg (by linarith [hu.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hu.2])⟩, ?_⟩
    show J (T.curve e (A ((u - (t₀ - δ)) / (2 * δ)))) = φ x
    rw [show A ((u - (t₀ - δ)) / (2 * δ)) = u by simp only [hA]; field_simp; ring, hue, hJι]
  · obtain hmem | hmem := (himg x).2 hx
    · obtain ⟨k, u, hu, huk⟩ := mem_iUnion.1 hmem
      rcases k with k | k
      · exact k.elim0
      refine .inl (mem_iUnion.2 ⟨e, A u, interior_subset (hAD u hu).1, ?_⟩)
      rw [← huk]
      exact (hιJ _ (hAD u hu).2).symm
    · exact (mem_iUnion.1 hmem).elim fun c => c.elim0
  obtain ⟨-, hval, hband, a, ha, hv⟩ := hσ z
  have hm := hAD (σ z) (hσI z)
  have hφc : MDifferentiableAt (𝓡 3) (𝓡 3) φ !₂[1, 0, z] :=
    (hloc _).contMDiffAt.mdifferentiableAt (by simp)
  have hch : ∀ w, differential (𝓡 3) I (ι ∘ φ) !₂[1, 0, z] w =
      differential (𝓡 3) I ι (J (T.curve e (A (σ z))))
        (differential (𝓡 3) (𝓡 3) φ !₂[1, 0, z] w) := fun w => by
    rw [differential, mfderiv_comp _ (hι.mdifferentiable (by simp) _) hφc, hval]
    rfl
  refine ⟨hm.1, ?_, ?_, a / (2 * δ), div_pos ha (by linarith), ?_⟩
  · rw [hval]
    exact hιJ _ hm.2
  · rw [hch, hband]
    exact hback _ hm.2 _
  · have hv' : (2 * δ) • differential I (𝓡 3) J (T.curve e (A (σ z))) (T.velocity e (A (σ z))) =
        a • differential (𝓡 3) (𝓡 3) φ !₂[1, 0, z] !₂[0, 0, 1] := (hvel _ (hσI z)).symm.trans hv
    rw [hch, div_eq_inv_mul, mul_smul, ← map_smul _ a, ← hv', map_smul, hback _ hm.2,
      inv_smul_smul₀ (by positivity)]

/-- A strand with an inner point in the interior has a meridian. -/
theorem exists_isMeridianLoop_of_mem_interior [FiniteDimensional ℝ E] {F : Type}
    [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F] (L : E ≃L[ℝ] E3)
    (o : ManifoldOrientation I F) (T : EmbeddedRibbonGraph κ Coupon I F) {e : T.Strand} {t₀ : ℝ}
    (ht : t₀ ∈ interior (T.domain e)) (hint : T.curve e t₀ ∈ I.interior F) :
    ∃ γ : C(Circle, ↥T.imageᶜ), IsMeridianLoop o T.image (T.curve e) (T.domain e) γ := by
  have : IsManifold I 1 F := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨X, _, _, _, _, o₀, ι, hι, he, hr, hιo⟩ := exists_interiorModel_of_equiv L o
  obtain ⟨φ, s, hl, hi, ho, hK, hs, hsc, -, ha⟩ :=
    T.exists_strandBox_preimage hι he o₀ ht (hr.symm ▸ hint)
  set v : E3 := !₂[1, 0, 1]
  let shift : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toEquiv := Equiv.addRight v
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  have hshift : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      fun x : E3 => x + v := fun y => by
    show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv,
      (show HasFDerivAt (fun x : E3 => x + v) (ContinuousLinearMap.id ℝ E3) y from
        (hasFDerivAt_id y).add_const v).fderiv]
    show 0 < LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3)
    simp
  set ψ : E3 → F := (ι ∘ φ) ∘ fun x => x + v
  have hψK : ∀ x, ψ x ∈ T.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => (hK _).trans (by simp [v])
  have hψc : Continuous ψ := ((hι.contMDiff.continuous).comp
    (continuous_iff_continuousAt.2 fun x => (hl x).contMDiffAt.continuousAt)).comp
      (continuous_id.add continuous_const)
  refine ⟨⟨fun w => ⟨ψ !₂[(w : ℂ).re, (w : ℂ).im, 0], fun h => ?_⟩, ?_⟩, ψ, fun x =>
    ((shift.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := X) (hl _)).comp (K := I) (P := F) (hι _),
    (he.injective.comp hi).comp fun x y e => add_right_cancel e, ?_, hψK,
    ⟨fun z => s (z + 1), hs.comp fun z z' h => by linarith,
      hsc.comp (continuous_id.add continuous_const), fun z => ⟨interior_subset (ha _).1, ?_⟩⟩,
    fun w => rfl⟩
  · have h' := (hψK _).1 h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h'
    have := w.coe_ne_zero
    exact this (Complex.ext (by simpa using h'.1) (by simpa using h'.2))
  · exact (hψc.comp (by fun_prop)).subtype_mk _
  · exact (hιo.comp ho (hι.contMDiff.mdifferentiable (by simp))
      fun x => (hl x).mdifferentiableAt (by simp)).comp hshift
        ((hι.contMDiff.comp fun x => (hl x).contMDiffAt).mdifferentiable (by simp))
        (shift.mdifferentiable (by simp))
  · refine Eq.trans ?_ (ha (z + 1)).2.1
    show (ι ∘ φ) _ = ι (φ _)
    refine congrArg (ι ∘ φ) ?_
    ext k; fin_cases k <;> simp [v]

end EmbeddedRibbonGraph

end Canon

end
