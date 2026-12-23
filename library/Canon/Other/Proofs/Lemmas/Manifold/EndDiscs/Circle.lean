import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelCircles
import Canon.Other.Proofs.Lemmas.Topology.Plane.EnclosingCurve
import Canon.Other.Proofs.Skein.Curves

/-!
# Smooth circles round the ends of a surface

An end of a surface is given by a topological coordinate on a punctured plane in which small
punctured discs are closed in the surface. Some smooth simple closed curve cuts the end off: in the
coordinate it bounds a disc round the puncture.

## Main results

* `exists_endCircle`: the curve.
-/

noncomputable section

open Set Metric Function Filter Bornology
open scoped Manifold ContDiff Topology

namespace Canon

/-- A coordinate at an end: an open embedding of the punctured plane in which every closed
punctured disc is closed in the space. -/
structure IsEndCoordinate {F : Type*} [TopologicalSpace F] (q : {z : ℂ // z ≠ 0} → F) : Prop where
  isOpenEmbedding : Topology.IsOpenEmbedding q
  isClosed_image : ∀ R : ℝ, IsClosed (q '' {z | ‖(z : ℂ)‖ ≤ R})

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [SecondCountableTopology F]

/-- The circles of a compact regular level are simple closed curves. -/
theorem exists_levelCurves (o : ManifoldOrientation (𝓡 2) F) {f : F → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ} (hc : IsCompact (f ⁻¹' {c}))
    (hreg : ∀ x, f x = c → ¬ IsCriticalPoint (𝓡 2) f x) :
    ∃ (n : ℕ) (γ : Fin n → SimpleClosedCurve (𝓡 2) F),
      Pairwise (Disjoint on fun i ↦ (γ i).range) ∧ f ⁻¹' {c} = ⋃ i, (γ i).range := by
  have : LocallyCompactSpace F := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) F
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨n, j, hj, hinj, hjc, hsurj, hor⟩ := TQFT.exists_levelCircles finrank_euclideanSpace_fin
    o hf hc (fun x _ ↦ BoundarylessManifold.isInteriorPoint) hreg
  have hmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ ↦ 2 * Real.pi * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hexp : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t : ℝ ↦ j i (Circle.exp t) := fun i ↦
    (hj i).comp contMDiff_circleExp
  let γ : Fin n → SimpleClosedCurve (𝓡 2) F := fun i ↦
    { toFun := fun t ↦ j i (Circle.exp (2 * Real.pi * t))
      contMDiff_toFun := (hexp i).comp hmul
      periodic := fun t ↦ by
        show j i (Circle.exp (2 * Real.pi * (t + 1))) = _
        rw [mul_add, mul_one, Circle.exp_add_two_pi]
      injective_mod := fun s t h ↦ by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd (hinj (a₁ := (i, _))
          (a₂ := (i, _)) h))
        exact ⟨-m, by push_cast; nlinarith [hm]⟩
      immersion := fun t h0 ↦ by
        set s := 2 * Real.pi * t
        have hd : differential 𝓘(ℝ, ℝ) (𝓡 2) (fun u ↦ j i (Circle.exp u)) s 1 = 0 := by
          have hc := differential_comp (g := fun u ↦ j i (Circle.exp u))
            (f := fun u : ℝ ↦ 2 * Real.pi * u) (x := t) ((hexp i).mdifferentiable (by simp) s)
            (hmul.mdifferentiable (by simp) t) (I := 𝓘(ℝ, ℝ)) (K := 𝓡 2)
          have h1 : differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ 2 * Real.pi * u) t 1 =
              2 * Real.pi := by
            have hd : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u) (2 * Real.pi * 1) t :=
              (hasDerivAt_id t).const_mul _
            show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ 2 * Real.pi * u) t 1 = _
            rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
            exact ((one_smul ℝ _).trans (mul_one _) :
              (1 : ℝ) • (2 * Real.pi * 1) = 2 * Real.pi)
          have h2 : differential 𝓘(ℝ, ℝ) (𝓡 2) (fun u ↦ j i (Circle.exp u)) s
              (differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ 2 * Real.pi * u) t 1) = 0 :=
            (DFunLike.congr_fun hc 1).symm.trans h0
          rw [h1, show (2 * Real.pi : ℝ) = (2 * Real.pi) • (1 : ℝ) by simp, map_smul] at h2
          exact (smul_eq_zero.1 h2).resolve_left hπ.ne'
        obtain ⟨u, hu⟩ : ∃ u, 0 < differential (𝓡 2) 𝓘(ℝ, ℝ) f (j i (Circle.exp s)) u := by
          obtain ⟨u, hu⟩ := LinearMap.surjective_iff_ne_zero.2
            (fun h ↦ hreg _ (hjc i _) ⟨hf.mdifferentiable (by simp) _,
              ContinuousLinearMap.coe_injective h⟩) (1 : ℝ)
          exact ⟨u, by erw [hu]; exact one_pos⟩
        have := (hor i s u hu).bijective.1
        rw [hd] at this
        have h10 := @this (1, 0) 0 (by simp)
        simp at h10 }
  have hrange : ∀ i, (γ i).range = range (j i) := fun i ↦
    (Circle.exp_surjective.comp fun y ↦ ⟨y / (2 * Real.pi), mul_div_cancel₀ y hπ.ne'⟩).range_comp
      (j i)
  refine ⟨n, γ, fun i i' hne ↦ ?_, ?_⟩
  · simp only [onFun, hrange, disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', hz⟩
    exact hne (congrArg Prod.fst (hinj (a₁ := (i', z')) (a₂ := (i, z)) hz)).symm
  · ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, hrange, mem_range]
    exact ⟨hsurj x, by rintro ⟨i, z, rfl⟩; exact hjc i z⟩

/-- An end is cut off by a smooth simple closed curve, which in the coordinate bounds a disc
round the puncture. -/
theorem exists_endCircle (o : ManifoldOrientation (𝓡 2) F) {q : {z : ℂ // z ≠ 0} → F}
    (hq : IsEndCoordinate q) :
    ∃ (γ : SimpleClosedCurve (𝓡 2) F) (G : ℂ → ℂ), ContinuousOn G (closedBall 0 1) ∧
      InjOn G (closedBall 0 1) ∧ G 0 = 0 ∧ IsOpen (G '' ball 0 1) ∧
      q '' (Subtype.val ⁻¹' (G '' sphere 0 1)) = γ.range := by
  have : LocallyCompactSpace F := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) F
  have hqi := hq.isOpenEmbedding.injective
  set s : Set F := (q '' {z | ‖(z : ℂ)‖ < 2})ᶜ
  set u : Set F := (q '' {z | ‖(z : ℂ)‖ ≤ 1})ᶜ
  have hs : IsClosed s := (hq.isOpenEmbedding.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  have hsu : s ⊆ interior u := by
    rw [(hq.isClosed_image 1).isOpen_compl.interior_eq]
    exact compl_subset_compl.2 (image_mono fun z (hz : ‖(z : ℂ)‖ ≤ 1) ↦
      show ‖(z : ℂ)‖ < 2 by linarith)
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (𝓡 2) hs hsu
  obtain ⟨c, hc, hreg⟩ := exists_regularValue f.contMDiff
  have hout : ∀ z : {z : ℂ // z ≠ 0}, 2 ≤ ‖(z : ℂ)‖ → f (q z) = 1 := fun z hz ↦
    hf1.self_of_nhdsSet _ fun ⟨w, hw, hwz⟩ ↦ hz.not_gt (hqi hwz ▸ hw)
  have hin : ∀ z : {z : ℂ // z ≠ 0}, ‖(z : ℂ)‖ ≤ 1 → f (q z) = 0 := fun z hz ↦
    hf0 _ fun h ↦ h ⟨z, hz, rfl⟩
  set R : Set {z : ℂ // z ≠ 0} := {z | 1 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 2}
  have hR : IsCompact R := by
    refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
    have hR' : (Subtype.val : {z : ℂ // z ≠ 0} → ℂ) '' R = {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} :=
      Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz) fun z hz ↦
        ⟨⟨z, fun h ↦ by simp [h] at hz; linarith [hz]⟩, hz, rfl⟩
    erw [hR']
    refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset ((isClosed_le continuous_const
      continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun z hz ↦ ?_
    simpa using hz.2
  have hlevel : f ⁻¹' {c} ⊆ q '' R := by
    intro x (hx : f x = c)
    obtain ⟨z, hz, rfl⟩ : x ∈ q '' {z | ‖(z : ℂ)‖ < 2} := by
      by_contra h
      exact hc.2.ne (hx.symm.trans (hf1.self_of_nhdsSet x h))
    refine ⟨z, ⟨?_, le_of_lt hz⟩, rfl⟩
    by_contra h
    exact hc.1.ne ((hin z (le_of_not_ge h)).symm.trans hx)
  have hcrit : ∀ x, f x = c → ¬ IsCriticalPoint (𝓡 2) f x := fun x hx h ↦ by
    obtain ⟨z, hxz, hd⟩ := hreg x hx
    exact hd (by simpa using (isCriticalPoint_iff_fderiv_extend_eq_zero
      (IsManifold.chart_mem_maximalAtlas z) hxz BoundarylessManifold.isInteriorPoint
      ((f.contMDiff x).of_le (WithTop.coe_le_coe.2 le_top))).1 h)
  obtain ⟨n, γ, hγd, hγU⟩ := exists_levelCurves o f.contMDiff
    ((hR.image hq.isOpenEmbedding.continuous).of_isClosed_subset
      (isClosed_singleton.preimage f.contMDiff.continuous) hlevel) hcrit
  have hγq : ∀ i, (γ i).range ⊆ q '' R := fun i ↦
    ((subset_iUnion (fun i ↦ (γ i).range) i).trans hγU.symm.subset).trans hlevel
  let K : Fin n → Set ℂ := fun i ↦ Subtype.val '' (q ⁻¹' (γ i).range)
  have hKq : ∀ i, q '' (Subtype.val ⁻¹' K i) = (γ i).range := fun i ↦ by
    rw [preimage_image_eq _ Subtype.val_injective, image_preimage_eq_of_subset]
    exact (hγq i).trans (image_subset_range _ _)
  -- the coordinate of a curve
  have hlift : ∀ i, ∃ κ : Circle → ℂ, Continuous κ ∧ Injective κ ∧ range κ = K i ∧
      ∀ w, κ w ≠ 0 := fun i ↦ by
    have hmem : ∀ w : Circle, γ i ((w : ℂ).arg / (2 * Real.pi)) ∈ range q := fun w ↦
      image_subset_range _ _ (hγq i (mem_range_self _))
    let ι := hq.isOpenEmbedding.isEmbedding.toHomeomorph
    let δ : Circle → F := fun w ↦ γ i ((w : ℂ).arg / (2 * Real.pi))
    have hper : ∀ t, δ (Circle.exp (2 * Real.pi * t)) = γ i t := fun t ↦ by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * t)))
      show γ i _ = γ i t
      rw [hm, show (2 * Real.pi * t + m * (2 * Real.pi)) / (2 * Real.pi) = t + m * 1 by
        field_simp]
      exact ((γ i).periodic.int_mul m) t
    have hδc : Continuous δ := by
      have hquot : Topology.IsQuotientMap fun t : ℝ ↦ Circle.exp (2 * Real.pi * t) :=
        (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).comp
          (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isQuotientMap
      rw [hquot.continuous_iff]
      exact ((γ i).contMDiff_toFun.continuous).congr fun t ↦ (hper t).symm
    have hδr : range δ = (γ i).range := by
      refine Subset.antisymm (range_subset_iff.2 fun w ↦ mem_range_self _) ?_
      rintro _ ⟨t, rfl⟩
      exact ⟨_, hper t⟩
    refine ⟨fun w ↦ (ι.symm ⟨δ w, hmem w⟩ : ℂ), continuous_subtype_val.comp
      (ι.symm.continuous.comp (hδc.subtype_mk _)), fun a b h ↦ ?_, ?_,
      fun w ↦ (ι.symm ⟨δ w, hmem w⟩).2⟩
    · have h' : δ a = δ b := congrArg Subtype.val (ι.symm.injective (Subtype.ext h))
      obtain ⟨m, hm⟩ := (γ i).injective_mod _ _ h'
      rw [← Circle.exp_arg a, ← Circle.exp_arg b, Circle.exp_eq_exp]
      refine ⟨-m, ?_⟩
      field_simp at hm
      push_cast
      linarith [hm]
    · ext z
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨_, ?_, rfl⟩
        rw [mem_preimage]
        rw [show q (ι.symm ⟨δ w, hmem w⟩) = δ w from congrArg Subtype.val
          (ι.apply_symm_apply ⟨δ w, hmem w⟩)]
        exact mem_range_self _
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨w, hw⟩ := hδr.ge hz
        refine ⟨w, congrArg Subtype.val (hqi ?_)⟩
        rw [show q (ι.symm ⟨δ w, hmem w⟩) = δ w from congrArg Subtype.val
          (ι.apply_symm_apply ⟨δ w, hmem w⟩)]
        exact hw
  choose κ hκc hκi hκr hκ0 using hlift
  have h0 : (0 : ℂ) ∉ ⋃ i, K i := by
    simp only [mem_iUnion, not_exists]
    rintro i ⟨z, -, hz⟩
    exact z.2 hz
  have hb : IsBounded (connectedComponentIn (⋃ i, K i)ᶜ 0) := by
    classical
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 3)).subset fun w hw ↦ ?_
    by_contra hw3
    rw [mem_closedBall_zero_iff, not_le] at hw3
    let g : ℂ → ℝ := fun z ↦ if h : z = 0 then 0 else f (q ⟨z, h⟩)
    have hg : Continuous g := continuous_iff_continuousAt.2 fun z ↦ by
      rcases eq_or_ne z 0 with rfl | hz
      · refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
        filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
        by_cases h : z = 0
        · simp [g, h]
        · simp [g, h, hin ⟨z, h⟩ (mem_closedBall_zero_iff.1 hz)]
      · refine (ContinuousOn.continuousAt ?_ (isOpen_ne.mem_nhds hz))
        rw [continuousOn_iff_continuous_domRestrict]
        refine (f.contMDiff.continuous.comp hq.isOpenEmbedding.continuous).congr fun z ↦ ?_
        simp [g, domRestrict, z.2]
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨z, hz, hgz⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn h0) hw hg.continuousOn (show c ∈ Icc (g 0) (g w) by
        simp only [g, dif_neg hw0, dif_pos]
        rw [hout ⟨w, hw0⟩ (by show 2 ≤ ‖w‖; linarith)]
        exact Ioo_subset_Icc_self hc)
    have hz0 : z ≠ 0 := fun h ↦ hc.1.ne (by simpa [g, h] using hgz)
    refine connectedComponentIn_subset _ _ hz ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hγU.subset (show f (q ⟨z, hz0⟩) = c by
      simpa [g, hz0] using hgz))
    exact mem_iUnion.2 ⟨i, ⟨z, hz0⟩, hi, rfl⟩
  obtain ⟨i, hi⟩ := exists_isBounded_connectedComponentIn (K := K)
    (fun i ↦ hκr i ▸ isCompact_range (hκc i))
    (fun i i' hne ↦ ((hγd hne).preimage q).image Subtype.val_injective.injOn
      (subset_univ _) (subset_univ _)) h0 hb
  obtain ⟨G, hGc, hGi, hGS, hGB, hG0⟩ := exists_jordan_disc_centred (hκc i) (hκi i)
    (fun ⟨w, hw⟩ ↦ hκ0 i w hw) (hκr i ▸ hi)
  exact ⟨γ i, G, hGc, hGi, hG0,
    hGB ▸ (isCompact_range (hκc i)).isClosed.isOpen_compl.connectedComponentIn,
    by rw [hGS, hκr, hKq]⟩

end Canon
