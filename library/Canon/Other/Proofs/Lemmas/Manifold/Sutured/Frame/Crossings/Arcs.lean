import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Local
import Canon.Other.Proofs.Lemmas.Topology.ComponentsPartition
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldBoundary

/-!
# The arcs of a sheet on a disc of a frame

A sheet transversal to a disc of a frame meets it in finitely many arcs and circles with the ends
of the arcs on the rim. So, without circles, the points on the rim are twice as many as the arcs.

## Main results

* `Canon.Sutured.Frame.oneManifoldBoundary`
* `Canon.Sutured.Frame.finite_arcs`
* `Canon.Sutured.Frame.ncard_inter_rim`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A segment that fills a set near one of its points is a parametrisation with open image. -/
private theorem exists_param {X : Type*} [TopologicalSpace X] {e : OpenPartialHomeomorph N X}
    {Z : Set N} {a b : ℝ} (hab : a ≤ b) {line : ℝ → X} (hc : Continuous line)
    (hinj : Injective line) {T T' : Set X} {S I : Set ℝ} (hT'o : IsOpen T') (hT'T : T' ⊆ T)
    (hTe : T ⊆ e.target) (hline : ∀ t ∈ Icc a b, line t ∈ T) (hS : Icc a b ⊆ S)
    (hiff : ∀ w ∈ T, e.symm w ∈ Z ↔ w ∈ line '' S) (hI : I ⊆ Icc a b)
    (hT' : ∀ t ∈ S, line t ∈ T' ↔ t ∈ I) :
    ∃ g : ℝ → Z, ContinuousOn g (Icc a b) ∧ InjOn g (Icc a b) ∧ IsOpen (g '' I) ∧
      ∀ t ∈ Icc a b, (g t : N) = e.symm (line t) := by
  have hcl : ∀ t, (projIcc a b hab t : ℝ) ∈ Icc a b := fun t => (projIcc a b hab t).2
  let g : ℝ → Z := fun t => ⟨e.symm (line (projIcc a b hab t)),
    (hiff _ (hline _ (hcl t))).2 ⟨_, hS (hcl t), rfl⟩⟩
  have hg : ∀ t ∈ Icc a b, (g t : N) = e.symm (line t) := fun t ht => by
    simp only [g, projIcc_of_mem hab ht]
  refine ⟨g, ?_, fun s hs t ht h => ?_, ?_, hg⟩
  · refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact e.continuousOn_symm.comp_continuous
      (hc.comp (continuous_subtype_val.comp continuous_projIcc)) fun t => hTe (hline _ (hcl t))
  · have h' := congrArg Subtype.val h
    rw [hg s hs, hg t ht] at h'
    exact hinj (e.symm.injOn (hTe (hline s hs)) (hTe (hline t ht)) h')
  · rw [show g '' I = Subtype.val ⁻¹' (e.source ∩ e ⁻¹' T') from ?_]
    · exact (e.continuousOn.isOpen_inter_preimage e.open_source hT'o).preimage
        continuous_subtype_val
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      have htT := hTe (hline t (hI ht))
      rw [mem_preimage, hg t (hI ht), mem_inter_iff, mem_preimage, e.right_inv htT]
      exact ⟨e.map_target htT, (hT' t (hS (hI ht))).2 ht⟩
    · rintro ⟨hzs, hzT⟩
      obtain ⟨t, ht, htz⟩ := (hiff _ (hT'T hzT)).1 (by rw [e.left_inv hzs]; exact z.2)
      have htI : t ∈ I := (hT' t ht).1 (htz.symm ▸ hzT)
      exact ⟨t, htI, Subtype.ext (by rw [hg t (hI htI), htz, e.left_inv hzs])⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {O : Set N} {P : Piece N} (F : Frame O P) {φ : N → ℂ} {D : Set N}
  (hφ : P.IsSheet φ) (hD : D ∈ F.discs)
  (hcores : ∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x ≠ 1)
  (htr : ∀ x ∈ D, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
    (fun y => ((φ y).im, (F.disc y).im)) x))
  (hedge : ∀ x ∈ D, P.height x = 0 → φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
    (fun y => (P.height y, (φ y).im, (F.disc y).im)) x))

omit [T2Space N] in
include hφ hD hcores in
/-- Near a point of the sheet on a disc both are read by the two imaginary parts. -/
private theorem eventually_mem_iff_sheet {p : N} (hp : p ∈ D ∩ φ ⁻¹' {1}) :
    ∀ᶠ y in 𝓝 p, y ∈ D ∩ φ ⁻¹' {1} ↔
      0 ≤ P.height y ∧ (φ y).im = 0 ∧ (F.disc y).im = 0 := by
  have hre : ∀ᶠ y in 𝓝 p, 0 < (φ y).re :=
    continuousAt_const.eventually_lt
      (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt
      (by simp [show φ p = 1 from hp.2])
  filter_upwards [hre, F.eventually_mem_iff_of_core_neg hD hp.1
    fun i => F.core_neg_of_eq_one hD hp.1 hp.2 hcores i] with y hy hyD
  simp only [mem_inter_iff, hyD, mem_preimage, mem_singleton_iff]
  exact ⟨fun ⟨⟨h0, hd⟩, h1⟩ => ⟨h0, by simp [h1], hd⟩,
    fun ⟨h0, hv, hd⟩ => ⟨⟨h0, hd⟩, hφ.eq_one_of_im_eq_zero h0 hv hy.le⟩⟩

include hφ hD hcores htr hedge

omit [T2Space N] in
/-- The sheet on a disc is a one-manifold whose ends are on the rim. -/
theorem oneManifoldBoundary :
    Canon.OneManifoldBoundary fun z : ↥(D ∩ φ ⁻¹' {1}) => P.height z where
  continuous := P.isCompactSide.contMDiff.continuous.comp continuous_subtype_val
  nonneg z := (F.subset_discSet hD z.2.1).1.1
  arc := by
    rintro ⟨p, hp⟩ (h0 : 0 < P.height p)
    have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => ((φ y).im, (F.disc y).im) :=
      hφ.contMDiff_im.prodMk_space (Complex.imCLM.contMDiff.comp F.contMDiff)
    obtain ⟨e, hpe, he⟩ := exists_submersionChart hG (htr p hp.1 hp.2) (k := 1) (by simp)
    have hdp : (F.disc p).im = 0 := by
      simp [show F.disc p = 1 from (F.subset_discSet hD hp.1).2]
    have hep : e p = ((0, 0), (e p).2) := Prod.ext (by
      rw [he p hpe, show φ p = 1 from hp.2, hdp]; rfl) rfl
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      (e.open_target.mem_nhds (e.map_source hpe))
      ((e.continuousAt_symm (e.map_source hpe)).preimage_mem_nhds (by
        rw [e.left_inv hpe]
        exact (F.eventually_mem_iff_sheet hφ hD hcores hp).and
          ((continuousAt_const (y := (0 : ℝ))).eventually_lt
            P.isCompactSide.contMDiff.continuous.continuousAt h0))))
    let line : ℝ → (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) := fun t =>
      ((0, 0), (e p).2 + (R / 2 * t) • EuclideanSpace.single 0 (1 : ℝ))
    have hnorm : ∀ t, dist (line t) (e p) = R / 2 * |t| := fun t => by
      rw [hep, Prod.dist_eq, dist_self, dist_eq_norm (a := (line t).2), add_sub_cancel_left,
        norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (half_pos hR), max_eq_right (by positivity)]
    have hinj : Injective line := fun s t h => by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0)
        (add_left_cancel (congrArg Prod.snd h))
      simp only [PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one] at this
      exact mul_left_cancel₀ (half_pos hR).ne' this
    have hsurj : ∀ w : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1), w.1 = (0, 0) →
        ∃ t, line t = w := fun w hw => by
      refine ⟨(w.2 - (e p).2) 0 / (R / 2), Prod.ext hw.symm ?_⟩
      ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [line, mul_div_cancel₀ _ (half_pos hR).ne']
    have hiff : ∀ w ∈ ball (e p) R, e.symm w ∈ D ∩ φ ⁻¹' {1} ↔ w ∈ line '' univ := by
      intro w hw
      have h := he _ (e.map_target (hball hw).1)
      rw [e.right_inv (hball hw).1] at h
      obtain ⟨hZ, hpos⟩ := (hball hw).2
      rw [hZ]
      exact ⟨fun ⟨_, hv, hd⟩ =>
          (hsurj w (h.trans (Prod.ext hv hd))).imp fun t ht => ⟨mem_univ t, ht⟩,
        fun ⟨t, _, ht⟩ => ⟨hpos.le, by
          subst ht
          exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩⟩
    obtain ⟨g, hgc, hgi, hgo, hg⟩ := exists_param (e := e) (Z := D ∩ φ ⁻¹' {1})
      (show (-1 : ℝ) ≤ 1 by norm_num) (by fun_prop : Continuous line) hinj (T := ball (e p) R)
      (T' := ball (e p) (R / 2)) (S := univ) (I := Ioo (-1) 1) isOpen_ball
      (ball_subset_ball (by linarith)) (fun w hw => (hball hw).1)
      (fun t ht => by
        rw [mem_ball, hnorm]
        nlinarith [abs_le.2 ⟨ht.1, ht.2⟩])
      (subset_univ _) hiff Ioo_subset_Icc_self
      (fun t _ => by
        rw [mem_ball, hnorm, mul_lt_iff_lt_one_right (half_pos hR), abs_lt]
        rfl)
    refine ⟨g, hgc, hgi, Subtype.ext ?_, hgo, fun t ht => ?_⟩
    · rw [hg 0 ⟨by norm_num, zero_le_one⟩, show line 0 = e p from ?_, e.left_inv hpe]
      rw [hep]
      simp [line]
    · show 0 < P.height (g t : N)
      rw [hg t (Ioo_subset_Icc_self ht)]
      refine (hball ?_).2.2
      rw [mem_ball, hnorm]
      nlinarith [abs_lt.2 ⟨ht.1, ht.2⟩]
  halfArc := by
    rintro ⟨p, hp⟩ (h0 : P.height p = 0)
    have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        fun y => (P.height y, (φ y).im, (F.disc y).im) :=
      P.isCompactSide.contMDiff.prodMk_space
        (hφ.contMDiff_im.prodMk_space (Complex.imCLM.contMDiff.comp F.contMDiff))
    obtain ⟨e, hpe, he⟩ := exists_submersionChart hG (hedge p hp.1 h0 hp.2) (k := 0) (by simp)
    have hep : e p = ((0, 0, 0), 0) := Prod.ext (by
      rw [he p hpe, h0, show φ p = 1 from hp.2,
        show F.disc p = 1 from (F.subset_discSet hD hp.1).2]
      rfl) (Subsingleton.elim _ _)
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      (e.open_target.mem_nhds (e.map_source hpe))
      ((e.continuousAt_symm (e.map_source hpe)).preimage_mem_nhds (by
        rw [e.left_inv hpe]
        exact F.eventually_mem_iff_sheet hφ hD hcores hp)))
    let line : ℝ → (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 0) := fun t => ((R / 2 * t, 0, 0), 0)
    have hnorm : ∀ t, dist (line t) (e p) = R / 2 * |t| := fun t => by
      simp [hep, line, Prod.dist_eq, abs_of_pos hR]
      positivity
    have hinj : Injective line := fun s t h =>
      mul_left_cancel₀ (half_pos hR).ne' (congrArg (fun w => w.1.1) h)
    have hiff : ∀ w ∈ ball (e p) R, e.symm w ∈ D ∩ φ ⁻¹' {1} ↔ w ∈ line '' Ici 0 := by
      intro w hw
      have h := he _ (e.map_target (hball hw).1)
      rw [e.right_inv (hball hw).1] at h
      have hZ : e.symm w ∈ D ∩ φ ⁻¹' {1} ↔ 0 ≤ P.height (e.symm w) ∧ (φ (e.symm w)).im = 0 ∧
          (F.disc (e.symm w)).im = 0 := (hball hw).2
      rw [hZ]
      constructor
      · rintro ⟨hh, hv, hd⟩
        refine ⟨w.1.1 / (R / 2), ?_, Prod.ext ?_ (Subsingleton.elim _ _)⟩
        · rw [h]
          exact div_nonneg hh (half_pos hR).le
        · rw [h]
          simp [line, hv, hd, mul_div_cancel₀ _ (half_pos hR).ne']
      · rintro ⟨t, ht, rfl⟩
        simp only [line, Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨h1 ▸ mul_nonneg (half_pos hR).le ht, h2.symm, h3.symm⟩
    obtain ⟨g, hgc, hgi, hgo, hg⟩ := exists_param (e := e) (Z := D ∩ φ ⁻¹' {1})
      zero_le_one (by fun_prop : Continuous line) hinj (T := ball (e p) R)
      (T' := ball (e p) (R / 2)) (S := Ici 0) (I := Ico 0 1) isOpen_ball
      (ball_subset_ball (by linarith)) (fun w hw => (hball hw).1)
      (fun t ht => by
        rw [mem_ball, hnorm, abs_of_nonneg ht.1]
        nlinarith [ht.2])
      Icc_subset_Ici_self hiff Ico_subset_Icc_self
      (fun t ht => by
        rw [mem_ball, hnorm, mul_lt_iff_lt_one_right (half_pos hR), abs_of_nonneg ht]
        exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩)
    refine ⟨g, hgc, hgi, Subtype.ext ?_, hgo, fun t ht => ?_⟩
    · rw [hg 0 ⟨le_rfl, zero_le_one⟩, show line 0 = e p from ?_, e.left_inv hpe]
      simp [line, hep]
    · have hm : line t ∈ ball (e p) R := by
        rw [mem_ball, hnorm, abs_of_pos ht.1]
        nlinarith [ht.2]
      have h := he _ (e.map_target (hball hm).1)
      rw [e.right_inv (hball hm).1] at h
      show 0 < P.height (g t : N)
      have hh : R / 2 * t = P.height (e.symm (line t)) := congrArg Prod.fst h
      rw [hg t (Ioc_subset_Icc_self ht), ← hh]
      exact mul_pos (half_pos hR) ht.1

/-- The sheet meets a disc in finitely many components. -/
theorem finite_arcs :
    (connectedComponentIn (D ∩ φ ⁻¹' {1}) '' (D ∩ φ ⁻¹' {1})).Finite := by
  have : CompactSpace ↥(D ∩ φ ⁻¹' {1}) := isCompact_iff_compactSpace.1
    ((F.isCompact_of_mem_discs hD).inter_right
      (isClosed_singleton.preimage hφ.contMDiff.continuous))
  refine (((oneManifoldBoundary F hφ hD hcores htr hedge).finite_components).image
    (fun s => Subtype.val '' s)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, mem_range_self ⟨x, hx⟩, (connectedComponentIn_eq_image hx).symm⟩

/-- An arc of the sheet on a disc has two points on the rim. -/
theorem ncard_arc_inter_rim {x : N} (hx : x ∈ D ∩ φ ⁻¹' {1})
    (harc : (connectedComponentIn (D ∩ φ ⁻¹' {1}) x ∩ P.edge).Nonempty) :
    (connectedComponentIn (D ∩ φ ⁻¹' {1}) x ∩ (D ∩ P.rim φ)).ncard = 2 := by
  have : CompactSpace ↥(D ∩ φ ⁻¹' {1}) := isCompact_iff_compactSpace.1
    ((F.isCompact_of_mem_discs hD).inter_right
      (isClosed_singleton.preimage hφ.contMDiff.continuous))
  have hM := oneManifoldBoundary F hφ hD hcores htr hedge
  obtain ⟨y, hyC, hy0⟩ := harc
  rw [connectedComponentIn_eq_image hx] at hyC ⊢
  obtain ⟨y, hyC, rfl⟩ := hyC
  rcases hM.arc_or_circle ⟨x, hx⟩ with ⟨E, hE⟩ | ⟨-, hpos⟩
  swap
  · exact absurd hy0 (hpos y hyC).ne'
  let end' : Icc (0 : ℝ) 1 → N := fun t => (E t).1.1
  have hinj : Injective end' :=
    Subtype.val_injective.comp (Subtype.val_injective.comp E.injective)
  rw [show Subtype.val '' connectedComponent (⟨x, hx⟩ : ↥(D ∩ φ ⁻¹' {1})) ∩ (D ∩ P.rim φ) =
      end' '' {⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩} from ?_]
  · rw [hinj.injOn.ncard_image, ncard_pair (fun h => zero_ne_one (congrArg Subtype.val h))]
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, -, hz0, -⟩
    obtain ⟨t, ht⟩ := E.surjective ⟨w, hw⟩
    refine ⟨t, ?_, congrArg (fun u => u.1.1) ht⟩
    rcases (hE t).1 (by rw [ht]; exact hz0) with h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨(E t).1, (E t).2, rfl⟩, (E t).1.2.1, (hE t).2 ?_, (E t).1.2.2⟩
    rcases ht with rfl | rfl
    exacts [.inl rfl, .inr rfl]

/-- An arc of the sheet from the edge is locally connected. -/
theorem exists_preconnected_nhd_arc {x w : N} (hx : x ∈ D ∩ φ ⁻¹' {1})
    (harc : (connectedComponentIn (D ∩ φ ⁻¹' {1}) x ∩ P.edge).Nonempty)
    (hw : w ∈ connectedComponentIn (D ∩ φ ⁻¹' {1}) x) {U : Set N} (hU : U ∈ 𝓝 w) :
    ∃ C, IsPreconnected C ∧ w ∈ C ∧ C ⊆ connectedComponentIn (D ∩ φ ⁻¹' {1}) x ∩ U ∧
      ∀ᶠ y in 𝓝 w, y ∈ connectedComponentIn (D ∩ φ ⁻¹' {1}) x → y ∈ C := by
  have : CompactSpace ↥(D ∩ φ ⁻¹' {1}) := isCompact_iff_compactSpace.1
    ((F.isCompact_of_mem_discs hD).inter_right
      (isClosed_singleton.preimage hφ.contMDiff.continuous))
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨y, hyC, hy0⟩ := harc
  rw [connectedComponentIn_eq_image hx] at hyC hw ⊢
  obtain ⟨y, hyC, rfl⟩ := hyC
  rcases (oneManifoldBoundary F hφ hD hcores htr hedge).arc_or_circle ⟨x, hx⟩ with ⟨E, -⟩ | ⟨-, hp⟩
  swap
  · exact absurd hy0 (hp y hyC).ne'
  obtain ⟨w, hwC, rfl⟩ := hw
  let param : Icc (0 : ℝ) 1 → N := fun t => (E t).1.1
  have hemb : IsEmbedding param :=
    IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp E.isEmbedding)
  obtain ⟨t, ht⟩ := E.surjective ⟨w, hwC⟩
  have htw : param t = w.1 := congrArg (fun u => u.1.1) ht
  have hrange : range param =
      Subtype.val '' connectedComponent (⟨x, hx⟩ : ↥(D ∩ φ ⁻¹' {1})) := by
    refine Subset.antisymm (range_subset_iff.2 fun s => ⟨_, (E s).2, rfl⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (E.surjective ⟨u, hu⟩).imp fun s hs => congrArg (fun u => u.1.1) hs
  have hnhd : param ⁻¹' U ∈ 𝓝 t := hemb.continuous.continuousAt.preimage_mem_nhds (htw ▸ hU)
  refine ⟨param '' connectedComponentIn (param ⁻¹' U) t,
    isPreconnected_connectedComponentIn.image _ hemb.continuous.continuousOn,
    ⟨t, mem_connectedComponentIn (mem_of_mem_nhds hnhd), htw⟩, ?_, eventually_nhdsWithin_iff.1 ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨hrange ▸ mem_range_self s, connectedComponentIn_subset (param ⁻¹' U) t hs⟩
  · rw [← hrange, ← htw, ← hemb.map_nhds_eq]
    exact image_mem_map (connectedComponentIn_mem_nhds hnhd)

/-- Without circles the points on the rim are twice as many as the arcs. -/
theorem ncard_inter_rim
    (harcs : ∀ x ∈ D ∩ φ ⁻¹' {1},
      (connectedComponentIn (D ∩ φ ⁻¹' {1}) x ∩ P.edge).Nonempty)
    (hfin : (D ∩ P.rim φ).Finite) :
    (D ∩ P.rim φ).ncard =
      2 * (connectedComponentIn (D ∩ φ ⁻¹' {1}) '' (D ∩ φ ⁻¹' {1})).ncard := by
  classical
  have harcfin := finite_arcs F hφ hD hcores htr hedge
  rw [← finsum_ncard_connectedComponentIn_inter harcfin hfin fun x hx => ⟨hx.1, hx.2.2⟩,
    finsum_mem_eq_finite_toFinset_sum _ harcfin, ncard_eq_toFinset_card _ harcfin,
    mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨x, hx, rfl⟩ := harcfin.mem_toFinset.1 hC
  exact ncard_arc_inter_rim F hφ hD hcores htr hedge hx (harcs x hx)

end Canon.Sutured.Frame

end
