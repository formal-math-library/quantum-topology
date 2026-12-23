import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.SheetHalfDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs

/-!
# Clean ends carried along collars

A carrier moves an arc through points off the cores and keeps the sheet, the edge and the sutures.
Along it a disc of the sheet beside the edge and a bigon in the edge at the sheet go to others
whose upper arc is the moved one.

## Main definitions

* `Canon.Sutured.Frame.IsCarrier`

## Main results

* `Canon.Sutured.Frame.IsCarrier.exists_sheetDisc`
* `Canon.Sutured.Piece.IsSheet.exists_bigon_to_component`
* `Canon.Sutured.Frame.IsCarrier.exists_edgeBigon`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

/-- A motion `K` of the set `A` off the cores that keeps the sheet, the edge and the sutures. -/
structure Frame.IsCarrier (F : Frame O P) (φ : N → ℂ) (A : Set N) (K : N × ℝ → N) : Prop where
  continuousOn : ContinuousOn K (A ×ˢ Icc 0 1)
  injOn : InjOn K (A ×ˢ Icc 0 1)
  apply_zero : ∀ z ∈ A, K (z, 0) = z
  core_neg : ∀ z ∈ A, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, F.core i (K (z, u)) < 0
  sheet_iff : ∀ z ∈ A, ∀ u ∈ Icc (0 : ℝ) 1, φ (K (z, u)) = 1 ↔ φ z = 1
  pos : ∀ z ∈ A, 0 < P.height z → ∀ u ∈ Icc (0 : ℝ) 1, 0 < P.height (K (z, u))
  height_eq_zero : ∀ z ∈ A, P.height z = 0 → ∀ u ∈ Icc (0 : ℝ) 1, P.height (K (z, u)) = 0
  sign_ne_zero : ∀ z ∈ A, P.height z = 0 → P.sign z ≠ 0 →
    ∀ u ∈ Icc (0 : ℝ) 1, P.sign (K (z, u)) ≠ 0

/-- A carrier carries a part of its set. -/
theorem Frame.IsCarrier.mono {F : Frame O P} {φ : N → ℂ} {A B : Set N} {K : N × ℝ → N}
    (k : F.IsCarrier φ A K) (h : B ⊆ A) : F.IsCarrier φ B K :=
  ⟨k.continuousOn.mono (prod_mono h subset_rfl), k.injOn.mono (prod_mono h subset_rfl),
    fun z hz => k.apply_zero z (h hz), fun z hz => k.core_neg z (h hz),
    fun z hz => k.sheet_iff z (h hz), fun z hz => k.pos z (h hz),
    fun z hz => k.height_eq_zero z (h hz), fun z hz => k.sign_ne_zero z (h hz)⟩

variable [IsManifold (𝓡 3) ∞ N] {φ : N → ℂ}

/-- Near a point of the rim the edge on each side of the sheet is connected, and the rim is too. -/
theorem Piece.IsSheet.exists_side_nhd_edge (hφ : P.IsSheet φ) {x : N} (hx : x ∈ P.rim φ)
    {U : Set N} (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ (∀ y ∈ W ∩ P.edge, (φ y).im = 0 → φ y = 1) ∧
      IsPreconnected (W ∩ P.rim φ) ∧
      ∀ τ : ℝ, IsPreconnected {y | y ∈ W ∧ y ∈ P.edge ∧ 0 < τ * (φ y).im} := by
  obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box
    (P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im) (hφ.transverse x hx.1 hx.2)
    (inter_mem hU ((isOpen_lt continuous_const
      (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
        (show 0 < (φ x).re by simp [hx.2])))
  have hone : ∀ y ∈ W ∩ P.edge, (φ y).im = 0 → φ y = 1 := fun y hy hi =>
    hφ.eq_one_of_im_eq_zero (le_of_eq hy.2.symm) hi (hWU hy.1).2.le
  refine ⟨W, hW.mem_nhds hxW, fun y hy => (hWU hy).1, hone, ?_, fun τ => ?_⟩
  · convert (hbox _ ((convex_singleton (0 : ℝ)).prod (convex_singleton (0 : ℝ)))).1 using 1
    ext y
    exact ⟨fun h => ⟨h.1, h.2.1, show (φ y).im = 0 by rw [h.2.2]; rfl⟩,
      fun h => ⟨h.1, h.2.1, hone y ⟨h.1, h.2.1⟩ h.2.2⟩⟩
  · convert (hbox _ ((convex_singleton (0 : ℝ)).prod
      ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ τ)))).1 using 1
    ext y
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

variable [T2Space N] {F : Frame O P} {A : Set N} {K : N × ℝ → N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The moved points are off the sutures. -/
theorem Frame.IsCarrier.notMem_sutures (k : F.IsCarrier φ A K) {z : N} (hz : z ∈ A)
    (hh : 0 ≤ P.height z) (hzs : z ∉ P.sutures) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    K (z, u) ∉ P.sutures := fun hs => by
  rcases hh.eq_or_lt with h | h
  · exact k.sign_ne_zero z hz h.symm (fun h' => hzs ⟨h.symm, h'⟩) u hu hs.2
  · exact (k.pos z hz h u hu).ne' hs.1

/-- **A disc of the sheet beside the edge goes along a carrier** of its upper arc. -/
theorem Frame.IsCarrier.exists_sheetDisc {f : ℂ → N} (hφ : P.IsSheet φ) (hf : IsDiscMap f)
    (k : F.IsCarrier φ (f '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) K)
    (hball : MapsTo f (ball 0 1) {x | x ∈ P.sheet φ ∧ 0 < P.height x})
    (hopen : MapsTo f {w | ‖w‖ = 1 ∧ 0 < w.im} {x | x ∈ P.sheet φ ∧ 0 < P.height x})
    (hlow : MapsTo f {w | ‖w‖ = 1 ∧ w.im ≤ 0} (P.rim φ))
    (hneg : ∀ x ∈ f '' closedBall 0 1, ∀ i, F.core i x < 0)
    (hoff : Disjoint (f '' closedBall 0 1) P.sutures) :
    ∃ g : ℂ → N, IsDiscMap g ∧
      MapsTo g (ball 0 1) {x | x ∈ P.sheet φ ∧ 0 < P.height x} ∧
      MapsTo g {w | ‖w‖ = 1 ∧ 0 < w.im} {x | x ∈ P.sheet φ ∧ 0 < P.height x} ∧
      MapsTo g {w | ‖w‖ = 1 ∧ w.im ≤ 0} (P.rim φ) ∧
      (∀ x ∈ g '' closedBall 0 1, ∀ i, F.core i x < 0) ∧
      Disjoint (g '' closedBall 0 1) P.sutures ∧
      g '' closedBall 0 1 ⊆
        f '' closedBall 0 1 ∪ K '' ((f '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) ×ˢ Icc 0 1) ∧
      g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} =
        (fun z => K (z, 1)) '' (f '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) := by
  set U := {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  have hUb : U ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 hw.1.le
  have hUs : ∀ z ∈ f '' U, 0 ≤ P.height z := by
    rintro _ ⟨w, hw, rfl⟩
    rcases hw.2.lt_or_eq with hi | hi
    exacts [(hopen ⟨hw.1, hi⟩).2.le, (hlow ⟨hw.1, hi.ge⟩).1.ge]
  obtain ⟨g, hg, hgb, hgo, hgl, hgcb, hgU⟩ := hf.exists_band_disc hφ.hasPlaneCharts_sheet
    (E := P.rim φ) (disjoint_left.2 fun x hx hxE => hx.2.ne' hxE.1) hball hopen hlow
    (σ := fun _ => 1) continuous_const (fun y _ => .of_forall fun x _ => one_ne_zero)
    (fun y hy V hV τ => by
      obtain ⟨W, hW, hWV, hWc, -⟩ := hφ.exists_side_nhd_sheet hy hV
      refine ⟨W, hW, hWV, ?_⟩
      rcases le_or_gt τ 0 with hτ | hτ
      · convert isPreconnected_empty
        exact eq_empty_iff_forall_notMem.2 fun x hx => by
          have : 0 < τ * 1 := hx.2
          linarith
      · convert hWc using 1
        ext x
        exact ⟨fun h => h.1, fun h => ⟨h, by simpa using hτ⟩⟩)
    k.continuousOn k.injOn k.apply_zero
    fun z hz u hu => ⟨fun hzX => ⟨⟨(k.pos z hz hzX.2 u hu).le,
      (k.sheet_iff z hz u hu).2 hzX.1.2⟩, k.pos z hz hzX.2 u hu⟩,
      fun hzE => ⟨k.height_eq_zero z hz hzE.1 u hu, (k.sheet_iff z hz u hu).2 hzE.2⟩⟩
  refine ⟨g, hg, hgb, hgo, hgl, fun x hx => ?_, disjoint_left.2 fun x hx => ?_, hgcb, hgU⟩
  · rcases hgcb hx with h | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
    exacts [hneg x h, k.core_neg z hz u hu]
  · rcases hgcb hx with h | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
    exacts [disjoint_left.1 hoff h,
      k.notMem_sutures hz (hUs z hz) (disjoint_left.1 hoff (image_mono hUb hz)) hu]

/-- A bigon in the edge at the sheet has inside it one that meets the component of the rim at its
lower side only there. -/
theorem Piece.IsSheet.exists_bigon_to_component (hφ : P.IsSheet φ) {g : ℂ → N} (hg : IsDiscMap g)
    (hedge : MapsTo g (closedBall 0 1) P.edge)
    (hsheet : MapsTo g {w | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}))
    (hinter : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → φ (g w) ≠ 1) :
    ∃ f : ℂ → N, IsDiscMap f ∧ f '' closedBall 0 1 ⊆ g '' closedBall 0 1 ∧
      f '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} ∧
      MapsTo f {w | ‖w‖ = 1 ∧ w.im ≤ 0} (connectedComponentIn (P.rim φ) (g 1)) ∧
      (∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → φ (f w) ≠ 1) ∧
      Disjoint (f '' ball 0 1) (connectedComponentIn (P.rim φ) (g 1)) := by
  set L := {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0}
  set L₀ := {w : ℂ | ‖w‖ = 1 ∧ w.im < 0}
  set U := {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  have hLb : L ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 hw.1.le
  have hUb : U ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 hw.1.le
  have h1L : (1 : ℂ) ∈ L := ⟨norm_one, le_rfl⟩
  have hm1L : (-1 : ℂ) ∈ L := ⟨by simp, by simp⟩
  set C := connectedComponentIn (P.rim φ) (g 1)
  have hLrim : g '' L ⊆ P.rim φ := image_subset_iff.2 fun w hw => ⟨hedge (hLb hw), hsheet hw⟩
  set lo : ℝ → ℂ := fun s => ⟨s, -√(1 - s ^ 2)⟩
  have hlo : Continuous lo := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_id.prodMk (continuous_const.sub (continuous_id.pow 2)).sqrt.neg)
  have hloI : ∀ w ∈ L, w = lo w.re := fun w hw => by
    have h := Complex.sq_norm w
    rw [hw.1, Complex.normSq_apply] at h
    refine Complex.ext rfl ?_
    show w.im = -√(1 - w.re ^ 2)
    rw [show 1 - w.re ^ 2 = w.im ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_nonpos hw.2, neg_neg]
  have hloL : ∀ s ∈ Icc (-1 : ℝ) 1, lo s ∈ L := fun s hs => by
    refine ⟨?_, by simp [lo, Real.sqrt_nonneg]⟩
    have h : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    simp [lo, Real.sq_sqrt h]
  have hLimg : L = lo '' Icc (-1) 1 := Subset.antisymm (fun w hw => ⟨w.re,
    abs_le.1 ((Complex.abs_re_le_norm w).trans hw.1.le), (hloI w hw).symm⟩)
    (image_subset_iff.2 hloL)
  have hLp : IsPreconnected L := hLimg ▸ isPreconnected_Icc.image _ hlo.continuousOn
  have hLk : IsCompact L := hLimg ▸ isCompact_Icc.image hlo
  have hLC : g '' L ⊆ C :=
    (hLp.image g (hg.continuousOn.mono hLb)).subset_connectedComponentIn
      (mem_image_of_mem g h1L) hLrim
  obtain ⟨γ, hγi, hγr⟩ := exists_circle_range_eq hφ.isCompact_rim hφ.hasArcs_rim
    (hLrim (mem_image_of_mem g h1L))
  obtain ⟨a₀, ha₀⟩ : g 1 ∈ range γ := hγr.ge (hLC (mem_image_of_mem g h1L))
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective a₀
  have hπ := Real.two_pi_pos
  set c : ℝ → N := fun t => γ (Circle.exp (θ + t))
  have hcc : Continuous c := γ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  have hcC : ∀ t, c t ∈ C := fun t => hγr.le (mem_range_self _)
  have hper : c (2 * π) = c 0 := by simp [c, Circle.exp_add, Circle.exp_two_pi]
  have hci : InjOn c (Ico 0 (2 * π)) := fun s hs t ht e => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hγi e)
    have : (n : ℝ) = 0 := by
      have h1 : (n : ℝ) < 1 := by
        nlinarith [hs.1, hs.2, ht.1, ht.2]
      have h2 : (-1 : ℝ) < n := by nlinarith [hs.1, hs.2, ht.1, ht.2]
      exact_mod_cast (show n = 0 by
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega)
    simpa [this] using hn
  have hcov : ∀ x ∈ C, ∃ t ∈ Ico (0 : ℝ) (2 * π), c t = x := fun x hx => by
    obtain ⟨a, rfl⟩ := hγr.ge hx
    obtain ⟨α, rfl⟩ := Circle.exp_surjective a
    refine ⟨toIcoMod hπ 0 (α - θ), by simpa using toIcoMod_mem_Ico hπ 0 (α - θ),
      congrArg γ (Circle.exp_eq_exp.2 ⟨-toIcoDiv hπ 0 (α - θ), ?_⟩)⟩
    have := self_sub_toIcoDiv_zsmul hπ 0 (α - θ)
    simp only [zsmul_eq_mul] at this
    push_cast
    linarith
  have hc0 : c 0 = g 1 := by simp [c, ha₀]
  obtain ⟨δ, hδ, hδe⟩ := hcov _ (hLC (mem_image_of_mem g hm1L))
  have hne : g 1 ≠ g (-1) := fun e => by
    have := hg.injOn (hLb h1L) (hLb hm1L) e
    norm_num at this
  have hδ0 : 0 < δ := hδ.1.lt_of_ne fun e => hne (by rw [← hδe, ← e, hc0])
  -- an open arc of the circle lies in the open lower side or misses it
  have harc : ∀ p q : ℝ, Ioo p q ⊆ Ioo 0 δ ∪ Ioo δ (2 * π) →
      c '' Ioo p q ⊆ g '' L₀ ∨ Disjoint (c '' Ioo p q) (g '' L₀) := fun p q hpq => by
    have hloL : ∀ s ∈ Ioo (-1 : ℝ) 1, lo s ∈ L₀ := fun s hs =>
      ⟨(hloL s (Ioo_subset_Icc_self hs)).1,
        by simpa [lo] using Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2] : (0 : ℝ) < 1 - s ^ 2)⟩
    have hL₀ : g '' L₀ = g '' (lo '' Ioo (-1) 1) :=
      congrArg _ (Subset.antisymm (fun w hw => ⟨w.re,
        abs_lt.1 ((Complex.abs_re_lt_norm.2 hw.2.ne).trans_eq hw.1),
        (hloI w ⟨hw.1, hw.2.le⟩).symm⟩) (image_subset_iff.2 hloL))
    classical
    set G : ℝ → P.rim φ := fun s => if h : g (lo s) ∈ P.rim φ then ⟨_, h⟩
      else ⟨g 1, hLrim (mem_image_of_mem g h1L)⟩
    have hsub : L₀ ⊆ L := fun w hw => ⟨hw.1, hw.2.le⟩
    have hG : ∀ s ∈ Ioo (-1 : ℝ) 1, (G s : N) = g (lo s) := fun s hs => by
      simp only [G, dif_pos (hLrim (mem_image_of_mem g (hsub (hloL s hs))))]
    have hop : IsOpen (G '' Ioo (-1) 1) := hφ.hasArcs_rim.isOpen_image isOpen_Ioo
      (IsInducing.subtypeVal.continuousOn_iff.2 ((hg.continuousOn.comp hlo.continuousOn
        fun s hs => hLb (hsub (hloL s hs))).congr hG))
      fun s hs t ht e => congrArg Complex.re (hg.injOn (hLb (hsub (hloL s hs)))
        (hLb (hsub (hloL t ht))) (by rw [← hG s hs, ← hG t ht, e]))
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 hop
    have hVL : P.rim φ ∩ V = g '' L₀ := by
      rw [← Subtype.image_preimage_coe, hVe, image_image, hL₀, image_image]
      exact image_congr hG
    have hmiss : ∀ t ∈ Ioo p q, c t ∈ g '' L → c t ∈ g '' L₀ := fun t ht ⟨w, hw, e⟩ => by
      refine ⟨w, ⟨hw.1, hw.2.lt_of_ne fun hi => ?_⟩, e⟩
      have hre : |w.re| = 1 := by rw [Complex.abs_re_eq_norm.2 hi, hw.1]
      have htI : t ∈ Ico 0 (2 * π) := (hpq ht).elim
        (fun h => ⟨h.1.le, by linarith [h.2, hδ.2]⟩) fun h => ⟨by linarith [h.1], h.2⟩
      rcases abs_eq (zero_le_one' ℝ) |>.1 hre with h | h
      · obtain rfl : w = 1 := Complex.ext h hi
        rcases hpq ht with h' | h' <;>
          linarith [h'.1, hci htI ⟨le_rfl, hπ⟩ (e.symm.trans hc0.symm)]
      · obtain rfl : w = -1 := Complex.ext h (by simpa using hi)
        have := hci htI hδ (e.symm.trans hδe.symm)
        rcases hpq ht with h' | h' <;> linarith [h'.1, h'.2]
    rcases (c '' Ioo p q ∩ g '' L₀).eq_empty_or_nonempty with h | h
    · exact .inr (disjoint_iff_inter_eq_empty.2 h)
    refine .inl fun x hx => by_contra fun hxL => ?_
    have hLc : IsClosed (g '' L) :=
      (hLk.image_of_continuousOn (hg.continuousOn.mono hLb)).isClosed
    have hrimC : ∀ t, c t ∈ P.rim φ := fun t => connectedComponentIn_subset _ _ (hcC t)
    obtain ⟨y, ⟨t, ht, rfl⟩, hyV, hyL⟩ := (isPreconnected_Ioo.image c hcc.continuousOn) V _ hV
      hLc.isOpen_compl (by
        rintro _ ⟨t, ht, rfl⟩
        by_cases hm : c t ∈ g '' L
        · exact .inl (hVL.ge (hmiss t ht hm)).2
        · exact .inr hm)
      (h.mono fun y hy => ⟨hy.1, (hVL.ge hy.2).2⟩)
      ⟨x, hx, fun hm => hxL (by obtain ⟨t, ht, rfl⟩ := hx; exact hmiss t ht hm)⟩
    exact hyL (image_mono hsub (hVL.le ⟨hrimC t, hyV⟩))
  have hrimU : ∀ x ∈ g '' U, x ∈ C → x = g 1 ∨ x = g (-1) := by
    rintro _ ⟨w, hw, rfl⟩ hx
    rcases hw.2.lt_or_eq with hi | hi
    · exact absurd (connectedComponentIn_subset _ _ hx).2 (hinter w hw.1 hi)
    · rcases abs_eq (zero_le_one' ℝ) |>.1 (by rw [Complex.abs_re_eq_norm.2 hi.symm, hw.1] :
        |w.re| = 1) with h | h
      · exact .inl (congrArg g (Complex.ext h hi.symm))
      · exact .inr (congrArg g (Complex.ext h (by simpa using hi.symm)))
  have hint : ∀ t ∈ Ioo 0 δ ∪ Ioo δ (2 * π), c t ≠ g 1 ∧ c t ≠ g (-1) := fun t ht => by
    have htI : t ∈ Ico 0 (2 * π) :=
      ht.elim (fun h => ⟨h.1.le, by linarith [h.2, hδ.2]⟩) fun h => ⟨by linarith [h.1], h.2⟩
    constructor <;> intro e
    · have := hci htI ⟨le_rfl, hπ⟩ (e.trans hc0.symm)
      rcases ht with h | h <;> linarith [h.1]
    · have := hci htI hδ (e.trans hδe.symm)
      rcases ht with h | h <;> linarith [h.1, h.2]
  by_cases hball : ∀ x ∈ g '' ball 0 1, x ∉ C
  · exact ⟨g, hg, subset_rfl, rfl, fun w hw => hLC (mem_image_of_mem g hw), hinter,
      disjoint_left.2 hball⟩
  push Not at hball
  obtain ⟨_, ⟨v, hv, rfl⟩, hvC⟩ := hball
  obtain ⟨t₀, ht₀, ht₀e⟩ := hcov _ hvC
  have hv_ne : ∀ u ∈ L, g v ≠ g u := fun u hu e => by
    rw [hg.injOn (ball_subset_closedBall hv) (hLb hu) e] at hv
    exact (mem_ball_zero_iff.1 hv).ne hu.1
  have ht₀' : t₀ ∈ Ioo 0 δ ∪ Ioo δ (2 * π) := by
    rcases lt_trichotomy t₀ δ with h | h | h
    · refine .inl ⟨ht₀.1.lt_of_ne fun e => ?_, h⟩
      exact hv_ne 1 h1L (by rw [← ht₀e, ← e, hc0])
    · exact absurd (by rw [← ht₀e, h, hδe]) (hv_ne (-1) hm1L)
    · exact .inr ⟨h, ht₀.2⟩
  -- the arc through the point inside, from `g 1` to `g (-1)`
  obtain ⟨b, p, q, p', q', hbc, hbi, hb0, hb1, hbC, hpp, hbI, hbt⟩ : ∃ (b : ℝ → N) (p q p' q' : ℝ),
      ContinuousOn b (Icc 0 1) ∧ InjOn b (Icc 0 1) ∧ b 0 = g 1 ∧ b 1 = g (-1) ∧
      b '' Icc 0 1 ⊆ C ∧ Ioo p q ∪ Ioo p' q' = Ioo 0 δ ∪ Ioo δ (2 * π) ∧
      b '' Ioo 0 1 = c '' Ioo p q ∧ g v ∈ b '' Ioo 0 1 := by
    rcases ht₀' with h | h
    · refine ⟨fun s => c (δ * s), 0, δ, δ, 2 * π, (hcc.comp (by fun_prop)).continuousOn,
        fun s hs t ht e => ?_, by simp [hc0], by simp [hδe], image_subset_iff.2 fun s _ => hcC _,
        rfl, ?_, ⟨t₀ / δ, ⟨div_pos h.1 hδ0, (div_lt_one hδ0).2 h.2⟩, ?_⟩⟩
      · have := hci ⟨by nlinarith [hs.1], by nlinarith [hs.2, hδ.2]⟩
          ⟨by nlinarith [ht.1], by nlinarith [ht.2, hδ.2]⟩ e
        exact mul_left_cancel₀ hδ0.ne' this
      · rw [show (fun s => c (δ * s)) '' Ioo 0 1 = c '' ((fun s => δ * s) '' Ioo 0 1) from
          (image_image _ _ _).symm, Set.image_mul_left_Ioo hδ0, mul_zero, mul_one]
      · simp only [mul_div_cancel₀ t₀ hδ0.ne', ht₀e]
    · have hd : 0 < 2 * π - δ := by linarith [hδ.2]
      refine ⟨fun s => c (2 * π - (2 * π - δ) * s), δ, 2 * π, 0, δ,
        (hcc.comp (by fun_prop)).continuousOn,
        fun s hs t ht e => ?_, by simp [hper, hc0], by simp [hδe],
        image_subset_iff.2 fun s _ => hcC _, union_comm _ _, ?_,
        ⟨(2 * π - t₀) / (2 * π - δ), ⟨div_pos (by linarith [h.2]) hd,
          (div_lt_one hd).2 (by linarith [h.1])⟩, ?_⟩⟩
      · rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
        · rfl
        · have := hci (⟨le_rfl, hπ⟩ : (0 : ℝ) ∈ Ico 0 (2 * π))
            (show 2 * π - (2 * π - δ) * t ∈ Ico 0 (2 * π) from
              ⟨by nlinarith [ht.2], by nlinarith⟩) (by simpa [hper] using e)
          nlinarith [ht.2, hδ0]
        · have := hci (show 2 * π - (2 * π - δ) * s ∈ Ico 0 (2 * π) from
              ⟨by nlinarith [hs.2], by nlinarith⟩) (⟨le_rfl, hπ⟩ : (0 : ℝ) ∈ Ico 0 (2 * π))
            (by simpa [hper] using e)
          nlinarith [hs.2, hδ0]
        · have := hci ⟨by nlinarith [hs.2], by nlinarith⟩ ⟨by nlinarith [ht.2], by nlinarith⟩ e
          exact mul_left_cancel₀ hd.ne' (by linarith)
      · refine Subset.antisymm (image_subset_iff.2 fun s hs =>
          ⟨_, ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩, rfl⟩) ?_
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨(2 * π - t) / (2 * π - δ), ⟨div_pos (by linarith [ht.2]) hd,
          (div_lt_one hd).2 (by linarith [ht.1])⟩, congrArg c ?_⟩
        rw [mul_div_cancel₀ _ hd.ne']
        ring
      · simp only [mul_div_cancel₀ (2 * π - t₀) hd.ne', sub_sub_cancel, ht₀e]
  have hpq : Ioo p q ⊆ Ioo 0 δ ∪ Ioo δ (2 * π) := subset_union_left.trans hpp.le
  have hdis : Disjoint (c '' Ioo p q) (g '' L₀) :=
    (harc p q hpq).resolve_left fun h => by
      obtain ⟨u, hu, e⟩ := h (hbI ▸ hbt)
      exact hv_ne u ⟨hu.1, hu.2.le⟩ e.symm
  have hmiss : Disjoint (b '' Ioo 0 1) (g '' sphere 0 1) := disjoint_left.2 fun x hx hxs => by
    rw [hbI] at hx
    obtain ⟨w, hw, rfl⟩ := hxs
    rw [mem_sphere_zero_iff_norm] at hw
    obtain ⟨t, ht, e⟩ := hx
    rcases lt_or_ge w.im 0 with hi | hi
    · exact disjoint_left.1 hdis (mem_image_of_mem c ht) (e ▸ mem_image_of_mem g ⟨hw, hi⟩)
    · exact (hrimU _ (mem_image_of_mem g (show w ∈ U from ⟨hw, hi⟩)) (e ▸ hcC t)).elim
        (fun h => (hint t (hpq ht)).1 (e.trans h)) fun h => (hint t (hpq ht)).2 (e.trans h)
  have hball_b : b '' Ioo 0 1 ⊆ g '' ball 0 1 := by
    refine hg.subset_image_ball_of_meets P.hasPlaneCharts_edge
      (fun w hw => hedge (ball_subset_closedBall hw))
      (isPreconnected_Ioo.image b (hbc.mono Ioo_subset_Icc_self))
      (fun x hx => (connectedComponentIn_subset _ _
        (hbC (image_mono Ioo_subset_Icc_self hx))).1) hmiss
      ⟨g v, hbt, mem_image_of_mem g (ball_subset_closedBall hv)⟩
  set a : ℝ → N := fun s => g (Circle.exp (Real.pi * s))
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, (Circle.exp (Real.pi * s) : ℂ) ∈ U := fun s hs =>
    ⟨Circle.norm_coe _, by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le hs.1,
        mul_le_of_le_one_right Real.pi_pos.le hs.2⟩⟩
  have hai : InjOn a (Icc 0 1) := fun s hs' t ht e => by
    have h := congrArg Complex.arg (hg.injOn (hUb (hs s hs')) (hUb (hs t ht)) e)
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, Real.pi * s ∈ Ioc (-Real.pi) Real.pi := fun s hs =>
      ⟨by nlinarith [hs.1, Real.pi_pos], mul_le_of_le_one_right Real.pi_pos.le hs.2⟩
    rw [Circle.arg_exp (hmem s hs').1 (hmem s hs').2, Circle.arg_exp (hmem t ht).1 (hmem t ht).2]
      at h
    exact mul_left_cancel₀ Real.pi_ne_zero h
  have haU : a '' Icc 0 1 = g '' U := by
    refine Subset.antisymm (image_subset_iff.2 fun s hs' => mem_image_of_mem g (hs s hs')) ?_
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w.arg / Real.pi, ⟨div_nonneg (Complex.arg_nonneg_iff.2 hw.2) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Complex.arg_le_pi w)⟩, congrArg g ?_⟩
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.coe_exp]
    simpa [hw.1] using Complex.norm_mul_exp_arg_mul_I w
  have hbball : b '' Icc 0 1 ⊆ g '' closedBall 0 1 := by
    rintro _ ⟨s, hs', rfl⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs' with rfl | rfl | hI
    · exact hb0 ▸ mem_image_of_mem g (hLb h1L)
    · exact hb1 ▸ mem_image_of_mem g (hLb hm1L)
    · exact image_mono ball_subset_closedBall (hball_b (mem_image_of_mem b hI))
  obtain ⟨f, hf, hf1, hfn, hfs, hfg, hfb, -⟩ := exists_isBigon_of_mapsTo hg (a := a) (b := b)
    (hg.continuousOn.comp ((Circle.exp.continuous.comp (by fun_prop)).subtype_val).continuousOn
      fun s hs' => hUb (hs s hs'))
    hbc hai hbi (by simp [a, hb0]) (by simp [a, hb1, Circle.coe_exp, Complex.exp_pi_mul_I])
    (fun t ht hm => by
      have hw := hs t (Ioo_subset_Icc_self ht)
      refine (hinter _ hw.1 ?_) (connectedComponentIn_subset _ _ (hbC hm)).2
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
        ((mul_lt_iff_lt_one_right Real.pi_pos).2 ht.2))
    (fun s hs' => mem_image_of_mem g (hUb (hs s hs'))) fun s hs' => hbball (mem_image_of_mem b hs')
  have haC : ∀ x ∈ a '' Icc 0 1, x ∈ C → x = g 1 ∨ x = g (-1) := fun x hx =>
    hrimU x (haU.le hx)
  have hend : ∀ w : ℂ, ‖w‖ = 1 → f w ∈ C → f w ∈ a '' Icc 0 1 → w.im = 0 := fun w hw hwC hwa => by
    have hwb : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
    rcases haC _ hwa hwC with e | e
    · rw [show g 1 = f 1 by rw [hf1]; simp [a]] at e
      rw [hf.isDiscMap.injOn hwb (hUb ⟨norm_one, le_rfl⟩) e]
      rfl
    · rw [show g (-1) = f (-1) by
        rw [hfn]; simp [a, Circle.coe_exp, Complex.exp_pi_mul_I]] at e
      rw [hf.isDiscMap.injOn hwb (hLb hm1L) e]
      simp
  refine ⟨f, hf.isDiscMap, hfg, ?_, fun w hw => hbC (hf.lower hw), fun w hw hi h1 => ?_,
    disjoint_left.2 fun x hx hxC => ?_⟩
  · rw [← haU]
    refine Subset.antisymm (image_subset_iff.2 hf.upper) fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := hfs.ge (.inl hx)
    rw [mem_sphere_zero_iff_norm] at hw
    rcases le_or_gt 0 w.im with hi | hi
    · exact mem_image_of_mem f ⟨hw, hi⟩
    · exact absurd (hend w hw (hbC (hf.lower ⟨hw, hi.le⟩)) hx) hi.ne
  · obtain ⟨u, hu, e⟩ := haU.le (hf.upper ⟨hw, hi.le⟩)
    rcases hu.2.lt_or_eq with h | h
    · exact hinter u hu.1 h (e ▸ h1)
    · exact hi.ne' (hend w hw (e ▸ hLC (mem_image_of_mem g ⟨hu.1, h.ge⟩))
        (hf.upper ⟨hw, hi.le⟩))
  · obtain ⟨t, ht, rfl⟩ := hcov x hxC
    obtain ⟨w, hw, e⟩ := hx
    have hsph : c t ∉ a '' Icc 0 1 ∪ b '' Icc 0 1 := fun h => by
      obtain ⟨u, hu, e'⟩ := hfs.ge h
      rw [hf.isDiscMap.injOn (sphere_subset_closedBall hu) (ball_subset_closedBall hw)
        (e'.trans e.symm)] at hu
      exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hu)
    have htI : t ∈ Ioo 0 δ ∪ Ioo δ (2 * π) := by
      rcases lt_trichotomy t δ with h | h | h
      · refine .inl ⟨ht.1.lt_of_ne fun e0 => hsph (.inr ⟨0, by norm_num, ?_⟩), h⟩
        rw [hb0, ← e0, hc0]
      · exact absurd (.inr ⟨1, by norm_num, by rw [hb1, h, hδe]⟩) hsph
      · exact .inr ⟨h, ht.2⟩
    by_cases htpq : t ∈ Ioo p q
    · exact hsph (.inr (image_mono Ioo_subset_Icc_self (hbI ▸ mem_image_of_mem c htpq)))
    -- the other arc lies in the open lower side
    have htq : t ∈ Ioo p' q' := (hpp.ge htI).resolve_left htpq
    have hL₀ : (-Complex.I) ∈ L₀ := ⟨by simp, by simp⟩
    obtain ⟨t₁, ht₁, e₁⟩ := hcov _ (hLC (mem_image_of_mem g
      (show -Complex.I ∈ L from ⟨hL₀.1, hL₀.2.le⟩)))
    have ht₁I : t₁ ∈ Ioo 0 δ ∪ Ioo δ (2 * π) := by
      have hne1 : ∀ u : ℂ, u.im = 0 → ‖u‖ = 1 → g (-Complex.I) ≠ g u := fun u hu hu1 e => by
        rw [← hg.injOn (hLb (show -Complex.I ∈ L from ⟨hL₀.1, hL₀.2.le⟩))
          (mem_closedBall_zero_iff.2 hu1.le) e] at hu
        simp at hu
      rcases lt_trichotomy t₁ δ with h | h | h
      · refine .inl ⟨ht₁.1.lt_of_ne fun e0 => hne1 1 rfl norm_one ?_, h⟩
        rw [← e₁, ← e0, hc0]
      · exact absurd (by rw [← e₁, h, hδe]) (hne1 (-1) (by simp) (by simp))
      · exact .inr ⟨h, ht₁.2⟩
    have ht₁q : t₁ ∈ Ioo p' q' := (hpp.ge ht₁I).resolve_left fun h =>
      disjoint_left.1 hdis (mem_image_of_mem c h) (e₁ ▸ mem_image_of_mem g hL₀)
    have hin : c '' Ioo p' q' ⊆ g '' L₀ :=
      (harc p' q' (subset_union_right.trans hpp.le)).resolve_right fun h =>
        disjoint_left.1 h (mem_image_of_mem c ht₁q) (e₁ ▸ mem_image_of_mem g hL₀)
    obtain ⟨u, hu, e'⟩ := hin (mem_image_of_mem c htq)
    obtain ⟨u', hu', e''⟩ := hfb (mem_image_of_mem f hw)
    rw [← hg.injOn (ball_subset_closedBall hu') (hLb ⟨hu.1, hu.2.le⟩)
      ((e''.trans e).trans e'.symm)] at hu
    exact (mem_ball_zero_iff.1 hu').ne hu.1

/-- **A bigon in the edge at the sheet goes along a carrier** of its upper arc. -/
theorem Frame.IsCarrier.exists_edgeBigon {g : ℂ → N} (hφ : P.IsSheet φ) (hg : IsDiscMap g)
    (k : F.IsCarrier φ (g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) K)
    (hedge : g '' closedBall 0 1 ⊆ P.edge \ P.sutures)
    (hsheet : MapsTo g {w | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}))
    (hinter : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → φ (g w) ≠ 1)
    (hneg : ∀ x ∈ g '' closedBall 0 1, ∀ i, F.core i x < 0) :
    ∃ f : ℂ → N, IsDiscMap f ∧ f '' closedBall 0 1 ⊆ P.edge \ P.sutures ∧
      MapsTo f {w | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}) ∧
      (∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → φ (f w) ≠ 1) ∧
      (∀ x ∈ f '' closedBall 0 1, ∀ i, F.core i x < 0) ∧
      f '' closedBall 0 1 ⊆
        g '' closedBall 0 1 ∪ K '' ((g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) ×ˢ Icc 0 1) ∧
      f '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} =
        (fun z => K (z, 1)) '' (g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) := by
  obtain ⟨g', hg', hsub, hU, hL, hU1, hball⟩ := hφ.exists_bigon_to_component hg
    (fun w hw => (hedge (mem_image_of_mem g hw)).1) hsheet hinter
  set U := {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  have hUb : U ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 hw.1.le
  set C := connectedComponentIn (P.rim φ) (g 1)
  set X := {y | y ∈ P.edge ∧ y ∉ C}
  have hC : C ⊆ P.rim φ := connectedComponentIn_subset _ _
  have hCc : IsClosed C :=
    TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hφ.isCompact_rim.isClosed _
  have hX : HasPlaneCharts X := fun x => exists_planeChart_of_inter_eq P.hasPlaneCharts_edge
    hCc.isOpen_compl (show X ∩ Cᶜ = P.edge ∩ Cᶜ from
      Set.ext fun y => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.2⟩⟩) x x.2.2
  have hin : g' '' closedBall 0 1 ⊆ P.edge := hsub.trans fun x hx => (hedge hx).1
  have hrimC : ∀ y ∈ C, ∀ W, IsPreconnected (W ∩ P.rim φ) → y ∈ W → W ∩ P.rim φ ⊆ C :=
    fun y hy W hc hyW => (hc.subset_connectedComponentIn ⟨hyW, hC hy⟩ inter_subset_right).trans
      (connectedComponentIn_eq hy).ge
  obtain ⟨f, hf, hfb, hfo, hfl, hfcb, hfU⟩ := hg'.exists_band_disc hX (E := C)
    (disjoint_left.2 fun x hx hxC => hx.2 hxC)
    (fun w hw => ⟨hin (mem_image_of_mem g' (ball_subset_closedBall hw)),
      disjoint_left.1 hball (mem_image_of_mem g' hw)⟩)
    (fun w hw => ⟨hin (mem_image_of_mem g' (mem_closedBall_zero_iff.2 hw.1.le)),
      fun h => hU1 w hw.1 hw.2 (hC h).2⟩)
    hL (σ := fun x => (φ x).im) (Complex.continuous_im.comp hφ.contMDiff.continuous)
    (fun y hy => by
      obtain ⟨W, hW, -, hone, hWr, -⟩ := hφ.exists_side_nhd_edge (hC hy) univ_mem
      filter_upwards [hW] with x hxW hxX h0
      exact hxX.2 (hrimC y hy W hWr (mem_of_mem_nhds hW) ⟨hxW, hxX.1, hone x ⟨hxW, hxX.1⟩ h0⟩))
    (fun y hy V hV τ => by
      obtain ⟨W, hW, hWV, -, -, hWτ⟩ := hφ.exists_side_nhd_edge (hC hy) hV
      refine ⟨W, hW, hWV, ?_⟩
      convert hWτ τ using 1
      ext x
      exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, fun hxC => by
        have := h.2.2
        simp [(hC hxC).2] at this⟩, h.2.2⟩⟩)
    (K := K) (hU ▸ k.continuousOn) (hU ▸ k.injOn) (fun z hz => k.apply_zero z (hU ▸ hz))
    fun z hz u hu => by
      have hz' : z ∈ g '' U := hU ▸ hz
      have hz0 : P.height z = 0 := hin (image_mono hUb hz)
      refine ⟨fun hzX => ⟨k.height_eq_zero z hz' hz0 u hu, fun h => ?_⟩, fun hzC => ?_⟩
      · obtain ⟨w, hw, rfl⟩ := hz
        rcases hw.2.lt_or_eq with hi | hi
        · exact hU1 w hw.1 hi ((k.sheet_iff _ hz' u hu).1 (hC h).2)
        · exact hzX.2 (hL ⟨hw.1, hi.ge⟩)
      · have hp : IsPreconnected ((fun t => K (z, t)) '' Icc 0 1) :=
          isPreconnected_Icc.image _ (k.continuousOn.comp
            (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hz', ht⟩)
        refine (hp.subset_connectedComponentIn ⟨0, by norm_num, k.apply_zero z hz'⟩ ?_).trans
          (connectedComponentIn_eq hzC).ge (mem_image_of_mem _ hu)
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨k.height_eq_zero z hz' hz0 t ht, (k.sheet_iff z hz' t ht).2 (hC hzC).2⟩
  have hcov : f '' closedBall 0 1 ⊆ g '' closedBall 0 1 ∪ K '' ((g '' U) ×ˢ Icc 0 1) :=
    hfcb.trans (union_subset_union hsub (by rw [hU]))
  refine ⟨f, hf, fun x hx => ?_, fun w hw => (hC (hfl hw)).2, fun w hw hi h1 => ?_,
    fun x hx => ?_, hcov, by rw [hfU, hU]⟩
  · rcases hcov hx with h | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
    · exact hedge h
    · exact ⟨k.height_eq_zero z hz (hedge (image_mono hUb hz)).1 u hu,
        k.notMem_sutures hz ((hedge (image_mono hUb hz)).1.ge) (hedge (image_mono hUb hz)).2 hu⟩
  · obtain ⟨z, hz, e⟩ := hfU.le (mem_image_of_mem f (show w ∈ U from ⟨hw, hi.le⟩))
    have hz1 : φ z = 1 := (k.sheet_iff z (hU ▸ hz) 1 (right_mem_Icc.2 zero_le_one)).1 (by
      rw [show K (z, 1) = f w from e, h1])
    obtain ⟨u, hu, rfl⟩ := hz
    rcases hu.2.lt_or_eq with h | h
    · exact hU1 u hu.1 h hz1
    · refine (hfo ⟨hw, hi⟩).2 ?_
      rw [← e]
      have hz' : g' u ∈ g '' U := hU ▸ mem_image_of_mem g' hu
      have hp : IsPreconnected ((fun t => K (g' u, t)) '' Icc 0 1) :=
        isPreconnected_Icc.image _ (k.continuousOn.comp
          (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hz', ht⟩)
      have hz0 : P.height (g' u) = 0 := hin (image_mono hUb (mem_image_of_mem g' hu))
      refine (hp.subset_connectedComponentIn ⟨0, by norm_num, k.apply_zero _ hz'⟩ ?_).trans
        (connectedComponentIn_eq (hL ⟨hu.1, h.ge⟩)).ge
        (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨k.height_eq_zero _ hz' hz0 t ht, (k.sheet_iff _ hz' t ht).2 hz1⟩
  · rcases hcov hx with h | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
    exacts [hneg x h, k.core_neg z hz u hu]

end Canon.Sutured
