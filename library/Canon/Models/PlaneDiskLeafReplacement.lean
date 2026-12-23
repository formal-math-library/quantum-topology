import Canon.Models.PlaneDiskLeafClasper


noncomputable section

namespace PlaneDiskLeafReplacement

open Set Topology Kauffman Clasper
open scoped Manifold ContDiff unitInterval

local instance fact_finrank : Fact (Module.finrank ℝ (ℂ × ℝ) = 3) :=
  ⟨PlaneClasper.finrank_eq_three⟩

def χ : C(SkeinCube, ℂ × ℝ) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(BasicClasper.model, ℂ × ℝ)).comp
    BasicClasper.modelChart

theorem χ_mem_orientedCharts : χ ∈ SkeinCube.orientedCharts PlaneClasper.orientation := by
  let L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℂ × ℝ :=
    ((Complex.equivRealProdLm.prodCongr (LinearEquiv.refl ℝ ℝ)).trans
      (LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)).symm
  let S : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ :=
    LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ × ℝ) (1 / 10) (by norm_num)
  have hL (x y z : ℝ) : L (x, y, z) = ((x : ℂ) + (y : ℂ) * Complex.I, z) := by
    change (Complex.equivRealProd.symm (x, y), z) = _
    rw [Complex.equivRealProd_symm_apply]
  have hS : Orientation.map (Fin 3) S Canon.Skein.StandardBall.orientation =
      Canon.Skein.StandardBall.orientation := by
    rw [Orientation.map_eq_iff_det_pos _ _ (by simp [Module.finrank_prod])]
    have : (S : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = (1 / 10 : ℝ) • LinearMap.id := by
      ext <;> simp [S]
    rw [this, LinearMap.det_smul, LinearMap.det_id]
    norm_num
  have htrans (x : Orientation ℝ (ℝ × ℝ × ℝ) (Fin 3)) :
      Orientation.map (Fin 3) (S.trans L) x = Orientation.map (Fin 3) L
        (Orientation.map (Fin 3) S x) := by
    induction x using Module.Ray.ind with
    | h v hv => rfl
  have hre {n m : ℕ} (h : n = m) (h' : m = n) (x : Orientation ℝ (ℂ × ℝ) (Fin n)) :
      Orientation.reindex ℝ (ℂ × ℝ) (finCongr h') (Orientation.reindex ℝ (ℂ × ℝ) (finCongr h) x) =
        x := by
    subst h
    simp [Orientation.reindex_refl]
  let e : (ℝ × ℝ × ℝ) ≃L[ℝ] ℂ × ℝ := (S.trans L).toContinuousLinearEquiv
  let T : ℝ × ℝ × ℝ → ℂ × ℝ := fun y => ((4 : ℂ), (0 : ℝ)) + e y
  refine ⟨inferInstance, univ, T, isOpen_univ, fun _ => mem_univ _, ?_, ?_, fun p _ => ?_, ?_⟩
  · exact (contMDiff_iff_contDiff.2 (contDiff_const.add e.contDiff)).contMDiffOn
  · exact fun a _ b _ h => e.injective (add_left_cancel h)
  · refine ⟨e, ?_, ?_⟩
    · rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe]
      simp only [id, T]
      rw [fderiv_const_add, ContinuousLinearEquiv.fderiv]
    · change Orientation.map (Fin 3) (S.trans L) Canon.Skein.StandardBall.orientation = _
      rw [htrans, hS]
      exact (hre _ _ _).symm
  · intro q
    show _ = ((4 : ℂ), (0 : ℝ)) + L ((1 / 10 : ℝ) • ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)))
    rw [Prod.smul_mk, Prod.smul_mk, hL]
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
      simp [χ, SkeinCube.ofStandardBall, BasicClasper.modelChart] <;> ring

def stdBasic : BasicClasper 𝓘(ℝ, ℂ × ℝ) PlaneClasper.orientation where
  toFun := ⟨Subtype.val, continuous_subtype_val⟩
  injective := Subtype.val_injective
  mem_interior _ := by rw [ModelWithCorners.interior_eq_univ]; trivial
  chart_mem := ⟨χ, χ_mem_orientedCharts,
    SkeinCube.mem_isotopicBalls_self (SkeinCube.isTameBall_of_mem_orientedCharts _
      χ_mem_orientedCharts)⟩

theorem le_norm_of_sq {r : ℝ} (z : ℂ) (h : r ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : r ≤ ‖z‖ := by
  nlinarith [PlaneClasper.norm_sq_eq_re_sq_add_im_sq z, norm_nonneg z]

theorem bandY_sq_le (t : I) : PlaneClasper.bandY t ^ 2 ≤ 1 / 16 := by
  have h1 := t.2.1; have h2 := t.2.2
  unfold PlaneClasper.bandY
  nlinarith

theorem half_le_bandA (t : I) : 1 / 2 ≤ PlaneClasper.bandA t := by
  nlinarith [PlaneClasper.bandA_sq t, bandY_sq_le t, PlaneClasper.bandA_nonneg t]

theorem abs_bandY_le (t : I) : |PlaneClasper.bandY t| ≤ 1 / 4 := by
  have h1 := t.2.1; have h2 := t.2.2
  unfold PlaneClasper.bandY; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem bandFun_mem_modelEdge (p : I × I) :
    PlaneClasper.bandFun p ∈ BasicClasper.modelEdge := by
  obtain ⟨s, t⟩ := p
  have hs1 := s.2.1; have hs2 := s.2.2
  have ha := half_le_bandA t; have ha1 := PlaneClasper.bandA_le_one t
  have ha2 := PlaneClasper.bandA_sq t
  have c0 : BasicClasper.center 0 = -2 := rfl
  have c1 : BasicClasper.center 1 = 2 := rfl
  refine ⟨by rw [PlaneClasper.bandFun_im]; exact abs_bandY_le t, ?_, ?_, ?_, rfl⟩
  · rw [PlaneClasper.bandFun_re]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · rw [c0]
    refine le_norm_of_sq _ ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
      Complex.im_ofNat, PlaneClasper.bandFun_re, PlaneClasper.bandFun_im]
    have : PlaneClasper.bandA t ≤ (PlaneClasper.bandA t - 2) * (1 - 2 * s) - -2 := by nlinarith
    nlinarith
  · rw [c1]
    refine le_norm_of_sq _ ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat,
      PlaneClasper.bandFun_re, PlaneClasper.bandFun_im]
    have : PlaneClasper.bandA t ≤ -((PlaneClasper.bandA t - 2) * (1 - 2 * s) - 2) := by
      nlinarith
    nlinarith

theorem mem_range_bandFun {q : ℂ × ℝ} (hq : q ∈ BasicClasper.modelEdge) :
    q ∈ range PlaneClasper.bandFun := by
  obtain ⟨hy, hx, h0, h1, hz⟩ := hq
  have c0 : BasicClasper.center 0 = -2 := rfl
  have c1 : BasicClasper.center 1 = 2 := rfl
  rw [c0] at h0; rw [c1] at h1
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  set t : I := ⟨2 * q.1.im + 1 / 2, by linarith, by linarith⟩
  have ht : PlaneClasper.bandY t = q.1.im := by simp only [PlaneClasper.bandY, t]; ring
  have ha := half_le_bandA t; have ha2 := PlaneClasper.bandA_sq t
  rw [ht] at ha2
  have e0 := PlaneClasper.norm_sq_eq_re_sq_add_im_sq (q.1 - -2)
  have e1 := PlaneClasper.norm_sq_eq_re_sq_add_im_sq (q.1 - 2)
  simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat, neg_zero, sub_zero] at e0 e1
  have k0 : PlaneClasper.bandA t ≤ q.1.re + 2 := by nlinarith
  have k1 : PlaneClasper.bandA t ≤ 2 - q.1.re := by nlinarith
  have hd : (0 : ℝ) < 2 - PlaneClasper.bandA t := by linarith [PlaneClasper.bandA_le_one t]
  have l0 : -1 ≤ q.1.re / (2 - PlaneClasper.bandA t) := by rw [le_div_iff₀ hd]; linarith
  have l1 : q.1.re / (2 - PlaneClasper.bandA t) ≤ 1 := by rw [div_le_iff₀ hd]; linarith
  set s : I := ⟨(1 + q.1.re / (2 - PlaneClasper.bandA t)) / 2, by linarith, by linarith⟩
  refine ⟨(s, t), Prod.ext (Complex.ext ?_ ?_) hz.symm⟩
  · rw [PlaneClasper.bandFun_re]
    simp only [s]
    field_simp
    ring
  · rw [PlaneClasper.bandFun_im, ht]

theorem modelEdge_eq : BasicClasper.modelEdge = range PlaneClasper.bandFun :=
  Set.ext fun _ => ⟨mem_range_bandFun, by rintro ⟨p, rfl⟩; exact bandFun_mem_modelEdge p⟩

theorem modelEdge_subset_model : BasicClasper.modelEdge ⊆ BasicClasper.model := by
  rintro q ⟨hy, hx, h0, h1, hz⟩
  refine ⟨?_, by linarith, by linarith, by rw [hz]; norm_num⟩
  have := Complex.norm_le_abs_re_add_abs_im q.1
  linarith

theorem quarter_le_norm_sub (w c : ℂ) (h : 1 / 4 ≤ |w.re - c.re|) : 1 / 4 ≤ ‖w - c‖ :=
  h.trans (by simpa using Complex.abs_re_le_norm (w - c))

theorem modelLeaf_subset_model (i : Fin 2) :
    BasicClasper.modelLeaf i ⊆ BasicClasper.model := by
  rintro q ⟨h0, h1, hz⟩
  have c0 : BasicClasper.center 0 = -2 := rfl
  have c1 : BasicClasper.center 1 = 2 := rfl
  have a := Complex.abs_re_le_norm (q.1 - BasicClasper.center i)
  have b := norm_sub_norm_le q.1 (BasicClasper.center i)
  refine ⟨?_, ?_, ?_, by rw [hz]; norm_num⟩ <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, c0, c1, Complex.sub_re, Complex.neg_re,
      Complex.re_ofNat, norm_neg, Complex.norm_ofNat] at a b h0 h1 ⊢ <;>
    first
    | linarith
    | exact quarter_le_norm_sub _ _ (le_abs.2 (Or.inr (by
        simp only [Complex.neg_re, Complex.re_ofNat]; linarith [abs_le.1 (a.trans h1)])))
    | exact quarter_le_norm_sub _ _ (le_abs.2 (Or.inl (by
        simp only [Complex.neg_re, Complex.re_ofNat]; linarith [abs_le.1 (a.trans h1)])))

theorem stdBasic_edge : stdBasic.edge = range PlaneClasper.bandFun := by
  rw [BasicClasper.edge, ← modelEdge_eq]
  show Subtype.val '' _ = _
  rw [Subtype.image_preimage_coe, inter_eq_right.2 modelEdge_subset_model]

theorem stdBasic_leaf (i : Fin 2) : stdBasic.leaf i = BasicClasper.modelLeaf i := by
  rw [BasicClasper.leaf]
  show Subtype.val '' _ = _
  rw [Subtype.image_preimage_coe, inter_eq_right.2 (modelLeaf_subset_model i)]

theorem modelLeaf_one : BasicClasper.modelLeaf 1 = range (PlaneClasper.piece .leaf 1) := by
  ext ⟨w, h⟩
  constructor
  · rintro ⟨h0, h1, rfl⟩
    exact ⟨⟨w - BasicClasper.center 1, h0, h1⟩, Prod.ext (by simp [PlaneClasper.piece]) rfl⟩
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact ⟨by simpa [PlaneClasper.piece] using z.2.1, by simpa [PlaneClasper.piece] using z.2.2,
      rfl⟩

theorem modelLeaf_zero : BasicClasper.modelLeaf 0 =
    PlaneClasper.piece .diskLeaf 0 '' {z | 1 / 2 ≤ ‖(z : ℂ)‖} := by
  ext ⟨w, h⟩
  constructor
  · rintro ⟨h0, h1, rfl⟩
    refine ⟨⟨w - BasicClasper.center 0, Metric.mem_closedBall.2 (by simpa using h1)⟩, h0,
      Prod.ext (by simp [PlaneClasper.piece]) rfl⟩
  · rintro ⟨z, hz, hz'⟩
    rw [← hz']
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    exact ⟨by simpa [PlaneClasper.piece] using hz, by simpa [PlaneClasper.piece] using h1, rfl⟩

theorem twoLink_notMem_model (x : PlaneDiskLeafClasper.twoPattern.Source) :
    PlaneDiskLeafClasper.twoLink.toFun x ∉ BasicClasper.model := by
  rcases x with ⟨b, ζ⟩ | ⟨a, _⟩
  · change PlaneDiskLeafClasper.circ (b, ζ) ∉ BasicClasper.model
    rintro ⟨hn, h0, h1, hz⟩
    have hc := PlaneClasper.circle_re_sq_add_im_sq ζ
    have c0 : BasicClasper.center 0 = -2 := rfl
    have c1 : BasicClasper.center 1 = 2 := rfl
    rw [c0] at h0
    rw [c1] at h1
    simp only [PlaneDiskLeafClasper.circ] at hn h0 h1 hz
    rw [abs_le] at hz
    have hr := Complex.abs_re_le_norm
      (((-5 + PlaneDiskLeafClasper.shiftRe b + 3 * (ζ : ℂ).re : ℝ) : ℂ))
    rw [Complex.ofReal_re] at hr
    cases b
    · simp only [PlaneDiskLeafClasper.shiftRe, Bool.false_eq_true, ↓reduceIte,
        add_zero] at hn h0 hr
      have e : ((-5 + 3 * (ζ : ℂ).re : ℝ) : ℂ) - -2 = ((3 * (ζ : ℂ).re - 3 : ℝ) : ℂ) := by
        push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs] at h0
      have hre0 : 0 ≤ (ζ : ℂ).re := by
        have := (abs_le.1 (hr.trans hn)).1
        linarith
      have hre1 : (ζ : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (ζ : ℂ).im]
      rw [abs_of_nonpos (by linarith)] at h0
      nlinarith
    · simp only [PlaneDiskLeafClasper.shiftRe, ↓reduceIte] at hn h1 hr
      have e : ((-5 + 10 + 3 * (ζ : ℂ).re : ℝ) : ℂ) - 2 = ((3 * (ζ : ℂ).re + 3 : ℝ) : ℂ) := by
        push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
      have hre0 : (ζ : ℂ).re ≤ 0 := by
        have := (abs_le.1 (hr.trans hn)).2
        linarith
      have hre1 : -1 ≤ (ζ : ℂ).re := by nlinarith [sq_nonneg (ζ : ℂ).im]
      rw [abs_of_nonneg (by linarith)] at h1
      nlinarith
  · exact a.elim

theorem not_node_or_box (c : PlaneDiskLeafClasper.clasper.Constituent) :
    ¬ (PlaneDiskLeafClasper.clasper.kind c = .node ∨
      PlaneDiskLeafClasper.clasper.kind c = .box) := by
  rcases PlaneDiskLeafClasper.kind_cases c with h | h <;>
    rintro (h' | h') <;> rw [show PlaneDiskLeafClasper.clasper.kind c = _ from h] at h' <;>
    simp at h'

def holedSlab : Set (ℂ × ℝ) := {p | ‖p.1‖ ≤ 5 ∧ 1 / 4 ≤ ‖p.1 - 2‖ ∧ |p.2| ≤ 1}

theorem surface_subset_interior_holedSlab :
    PlaneDiskLeafClasper.clasper.surface ⊆ interior holedSlab := by
  have ho : IsOpen {p : ℂ × ℝ | ‖p.1‖ < 5 ∧ 1 / 4 < ‖p.1 - 2‖ ∧ |p.2| < 1} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const
        (continuous_norm.comp (continuous_fst.sub continuous_const))).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
  refine Subset.trans ?_ (interior_maximal (fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) ho)
  intro p hp
  change p ∈ (⋃ c : Fin 2, range (PlaneClasper.piece (PlaneDiskLeafClasper.kind c) c)) ∪
    ⋃ _ : Unit, range PlaneClasper.bandFun at hp
  simp only [mem_union, mem_iUnion, mem_range] at hp
  rcases hp with ⟨c, z, rfl⟩ | ⟨-, q, rfl⟩
  · have hz := PlaneClasper.norm_le_one_of_mem (PlaneDiskLeafClasper.kind_cases c) z
    have hc : ‖BasicClasper.center c‖ = 2 := by
      fin_cases c <;> simp [BasicClasper.center]
    refine ⟨?_, ?_, by simp [PlaneClasper.piece]⟩
    · calc ‖(PlaneClasper.piece (PlaneDiskLeafClasper.kind c) c z).1‖
          = ‖BasicClasper.center c + (z : ℂ)‖ := rfl
        _ ≤ ‖BasicClasper.center c‖ + ‖(z : ℂ)‖ := norm_add_le _ _
        _ < 5 := by linarith
    · change 1 / 4 < ‖BasicClasper.center c + (z : ℂ) - 2‖
      fin_cases c
      · have e : BasicClasper.center 0 + (z : ℂ) - 2 = (z : ℂ) - 4 := by
          simp [BasicClasper.center]; ring
        show 1 / 4 < ‖BasicClasper.center 0 + (z : ℂ) - 2‖
        rw [e]
        have := norm_sub_norm_le (4 : ℂ) (z : ℂ)
        rw [norm_sub_rev] at this
        simp only [Complex.norm_ofNat] at this
        linarith
      · have e : BasicClasper.center 1 + (z : ℂ) - 2 = (z : ℂ) := by
          simp [BasicClasper.center]
        show 1 / 4 < ‖BasicClasper.center 1 + (z : ℂ) - 2‖
        rw [e]
        have := z.2.1
        change 1 / 2 ≤ ‖(z : ℂ)‖ at this
        linarith
  · have hy := abs_bandY_le q.2
    have ha := half_le_bandA q.2
    have ha1 := PlaneClasper.bandA_le_one q.2
    have hs : |1 - 2 * (q.1 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [q.1.2.2], by linarith [q.1.2.1]⟩
    have hm : |(PlaneClasper.bandA q.2 - 2) * (1 - 2 * (q.1 : ℝ))| ≤ 3 / 2 := by
      rw [abs_mul, abs_of_neg (by linarith : PlaneClasper.bandA q.2 - 2 < 0)]
      nlinarith [abs_nonneg (1 - 2 * (q.1 : ℝ))]
    refine ⟨?_, ?_, by simp [PlaneClasper.bandFun]⟩
    · have h1 := Complex.norm_le_abs_re_add_abs_im (PlaneClasper.bandFun q).1
      rw [PlaneClasper.bandFun_re, PlaneClasper.bandFun_im] at h1
      linarith
    · have h1 := Complex.abs_re_le_norm ((PlaneClasper.bandFun q).1 - 2)
      rw [Complex.sub_re, PlaneClasper.bandFun_re, Complex.re_ofNat] at h1
      have := (abs_le.1 hm).2
      rw [abs_of_neg (by linarith)] at h1
      linarith

def replacement : PlaneDiskLeafClasper.clasper.BasicReplacement PlaneClasper.orientation where
  nbhd := holedSlab
  surface_subset := surface_subset_interior_holedSlab
  basic _ := stdBasic
  nbhd_subset _ := by
    rintro _ ⟨p, rfl⟩
    exact ⟨p.2.1, p.2.2.2.1, p.2.2.2.2⟩
  disjoint e e' h := (h (Subsingleton.elim (α := Unit) e e')).elim
  basic_ne_link _ p x h := twoLink_notMem_model x (h ▸ p.2)
  nodeChart c h := (not_node_or_box c h).elim
  nodeChart_injective c h := (not_node_or_box c h).elim
  nodeChart_mem c h := (not_node_or_box c h).elim
  nodeChart_piece c h := (not_node_or_box c h).elim
  range_nodeChart_subset c h := (not_node_or_box c h).elim
  nodeChart_ne_link c h := (not_node_or_box c h).elim
  nodeChart_disjoint c h := (not_node_or_box c h).elim
  nodeChart_inter_surface c h := (not_node_or_box c h).elim
  edge_mem e s t _ := by rw [stdBasic_edge]; exact mem_range_self _
  edge_subset e := by rw [stdBasic_edge]; exact subset_union_left
  leaf_eq e b h := by
    cases b
    · exact absurd h (by simp [PlaneDiskLeafClasper.clasper, PlaneDiskLeafClasper.kind,
        PlaneClasper.target])
    · exact (stdBasic_leaf 1).trans modelLeaf_one
  diskLeaf_eq e b h := by
    cases b
    · refine ⟨1 / 2, by norm_num, by norm_num, fun z x hx => ?_, ?_⟩
      · rw [PlaneDiskLeafClasper.eq_zero_of_piece_zero_eq z x hx, norm_zero]
        norm_num
      · exact (stdBasic_leaf 0).trans modelLeaf_zero
    · exact absurd h (by simp [PlaneDiskLeafClasper.clasper, PlaneDiskLeafClasper.kind,
        PlaneClasper.target])
  node_eq c h := (not_node_or_box c (.inl h)).elim
  box_eq c h := (not_node_or_box c (.inr h)).elim

theorem twoLink_mem_tubeExterior (x : PlaneDiskLeafClasper.twoPattern.Source) :
    PlaneDiskLeafClasper.twoLink.toFun x ∈ replacement.link.tubeExterior := by
  simp only [FramedLink.tubeExterior, mem_compl_iff, mem_iUnion, mem_image, not_exists,
    not_and]
  intro k y _ hy
  apply twoLink_notMem_model x
  rw [← hy]
  exact (BasicClasper.modelClasp.toFun k.2 y).2

def tameIn (V : HandlebodyUnion 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) (hV : holedSlab ⊆ interior V.carrier)
    (Φ : (ℂ × ℝ) ≃ₜ replacement.Surgery)
    (hΦ : ∀ x ∉ interior V.carrier,
      ∃ h : x ∈ replacement.link.tubeExterior, Φ x = Quot.mk _ (.inl ⟨x, h⟩)) :
    PlaneDiskLeafClasper.clasper.TameIn PlaneClasper.orientation V :=
  ⟨replacement, hV, twoLink_mem_tubeExterior, Φ, hΦ⟩

theorem quarter_le_norm (p : handlebodyModel 1) : 1 / 4 ≤ ‖(p : ℂ × ℝ).1‖ := by
  have := p.2.2.1 0
  simpa using this

def torusMap : C(handlebodyModel 1, ℂ × ℝ) :=
  ⟨fun p => (2 + (((9 / 2 - 1 / ‖(p : ℂ × ℝ).1‖ : ℝ)) : ℂ) * (p : ℂ × ℝ).1, 2 * (p : ℂ × ℝ).2),
    by
      have hn : Continuous fun p : handlebodyModel 1 => ‖(p : ℂ × ℝ).1‖ := by fun_prop
      have hd : Continuous fun p : handlebodyModel 1 => 1 / ‖(p : ℂ × ℝ).1‖ :=
        continuous_const.div hn fun p => by linarith [quarter_le_norm p]
      fun_prop⟩

theorem norm_radial {w : ℂ} (hw : 1 / 4 ≤ ‖w‖) :
    ‖(((9 / 2 - 1 / ‖w‖ : ℝ)) : ℂ) * w‖ = 9 / 2 * ‖w‖ - 1 := by
  have hpos : 0 < ‖w‖ := by linarith
  have hc : 0 ≤ 9 / 2 - 1 / ‖w‖ := by
    rw [sub_nonneg, div_le_iff₀ hpos]
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  field_simp

theorem torusMap_injective : Function.Injective torusMap := by
  rintro ⟨⟨w, h⟩, hp⟩ ⟨⟨w', h'⟩, hp'⟩ e
  simp only [torusMap, ContinuousMap.coe_mk, Prod.mk.injEq, add_right_inj] at e
  obtain ⟨e1, e2⟩ := e
  have hw := quarter_le_norm ⟨(w, h), hp⟩
  have hw' := quarter_le_norm ⟨(w', h'), hp'⟩
  simp only at hw hw'
  have hn := congrArg norm e1
  rw [norm_radial hw, norm_radial hw'] at hn
  have hnn : ‖w‖ = ‖w'‖ := by linarith
  rw [hnn] at e1
  have hc : (((9 / 2 - 1 / ‖w'‖ : ℝ)) : ℂ) ≠ 0 := by
    have hpos : 0 < ‖w'‖ := by linarith
    have : 0 < 9 / 2 - 1 / ‖w'‖ := by
      rw [sub_pos, div_lt_iff₀ hpos]
      linarith
    exact_mod_cast this.ne'
  have hww : w = w' := mul_left_cancel₀ hc e1
  have hhh : h = h' := by linarith
  subst hww hhh
  rfl

def solidTorus : HandlebodyUnion 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  ι := Unit
  genus _ := 1
  toFun _ := torusMap
  injective := by
    rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩ h
    exact Sigma.ext rfl (heq_of_eq (torusMap_injective h))
  mem_interior _ _ := by rw [ModelWithCorners.interior_eq_univ]; trivial

theorem mem_carrier {q : ℂ × ℝ} (h1 : 1 / 8 ≤ ‖q.1 - 2‖) (h2 : ‖q.1 - 2‖ ≤ 8)
    (h3 : |q.2| ≤ 2) : q ∈ solidTorus.carrier := by
  set ρ := ‖q.1 - 2‖ with hρ
  have hρpos : 0 < ρ := by linarith
  set r : ℝ := (ρ + 1) / (9 / 2) with hr
  have hr1 : 1 / 4 ≤ r := by rw [hr, le_div_iff₀ (by norm_num)]; linarith
  have hr2 : r ≤ 2 := by rw [hr, div_le_iff₀ (by norm_num)]; linarith
  set w : ℂ := ((r / ρ : ℝ) : ℂ) * (q.1 - 2) with hwd
  have hw : ‖w‖ = r := by
    rw [hwd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) hρpos.le), ← hρ]
    field_simp
  have hmem : (w, q.2 / 2) ∈ handlebodyModel 1 := by
    refine ⟨by rw [hw]; exact_mod_cast hr2, fun k => ?_, ?_⟩
    · fin_cases k
      simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, sub_self, Complex.ofReal_zero,
        sub_zero]
      rw [hw]
      exact hr1
    · rw [abs_div, abs_two]
      linarith
  refine mem_iUnion.2 ⟨(), ⟨⟨(w, q.2 / 2), hmem⟩, ?_⟩⟩
  change (2 + (((9 / 2 - 1 / ‖w‖ : ℝ)) : ℂ) * w, 2 * (q.2 / 2)) = q
  refine Prod.ext ?_ (by ring)
  rw [hw, hwd, ← mul_assoc, ← Complex.ofReal_mul]
  have hs : (9 / 2 - 1 / r) * (r / ρ) = 1 := by
    have hr0 : r ≠ 0 := by linarith
    field_simp
    rw [hr]
    field_simp
    ring
  rw [hs, Complex.ofReal_one, one_mul]
  ring

theorem holedSlab_subset_interior : holedSlab ⊆ interior solidTorus.carrier := by
  have ho : IsOpen {p : ℂ × ℝ | 1 / 8 < ‖p.1 - 2‖ ∧ ‖p.1 - 2‖ < 8 ∧ |p.2| < 2} :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_const))).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const))
        continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
  refine Subset.trans ?_ (interior_maximal
    (fun p hp => mem_carrier hp.1.le hp.2.1.le hp.2.2.le) ho)
  rintro p ⟨h1, h2, h3⟩
  have := norm_sub_le p.1 2
  simp only [Complex.norm_ofNat] at this
  refine ⟨by linarith, by linarith, by linarith⟩

theorem surface_subset_interior_solidTorus :
    PlaneDiskLeafClasper.clasper.surface ⊆ interior solidTorus.carrier :=
  surface_subset_interior_holedSlab.trans (interior_subset.trans holedSlab_subset_interior)

theorem isCompact_handlebodyModel_one : IsCompact (handlebodyModel 1) := by
  have hc : IsClosed (handlebodyModel 1) := by
    have : handlebodyModel 1 = {p : ℂ × ℝ | ‖p.1‖ ≤ 2 ∧ 1 / 4 ≤ ‖p.1‖ ∧ |p.2| ≤ 1} := by
      ext p
      simp only [handlebodyModel, Nat.cast_one, Fin.forall_fin_one, Fin.val_zero,
        Nat.cast_zero, mul_zero, zero_add, sub_self, Complex.ofReal_zero, sub_zero, mem_ofPred_eq]
      norm_num
    rw [this]
    exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_const))
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 3)).subset fun p hp => ?_
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  have h1 : ‖p.1‖ ≤ 2 := by
    have := hp.1
    norm_num at this
    linarith
  have h3 := hp.2.2
  rw [Real.norm_eq_abs]
  exact max_le (by linarith) (by linarith)

theorem isCompact_solidTorus : IsCompact solidTorus.carrier := by
  have : CompactSpace (handlebodyModel 1) :=
    isCompact_iff_compactSpace.1 isCompact_handlebodyModel_one
  have h : solidTorus.carrier = range torusMap := by
    change (⋃ _ : Unit, range torusMap) = range torusMap
    exact iUnion_const _
  rw [h]
  exact isCompact_range torusMap.continuous

def tameInSolidTorus (Φ : (ℂ × ℝ) ≃ₜ replacement.Surgery)
    (hΦ : ∀ x ∉ interior solidTorus.carrier,
      ∃ h : x ∈ replacement.link.tubeExterior, Φ x = Quot.mk _ (.inl ⟨x, h⟩)) :
    PlaneDiskLeafClasper.clasper.TameIn PlaneClasper.orientation solidTorus :=
  tameIn solidTorus holedSlab_subset_interior Φ hΦ

end PlaneDiskLeafReplacement
