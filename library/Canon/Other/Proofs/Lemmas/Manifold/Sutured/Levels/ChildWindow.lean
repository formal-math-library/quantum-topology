import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.FilmEnds
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.RadialIn

/-!
# The children of a radial sheet in the window

Where a sheet is radial in a product of the window, the filled sutures of a thin child are lines
at zeros of two functions of the point of the normal disc whose differentials are independent, in
the order of those at the filled sutures of the parent. So the child lies in the window. The
product is kept by changes of the sheet off it, and there the rim has witnesses.

## Main results

* `Canon.Sutured.IsRadialIn.isInWindow`
* `Canon.Sutured.IsRadialIn.disjoint_side`
* `Canon.Sutured.IsRadialIn.congr_edge`
* `Canon.Sutured.IsRadialIn.exists_witness`
* `Canon.Sutured.IsRadialIn.eventually_isInWindow`
-/

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {W : Window K} {Q : Piece SphereThree} {φ : SphereThree → ℂ}

/-- For a compact space the points over which a whole fibre is in an open set form an open set. -/
private theorem isOpen_setOf_forall {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] {T : Set (X × Y)} (hT : IsOpen T) : IsOpen {y | ∀ x, (x, y) ∈ T} := by
  have h : {y | ∀ x, (x, y) ∈ T} = (Prod.snd '' Tᶜ)ᶜ := by
    ext y
    simp
  rw [h]
  exact (isClosedMap_snd_of_compactSpace _ hT.isClosed_compl).isOpen_compl

/-! ### The data of a radial sheet -/

/-- The data of a sheet that is radial in a product of the window, by name. -/
private structure Radial (W : Window K) (P : Piece SphereThree) (φ : SphereThree → ℂ)
    (points : Finset ℂ) (V : Set ℂ) (H S : ℂ → ℝ) (F : ℂ → ℂ) (e : ℝ) : Prop where
  isOpen : IsOpen V
  subset_tips : V ⊆ W.tips
  points_subset : (points : Set ℂ) ⊆ V
  filled_eq : P.filled = W.tube '' (univ ×ˢ (points : Set ℂ))
  eq : ∀ θ, ∀ w ∈ V, P.height (W.tube (θ, w)) = H w ∧ P.sign (W.tube (θ, w)) = S w ∧
    φ (W.tube (θ, w)) = F w
  radial : ∀ w ∈ V, 0 < fderiv ℝ H w w ∧ fderiv ℝ F w w = 0
  ray : ∀ θ, ∀ w ∈ V, ∀ s ∈ Ico (0 : ℝ) 1, W.tube (θ, s • w) ∉ P.side ∨
    s • w ∈ V ∧ F (s • w) = F w ∧ H (s • w) < H w
  turn_filled : ∀ w ∈ points, 0 < e * (fderiv ℝ H w w * fderiv ℝ S w (Complex.I * w) -
    fderiv ℝ H w (Complex.I * w) * fderiv ℝ S w w)
  turn_rim : ∀ w ∈ V, H w = 0 → F w = 1 → 0 < e * (fderiv ℝ F w (Complex.I * w)).im
  arc : ∀ y, P.IsParallelToFilled φ y → ∃ (θ : Circle) (g : ℝ → ℂ), ContinuousOn g (Icc 0 1) ∧
    InjOn g (Icc 0 1) ∧ y = W.tube (θ, g 0) ∧ g 1 ∈ points ∧
    ∀ t ∈ Ico (0 : ℝ) 1, g t ∈ V ∧ H (g t) = 0 ∧ S (g t) ≠ 0

private theorem IsRadialIn.exists_data (hr : IsRadialIn W Q φ) :
    ∃ points V H S F e, Radial W Q φ points V H S F e := by
  obtain ⟨points, V, H, S, F, h1, h2, h3, h4, h5, h6, h7, ⟨e, h8, h9⟩, h10⟩ := hr
  exact ⟨points, V, H, S, F, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

namespace Radial

variable {points : Finset ℂ} {V : Set ℂ} {H S : ℂ → ℝ} {F : ℂ → ℂ} {e : ℝ}
  (h : Radial W Q φ points V H S F e)
include h

private theorem height_points {w : ℂ} (hw : w ∈ points) : H w = 0 ∧ S w = 0 := by
  have hmem : W.tube (1, w) ∈ Q.filled :=
    h.filled_eq ▸ mem_image_of_mem W.tube (mk_mem_prod (mem_univ _) hw)
  obtain ⟨hH, hS⟩ := Q.filled_subset hmem
  obtain ⟨e₁, e₂, -⟩ := h.eq 1 w (h.points_subset hw)
  exact ⟨e₁.symm.trans hH, e₂.symm.trans hS⟩

private theorem segment_notMem {w : ℂ} (hw : w ∈ V) (hH : H w ≤ 0) (θ : Circle) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : W.tube (θ, s • w) ∉ Q.side := fun hside => by
  rcases h.ray θ w hw s hs with hout | ⟨hV, -, hlt⟩
  · exact hout hside
  · have h0 : 0 ≤ H (s • w) := (h.eq θ _ hV).1 ▸ hside
    linarith

private theorem tube_mem_edge {w : ℂ} (hw : w ∈ V) (hH : H w = 0) (θ : Circle) :
    W.tube (θ, w) ∈ Q.edge :=
  show Q.height _ = 0 from (h.eq θ w hw).1.trans hH

/-- The product shrinks to an open set that holds the filled lines and the arcs, if the sheet is
kept there and on the edge. -/
private theorem restrict {ψ : SphereThree → ℂ} {O : Set ℂ} (hO : IsOpen O) (hOV : O ⊆ V)
    (hedge : EqOn ψ φ Q.edge) (hψ : ∀ θ, ∀ w ∈ O, ψ (W.tube (θ, w)) = φ (W.tube (θ, w)))
    (hpts : (points : Set ℂ) ⊆ O)
    (harc : ∀ y, Q.IsParallelToFilled φ y → ∃ (θ : Circle) (g : ℝ → ℂ), ContinuousOn g (Icc 0 1) ∧
      InjOn g (Icc 0 1) ∧ y = W.tube (θ, g 0) ∧ g 1 ∈ points ∧
      ∀ t ∈ Ico (0 : ℝ) 1, g t ∈ O ∧ H (g t) = 0 ∧ S (g t) ≠ 0) : IsRadialIn W Q ψ := by
  set T : Set ((Circle × Icc (0 : ℝ) 1) × ℂ) :=
    {q | W.tube (q.1.1, (q.1.2 : ℝ) • q.2) ∉ Q.side} ∪ {q | (q.1.2 : ℝ) • q.2 ∈ O}
  have hT : IsOpen T := (Q.isCompact_side.isClosed.isOpen_compl.preimage
    (W.contMDiff_tube.continuous.comp (by fun_prop))).union (hO.preimage (by fun_prop))
  set V' := O ∩ {w | ∀ p, (p, w) ∈ T}
  have hV' : IsOpen V' := hO.inter (isOpen_setOf_forall hT)
  have hzero : ∀ w ∈ O, H w = 0 → w ∈ V' := fun w hw hH => ⟨hw, fun ⟨θ, s⟩ => by
    rcases s.2.2.lt_or_eq with hs | hs
    · exact .inl (h.segment_notMem (hOV hw) hH.le θ ⟨s.2.1, hs⟩)
    · exact .inr (show (s : ℝ) • w ∈ O by rwa [hs, one_smul])⟩
  refine ⟨points, V', H, S, F, hV', fun w hw => h.subset_tips (hOV hw.1),
    fun w hw => hzero w (hpts hw) (h.height_points hw).1, h.filled_eq, fun θ w hw => ?_,
    fun w hw => h.radial w (hOV hw.1), fun θ w hw s hs => ?_,
    ⟨e, h.turn_filled, fun w hw => h.turn_rim w (hOV hw.1)⟩, fun y hy => ?_⟩
  · obtain ⟨e₁, e₂, e₃⟩ := h.eq θ w (hOV hw.1)
    exact ⟨e₁, e₂, (hψ θ w hw.1).trans e₃⟩
  · by_cases hside : W.tube (θ, s • w) ∈ Q.side
    · obtain ⟨-, hF, hlt⟩ := (h.ray θ w (hOV hw.1) s hs).resolve_left fun hc => hc hside
      refine .inr ⟨⟨(hw.2 (θ, ⟨s, hs.1, hs.2.le⟩)).resolve_left fun hc => hc hside,
        fun ⟨θ', s'⟩ => ?_⟩, hF, hlt⟩
      have h' := hw.2 (θ', ⟨s' * s, mul_nonneg s'.2.1 hs.1,
        (mul_le_mul s'.2.2 hs.2.le hs.1 zero_le_one).trans (one_mul 1).le⟩)
      simpa [T, smul_smul, mul_assoc] using h'
    · exact .inl hside
  · have hrim : Q.rim ψ = Q.rim φ := ext fun z =>
      ⟨fun hz => ⟨hz.1, (hedge hz.1).symm.trans hz.2⟩, fun hz => ⟨hz.1, (hedge hz.1).trans hz.2⟩⟩
    obtain ⟨θ, g, hgc, hgi, hy0, hg1, hg⟩ :=
      harc y ((Piece.isParallelToFilled_congr hrim).1 hy)
    exact ⟨θ, g, hgc, hgi, hy0, hg1, fun t ht =>
      ⟨hzero _ (hg t ht).1 (hg t ht).2.1, (hg t ht).2⟩⟩

omit h in
/-- A function of the product is as smooth as its source. -/
private theorem contDiffOn_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SphereThree → E} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ f) {G : ℂ → E}
    (hG : ∀ w ∈ V, f (W.tube (1, w)) = G w) : ContDiffOn ℝ ∞ G V :=
  (contMDiff_iff_contDiff.1 (hf.comp (W.contMDiff_tube.comp
    (contMDiff_const.prodMk contMDiff_id)))).contDiffOn.congr fun w hw => (hG w hw).symm

private theorem contDiffOn_height : ContDiffOn ℝ ∞ H V :=
  contDiffOn_of_eq Q.isCompactSide.contMDiff fun w hw => (h.eq 1 w hw).1

private theorem contDiffOn_sign : ContDiffOn ℝ ∞ S V :=
  contDiffOn_of_eq Q.contMDiff_sign fun w hw => (h.eq 1 w hw).2.1

private theorem contDiffOn_sheet (hφ : Q.IsSheet φ) : ContDiffOn ℝ ∞ F V :=
  contDiffOn_of_eq hφ.contMDiff fun w hw => (h.eq 1 w hw).2.2

end Radial

/-! ### The knot, and changes of the sheet -/

/-- The piece of a sheet that is radial in the window lies in the window. -/
theorem IsRadialIn.isInWindow (hr : IsRadialIn W Q φ) : IsInWindow W Q := by
  obtain ⟨points, V, H, S, F, e, h⟩ := hr.exists_data
  exact ⟨points, V, H, S, h.isOpen,
    fun w hw => ⟨h.points_subset hw, h.subset_tips (h.points_subset hw)⟩, h.filled_eq,
    fun θ w hw => ⟨(h.eq θ w hw).1, (h.eq θ w hw).2.1⟩,
    fun w hw => (h.radial w (h.points_subset hw)).1,
    fun θ w hw s hs => h.segment_notMem (h.points_subset hw) (h.height_points hw).1.le θ hs,
    e, h.turn_filled⟩

/-- The piece is off the knot. -/
theorem IsRadialIn.disjoint_side (hr : IsRadialIn W Q φ) (hf : Q.filled.Nonempty) :
    Disjoint Q.side K.1.sphereImage :=
  hr.isInWindow.disjoint_side hf

/-- The product is kept with the sheet near the edge. -/
theorem IsRadialIn.congr_edge (hr : IsRadialIn W Q φ) {ψ : SphereThree → ℂ}
    (he : ∃ U, IsOpen U ∧ Q.edge ⊆ U ∧ EqOn ψ φ U) : IsRadialIn W Q ψ := by
  obtain ⟨U, hU, hQU, hψ⟩ := he
  obtain ⟨points, V, H, S, F, e, h⟩ := hr.exists_data
  refine h.restrict (O := V ∩ {w | ∀ θ, W.tube (θ, w) ∈ U})
    (h.isOpen.inter (isOpen_setOf_forall (T := W.tube ⁻¹' U)
      (hU.preimage W.contMDiff_tube.continuous))) inter_subset_left (hψ.mono hQU)
    (fun θ w hw => hψ (hw.2 θ)) (fun w hw => ⟨h.points_subset hw, fun θ => hQU
      (h.tube_mem_edge (h.points_subset hw) (h.height_points hw).1 θ)⟩) fun y hy => ?_
  obtain ⟨θ, g, hgc, hgi, hy0, hg1, hg⟩ := h.arc y hy
  exact ⟨θ, g, hgc, hgi, hy0, hg1, fun t ht =>
    ⟨⟨(hg t ht).1, fun z => hQU (h.tube_mem_edge (hg t ht).1 (hg t ht).2.1 z)⟩, (hg t ht).2⟩⟩

/-! ### Zeros of two functions of the point of the disc -/

/-- A compact set of common zeros at which the differentials of two functions are independent is
finite. -/
private theorem finite_zeros {Z : Set ℂ} (hZ : IsCompact Z) {A B : ℂ → ℝ}
    (hzero : ∀ w ∈ Z, A w = 0 ∧ B w = 0)
    (hd : ∀ w ∈ Z, w ≠ 0 ∧ DifferentiableAt ℝ A w ∧ DifferentiableAt ℝ B w ∧
      fderiv ℝ A w w * fderiv ℝ B w (Complex.I * w) -
        fderiv ℝ A w (Complex.I * w) * fderiv ℝ B w w ≠ 0) : Z.Finite := by
  refine hZ.finite (isDiscrete_iff_nhdsNE.2 fun w hw => Filter.inf_principal_eq_bot.2 ?_)
  obtain ⟨hw0, hA, hB, hdet⟩ := hd w hw
  have hg := hA.hasFDerivAt.prodMk hB.hasFDerivAt
  set L := (fderiv ℝ A w).prod (fderiv ℝ B w)
  have hinj : (L : ℂ →ₗ[ℝ] ℝ × ℝ).ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
    have hv' : v = (v / w).re • w + (v / w).im • (Complex.I * w) := by
      conv_lhs => rw [← div_mul_cancel₀ v hw0, ← Complex.re_add_im (v / w)]
      simp only [Complex.real_smul]
      ring
    have h1 : fderiv ℝ A w v = 0 := congrArg Prod.fst hv
    have h2 : fderiv ℝ B w v = 0 := congrArg Prod.snd hv
    rw [hv', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1 h2
    have ha : (v / w).re = 0 := mul_left_cancel₀ hdet (by
      linear_combination fderiv ℝ B w (Complex.I * w) * h1 - fderiv ℝ A w (Complex.I * w) * h2)
    have hb : (v / w).im = 0 := mul_left_cancel₀ hdet (by
      linear_combination fderiv ℝ A w w * h2 - fderiv ℝ B w w * h1)
    rw [hv', ha, hb, zero_smul, zero_smul, add_zero]
  obtain ⟨c, -, hc⟩ := (L : ℂ →ₗ[ℝ] ℝ × ℝ).exists_antilipschitzWith hinj
  filter_upwards [hg.eventually_ne (c := ((0 : ℝ), (0 : ℝ))) ⟨c, hc⟩] with z hz hzZ
  exact hz (Prod.ext (hzero z hzZ).1 (hzero z hzZ).2)

/-! ### Witnesses -/

/-- Near the product, on which the sheet may be fixed, the rim has witnesses already. -/
theorem IsRadialIn.exists_witness (hr : IsRadialIn W Q φ) (hφ : Q.IsSheet φ) :
    ∃ A : Set SphereThree, IsClosed A ∧
      (∀ ψ, EqOn ψ φ (A ∪ Q.edge) → IsRadialIn W Q ψ) ∧
      ∀ x ∈ Q.rim φ ∩ A, ∀ (σ : ℝ), σ ^ 2 = 1 →
        (levelHeight x ∈ Icc W.bottom W.top ∨ σ = 1 ∧ levelHeight x ∈ Icc W.low W.bottom ∨
          σ = -1 ∧ levelHeight x ∈ Icc W.top W.high) →
        ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) levelHeight x w = 1 ∧
          mvfderiv (𝓡 3) (fun y => (φ y).im) x w = 0 ∧
            0 < σ * mvfderiv (𝓡 3) Q.height x w := by
  obtain ⟨points, V, H, S, F, e, h⟩ := hr.exists_data
  have hemb : IsOpenEmbedding W.tube := W.seifert.1.isOpenEmbedding
  -- the parallel circles are finitely many
  set Z : Set ℂ := Prod.snd '' (W.tube ⁻¹' {y | Q.IsParallelToFilled φ y})
  have hsub : {y | Q.IsParallelToFilled φ y} ⊆ W.tube '' (univ ×ˢ V) := fun y hy => by
    obtain ⟨θ, g, -, -, hy0, -, hg⟩ := h.arc y hy
    exact ⟨(θ, g 0), ⟨mem_univ _, (hg 0 ⟨le_rfl, one_pos⟩).1⟩, hy0.symm⟩
  have hpar : IsCompact {y | Q.IsParallelToFilled φ y} := by
    have hc := hφ.isCompact_filmEnd.1
    refine hc.of_isClosed_subset ?_ subset_union_right
    refine isClosed_of_closure_subset fun y hy => ?_
    have hmem := closure_minimal (subset_union_right (s := Q.filled)) hc.isClosed hy
    refine hmem.resolve_left fun hf => hφ.ne_one_of_filled y hf ?_
    exact (closure_minimal (fun z hz => (hz.1.2 : φ z = 1))
      (isClosed_eq hφ.contMDiff.continuous continuous_const) hy :)
  have hZV : ∀ w ∈ Z, w ∈ V ∧ H w = 0 ∧ F w = 1 := by
    rintro _ ⟨⟨θ, w⟩, hp, rfl⟩
    obtain ⟨⟨θ', w'⟩, ⟨-, hw'⟩, he'⟩ := hsub hp
    obtain rfl : w' = w := congrArg Prod.snd (hemb.injective he')
    exact ⟨hw', (h.eq θ w' hw').1.symm.trans hp.1.1, (h.eq θ w' hw').2.2.symm.trans hp.1.2⟩
  have hZc : IsCompact Z := (hemb.isInducing.isCompact_preimage' hpar
    (hsub.trans (image_subset_range _ _))).image continuous_snd
  have hZf : Z.Finite := finite_zeros hZc (A := H) (B := fun w => (F w).im)
    (fun w hw => ⟨(hZV w hw).2.1, by simp [(hZV w hw).2.2]⟩) fun w hw => by
      obtain ⟨hwV, hH, hF⟩ := hZV w hw
      have hFd : DifferentiableAt ℝ F w :=
        ((h.contDiffOn_sheet hφ).differentiableOn (by simp)).differentiableAt
          (h.isOpen.mem_nhds hwV)
      have him : fderiv ℝ (fun w => (F w).im) w = Complex.imCLM.comp (fderiv ℝ F w) :=
        (Complex.imCLM.hasFDerivAt.comp w hFd.hasFDerivAt).fderiv
      refine ⟨(W.norm_tips w (h.subset_tips hwV)).1,
        (h.contDiffOn_height.differentiableOn (by simp)).differentiableAt (h.isOpen.mem_nhds hwV),
        Complex.imCLM.differentiableAt.comp w hFd, ?_⟩
      rw [him, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, (h.radial w hwV).2]
      simp only [map_zero, mul_zero, sub_zero, Complex.imCLM_apply]
      exact mul_ne_zero (h.radial w hwV).1.ne'
        (right_ne_zero_of_mul (h.turn_rim w hwV hH hF).ne')
  -- chosen arcs, in a compact part of the product
  have hch : ∀ w ∈ Z, ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g 0 = w ∧
      g 1 ∈ points ∧ ∀ t ∈ Ico (0 : ℝ) 1, g t ∈ V ∧ H (g t) = 0 ∧ S (g t) ≠ 0 := by
    rintro _ ⟨⟨θ, w⟩, hp, rfl⟩
    obtain ⟨θ', g, hgc, hgi, he', hg1, hg⟩ := h.arc _ hp
    exact ⟨g, hgc, hgi, (congrArg Prod.snd (hemb.injective he')).symm, hg1, hg⟩
  choose! g hgc hgi hg0 hg1 hg using hch
  set Γ : Set ℂ := ↑points ∪ ⋃ w ∈ Z, g w '' Icc 0 1
  have hΓ : IsCompact Γ := points.finite_toSet.isCompact.union
    (hZf.isCompact_biUnion fun w hw => isCompact_Icc.image_of_continuousOn (hgc w hw))
  have hΓV : Γ ⊆ V := union_subset h.points_subset <| iUnion₂_subset fun w hw => by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.lt_or_eq with h1 | rfl
    · exact (hg w hw t ⟨ht.1, h1⟩).1
    · exact h.points_subset (hg1 w hw)
  obtain ⟨C, hC, hΓC, hCV⟩ := exists_compact_between hΓ h.isOpen hΓV
  refine ⟨W.tube '' (univ ×ˢ C), ((isCompact_univ.prod hC).image hemb.continuous).isClosed,
    fun ψ hψ => h.restrict isOpen_interior (interior_subset.trans hCV)
      (hψ.mono subset_union_right) (fun θ w hw => hψ (.inl ⟨(θ, w),
        ⟨mem_univ _, interior_subset hw⟩, rfl⟩)) (fun w hw => hΓC (.inl hw))
      fun y hy => ?_, ?_⟩
  · obtain ⟨⟨θ, w⟩, -, rfl⟩ := hsub hy
    have hwZ : w ∈ Z := ⟨(θ, w), hy, rfl⟩
    exact ⟨θ, g w, hgc w hwZ, hgi w hwZ, by rw [hg0 w hwZ], hg1 w hwZ, fun t ht =>
      ⟨hΓC (.inr (mem_iUnion₂.2 ⟨w, hwZ, t, Ico_subset_Icc_self ht, rfl⟩)), (hg w hwZ t ht).2⟩⟩
  rintro _ ⟨hrim, ⟨θ, w⟩, ⟨-, hwC⟩, rfl⟩ σ hσ hlev
  obtain ⟨u, rfl⟩ := Circle.exp_surjective θ
  have hwV := hCV hwC
  obtain ⟨hw0, hw1⟩ := W.norm_tips w (h.subset_tips hwV)
  have hz : tubeHeight W.tube (u, w) = levelHeight (W.tube (Circle.exp u, w)) := rfl
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have hcase : deriv (fun v => tubeHeight W.tube (v, w)) u = 0 →
      0 < σ * fderiv ℝ (tubeHeight W.tube) (u, w) (0, w) := fun hu => by
    rcases hlev with hmid | ⟨rfl, hlow⟩ | ⟨rfl, hhigh⟩
    · -- straight levels are crossed along the core
      exfalso
      have hd := W.differentiable_tubeHeight (u, w)
      have hflat : ∀ v : ℂ, fderiv ℝ (tubeHeight W.tube) (u, w) (0, v) = 0 := fun v => by
        have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) u).prodMk
            (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w)) (by simp)
        have hconst : (tubeHeight W.tube ∘ fun t : ℝ => (u, w + t • v)) =ᶠ[𝓝 0]
            fun _ => tubeHeight W.tube (u, 0) := by
          filter_upwards [(continuous_const.add (continuous_id.smul continuous_const) :
              Continuous fun t : ℝ => w + t • v).norm.continuousAt.eventually_lt_const
            (show ‖w + (0 : ℝ) • v‖ < 1 by simpa using hw1)] with t ht
          have hcore : (W.tube (Circle.exp u, 0)).1 3 ∈ Icc W.bottom W.top := by
            rw [← W.straight.straight _ w hw1.le (.inl hmid)]
            exact hmid
          exact W.straight.straight _ _ ht.le (.inr hcore)
        simpa using hc.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hconst)
      have hline : fderiv ℝ (tubeHeight W.tube) (u, w) (1, 0) = 0 :=
        ((hd.hasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => (v, w)) u
          ((hasDerivAt_id' u).prodMk (hasDerivAt_const u w))).deriv.symm.trans hu)
      refine fderiv_tubeHeight_ne_zero W.seifert.1.isLocalDiffeomorph (q := (u, w)) ?_
        (ContinuousLinearMap.ext fun v => ?_)
      · have h1 := W.straight.subset hmid
        show (W.tube (Circle.exp u, w)).1 3 ^ 2 ≠ 1
        nlinarith [h1.1, h1.2]
      · rw [show v = v.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), v.2) by simp, map_add, map_smul, hline,
          hflat, smul_zero, add_zero, zero_apply]
    · simpa using W.rising u w (h.subset_tips hwV) 1 ⟨one_pos, le_rfl⟩
        (by simp only [one_smul]; exact hz ▸ hlow)
        (by simpa using hu)
    · have := W.falling u w (h.subset_tips hwV) 1 ⟨one_pos, le_rfl⟩
        (by simp only [one_smul]; exact hz ▸ hhigh)
        (by simpa using hu)
      simp only [one_smul] at this
      linarith
  obtain ⟨v, hv1, hv2, a, hva⟩ :=
    W.exists_radial (H := H) (u := u) (h.radial w hwV).1 hσ0 hcase
  set G : ℝ × ℂ → SphereThree := fun q => W.tube (Circle.exp q.1, q.2)
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G := W.contMDiff_tube.comp contMDiff_unrollTube
  have hchain : ∀ {f : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      mvfderiv (𝓡 3) f (G (u, w)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G (u, w) v) =
        fderiv ℝ (f ∘ G) (u, w) v := fun {f} hf => by
    have h1 := mfderiv_comp (u, w) (hf.mdifferentiableAt (x := G (u, w)) (by simp))
      (hG.mdifferentiableAt (x := (u, w)) (by simp))
    rw [mfderiv_eq_fderiv] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have hVn : ∀ᶠ q in 𝓝 (u, w), q.2 ∈ V :=
    continuous_snd.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hwV)
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G (u, w) v, ?_, ?_, ?_⟩
  · exact (hchain (f := levelHeight) PropertyR.SurgerySphere.contMDiff_sphereHeight).trans hv1
  · have hev : ((fun y => (φ y).im) ∘ G) =ᶠ[𝓝 (u, w)] (fun w => (F w).im) ∘ Prod.snd :=
      hVn.mono fun q hq => congrArg Complex.im (h.eq _ q.2 hq).2.2
    have hFd : DifferentiableAt ℝ F w :=
      ((h.contDiffOn_sheet hφ).differentiableOn (by simp)).differentiableAt
        (h.isOpen.mem_nhds hwV)
    refine (hchain (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff)).trans ?_
    show fderiv ℝ ((fun y => (φ y).im) ∘ G) (u, w) v = 0
    rw [hev.fderiv_eq, ((Complex.imCLM.hasFDerivAt.comp w hFd.hasFDerivAt).comp
      (u, w) hasFDerivAt_snd).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hva, map_smul,
      (h.radial w hwV).2, smul_zero, map_zero]
  · have hev : Q.height ∘ G =ᶠ[𝓝 (u, w)] H ∘ Prod.snd :=
      hVn.mono fun q hq => (h.eq _ q.2 hq).1
    have hHd : DifferentiableAt ℝ H w :=
      (h.contDiffOn_height.differentiableOn (by simp)).differentiableAt (h.isOpen.mem_nhds hwV)
    show 0 < σ * mvfderiv (𝓡 3) Q.height (G (u, w)) _
    rw [hchain Q.isCompactSide.contMDiff, hev.fderiv_eq,
      (hHd.hasFDerivAt.comp (u, w) hasFDerivAt_snd).fderiv]
    simpa using hv2

/-! ### The children -/

/-- At a zero of the two functions of a cut the determinant is a multiple of an expression that
is near three times the product of the two derivatives where the sheet value is near one. -/
private theorem cut_det_eq {g a b H S rH tH rS tS ta tb : ℝ} (ha : a ≠ 0) (hS : S ≠ 0)
    (hg : g = (a - 1) ^ 2 + b ^ 2) (hn : a ^ 2 + b ^ 2 = 1) (hd : a * ta + b * tb = 0)
    (hz : g * S = H * b) :
    (g * rH) * ((g * tS + (2 * (a - 1) * ta + 2 * b * tb) * S) - (tH * b + H * tb)) -
        (g * tH + (2 * (a - 1) * ta + 2 * b * tb) * H) * (g * rS - rH * b) =
      g * H * (b / S * (rH * tS - tH * rS) + rH * tb * ((3 - g / 2) / a) -
        2 * b * tb * rS / a) := by
  have hta : ta = -b * tb / a := by field_simp; linear_combination hd
  have ha' : a = 1 - g / 2 := by linear_combination hg / 2 + hn / 2
  have hb : b ^ 2 = g - g ^ 2 / 4 := by
    subst ha'
    linear_combination hn
  have hk : 2 * (a - 1) * ta + 2 * b * tb = 2 * b * tb / a := by rw [hta]; field_simp; ring
  rw [hk]
  field_simp
  linear_combination (2 * g * a * (rH * tS - tH * rS) + 4 * S * rH * b * tb) * hz +
    8 * H * rH * tb * S * hb - 2 * g * H * rH * tb * S * ha'

/-- The turning of two functions at a point of the disc, radial direction first. -/
private def turn (A B : ℂ → ℝ) (w : ℂ) : ℝ :=
  fderiv ℝ A w w * fderiv ℝ B w (Complex.I * w) - fderiv ℝ A w (Complex.I * w) * fderiv ℝ B w w

/-- The height of the cut, up to its width, as a function of the point of the disc. -/
private def discHeight (H : ℂ → ℝ) (F : ℂ → ℂ) (w : ℂ) : ℝ := Piece.cutGauge F w * H w

/-- The sign of the cut as a function of the point of the disc. -/
private def discSign (H S : ℂ → ℝ) (F : ℂ → ℂ) (w : ℂ) : ℝ :=
  Piece.cutGauge F w * S w - H w * (F w).im

namespace Radial

variable {points : Finset ℂ} {V : Set ℂ} {H S : ℂ → ℝ} {F : ℂ → ℂ} {e : ℝ}
  (h : Radial W Q φ points V H S F e)
include h

private theorem contDiffOn_disc (hφ : Q.IsSheet φ) :
    ContDiffOn ℝ ∞ (discHeight H F) V ∧ ContDiffOn ℝ ∞ (discSign H S F) V := by
  have hF := h.contDiffOn_sheet hφ
  have hre := Complex.reCLM.contDiff.comp_contDiffOn hF
  have him := Complex.imCLM.contDiff.comp_contDiffOn hF
  have hg : ContDiffOn ℝ ∞ (Piece.cutGauge F) V :=
    (((hre.sub (contDiffOn_const (c := (1 : ℝ)))).mul
      (hre.sub (contDiffOn_const (c := (1 : ℝ))))).add (him.mul him)).congr
      fun w _ => by simp [Piece.cutGauge, Complex.normSq_apply]
  exact ⟨hg.mul h.contDiffOn_height, (hg.mul h.contDiffOn_sign).sub (h.contDiffOn_height.mul him)⟩

private theorem fderiv_disc (hφ : Q.IsSheet φ) {w : ℂ} (hw : w ∈ V) (v : ℂ) :
    fderiv ℝ (discHeight H F) w v = Piece.cutGauge F w * fderiv ℝ H w v +
        H w * (2 * ((F w).re - 1) * (fderiv ℝ F w v).re + 2 * (F w).im * (fderiv ℝ F w v).im) ∧
      fderiv ℝ (discSign H S F) w v = Piece.cutGauge F w * fderiv ℝ S w v +
          S w * (2 * ((F w).re - 1) * (fderiv ℝ F w v).re + 2 * (F w).im * (fderiv ℝ F w v).im) -
        (H w * (fderiv ℝ F w v).im + (F w).im * fderiv ℝ H w v) := by
  have hn := h.isOpen.mem_nhds hw
  have hH := ((h.contDiffOn_height.differentiableOn (by simp)).differentiableAt hn).hasFDerivAt
  have hS := ((h.contDiffOn_sign.differentiableOn (by simp)).differentiableAt hn).hasFDerivAt
  have hF :=
    (((h.contDiffOn_sheet hφ).differentiableOn (by simp)).differentiableAt hn).hasFDerivAt
  have hre := (Complex.reCLM.hasFDerivAt.comp w hF).sub_const (1 : ℝ)
  have him := Complex.imCLM.hasFDerivAt.comp w hF
  have hg : HasFDerivAt (Piece.cutGauge F) _ w :=
    ((hre.mul hre).add (him.mul him)).congr_of_eventuallyEq <| Eventually.of_forall fun z => by
      simp [Piece.cutGauge, Complex.normSq_apply]
  constructor
  · rw [show fderiv ℝ (discHeight H F) w = _ from (hg.mul hH).fderiv]
    simp
    ring
  · rw [show fderiv ℝ (discSign H S F) w = _ from ((hg.mul hS).sub (hH.mul him)).fderiv]
    simp
    ring

/-- About the filled lines and the circles parallel to them the zeros of a cut turn as the filled
lines do. -/
private theorem exists_turn_pos (hφ : Q.IsSheet φ) :
    ∃ O, IsOpen O ∧ O ⊆ V ∧ (points : Set ℂ) ⊆ O ∧
      (∀ θ w, Q.IsParallelToFilled φ (W.tube (θ, w)) → w ∈ O) ∧
      ∀ w ∈ O, 0 < discHeight H F w → discSign H S F w = 0 →
        0 < e * turn (discHeight H F) (discSign H S F) w := by
  have cd : ∀ {f : ℂ → ℝ}, ContDiffOn ℝ ∞ f V →
      ContinuousOn (fun w => fderiv ℝ f w w) V ∧
        ContinuousOn (fun w => fderiv ℝ f w (Complex.I * w)) V := fun {f} hf =>
    have hc := hf.continuousOn_fderiv_of_isOpen h.isOpen (by simp)
    ⟨hc.clm_apply continuousOn_id, hc.clm_apply (continuous_const.mul continuous_id).continuousOn⟩
  have cA := cd (h.contDiffOn_disc hφ).1
  have cB := cd (h.contDiffOn_disc hφ).2
  have cH := cd h.contDiffOn_height
  have cS := cd h.contDiffOn_sign
  have cF := (h.contDiffOn_sheet hφ).continuousOn
  have cre := Complex.continuous_re.comp_continuousOn cF
  have cim := Complex.continuous_im.comp_continuousOn cF
  have cb : ContinuousOn (fun w => (fderiv ℝ F w (Complex.I * w)).im) V :=
    Complex.continuous_im.comp_continuousOn
      (((h.contDiffOn_sheet hφ).continuousOn_fderiv_of_isOpen h.isOpen (by simp)).clm_apply
        (continuous_const.mul continuous_id).continuousOn)
  have cg : ContinuousOn (Piece.cutGauge F) V :=
    Complex.continuous_normSq.comp_continuousOn (cF.sub continuousOn_const)
  -- the factor of the turning at zeros of a cut
  set Ψ : ℂ → ℝ := fun w => (F w).im / S w * turn H S w +
    fderiv ℝ H w w * (fderiv ℝ F w (Complex.I * w)).im * ((3 - Piece.cutGauge F w / 2) / (F w).re) -
    2 * (F w).im * (fderiv ℝ F w (Complex.I * w)).im * fderiv ℝ S w w / (F w).re
  set V₂ := V ∩ (fun w => (((F w).re, S w) : ℝ × ℝ)) ⁻¹' (Ioi 0 ×ˢ {0}ᶜ) with hV₂d
  have hV₂ : IsOpen V₂ := (cre.prodMk h.contDiffOn_sign.continuousOn).isOpen_inter_preimage
    h.isOpen (isOpen_Ioi.prod isOpen_compl_singleton)
  have cΨ : ContinuousOn Ψ V₂ := by
    have hs : ∀ w ∈ V₂, S w ≠ 0 := fun w hw => hw.2.2
    have ha : ∀ w ∈ V₂, (F w).re ≠ 0 := fun w hw => (show 0 < (F w).re from hw.2.1).ne'
    have hsub : V₂ ⊆ V := inter_subset_left
    exact ((((cim.mono hsub).div (h.contDiffOn_sign.continuousOn.mono hsub) hs).mul
      (((cH.1.mul cS.2).sub (cH.2.mul cS.1)).mono hsub)).add
      (((cH.1.mono hsub).mul (cb.mono hsub)).mul
        ((continuousOn_const.sub ((cg.mono hsub).div_const 2)).div (cre.mono hsub) ha))).sub
      ((((continuousOn_const.mul (cim.mono hsub)).mul (cb.mono hsub)).mul (cS.1.mono hsub)).div
        (cre.mono hsub) ha)
  have hO₁ : IsOpen (V ∩ (fun w => e * turn (discHeight H F) (discSign H S F) w) ⁻¹' Ioi 0) :=
    (continuousOn_const.mul ((cA.1.mul cB.2).sub (cA.2.mul cB.1))).isOpen_inter_preimage
      h.isOpen isOpen_Ioi
  refine ⟨(V ∩ (fun w => e * turn (discHeight H F) (discSign H S F) w) ⁻¹' Ioi 0) ∪
      (V₂ ∩ (fun w => e * Ψ w) ⁻¹' Ioi 0),
    hO₁.union ((continuousOn_const.mul cΨ).isOpen_inter_preimage hV₂ isOpen_Ioi),
    union_subset inter_subset_left (inter_subset_left.trans inter_subset_left),
    fun w hw => .inl ⟨h.points_subset hw, ?_⟩, fun θ w hp => .inr ?_, fun w hw hA hB => ?_⟩
  · -- at a filled line
    obtain ⟨hH, hS⟩ := h.height_points hw
    have hwV := h.points_subset hw
    have hmem : W.tube (1, w) ∈ Q.filled :=
      h.filled_eq ▸ mem_image_of_mem W.tube (mk_mem_prod (mem_univ _) hw)
    have hg : 0 < Piece.cutGauge F w := Complex.normSq_pos.2 <| sub_ne_zero.2 fun hF =>
      hφ.ne_one_of_filled _ hmem ((h.eq 1 w hwV).2.2.trans hF)
    show 0 < e * turn _ _ w
    simp only [turn, h.fderiv_disc hφ hwV, hH, hS, (h.radial w hwV).2]
    simp only [Complex.zero_re, Complex.zero_im]
    nlinarith [mul_pos (pow_pos hg 2) (h.turn_filled w hw)]
  · -- at a parallel circle
    obtain ⟨θ', g, -, -, he', -, hg⟩ := h.arc _ hp
    obtain rfl : w = g 0 := congrArg Prod.snd (W.seifert.1.isOpenEmbedding.injective he')
    obtain ⟨hwV, hH, hS⟩ := hg 0 ⟨le_rfl, one_pos⟩
    have hF : F (g 0) = 1 := (h.eq θ _ hwV).2.2.symm.trans hp.1.2
    refine ⟨⟨hwV, by simp [hF], hS⟩, ?_⟩
    show 0 < e * Ψ (g 0)
    have h3 := mul_pos (h.radial _ hwV).1 (h.turn_rim _ hwV hH hF)
    simp only [Ψ, hF, Piece.cutGauge, Complex.one_re, Complex.one_im, sub_self, map_zero]
    ring_nf
    linarith
  rcases hw with hw | ⟨⟨hwV, ha : 0 < (F w).re, hS : S w ≠ 0⟩, hΨ : 0 < e * Ψ w⟩
  · exact hw.2
  have hg : 0 < Piece.cutGauge F w := (Complex.normSq_nonneg _).lt_of_ne' fun h0 => by
    simp [discHeight, Piece.cutGauge, h0] at hA
  have hH : 0 < H w := pos_of_mul_pos_right hA hg.le
  have hnorm : ∀ᶠ z in 𝓝 w, (F z).re * (F z).re + (F z).im * (F z).im = 1 := by
    filter_upwards [h.isOpen.mem_nhds hwV, (h.contDiffOn_height.continuousOn.continuousAt
      (h.isOpen.mem_nhds hwV)).eventually_const_lt hH] with z hz hz0
    have h1 := hφ.norm_eq_one (W.tube (1, z)) ((h.eq 1 z hz).1.symm ▸ hz0.le)
    rw [(h.eq 1 z hz).2.2] at h1
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1, one_pow]
  have hd : (F w).re * (fderiv ℝ F w (Complex.I * w)).re +
      (F w).im * (fderiv ℝ F w (Complex.I * w)).im = 0 := by
    have hF := (((h.contDiffOn_sheet hφ).differentiableOn (by simp)).differentiableAt
      (h.isOpen.mem_nhds hwV)).hasFDerivAt
    have hre := Complex.reCLM.hasFDerivAt.comp w hF
    have him := Complex.imCLM.hasFDerivAt.comp w hF
    have h0 := DFunLike.congr_fun (((hre.mul hre).add (him.mul him)).unique
      ((hasFDerivAt_const (1 : ℝ) w).congr_of_eventuallyEq hnorm)) (Complex.I * w)
    simp at h0
    linarith
  have hgeq : Piece.cutGauge F w = ((F w).re - 1) ^ 2 + (F w).im ^ 2 := by
    simp [Piece.cutGauge, Complex.normSq_apply, pow_two]
  have key := cut_det_eq (rH := fderiv ℝ H w w) (tH := fderiv ℝ H w (Complex.I * w))
    (rS := fderiv ℝ S w w) (tS := fderiv ℝ S w (Complex.I * w)) ha.ne' hS hgeq
    (by linarith [hnorm.self_of_nhds]) hd (show _ = H w * (F w).im from sub_eq_zero.1 hB)
  have hturn : turn (discHeight H F) (discSign H S F) w =
      Piece.cutGauge F w * H w * Ψ w := by
    simp only [turn, Ψ, h.fderiv_disc hφ hwV, (h.radial w hwV).2, Complex.zero_re,
      Complex.zero_im] at key ⊢
    rw [← key]
    ring
  rw [hturn]
  nlinarith [mul_pos (mul_pos hg hH) hΨ]

end Radial

/-- The children of small width of a radial sheet lie in the window. -/
theorem IsRadialIn.eventually_isInWindow (hr : IsRadialIn W Q φ) (hφ : Q.IsSheet φ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ P', Q.IsChildOfWidth φ ε P' →
      ∀ (U : Set SphereThree) (C : ℝ), 0 < C → IsOpen U → P'.edge ⊆ U →
        EqOn P'.height (Q.cutHeight φ ε) U → EqOn P'.sign (fun x => C * Q.cutSign φ x) U →
          IsInWindow W P' := by
  obtain ⟨points, V, H, S, F, e, h⟩ := hr.exists_data
  have hemb : IsOpenEmbedding W.tube := W.seifert.1.isOpenEmbedding
  obtain ⟨O, hO, hOV, hOp, hOa, hOt⟩ := h.exists_turn_pos hφ
  obtain ⟨ε₀, hε₀, hsmall⟩ := hφ.eventually_filled_subset
    (hemb.isOpenMap _ (isOpen_univ.prod hO))
    (h.filled_eq.trans_subset (image_mono (prod_mono_right hOp))) fun y hy => by
      obtain ⟨θ, g, -, -, rfl, -, -⟩ := h.arc y hy
      exact ⟨(θ, g 0), ⟨mem_univ _, hOa θ (g 0) hy⟩, rfl⟩
  refine ⟨ε₀, hε₀, fun ε hε P' hc U C hC hU hEU hheight hsign => ?_⟩
  set V' := V ∩ {w | ∀ θ, W.tube (θ, w) ∈ U}
  have hV' : IsOpen V' := h.isOpen.inter
    (isOpen_setOf_forall (T := W.tube ⁻¹' U) (hU.preimage W.contMDiff_tube.continuous))
  set H' : ℂ → ℝ := fun w => discHeight H F w - ε
  set S' : ℂ → ℝ := fun w => C * discSign H S F w
  have heq : ∀ θ, ∀ w ∈ V, W.tube (θ, w) ∈ U →
      P'.height (W.tube (θ, w)) = H' w ∧ P'.sign (W.tube (θ, w)) = S' w := fun θ w hw hx => by
    obtain ⟨e₁, e₂, e₃⟩ := h.eq θ w hw
    rw [hheight hx, hsign hx]
    simp [H', S', Piece.cutHeight, Piece.cutSign, Piece.cutGauge, discHeight, discSign, e₁, e₂, e₃]
  -- the filled sutures are whole circles over points near the old ones
  have hcircle : ∀ θ w, W.tube (θ, w) ∈ P'.filled →
      w ∈ O ∧ ∀ θ', W.tube (θ', w) ∈ P'.filled := fun θ w hx => by
    obtain ⟨⟨θ₁, w₁⟩, ⟨-, hw₁⟩, he₁⟩ := hsmall ε hε P' hc hx
    obtain rfl : w₁ = w := congrArg Prod.snd (hemb.injective he₁)
    refine ⟨hw₁, fun θ' => ?_⟩
    have hline : Continuous fun z => W.tube (z, w₁) :=
      W.contMDiff_tube.continuous.comp (continuous_id.prodMk continuous_const)
    have hxs : W.tube (θ, w₁) ∈ P'.sutures := P'.filled_subset hx
    obtain ⟨h₁, h₂⟩ := heq θ w₁ (hOV hw₁) (hEU hxs.1)
    have hall : ∀ z, W.tube (z, w₁) ∈ U → W.tube (z, w₁) ∈ P'.sutures := fun z hz => by
      obtain ⟨g₁, g₂⟩ := heq z w₁ (hOV hw₁) hz
      exact ⟨(g₁.trans h₁.symm).trans hxs.1, (g₂.trans h₂.symm).trans hxs.2⟩
    have hclopen : IsClopen ((fun z => W.tube (z, w₁)) ⁻¹' U) := by
      refine ⟨?_, hU.preimage hline⟩
      rw [show (fun z => W.tube (z, w₁)) ⁻¹' U = (fun z => W.tube (z, w₁)) ⁻¹' P'.sutures from
        Set.ext fun z => ⟨hall z, fun hz => hEU hz.1⟩]
      exact ((isClosed_eq P'.isCompactSide.contMDiff.continuous continuous_const).inter
        (isClosed_eq P'.contMDiff_sign.continuous continuous_const)).preimage hline
    have huniv := hclopen.eq_univ ⟨θ, hEU hxs.1⟩
    refine P'.filled_components _ hx ((isPreconnected_range hline).subset_connectedComponentIn
      ⟨θ, rfl⟩ ?_ ⟨θ', rfl⟩)
    rintro _ ⟨z, rfl⟩
    exact hall z (huniv.ge (mem_univ z))
  set Pf : Set ℂ := Prod.snd '' (W.tube ⁻¹' P'.filled)
  have hPf : ∀ w ∈ Pf, w ∈ O ∧ w ∈ V' ∧ H' w = 0 ∧ S' w = 0 ∧
      ∀ θ, W.tube (θ, w) ∈ P'.filled := by
    rintro _ ⟨⟨θ, w⟩, hx, rfl⟩
    obtain ⟨hwO, hall⟩ := hcircle θ w hx
    obtain ⟨h₁, h₂⟩ := heq θ w (hOV hwO) (hEU (P'.filled_subset hx).1)
    exact ⟨hwO, ⟨hOV hwO, fun z => hEU (P'.filled_subset (hall z)).1⟩,
      h₁.symm.trans (P'.filled_subset hx).1, h₂.symm.trans (P'.filled_subset hx).2, hall⟩
  have hcompact : IsCompact Pf :=
    (hemb.isInducing.isCompact_preimage' (P'.isCompact_side.of_isClosed_subset P'.isClosed_filled
      fun x hx => (P'.filled_subset hx).1.ge) fun x hx => by
        obtain ⟨p, -, rfl⟩ := hsmall ε hε P' hc hx
        exact mem_range_self p).image continuous_snd
  -- their turning
  have hpos : ∀ w ∈ Pf, 0 < Piece.cutGauge F w ∧ 0 < e * turn H' S' w := fun w hw => by
    obtain ⟨hwO, -, hH', hS', -⟩ := hPf w hw
    have hA : 0 < discHeight H F w := (sub_eq_zero.1 hH').symm ▸ hε.1
    have hB : discSign H S F w = 0 := (mul_eq_zero.1 hS').resolve_left hC.ne'
    have hd := ((h.contDiffOn_disc hφ).2.differentiableOn (by simp)).differentiableAt
      (h.isOpen.mem_nhds (hOV hwO))
    refine ⟨(Complex.normSq_nonneg _).lt_of_ne' fun h0 => by
      simp [discHeight, Piece.cutGauge, h0] at hA, ?_⟩
    have ht : turn H' S' w = C * turn (discHeight H F) (discSign H S F) w := by
      simp only [turn, H', S', fderiv_sub_const, fderiv_const_mul hd, smul_apply, smul_eq_mul]
      ring
    rw [ht]
    nlinarith [mul_pos hC (hOt w hwO hA hB)]
  have hfin : Pf.Finite := finite_zeros hcompact
    (fun w hw => ⟨(hPf w hw).2.2.1, (hPf w hw).2.2.2.1⟩) fun w hw => by
      have hn := h.isOpen.mem_nhds (hPf w hw).2.1.1
      exact ⟨(W.norm_tips w (h.subset_tips (hPf w hw).2.1.1)).1,
        (((h.contDiffOn_disc hφ).1.differentiableOn (by simp)).differentiableAt hn).sub_const ε,
        (((h.contDiffOn_disc hφ).2.differentiableOn (by simp)).differentiableAt hn).const_mul C,
        right_ne_zero_of_mul (hpos w hw).2.ne'⟩
  refine ⟨hfin.toFinset, V', H', S', hV', fun w hw => ?_, ?_,
    fun θ w hw => heq θ w hw.1 (hw.2 θ), fun w hw => ?_, fun θ w hw s hs hside => ?_,
    e, fun w hw => (hpos w (hfin.mem_toFinset.1 hw)).2⟩
  · have hw' := (hPf w (hfin.mem_toFinset.1 hw)).2.1
    exact ⟨hw', h.subset_tips hw'.1⟩
  · refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨⟨θ, w⟩, -, rfl⟩ := hsmall ε hε P' hc hx
      exact ⟨(θ, w), ⟨mem_univ _, hfin.mem_toFinset.2 ⟨(θ, w), hx, rfl⟩⟩, rfl⟩
    · rintro _ ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩
      exact (hPf w (hfin.mem_toFinset.1 hw)).2.2.2.2 θ
  · have hw' := hfin.mem_toFinset.1 hw
    have hwV := (hPf w hw').2.1.1
    simp only [H', fderiv_sub_const, h.fderiv_disc hφ hwV, (h.radial w hwV).2, Complex.zero_re,
      Complex.zero_im, mul_zero, add_zero]
    exact mul_pos (hpos w hw').1 (h.radial w hwV).1
  · have hw' := hfin.mem_toFinset.1 hw
    obtain ⟨hg, -⟩ := hpos w hw'
    obtain ⟨-, hwV', hH', -, -⟩ := hPf w hw'
    obtain ⟨x₀, -, hx₀⟩ := hc.2.1
    have hin : W.tube (θ, s • w) ∈ connectedComponentIn {x | 0 ≤ Q.cutHeight φ ε x} x₀ :=
      hx₀ ▸ hside
    have h0 : 0 ≤ Piece.cutGauge φ (W.tube (θ, s • w)) * Q.height (W.tube (θ, s • w)) - ε :=
      (connectedComponentIn_subset {x | 0 ≤ Q.cutHeight φ ε x} x₀ hin :)
    rcases h.ray θ w hwV'.1 s hs with hout | ⟨hsV, hF, hlt⟩
    · have hneg : Q.height (W.tube (θ, s • w)) < 0 := not_le.1 hout
      nlinarith [Complex.normSq_nonneg (φ (W.tube (θ, s • w)) - 1), hε.1,
        show Piece.cutGauge φ (W.tube (θ, s • w)) =
          Complex.normSq (φ (W.tube (θ, s • w)) - 1) from rfl]
    · obtain ⟨e₁, -, e₃⟩ := h.eq θ _ hsV
      rw [Piece.cutGauge, e₃, hF, e₁] at h0
      have hH0 : Piece.cutGauge F w * H w - ε = 0 := hH'
      simp only [Piece.cutGauge] at hH0 hg
      nlinarith [mul_lt_mul_of_pos_left hlt hg]

end Canon.Sutured

end
