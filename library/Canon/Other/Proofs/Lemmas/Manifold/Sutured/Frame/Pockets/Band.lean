import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Local

/-!
# The band of a pocket

The part of the edge in the closure of a pocket off the sheet is its band. Off the piece it is open
in the edge, at a point of the sheet it is one connected part, and near each of its points the
pocket is one connected part at each small level, which comes to the piece where the band does.

## Main results

* `Canon.Sutured.Frame.IsPocket.eventually_mem_band`
* `Canon.Sutured.Frame.IsPocket.exists_band_nhds`
* `Canon.Sutured.Frame.IsPocket.exists_level_box`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N} {φ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The numbers of one strict sign accumulate at zero. -/
private theorem zero_mem_closure_halfLine {c : ℝ} (hc : c ≠ 0) :
    (0 : ℝ) ∈ closure {a : ℝ | 0 < c * a} := by
  refine mem_closure_of_tendsto (f := fun t => t * c) (b := 𝓝[>] (0 : ℝ))
    (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  show 0 < c * (t * c)
  nlinarith [mul_pos ht (mul_self_pos.2 hc)]

omit [IsManifold (𝓡 3) ∞ N] in
/-- On the edge the differential of the height of the cuts is that of the height, scaled. -/
private theorem mfderiv_cutGauge_mul_apply (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {x : N}
    (h0 : P.height x = 0) {w : EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    (hw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x w = c) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Piece.cutGauge φ y * P.height y) x w =
      (Piece.cutGauge φ x * c : ℝ) := by
  have hd := ((((Piece.contMDiff_cutGauge hφ) x).mdifferentiableAt (by simp)).hasMFDerivAt.mul
    ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun hd w).trans ?_
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x
  let D' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Piece.cutGauge φ) x
  show Piece.cutGauge φ x * D w + P.height x * D' w = Piece.cutGauge φ x * c
  rw [h0, zero_mul, add_zero, show D w = c from hw]

omit [IsManifold (𝓡 3) ∞ N] in
/-- On the edge off the sheet the height of the cuts is a submersion with what the height is
one with. -/
private theorem surjective_mfderiv_cutGauge_mul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {f : N → V} {x : N} (h0 : P.height x = 0) (h1 : φ x ≠ 1)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f x)
    (hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, f y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V)
      (fun y => (Piece.cutGauge φ y * P.height y, f y)) x) := by
  have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x :=
    (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)
  have hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Piece.cutGauge φ y * P.height y) x :=
    (((Piece.contMDiff_cutGauge hφ).mul P.isCompactSide.contMDiff) x).mdifferentiableAt (by simp)
  intro v
  obtain ⟨w, hw, hwf⟩ := exists_mfderiv_pair hh hf hsurj ((Piece.cutGauge φ x)⁻¹ * v.1) v.2
  refine ⟨w, ?_⟩
  have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (Piece.cutGauge φ y * P.height y, f y)) x
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Piece.cutGauge φ y * P.height y) x).prod
        (mfderiv (𝓡 3) 𝓘(ℝ, V) f x)) :=
    ⟨hu.hasMFDerivAt.1.prodMk hf.hasMFDerivAt.1, hu.hasMFDerivAt.2.prodMk hf.hasMFDerivAt.2⟩
  rw [hd.mfderiv]
  refine Prod.ext ((mfderiv_cutGauge_mul_apply hφ h0 hw).trans ?_) hwf
  exact mul_inv_cancel_left₀ (Complex.normSq_pos.2 (sub_ne_zero.2 h1)).ne' _

namespace Frame.IsPocket

variable [T2Space N] [SigmaCompactSpace N] {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N}
  (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include h hφ

omit [SigmaCompactSpace N] in
/-- Off the piece the band is open in the edge. -/
theorem eventually_mem_band {x : N} (hx : x ∈ (closure R ∩ P.edge) \ φ ⁻¹' {1})
    (hxK : x ∉ closure (F.openPiece φ z)) :
    ∀ᶠ y in 𝓝 x, y ∈ P.edge → y ∈ (closure R ∩ P.edge) \ φ ⁻¹' {1} := by
  filter_upwards [h.eventually_mem_closure_edge hφ hx.1.1 hx.1.2 hx.2 hxK,
    hφ.contMDiff.continuous.continuousAt.eventually_ne hx.2] with y hy hy1 hye
  exact ⟨⟨hy.2 (le_of_eq (Eq.symm hye)), hye⟩, hy1⟩

include hpos

omit [SigmaCompactSpace N] in
/-- At a point of the sheet the band is one connected part. -/
theorem exists_band_nhds {x : N} (hx : x ∈ closure R ∩ P.edge) (h1 : φ x = 1) {V : Set N}
    (hV : V ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ V ∧ IsPreconnected (W ∩ ((closure R ∩ P.edge) \ φ ⁻¹' {1})) ∧
      x ∈ closure (W ∩ ((closure R ∩ P.edge) \ φ ⁻¹' {1})) := by
  have hσ : -σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
  have hhalf : ∀ c : ℝ, Convex ℝ {a : ℝ | 0 < c * a} := fun c =>
    (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ c)
  have hre : ∀ᶠ y in 𝓝 x, P.height y = 0 → (φ y = 1 ↔ (φ y).im = 0) := by
    filter_upwards [(Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt
      |>.eventually_const_lt (show 0 < (φ x).re by simp [h1])] with y hy hy0
    exact ⟨fun e => by simp [e], fun e => hφ.eq_one_of_im_eq_zero hy0.ge e (le_of_lt hy)⟩
  by_cases hxK : x ∈ closure (F.openPiece φ z)
  · have hxS : x ∈ discSet P F.core F.disc :=
      closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hxK
    obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box
      (P.isCompactSide.contMDiff.prodMk_space (hφ.contMDiff_im.prodMk_space
        (Complex.imCLM.contMDiff.comp F.contMDiff :
          ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im)))
      (hpos.transverse_edge x hxS hx.2 h1)
      (inter_mem (inter_mem hV hre) (h.eventually_mem_closure_arc hφ hpos hxK h1))
    have hC : Convex ℝ {a : ℝ | 0 ≤ s * a} :=
      (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ s)
    obtain ⟨hpre, hcl⟩ := hbox _ ((convex_singleton (0 : ℝ)).prod ((hhalf (-σ)).prod hC))
    have heq : W ∩ ((closure R ∩ P.edge) \ φ ⁻¹' {1}) =
        W ∩ (fun y => (P.height y, (φ y).im, (F.disc y).im)) ⁻¹'
          ({0} ×ˢ {a : ℝ | 0 < -σ * a} ×ˢ {a : ℝ | 0 ≤ s * a}) := by
      ext y
      constructor
      · rintro ⟨hy, ⟨hyR, hye⟩, hy1⟩
        have hyc := (hWU hy).2.1 hyR
        refine ⟨hy, hye, show 0 < -σ * (φ y).im from ?_, hyc.2.2⟩
        refine lt_of_le_of_ne (by linarith [hyc.2.1]) fun e => hy1 (((hWU hy).1.2 hye).2 ?_)
        exact (mul_eq_zero.1 e.symm).resolve_left hσ
      · rintro ⟨hy, hye, (hyv : 0 < -σ * (φ y).im), hyd⟩
        exact ⟨hy, ⟨(hWU hy).2.2 ⟨(Eq.symm hye).le, by linarith, hyd⟩, hye⟩,
          fun e => by simp [show φ y = 1 from e] at hyv⟩
    refine ⟨W, hW.mem_nhds hxW, fun y hy => (hWU hy).1.1, heq ▸ hpre, heq ▸ hcl x hxW ?_⟩
    rw [closure_prod_eq, closure_prod_eq]
    refine ⟨subset_closure hx.2, ?_, subset_closure (show (0 : ℝ) ≤ s * _ by
      simp [show F.disc x = 1 from hxS.2])⟩
    simpa [h1] using zero_mem_closure_halfLine hσ
  · obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box
      (P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im)
      (hφ.transverse x hx.2 h1)
      (inter_mem (inter_mem hV hre) (h.eventually_mem_closure_sheet hφ hpos hx.1 h1 hxK))
    obtain ⟨hpre, hcl⟩ := hbox _ ((convex_singleton (0 : ℝ)).prod (hhalf (-σ)))
    have heq : W ∩ ((closure R ∩ P.edge) \ φ ⁻¹' {1}) =
        W ∩ (fun y => (P.height y, (φ y).im)) ⁻¹' ({0} ×ˢ {a : ℝ | 0 < -σ * a}) := by
      ext y
      constructor
      · rintro ⟨hy, ⟨hyR, hye⟩, hy1⟩
        have hyc := (hWU hy).2.1 hyR
        refine ⟨hy, hye, show 0 < -σ * (φ y).im from ?_⟩
        refine lt_of_le_of_ne (by linarith [hyc.2]) fun e => hy1 (((hWU hy).1.2 hye).2 ?_)
        exact (mul_eq_zero.1 e.symm).resolve_left hσ
      · rintro ⟨hy, hye, (hyv : 0 < -σ * (φ y).im)⟩
        exact ⟨hy, ⟨(hWU hy).2.2 ⟨(Eq.symm hye).le, by linarith⟩, hye⟩,
          fun e => by simp [show φ y = 1 from e] at hyv⟩
    refine ⟨W, hW.mem_nhds hxW, fun y hy => (hWU hy).1.1, heq ▸ hpre, heq ▸ hcl x hxW ?_⟩
    rw [closure_prod_eq]
    refine ⟨subset_closure hx.2, ?_⟩
    simpa [h1] using zero_mem_closure_halfLine hσ

omit [SigmaCompactSpace N] in
/-- Near a point of the band the pocket is one connected part at each small level, and it comes
to the piece there. -/
theorem exists_level_box {x : N} (hx : x ∈ (closure R ∩ P.edge) \ φ ⁻¹' {1}) {V : Set N}
    (hV : V ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ V ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsPreconnected (W ∩ (R ∩ {y | P.cutHeight φ δ y = 0})) ∧
      (W ∩ (R ∩ {y | P.cutHeight φ δ y = 0})).Nonempty ∧
      ∀ a ∈ W, a ∈ F.openPiece φ z → P.cutHeight φ δ a = 0 →
        a ∈ closure (W ∩ (R ∩ {y | P.cutHeight φ δ y = 0})) := by
  have hφc := hφ.contMDiff.continuous
  obtain ⟨⟨hxR, hx0⟩, h1⟩ := hx
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Piece.cutGauge φ y * P.height y :=
    (Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff
  have hu0 : Piece.cutGauge φ x * P.height x = 0 := by
    rw [show P.height x = 0 from hx0, mul_zero]
  have hsign : ∀ᶠ y in 𝓝 x, 0 < P.height y ↔ 0 < Piece.cutGauge φ y * P.height y := by
    filter_upwards [hφc.continuousAt.eventually_ne h1] with y hy
    exact (mul_pos_iff_of_pos_left (Complex.normSq_pos.2 (sub_ne_zero.2 hy))).symm
  by_cases hxK : x ∈ closure (F.openPiece φ z)
  · have hxS : x ∈ discSet P F.core F.disc :=
      closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hxK
    have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
    have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
      Complex.imCLM.contMDiff.comp F.contMDiff
    obtain ⟨W, hW, hxW, hWU, himg, -, hbox⟩ := exists_submersion_box (hu.prodMk_space hd)
      (surjective_mfderiv_cutGauge_mul hφ.contMDiff hx0 h1 ((hd x).mdifferentiableAt (by simp))
        (F.transverse_edge x hxS hx0))
      (inter_mem (inter_mem hV hsign) (h.eventually_mem_iff_edge_piece hφ hpos hxK hx0 h1))
    have hhalf : Convex ℝ {a : ℝ | 0 < s * a} :=
      (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ s)
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((t, t * s) : ℝ × ℝ) ∈
        (fun y => (Piece.cutGauge φ y * P.height y, (F.disc y).im)) '' W := by
      refine (((continuous_id.prodMk (continuous_id.mul continuous_const)).tendsto' (0 : ℝ)
        (0, 0) (by simp)).mono_left nhdsWithin_le_nhds).eventually
          (himg.mem_nhds ⟨x, hxW, ?_⟩)
      simp [hu0, show F.disc x = 1 from hxS.2]
    refine ⟨W, hW.mem_nhds hxW, fun y hy => (hWU hy).1.1, ?_⟩
    filter_upwards [hnear, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
    obtain ⟨hpre, hcl⟩ := hbox _ ((convex_singleton δ).prod hhalf)
    have heq : W ∩ (R ∩ {y | P.cutHeight φ δ y = 0}) = W ∩
        (fun y => (Piece.cutGauge φ y * P.height y, (F.disc y).im)) ⁻¹'
          ({δ} ×ˢ {a : ℝ | 0 < s * a}) := by
      ext y
      constructor
      · rintro ⟨hy, hyR, hyu⟩
        exact ⟨hy, sub_eq_zero.1 hyu, ((hWU hy).2.1 hyR).2⟩
      · rintro ⟨hy, hyu, hyd⟩
        exact ⟨hy, (hWU hy).2.2 ⟨(hWU hy).1.2.2 (hδ0.trans_eq (Eq.symm hyu)), hyd⟩,
          sub_eq_zero.2 hyu⟩
    obtain ⟨y, hyW, hy⟩ := hδ
    simp only [Prod.mk.injEq] at hy
    refine ⟨heq ▸ hpre, heq ▸ ⟨y, hyW, hy.1, show 0 < s * (F.disc y).im from ?_⟩,
      fun a haW haK ha => heq ▸ hcl a haW ?_⟩
    · rw [hy.2]; nlinarith [mul_pos hδ0 (mul_self_pos.2 hs)]
    · rw [closure_prod_eq]
      refine ⟨subset_closure (sub_eq_zero.1 ha), ?_⟩
      simpa [show F.disc a = 1 from (F.openPiece_subset φ z haK).1.2]
        using zero_mem_closure_halfLine hs
  · obtain ⟨W, hW, hxW, hWU, himg, -, hbox⟩ := exists_submersion_box hu
      (fun v => by
        let r : ℝ := v
        obtain ⟨w, hw⟩ := surjective_mfderiv_of_ne_zero (P.isCompactSide.regular x hx0)
          ((Piece.cutGauge φ x)⁻¹ * r : ℝ)
        refine ⟨w, (mfderiv_cutGauge_mul_apply hφ.contMDiff hx0 hw).trans ?_⟩
        exact mul_inv_cancel_left₀ (Complex.normSq_pos.2 (sub_ne_zero.2 h1)).ne' r)
      (inter_mem (inter_mem (inter_mem hV hsign) (h.eventually_mem_iff_edge hφ hxR hx0 h1 hxK))
        (isClosed_closure.isOpen_compl.mem_nhds hxK))
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t ∈ (fun y => Piece.cutGauge φ y * P.height y) '' W :=
      (continuous_id.tendsto' (0 : ℝ) 0 rfl).mono_left nhdsWithin_le_nhds |>.eventually
        (himg.mem_nhds ⟨x, hxW, hu0⟩)
    refine ⟨W, hW.mem_nhds hxW, fun y hy => (hWU hy).1.1.1, ?_⟩
    filter_upwards [hnear, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
    have heq : W ∩ (R ∩ {y | P.cutHeight φ δ y = 0}) =
        W ∩ (fun y => Piece.cutGauge φ y * P.height y) ⁻¹' {δ} := by
      ext y
      constructor
      · rintro ⟨hy, -, hyu⟩
        exact ⟨hy, sub_eq_zero.1 hyu⟩
      · rintro ⟨hy, hyu⟩
        exact ⟨hy, (hWU hy).1.2.2 ((hWU hy).1.1.2.2 (hδ0.trans_eq (Eq.symm hyu))),
          sub_eq_zero.2 hyu⟩
    obtain ⟨y, hyW, hy⟩ := hδ
    exact ⟨heq ▸ (hbox _ (convex_singleton δ)).1, heq ▸ ⟨y, hyW, hy⟩,
      fun a haW haK _ => absurd (subset_closure haK) (hWU haW).2⟩

end Frame.IsPocket

end Canon.Sutured

end
