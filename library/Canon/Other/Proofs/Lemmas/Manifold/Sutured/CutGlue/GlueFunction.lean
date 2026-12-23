import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.GapFunction
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.GlueSheet

/-!
# A function glued across the band between two cuts

Let a function have the sign of the suture function of a cut on its edge and cross it
transversally at its zeros. For every smaller width there is a function that is the suture function
of the gap up to that width, is the given one from the cut on, and between the two crosses the
levels of the weight transversally at its zeros.

## Main results

* `Canon.Sutured.Piece.IsAdmissibleWidth.exists_bandFunction`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {δ ε : ℝ}

omit [T2Space N] in
/-- A function is transversal to the levels of one cut height when it is to those of another. -/
theorem surjective_mfderiv_cutHeight_pair (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {F : N → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (a b : ℝ) {x : N}
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ a y, F y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ b y, F y)) x) := fun w => by
  obtain ⟨v, hv⟩ := h w
  refine ⟨v, Eq.trans ?_ hv⟩
  have hd : ∀ c, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ c) x := fun c =>
    ((contMDiff_cutHeight hφ c) x).mdifferentiableAt (by simp)
  have hF' := (hF x).mdifferentiableAt (n := ∞) (by simp)
  exact (mfderiv_pair_apply (hd b) hF' v).trans
    ((congrArg (fun r : ℝ => (r, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x v)))
      (mfderiv_cutHeight_eq (P := P) hφ b a v)).trans (mfderiv_pair_apply (hd a) hF' v).symm)

/-- The function glued across the band between the cuts of widths `δ` and `ε`. -/
theorem IsAdmissibleWidth.exists_bandFunction (hε : P.IsAdmissibleWidth φ ε)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {G : N → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hzero : ∀ x, P.cutHeight φ ε x = 0 → (G x = 0 ↔ P.cutSign φ x = 0))
    (hpos : ∀ x, P.cutHeight φ ε x = 0 → (0 < G x ↔ 0 < P.cutSign φ x))
    (hpair : ∀ x, P.cutHeight φ ε x = 0 → G x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ ε y, G y)) x))
    (hδ : δ ∈ Ioo 0 ε) :
    ∃ T : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T ∧
      (∀ x, P.cutHeight φ δ x ≤ 0 → T x = P.gapSign φ δ x) ∧
      (∀ x, 0 ≤ P.cutHeight φ ε x → T x = G x) ∧
      ∀ x ∈ P.side, 0 ≤ P.cutHeight φ δ x → P.cutHeight φ ε x ≤ 0 → T x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ ε y, T y)) x) := by
  have hδε : δ ∈ Ioc 0 ε := ⟨hδ.1, hδ.2.le⟩
  have hS := contMDiff_cutSign (P := P) hφ
  have hgap := contMDiff_gapSign (P := P) hφ δ
  set d : N → ℝ := P.cutHeight φ 0 with hd
  have hdc : Continuous d := continuous_cutHeight hφ.continuous 0
  have he : ∀ c x, P.cutHeight φ c x = d x - c := fun c x => by simp [hd, cutHeight]
  obtain ⟨η₁, hη₁, hup⟩ := exists_pos_forall_surjective_blend
    (contMDiff_cutHeight (P := P) hφ ε) hS hG P.isCompact_side
    (fun x hx => (hzero x hx).symm) (fun x hx => (hpos x hx).symm)
    (fun x _ hx h0 => (hε.2 ε ⟨hε.1, le_rfl⟩).2 x hx h0) fun x _ hx h0 => hpair x hx h0
  obtain ⟨η₂, hη₂, hlow⟩ := exists_pos_forall_surjective_blend
    (contMDiff_cutHeight (P := P) hφ δ) hgap hS P.isCompact_side
    (fun x hx => by rw [gapSign_eq_cutSign hx]) (fun x hx => by rw [gapSign_eq_cutSign hx])
    (fun x _ hx h0 => hε.surjective_mfderiv_gapSign hφ hδε hx h0)
    fun x _ hx h0 => (hε.2 δ hδε).2 x hx h0
  set η := min η₁ ((ε - δ) / 3)
  set η' := min η₂ ((ε - δ) / 3)
  have hη : 0 < η := lt_min hη₁ (by linarith [hδ.2])
  have hη' : 0 < η' := lt_min hη₂ (by linarith [hδ.2])
  have hmid : δ + η' < ε - η := by
    linarith [min_le_right η₁ ((ε - δ) / 3), min_le_right η₂ ((ε - δ) / 3), hδ.2]
  set u₁ : N → ℝ := fun x => glueWeight (δ + η') η' (d x)
  set u₂ : N → ℝ := fun x => glueWeight ε η (d x)
  set T : N → ℝ := fun x => (1 - u₁ x) * P.gapSign φ δ x +
    u₁ x * ((1 - u₂ x) * P.cutSign φ x + u₂ x * G x)
  have hu : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => glueWeight a b (d x) := fun a b =>
    (contDiff_glueWeight a b).contMDiff.comp (contMDiff_cutHeight hφ 0)
  have hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T :=
    ((contMDiff_const.sub (hu _ _)).mul hgap).add ((hu _ _).mul
      (((contMDiff_const.sub (hu _ _)).mul hS).add ((hu _ _).mul hG)))
  refine ⟨T, hT, fun x hx => ?_, fun x hx => ?_, fun x hxs hlo hhi h0 => ?_⟩
  · simp only [T, u₁, glueWeight_of_le hη' (show d x ≤ δ + η' - η' by linarith [he δ x])]
    ring
  · simp only [T, u₁, u₂, glueWeight_of_ge hη' (show δ + η' ≤ d x by linarith [he ε x]),
      glueWeight_of_ge hη (show ε ≤ d x by linarith [he ε x])]
    ring
  rw [he] at hlo hhi
  rcases lt_or_ge (d x) (ε - η) with hl | hl
  · -- below the second blend
    set F : N → ℝ := fun y =>
      (1 - glueWeight (δ + η') η' (P.cutHeight φ δ y + δ)) * P.gapSign φ δ y +
        glueWeight (δ + η') η' (P.cutHeight φ δ y + δ) * P.cutSign φ y
    have hev : T =ᶠ[𝓝 x] F := by
      filter_upwards [hdc.continuousAt.eventually (gt_mem_nhds hl)] with y hy
      simp only [T, F, u₁, u₂, glueWeight_of_le hη hy.le, he, sub_add_cancel]
      ring
    rcases le_or_gt (d x) (δ + η') with hm | hm
    · have hb := hlow x hxs
        (by rw [he, abs_le]; constructor <;> linarith [min_le_left η₂ ((ε - δ) / 3)])
        (fun t => glueWeight (δ + η') η' (t + δ))
        ((contDiff_glueWeight _ _).comp (contDiff_id.add contDiff_const))
        (fun t => glueWeight_mem_Icc _ _ _) (hev.eq_of_nhds.symm.trans h0)
      have hev' : (fun y => (P.cutHeight φ δ y, T y)) =ᶠ[𝓝 x]
          fun y => (P.cutHeight φ δ y, F y) := hev.mono fun y hy => by simp only [hy]
      refine surjective_mfderiv_cutHeight_pair hφ hT δ ε ?_
      rw [hev'.mfderiv_eq]
      exact hb
    · have hcut : T =ᶠ[𝓝 x] P.cutSign φ := by
        filter_upwards [hev, hdc.continuousAt.eventually (lt_mem_nhds hm)] with y hy hy'
        rw [hy]
        simp only [F, he, sub_add_cancel, glueWeight_of_ge hη' hy'.le]
        ring
      refine surjective_mfderiv_cutHeight_pair hφ hT (d x) ε ?_
      have hev' : (fun y => (P.cutHeight φ (d x) y, T y)) =ᶠ[𝓝 x]
          fun y => (P.cutHeight φ (d x) y, P.cutSign φ y) := hcut.mono fun y hy => by simp only [hy]
      rw [hev'.mfderiv_eq]
      exact (hε.2 (d x) ⟨by linarith [hδ.1], by linarith⟩).2 x (by rw [he, sub_self])
        (hcut.eq_of_nhds.symm.trans h0)
  · -- above the first
    set F : N → ℝ := fun y =>
      (1 - glueWeight ε η (P.cutHeight φ ε y + ε)) * P.cutSign φ y +
        glueWeight ε η (P.cutHeight φ ε y + ε) * G y
    have hev : T =ᶠ[𝓝 x] F := by
      filter_upwards [hdc.continuousAt.eventually
        (lt_mem_nhds (show δ + η' < d x by linarith))] with y hy
      simp only [T, F, u₁, u₂, glueWeight_of_ge hη' hy.le, he, sub_add_cancel]
      ring
    have hb := hup x hxs
      (by rw [he, abs_le]; constructor <;> linarith [min_le_left η₁ ((ε - δ) / 3)])
      (fun t => glueWeight ε η (t + ε))
      ((contDiff_glueWeight _ _).comp (contDiff_id.add contDiff_const))
      (fun t => glueWeight_mem_Icc _ _ _) (hev.eq_of_nhds.symm.trans h0)
    have hev' : (fun y => (P.cutHeight φ ε y, T y)) =ᶠ[𝓝 x]
        fun y => (P.cutHeight φ ε y, F y) := hev.mono fun y hy => by simp only [hy]
    rw [hev'.mfderiv_eq]
    exact hb

end Canon.Sutured.Piece

end
