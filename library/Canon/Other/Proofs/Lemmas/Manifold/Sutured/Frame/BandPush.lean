import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Discs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Position
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SmallWidths

/-!
# Pushing a frame off the edges of the cuts

Let a frame be in position for a sheet. The height of the rounded cuts has no critical values
near zero on the part off the cores, on the discs, on the edges of the cores and where these meet.
So for small widths the part of a frame above a level of it deforms into the part above a higher
one, keeping discs and edges of cores, and a core meets the edge of a cut in a copy of its mouth.

## Main results

* `Canon.Sutured.Frame.IsTransversal.exists_regular`
* `Canon.Sutured.Frame.IsTransversal.eventually_deformation_offCores`
* `Canon.Sutured.Frame.IsTransversal.eventually_deformation_core`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A property of all small widths holds of all widths up to some positive one. -/
private theorem exists_forall_le {p : ℝ → Prop} (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), p δ) :
    ∃ η > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ η → p δ :=
  have ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  ⟨η, hη, fun _ h₁ h₂ => hsub ⟨h₁, h₂⟩⟩

variable [SigmaCompactSpace N]

namespace Frame.IsTransversal

variable (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include hφ hpos

omit [SigmaCompactSpace N] in
/-- Up to some width the edges of the cuts are regular and transversal to the cores, to the discs
and to both where they meet. -/
theorem exists_regular :
    ∃ η > (0 : ℝ), ∀ x, 0 ≤ P.height x → 0 < Piece.cutGauge φ x * P.height x →
      Piece.cutGauge φ x * P.height x ≤ η →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Piece.cutGauge φ y * P.height y) x ≠ 0 ∧
      (∀ i, F.core i x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (Piece.cutGauge φ y * P.height y, F.core i y)) x)) ∧
      (x ∈ discSet P F.core F.disc → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (Piece.cutGauge φ y * P.height y, (F.disc y).im)) x)) ∧
      (∀ i, x ∈ discSet P F.core F.disc → F.core i x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (Piece.cutGauge φ y * P.height y, F.core i y, (F.disc y).im)) x)) := by
  have hk : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) := fun i =>
    (F.isStage i).isCompactSide.contMDiff
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hcl : ∀ i, IsClosed {x | F.core i x = 0} := fun i =>
    isClosed_eq (hk i).continuous continuous_const
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ∀ x ∈ P.side ∩ {x | F.core i x = 0},
      Piece.cutGauge φ x * P.height x = δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (Piece.cutGauge φ y * P.height y, F.core i y)) x) :=
    eventually_all.2 fun i => eventually_surjective_cutGauge_mul hφ.contMDiff hφ.norm_eq_one
      (hk i) (P.isCompact_side.inter_right (hcl i)) inter_subset_left
      (fun x hx h0 _ => F.core_transverse i x h0 hx.2)
      (fun x hx _ h1 => absurd h1 (hpos.off_cores i x hx.1 (Eq.ge hx.2)))
      fun x hx _ h1 => absurd h1 (hpos.off_cores i x hx.1 (Eq.ge hx.2))
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ discSet P F.core F.disc,
      Piece.cutGauge φ x * P.height x = δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (Piece.cutGauge φ y * P.height y, (F.disc y).im)) x) :=
    eventually_surjective_cutGauge_mul hφ.contMDiff hφ.norm_eq_one ht F.isCompact_discSet
      (fun x hx => hx.1.1) (fun x hx h0 _ => F.transverse_edge x hx h0)
      (fun x hx _ h1 => hpos.transverse x hx h1) hpos.transverse_edge
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ∀ x ∈ discSet P F.core F.disc ∩ {x | F.core i x = 0},
      Piece.cutGauge φ x * P.height x = δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (Piece.cutGauge φ y * P.height y, F.core i y, (F.disc y).im)) x) :=
    eventually_all.2 fun i => eventually_surjective_cutGauge_mul hφ.contMDiff hφ.norm_eq_one
      ((hk i).prodMk_space ht) (F.isCompact_discSet.inter_right (hcl i)) (fun x hx => hx.1.1.1)
      (fun x hx h0 _ => F.transverse_mouth i x hx.1 h0 hx.2)
      (fun x hx _ h1 => absurd h1 (hpos.off_cores i x hx.1.1.1 (Eq.ge hx.2)))
      fun x hx _ h1 => absurd h1 (hpos.off_cores i x hx.1.1.1 (Eq.ge hx.2))
  obtain ⟨η, hη, h⟩ := exists_forall_le (h1.and (h2.and h3))
  obtain ⟨ε, hεη, hε⟩ := hφ.exists_isAdmissibleWidth hη
  refine ⟨ε, hε.1, fun x hx h0 hle => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h _ h0 (hle.trans hεη)
  refine ⟨fun hd => ?_, fun i hi => g1 i x ⟨hx, hi⟩ rfl, fun hD => g2 x hD rfl,
    fun i hD hi => g3 i x ⟨hD, hi⟩ rfl⟩
  refine ((hε.2 _ ⟨h0, hle⟩).1.regular x (sub_self _)) ?_
  have hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Piece.cutGauge φ y * P.height y) x :=
    (((Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff) x).mdifferentiableAt
      (by simp)
  have := ((hasFDerivAt_id (Piece.cutGauge φ x * P.height x)).add_const
    (-(Piece.cutGauge φ x * P.height x))).hasMFDerivAt.comp x hu.hasMFDerivAt
  rw [show P.cutHeight φ (Piece.cutGauge φ x * P.height x) = fun y =>
    Piece.cutGauge φ y * P.height y + -(Piece.cutGauge φ x * P.height x) from funext fun y => by
      rw [Piece.cutHeight]; ring]
  exact (this.mfderiv.trans (ContinuousLinearMap.id_comp _)).trans hd

/-- For small widths what of the part off the cores lies above one positive level of the height of
the cuts deforms into what lies above a higher one, keeping the discs and the edges of the
cores. -/
theorem eventually_deformation_offCores :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ a, 0 < a → ∀ b, a ≤ b → b ≤ η →
      ∃ H : ℝ × N → N, Continuous H ∧ (∀ x, H (0, x) = x) ∧
        (∀ x, b ≤ Piece.cutGauge φ x * P.height x → ∀ t, H (t, x) = x) ∧
        ∀ x ∈ offCores P F.core, a ≤ Piece.cutGauge φ x * P.height x →
          b ≤ Piece.cutGauge φ (H (1, x)) * P.height (H (1, x)) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
            H (t, x) ∈ offCores P F.core ∧
            a ≤ Piece.cutGauge φ (H (t, x)) * P.height (H (t, x)) ∧
            (H (t, x) ∈ discSet P F.core F.disc ↔ x ∈ discSet P F.core F.disc) ∧
            ∀ i, F.core i (H (t, x)) = 0 ↔ F.core i x = 0 := by
  obtain ⟨η₀, hη₀, hreg⟩ := hpos.exists_regular hφ
  filter_upwards [Ioc_mem_nhdsGT hη₀] with η hη a ha b hab hb
  set u : N → ℝ := fun y => Piece.cutGauge φ y * P.height y
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u :=
    (Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff
  have hk : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) := fun i =>
    (F.isStage i).isCompactSide.contMDiff
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  let σ : Option (Fin F.card) → N → ℝ := fun j =>
    j.elim (fun y => (F.disc y).im) fun i y => -F.core i y
  let Z : Option (Fin F.card) → Set N := fun j =>
    j.elim (discSet P F.core F.disc) fun i => offCores P F.core ∩ {y | F.core i y = 0}
  have hσ : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ j) := by
    rintro (_ | i)
    exacts [ht, (hk i).neg]
  have hZ : ∀ j, IsClosed (Z j) := by
    rintro (_ | i)
    exacts [F.isCompact_discSet.isClosed,
      F.isCompact_offCores.isClosed.inter (isClosed_eq (hk i).continuous continuous_const)]
  have hC : IsCompact (offCores P F.core ∩ u ⁻¹' Icc a b) :=
    F.isCompact_offCores.inter_right (isClosed_Icc.preimage hu.continuous)
  refine (exists_band_deformation (Z := Z) (J := range some) hu hσ hC hZ (fun x hx c v => ?_)
    ?_ ?_ (fun x hx => ?_) ?_ hab).elim fun H ⟨hH, h0, hfix, hmove, _⟩ => ?_
  · -- the differentials are independent
    obtain ⟨r0, r1, r2, r3⟩ := hreg x hx.1.1 (ha.trans_le hx.2.1) (hx.2.2.trans (hb.trans hη.2))
    have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
      fun hf => (hf x).mdifferentiableAt (by simp)
    have hneg : ∀ i w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x w = (-v (some i) : ℝ) →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ (some i)) x w = (v (some i) : ℝ) := fun i w hw => by
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-F.core i) x w = _
      rw [mfderiv_neg]
      show -(mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x w) = _
      rw [hw]
      exact neg_neg (v (some i))
    by_cases hcore : ∃ i, F.core i x = 0
    · obtain ⟨i, hi⟩ := hcore
      have huniq : ∀ j, F.core j x = 0 → j = i := fun j hj =>
        by_contra fun h => (F.disjoint h).le_bot ⟨hj.ge, hi.ge⟩
      by_cases hD : x ∈ discSet P F.core F.disc
      · obtain ⟨w, hw, hwk, hwt⟩ :=
          exists_mfderiv_triple (hmd hu) (hmd (hk i)) (hmd ht) (r3 i hD hi) c (-v (some i)) (v none)
        refine ⟨w, hw, ?_⟩
        rintro (_ | j) hj
        · exact hwt
        · obtain rfl := huniq j hj.2
          exact hneg j w hwk
      · obtain ⟨w, hw, hwk⟩ := exists_mfderiv_pair (hmd hu) (hmd (hk i)) (r1 i hi) c (-v (some i))
        refine ⟨w, hw, ?_⟩
        rintro (_ | j) hj
        · exact absurd hj hD
        · obtain rfl := huniq j hj.2
          exact hneg j w hwk
    · by_cases hD : x ∈ discSet P F.core F.disc
      · obtain ⟨w, hw, hwt⟩ := exists_mfderiv_pair (hmd hu) (hmd ht) (r2 hD) c (v none)
        refine ⟨w, hw, ?_⟩
        rintro (_ | j) hj
        exacts [hwt, absurd ⟨j, hj.2⟩ hcore]
      · obtain ⟨w, hw⟩ := exists_mfderiv_single r0 c
        refine ⟨w, hw, ?_⟩
        rintro (_ | j) hj
        exacts [absurd hj hD, absurd ⟨j, hj.2⟩ hcore]
  · rintro (_ | i) x - hx
    · exact (congrArg Complex.im hx.2).trans Complex.one_im
    · exact neg_eq_zero.2 hx.2
  · rintro x hx _ ⟨i, rfl⟩
    exact ⟨neg_nonneg.2 (hx.1.2 i), fun h => ⟨hx.1, neg_eq_zero.1 h⟩⟩
  · filter_upwards with y hy hyJ _
    refine ⟨?_, fun i => neg_nonneg.1 (hyJ (some i) ⟨i, rfl⟩)⟩
    by_contra hlt
    exact (ha.trans_le hy.1).not_ge
      (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (not_le.1 hlt).le)
  · rintro (_ | i) x - hxZ
    · have hre : ∀ᶠ y in 𝓝 x, 0 < (F.disc y).re := by
        refine (Complex.continuous_re.comp F.contMDiff.continuous).continuousAt.eventually_const_lt
          ?_
        simp [show F.disc x = 1 from hxZ.2]
      filter_upwards [hre] with y hyre hy hzero
      have him : (F.disc y).im = 0 := hzero none hxZ
      have hn := F.norm_eq_one y hy.1
      have h1 : (F.disc y).re * (F.disc y).re + (F.disc y).im * (F.disc y).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
      refine ⟨hy.1, Complex.ext ?_ (by simpa using him)⟩
      rw [Complex.one_re]
      nlinarith
    · filter_upwards with y hy hzero
      exact ⟨hy.1, neg_eq_zero.1 (hzero (some i) hxZ)⟩
  · exact ⟨H, hH, h0, hfix, fun x hx hax => ⟨(hmove x hx hax).1, fun t ht' => by
      obtain ⟨h1, h2, h3⟩ := (hmove x hx hax).2 t ht'
      exact ⟨h1, h2, h3 none, fun i => ⟨fun h => ((h3 (some i)).1 ⟨h1, h⟩).2,
        fun h => ((h3 (some i)).2 ⟨hx, h⟩).2⟩⟩⟩⟩

/-- For small widths a core meets the edge of the cut in a copy of its mouth, and what of it lies
in the piece deforms into what lies in the cut, keeping its edge and the discs there. -/
theorem eventually_deformation_core :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, ∀ b, 0 ≤ b → b ≤ η →
      ∃ H : ℝ × N → N, Continuous H ∧ (∀ x, H (0, x) = x) ∧
        (∀ x, b ≤ Piece.cutGauge φ x * P.height x → ∀ t, H (t, x) = x) ∧
        (∀ x, 0 ≤ P.height x → 0 ≤ F.core i x →
          b ≤ Piece.cutGauge φ (H (1, x)) * P.height (H (1, x)) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
            0 ≤ P.height (H (t, x)) ∧ 0 ≤ F.core i (H (t, x)) ∧
            (F.core i (H (t, x)) = 0 ↔ F.core i x = 0) ∧
            (F.core i x = 0 →
              (H (t, x) ∈ discSet P F.core F.disc ↔ x ∈ discSet P F.core F.disc))) ∧
        Nonempty ({x | P.height x = 0 ∧ 0 ≤ F.core i x} ≃ₜ
          {x | Piece.cutGauge φ x * P.height x = b ∧ 0 ≤ P.height x ∧ 0 ≤ F.core i x}) := by
  obtain ⟨η₀, hη₀, hreg⟩ := hpos.exists_regular hφ
  filter_upwards [Ioc_mem_nhdsGT hη₀] with η hη i b hb0 hb
  set u : N → ℝ := fun y => Piece.cutGauge φ y * P.height y
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u :=
    (Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) := (F.isStage i).isCompactSide.contMDiff
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hgauge : ∀ x, 0 ≤ P.height x → 0 ≤ F.core i x → 0 < Piece.cutGauge φ x := fun x h h' =>
    Complex.normSq_pos.2 (sub_ne_zero.2 (hpos.off_cores i x h h'))
  let σ : Bool → N → ℝ := fun j => bif j then F.core i else fun y => (F.disc y).im
  let K : Set N := {y | 0 ≤ P.height y ∧ 0 ≤ F.core i y}
  let Z : Bool → Set N := fun j => bif j then K ∩ {y | F.core i y = 0}
    else discSet P F.core F.disc ∩ {y | F.core i y = 0}
  have hσ : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ j) := by rintro (_ | _) <;> assumption
  have hKc : IsCompact K :=
    P.isCompact_side.inter_right (isClosed_le continuous_const hk.continuous)
  have hcl : IsClosed {y | F.core i y = 0} := isClosed_eq hk.continuous continuous_const
  have hZ : ∀ j, IsClosed (Z j) := by
    rintro (_ | _)
    exacts [F.isCompact_discSet.isClosed.inter hcl, hKc.isClosed.inter hcl]
  refine (exists_band_deformation (K := K) (Z := Z) (J := {true}) hu hσ
    (hKc.inter_right (isClosed_Icc.preimage hu.continuous)) hZ (fun x hx c v => ?_) ?_ ?_
    (fun x hx => ?_) ?_ hb0).elim fun H ⟨hH, h0, hfix, hmove, ⟨e⟩⟩ => ?_
  · -- the differentials are independent
    have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
      fun hf => (hf x).mdifferentiableAt (by simp)
    have hsome : ∃ (f : N → ℝ) (r : ℝ), r ≠ 0 ∧ MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x ∧
        (∀ w (t : ℝ), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x w = t →
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x w = (r * t : ℝ)) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0 ∧
        (F.core i x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, F.core i y)) x)) ∧
        (x ∈ discSet P F.core F.disc → F.core i x = 0 → Surjective (mfderiv (𝓡 3)
          𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (f y, F.core i y, (F.disc y).im)) x)) := by
      rcases hx.1.1.eq_or_lt with h | h
      · refine ⟨P.height, Piece.cutGauge φ x, (hgauge x hx.1.1 hx.1.2).ne',
          hmd P.isCompactSide.contMDiff, fun w t hw => ?_, P.isCompactSide.regular x h.symm,
          fun hk => F.core_transverse i x h.symm hk,
          fun hD hk => F.transverse_mouth i x hD h.symm hk⟩
        have hd := (((hmd (Piece.contMDiff_cutGauge hφ.contMDiff)).hasMFDerivAt).mul
          (hmd P.isCompactSide.contMDiff).hasMFDerivAt).mfderiv
        refine (DFunLike.congr_fun hd w).trans ?_
        let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x
        let D' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Piece.cutGauge φ) x
        show Piece.cutGauge φ x * D w + P.height x * D' w = Piece.cutGauge φ x * t
        rw [← h, zero_mul, add_zero, show D w = t from hw]
      · have h' : 0 < u x := mul_pos (hgauge x hx.1.1 hx.1.2) h
        obtain ⟨r0, r1, -, r3⟩ := hreg x hx.1.1 h' (hx.2.2.trans (hb.trans hη.2))
        exact ⟨u, 1, one_ne_zero, hmd hu, fun w t hw => hw.trans (one_mul t).symm, r0,
          fun hk => r1 i hk,
          fun hD hk => r3 i hD hk⟩
    obtain ⟨f, r, hr, hf, hfu, r0, r1, r3⟩ := hsome
    by_cases hk0 : F.core i x = 0
    · by_cases hD : x ∈ discSet P F.core F.disc
      · obtain ⟨w, hw, hwk, hwt⟩ :=
          exists_mfderiv_triple hf (hmd hk) (hmd ht) (r3 hD hk0) (c / r) (v true) (v false)
        refine ⟨w, (hfu w _ hw).trans (mul_div_cancel₀ c hr), ?_⟩
        rintro (_ | _) -
        exacts [hwt, hwk]
      · obtain ⟨w, hw, hwk⟩ := exists_mfderiv_pair hf (hmd hk) (r1 hk0) (c / r) (v true)
        refine ⟨w, (hfu w _ hw).trans (mul_div_cancel₀ c hr), ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj.1 hD, hwk]
    · obtain ⟨w, hw⟩ := exists_mfderiv_single r0 (c / r)
      refine ⟨w, (hfu w _ hw).trans (mul_div_cancel₀ c hr), ?_⟩
      rintro (_ | _) hj
      exacts [absurd hj.2 hk0, absurd hj.2 hk0]
  · rintro (_ | _) x - hx
    · exact (congrArg Complex.im hx.1.2).trans Complex.one_im
    · exact hx.2
  · rintro x hx _ rfl
    exact ⟨hx.1.2, fun h => ⟨hx.1, h⟩⟩
  · have hg : ∀ᶠ y in 𝓝 x, 0 < Piece.cutGauge φ y :=
      (Piece.contMDiff_cutGauge hφ.contMDiff).continuous.continuousAt.eventually_const_lt
        (hgauge x hx.1.1 hx.1.2)
    filter_upwards [hg] with y hy hyu hyJ _
    exact ⟨nonneg_of_mul_nonneg_right hyu.1 hy, hyJ true rfl⟩
  · rintro (_ | _) x hx hxZ
    · have hre : ∀ᶠ y in 𝓝 x, 0 < (F.disc y).re := by
        refine (Complex.continuous_re.comp F.contMDiff.continuous).continuousAt.eventually_const_lt
          ?_
        simp [show F.disc x = 1 from hxZ.1.2]
      filter_upwards [hre] with y hyre hy hzero
      have hky : F.core i y = 0 := hzero true ⟨hx.1, hxZ.2⟩
      have him : (F.disc y).im = 0 := hzero false hxZ
      have hoff : y ∈ offCores P F.core := ⟨hy.1.1, fun j => by
        rcases eq_or_ne j i with rfl | hne
        · exact hky.le
        · exact le_of_not_gt fun h => (F.disjoint hne).le_bot ⟨h.le, hky.ge⟩⟩
      have hn := F.norm_eq_one y hoff
      have h1 : (F.disc y).re * (F.disc y).re + (F.disc y).im * (F.disc y).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
      refine ⟨⟨hoff, Complex.ext ?_ (by simpa using him)⟩, hky⟩
      rw [Complex.one_re]
      nlinarith
    · filter_upwards with y hy hzero
      exact ⟨hy.1, hzero true hxZ⟩
  · refine ⟨H, hH, h0, hfix, fun x hx hx' => ?_, ⟨((Homeomorph.setCongr ?_).trans e).trans
      (Homeomorph.setCongr ?_)⟩⟩
    · have hux : 0 ≤ u x := mul_nonneg (Complex.normSq_nonneg _) hx
      refine ⟨(hmove x ⟨hx, hx'⟩ hux).1, fun t ht' => ?_⟩
      obtain ⟨h1, -, h3⟩ := (hmove x ⟨hx, hx'⟩ hux).2 t ht'
      have hk0 : F.core i (H (t, x)) = 0 ↔ F.core i x = 0 :=
        ⟨fun h => ((h3 true).1 ⟨h1, h⟩).2, fun h => ((h3 true).2 ⟨⟨hx, hx'⟩, h⟩).2⟩
      exact ⟨h1.1, h1.2, hk0, fun hk => ⟨fun h => ((h3 false).1 ⟨h, hk0.2 hk⟩).1,
        fun h => ((h3 false).2 ⟨h, hk⟩).1⟩⟩
    · ext y
      refine ⟨fun h => ⟨⟨h.1.ge, h.2⟩, by simp [u, h.1]⟩, fun h => ⟨?_, h.1.2⟩⟩
      exact (mul_eq_zero.1 (h.2 : u y = 0)).resolve_left (hgauge y h.1.1 h.1.2).ne'
    · ext y
      exact ⟨fun h => ⟨h.2, h.1.1, h.1.2⟩, fun h => ⟨⟨h.2.1, h.2.2⟩, h.1⟩⟩

end Frame.IsTransversal

end Canon.Sutured

end
