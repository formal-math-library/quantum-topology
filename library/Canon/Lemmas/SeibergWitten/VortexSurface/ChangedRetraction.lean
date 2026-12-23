/-
The retraction of a static curve, if the frames change outside a part of the three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.JoinedRetraction
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.ReframedSections
import Canon.Lemmas.SeibergWitten.VortexSurface.SameFrames
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticRetraction

/-!
# Static curves in changed frames

Let the frame and the vector field of a closed three-manifold change, but not over an open set `U`,
and let the components of the field be as before. Then a static curve is a curve in the new frame,
with a new retraction. Over a set with closure in `U` this is the old one in a narrow tube.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_isCurveSetting_of_closure`: **the curve and
  its retraction** in the changed frame.
-/

open Manifold Set SeibergWitten.LargeField
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e₁ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
  {u u₁ : (y : Y) → TangentSpace (𝓡 3) y} {U V : Set Y}

/-- Tangent vectors in two frames agree where the frames do, at all times. -/
private theorem tangentVector_eq (hU : IsSameOn he he₁ u u₁ 0 0 U) {y : Y} (hy : y ∈ U) (s t : ℝ)
    (h : ℍ[ℝ]) : (tangentVector e₁ (t, y) h : ℝ × EuclideanSpace ℝ (Fin 3)) =
      tangentVector e (s, y) h := by
  simp only [tangentVector, hU.frame_eq _ hy]
  rfl

variable [T2Space Y] [CompactSpace Y] {x : Y → ℍ[ℝ]} {v₀ : Y → Fin 3 → ℝ} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The retraction in other frames, which is the given one over a part where the frames agree. -/
private theorem exists_isRetraction (hU : IsSameOn he he₁ u u₁ 0 0 U) (hV : closure V ⊆ U)
    (hR : IsRetraction e (fun _ => x) d foot R)
    (hf : ∀ t y, ‖x y‖ < d → foot (t, y) = (t, (foot (0, y)).2))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he₁ u₁))
    (hn1 : ∀ y, direction he₁ u₁ y ⬝ᵥ direction he₁ u₁ y = 1)
    (hv : HasBoundedDerivs e₁ fun _ => v₀) (hv1 : ∀ y, v₀ y ⬝ᵥ v₀ y = 1)
    (hσ : IsTransverseSection he₁ u₁ (fun _ => v₀) fun _ => x) :
    ∃ (d₁ : ℝ) (foot₁ : Y → Y) (R₁ : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
      IsRetraction e₁ (fun _ => x) d₁ (fun p => (p.1, foot₁ p.2)) R₁ ∧
        ∀ y, ‖x y‖ < d₁ → foot₁ y ∈ V ∨ (foot (0, y)).2 ∈ V →
          y ∈ U ∧ (foot (0, y)).2 = foot₁ y := by
  set f : Y → Y := fun y => (foot (0, y)).2
  have hx : Continuous x := hσ.contMDiff.continuous.comp (.prodMk_right 0)
  have hfd : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f {y | ‖x y‖ < d} :=
    contMDiff_snd.comp_contMDiffOn (hR.contMDiffOn.comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun p hp => hp)
  have hd : IsOpen {y | ‖x y‖ < d} := isOpen_lt hx.norm continuous_const
  have hf0 {y : Y} (hy : x y = 0) : f y = y := congrArg Prod.snd (hR.eq_self (0, y) hy)
  have hO := (hfd.continuousOn.isOpen_inter_preimage hd hU.isOpen).inter hU.isOpen
  obtain ⟨d₂, foot₂, R₂, h1⟩ := hσ.exists_isRetraction hn hn1 hv fun _ => hv1
  obtain ⟨d₃, foot₃, R₃, h2, h3⟩ := h1.exists_eq_static he₁ ⟨hσ.contMDiff, hσ.exists_norm_le⟩
    (isClosed_closure (s := V).inter (isClosed_eq hx continuous_const)) hO (fun y hy => by
      have h2 : ‖x y‖ < d := by
        rw [hy.2, norm_zero]
        exact hR.pos
      exact ⟨⟨h2, by simpa [hf0 hy.2] using hV hy.1⟩, hV hy.1⟩)
    (fun _ _ _ => rfl) (hfd.mono fun y hy => hy.1.1) (fun t y hy => hR.eq_zero (0, y) hy.1.1)
    (fun y _ hy => hf0 hy) (R₁ := fun y => R 0 y) (fun t y hy h => by
      have h2 := ((hfd.contMDiffAt (hd.mem_nhds hy.1.1)).mdifferentiableAt (by simp)).hasMFDerivAt
      have h3 (t : ℝ) := ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (t, y)).prodMk
        (h2.comp (t, y) (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (t, y)))).mfderiv
      have h4 : (fun p : ℝ × Y => (p.1, f p.2)) =ᶠ[𝓝 (0, y)] foot := by
        filter_upwards [continuousAt_snd.eventually_mem (hd.mem_nhds hy.1.1)] with p hp
        exact (hf p.1 p.2 hp).symm
      have h5 := hR.mfderiv_apply (0, y) hy.1.1 h
      have h6 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℝ × Y => (p.1, f p.2))
        (t, y) = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) foot (0, y) :=
          (h3 t).trans ((h3 0).symm.trans h4.mfderiv_eq)
      refine Eq.trans ?_ (tangentVector_eq hU hy.1.2 0 t _).symm
      refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
        L (tangentVector e₁ (t, y) h)) h6).trans ?_
      exact (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) foot (0, y))
        (tangentVector_eq hU hy.2 0 t h)).trans h5) fun y hy h0 w => by
        rw [← hU.normalVector_eq hy.2]
        exact hR.apply_normalVector 0 y w h0
  obtain ⟨d₄, hd₄, R₄, h4⟩ := h2.exists_static hn hv hσ
  obtain ⟨W, hW, hKW, h5⟩ := eventually_nhdsSet_iff_exists.1 h3
  set f₁ : Y → Y := fun y => (foot₃ (0, y)).2
  obtain ⟨δ, hδ, hδd, hδd₄⟩ : ∃ δ > 0, δ < d ∧ δ < d₄ :=
    ⟨min d d₄ / 2, half_pos (lt_min hR.pos hd₄.1),
      lt_min_iff.1 (half_lt_self (lt_min hR.pos hd₄.1))⟩
  have hf₁ : ContinuousOn f₁ {y | ‖x y‖ ≤ δ} := continuous_snd.comp_continuousOn
    (h2.contMDiffOn.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => (lt_of_le_of_lt hy hδd₄).trans_le hd₄.2)
  have hfδ : ContinuousOn f {y | ‖x y‖ ≤ δ} :=
    hfd.continuousOn.mono fun y hy => lt_of_le_of_lt hy hδd
  have hδc : IsClosed {y | ‖x y‖ ≤ δ} := isClosed_le hx.norm continuous_const
  have hC := (((hf₁.preimage_isClosed_of_isClosed hδc (isClosed_closure (s := V))).union
    (hfδ.preimage_isClosed_of_isClosed hδc (isClosed_closure (s := V)))).inter
      (hW.inter hU.isOpen).isClosed_compl).isCompact
  obtain ⟨a, ha, h6⟩ := hC.exists_forall_le' hx.norm.continuousOn (a := 0) fun y hy => by
    refine norm_pos_iff.2 fun h0 => hy.2 ?_
    have h6 : f₁ y = y := congrArg Prod.snd (h2.eq_self (0, y) h0)
    have h7 : y ∈ closure V := by
      obtain h | h := hy.1
      · exact h6 ▸ h.2
      · exact hf0 h0 ▸ h.2
    exact ⟨hKW ⟨h7, h0⟩, hV h7⟩
  refine ⟨min δ a, f₁, R₄, h4.mono (lt_min hδ ha) ((min_le_left _ _).trans hδd₄.le),
    fun y hy h7 => ?_⟩
  obtain ⟨h8, h9⟩ := lt_min_iff.1 hy
  by_cases h10 : y ∈ W ∩ U
  · exact ⟨h10.2, (congrArg Prod.snd (h5 y h10.1 0 (h8.trans (hδd₄.trans_le hd₄.2))).1).symm⟩
  · exact absurd (h6 y ⟨h7.imp (fun h => ⟨h8.le, subset_closure h⟩) fun h =>
      ⟨h8.le, subset_closure h⟩, h10⟩) h9.not_ge

variable [MeasurableSpace Y] [BorelSpace Y] {g : ℕ} {X : WideCurve Y g}
  {K κ A r ℓ α β k c : ℝ} {p q q' : Fin g → Bool → ℝ}

/-- **A static curve in changed frames** has a narrow tube with a static retraction. Where one of
both retractions has values in `V`, they are the same. -/
theorem WideCurve.IsWide.exists_isCurveSetting_of_closure
    (hX : X.IsWide he u K κ A r ℓ α β k p q q') (hs : X.IsStatic c)
    (hU : IsSameOn he he₁ u u₁ 0 0 U) (hn : ∀ y, direction he₁ u₁ y = direction he u y)
    (hu₁ : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u₁ x⟩ : TangentBundle (𝓡 3) Y))) (hu₁0 : ∀ x, u₁ x ≠ 0)
    (hV : closure V ⊆ U) :
    ∃ d₀ > 0, ∃ (foot₁ : Y → Y) (R₁ : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
      IsTransverseSection he₁ u₁ X.v X.σ ∧ ∀ d ∈ Ioc 0 d₀, 2 * d ≤ X.d ∧
        IsCurveSetting he₁ u₁ X.v (X.Ω ∩ univ ×ˢ U) X.σ X.P X.B d (fun p => (p.1, foot₁ p.2)) R₁ ∧
        ∀ t y, ‖X.σ t y‖ < d → foot₁ y ∈ V ∨ (X.foot (t, y)).2 ∈ V →
          y ∈ U ∧ X.foot (t, y) = (t, foot₁ y) := by
  have hσ₁ := hX.isTransverseSection.of_frame hn
  replace hX := hX.isCurveSetting
  have hN := hX.isNormalSection
  have hn₁ := contMDiff_direction he₁ u₁ hu₁ hu₁0
  have hn₁1 (y : Y) := dotProduct_direction_self he₁ u₁ (hu₁0 y)
  have hb {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
      (hf : HasBoundedDerivs e f) := hf.of_frame he he₁
  have hbσ := hb ⟨hN.contMDiff, fun l => (hN.exists_norm_le l).imp fun _ h t y => (h t y).1⟩
  have hbv := hb ⟨hX.contMDiff, hX.exists_norm_pathDerivs_le⟩
  have hσ0 : X.σ = fun _ => X.σ 0 := funext hs.section_eq
  have hv0 : X.v = fun _ => X.v 0 := funext hs.field_eq
  obtain ⟨d₁, foot₁, R₁, h1, h2⟩ := exists_isRetraction (x := X.σ 0) (v₀ := X.v 0) hU hV
    (hσ0 ▸ hX.isRetraction) hs.foot_eq hn₁ hn₁1 (hv0 ▸ hbv) (hX.dotProduct_self 0) (by
      rw [← hσ0, ← hv0]
      exact hσ₁)
  rw [← hσ0] at h1
  obtain ⟨d₂, hd₂, h3, h4⟩ := h1.exists_coordinate hn₁ hn₁1 hX.contMDiff hbv.exists_norm_le
    hX.dotProduct_self hN.contMDiff hbσ.exists_norm_le hσ₁.imQ_mul
  have hXd := hX.isRetraction.pos
  have hd₂0 := h3.pos
  refine ⟨min d₂ (X.d / 2), by positivity, foot₁, R₁, hσ₁, fun d hd => ?_⟩
  obtain ⟨hdd₂, hdX⟩ := le_min_iff.1 hd.2
  refine ⟨by linarith, ⟨hu₁, hu₁0, hX.contMDiff, hX.dotProduct_self, hbv.exists_norm_le,
    ⟨hN.contMDiff, hN.contMDiff_form, hN.contMDiff_spinor, fun l => ?_, hσ₁.imQ_mul, fun t y => ?_,
      ?_, ?_⟩, h3.mono hd.1 hdd₂, ?_⟩, fun t y hy h => ?_⟩
  · obtain ⟨C, hC⟩ := hbσ.exists_norm_le l
    obtain ⟨D, hD⟩ := (hb ⟨hN.contMDiff_form, fun l =>
      (hN.exists_norm_le l).imp fun _ h t y => (h t y).2.1⟩).exists_norm_le l
    obtain ⟨E, hE⟩ := (hb ⟨hN.contMDiff_spinor, fun l =>
      (hN.exists_norm_le l).imp fun _ h t y => (h t y).2.2⟩).exists_norm_le l
    exact ⟨max C (max D E), fun t y => ⟨(hC t y).trans (le_max_left _ _), (hD t y).trans
      ((le_max_left _ _).trans (le_max_right _ _)), (hE t y).trans
        ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  · rw [hn]
    exact hN.imQ_mul_spinor t y
  · refine hN.exists_pathDirac_le.imp fun C hC t y h => ?_
    rw [← hU.pathDirac_eq h.2.2, pathGradient, ← hU.pathDeriv_eq h.2.2]
    exact hC t y h.1
  · refine hN.exists_normalVector_le.imp fun C hC t y h w hw => ?_
    rw [← hU.normalVector_eq h.2.2]
    exact hC t y h.1 w (hn y ▸ hw)
  · exact h4.imp fun C hC t y h => hC t y (h.trans_le hdd₂)
  · have h5 : ‖X.σ 0 y‖ < d := hs.section_eq t ▸ hy
    have h6 := hs.foot_eq t y (by linarith)
    obtain ⟨h7, h8⟩ := h2 y (h5.trans_le (hdd₂.trans hd₂)) (h.imp_right fun h => by
      rwa [h6] at h)
    exact ⟨h7, h6.trans (congrArg (t, ·) h8)⟩

end SeibergWitten.VortexSurface
