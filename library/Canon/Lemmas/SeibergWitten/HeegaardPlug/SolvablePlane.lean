/-
The linearised equation along the planes outside a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneBall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvablePunctures

/-!
# The equation along a plane

The planes outside a plug run to the short orbit. Near it they are graphs over a nondegenerate
orbit, and the rest is a ball on which the linearised equation is that of Cauchy and Riemann. So the
equation can be solved, and its adjoint can be solved up to two fields.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_isSolvablePart_plane`
-/

open Complex Filter Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Real RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L) {σ₀ : ℂ} (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2))

include hσ₀

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The planes are immersed. -/
private theorem PlugField.contMDiff_plane (hT : 6 < T) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun w => F.backMap (2 + I * σ₀, w)) ∧ ∀ w,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun w => F.backMap (2 + I * σ₀, w)) w) := by
  have h (w : ℂ) := (F.exists_isSurfaceChart_plane hσ₀ hT (‖w‖ + 1)).imp fun K h => h.2
    (he := F.isFrame) (v := fun _ => F.field) fun _ _ => .of_forall fun _ => ⟨rfl, fun _ => rfl⟩
  have hw (w : ℂ) : w ∈ ball (0 : ℂ) (‖w‖ + 1) := by simp
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨K, hF⟩ := h w
    exact hF.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hw w))
  · obtain ⟨K, hF⟩ := h w
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h1 := (hF.norm_le w (hw w) x 0 0 (hx.trans (by simp [tangentVector]; rfl))).1
    rw [map_zero, add_zero, norm_zero, mul_zero, norm_le_zero_iff] at h1
    exact congrArg Prod.fst h1

/-- **The linearised equation along a plane** outside the plug can be solved, and its adjoint up to
two fields. -/
theorem PlugField.exists_isSolvablePart_plane (hct : closedBall 0 2 ⊆ c.target) (hT : 6 < T)
    (hTi : Irrational T) {f : Fin 2 → ℂ → ℂ} (hf : ∀ i, IsPlaneTest univ (f i))
    (hf0 : LinearIndependent ℝ fun i => ∫ z, f i z) {δ : ℝ} (hδ : 0 < δ) : ∃ K L' : ℝ,
    ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {v : ℝ → M → Fin 3 → ℝ} {Ω Z' : Set (ℝ × M)}
      {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ} {foot : ℝ × M → ℝ × M} {R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
      {J : Set ℝ}, IsCurveSetting he u v Ω σ P B d foot R → IsClosed Z' → Z' ⊆ interior Ω →
      IsOpen J → J.OrdConnected →
      (∀ y ∈ F.short.image F.short.radius, ∀ k, e k y = F.frame k y) →
      (∀ p ∈ F.plane σ₀, p.1 ∈ J → p ∈ Z' ∧ σ p.1 p.2 = 0 ∧
        ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
      let E := {p ∈ F.plane σ₀ | Icc (p.1 - L') (p.1 + L') ⊆ J}
      IsSolvablePart he u v σ P B d foot E Z' K δ ∧
        ∀ q : Fin 2 → ℝ → M → ℍ[ℝ], (∀ i, IsTestField univ (q i) ∧
          ∀ (η : ℝ → M → ℍ[ℝ]) (h : ℂ → ℂ), IsTestField univ η → (∀ z ∈ tsupport (f i),
            let p := F.backMap (2 + I * σ₀, z)
            η p.1 p.2 = derivMap e σ p ((h z).re + (h z).im • imQ (F.field p.2))) →
              curveIntegral e σ foot (fun t y => ⟪q i t y, η t y⟫) = ∫ z, ⟪f i z, h z⟫) →
          IsDualSolvablePart he u v σ P B d foot q E Z' K δ := by
  obtain ⟨S₀, α, hα, hαp, hα1, hαF⟩ := F.exists_graph_plane (σ₀ := σ₀) hT hTi
    (lt_min one_pos F.short.radius_pos)
  obtain ⟨K₁, hK₁⟩ := exists_isSolvablePart_of_graph (Y := M)
    (F.isNondegenerate_short (by linarith))
  obtain ⟨L₁, hL₁, hgraph⟩ := hK₁ _ (half_pos hδ)
  obtain ⟨hG, hGi⟩ := F.contMDiff_plane hσ₀ hT
  have hG1 (w : ℂ) : (F.backMap (2 + I * σ₀, w)).1 = σ₀.re - F.backHeight w := by
    rw [F.backMap_eq]
  -- the rest of the plane is a ball
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, ∀ w, (F.backMap (2 + I * σ₀, w)).1 ≤ S₀ + L₁ → ‖w‖ < R₀ := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1
      ((F.tendsto_backHeight hct hT).eventually_lt_atBot (σ₀.re - (S₀ + L₁))))
    refine ⟨r⁻¹ + 1, fun w hw => not_le.1 fun h1 => ?_⟩
    have h2 : r⁻¹ < ‖w‖ := by linarith
    have h3 := h w⁻¹ (by
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_of_inv_lt₀ hr h2) (inv_ne_zero (norm_pos_iff.1 ((inv_pos.2 hr).trans h2)))
    rw [hG1] at hw
    rw [inv_inv] at h3
    linarith
  obtain ⟨K₂, r, hK₂, hball⟩ := F.exists_isSolvablePart_ball hσ₀ hct hT hTi hf hf0 R₀ (half_pos hδ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (max R₀ r)).exists_bound_of_continuousOn
    (continuous_fst.comp hG.continuous).continuousOn
  refine ⟨|K₁| + K₂, max L₁ (2 * C),
    fun {e he u v Ω Z' σ P B d foot R J} hS hZ' hΩ hJ hJc he' hJσ => ?_⟩
  intro E
  have hEo (p : ℝ × M) (hp : p ∈ E) : ∀ᶠ x : ℝ × M in 𝓝 p, σ x.1 x.2 = 0 → x ∈ E := by
    obtain ⟨hp, hpJ⟩ := hp
    obtain ⟨w, rfl⟩ := F.plane_eq_range hT hσ₀ ▸ hp
    have h0 : 0 < max L₁ (2 * C) := lt_max_of_lt_left hL₁
    have hw : (F.backMap (2 + I * σ₀, w)).1 ∈ J := hpJ ⟨by linarith, by linarith⟩
    obtain ⟨ε, hε, h1⟩ := isCompact_Icc.exists_thickening_subset_open hJ hpJ
    filter_upwards [continuous_fst.continuousAt (ball_mem_nhds _ hε),
      hS.eventually_mem_image_of_injective (hJ.preimage (continuous_fst.comp hG.continuous))
        hG.contMDiffOn (fun z hz => (hJσ _ (F.plane_eq_range hT hσ₀ ▸ ⟨z, rfl⟩) hz).imp
          (fun h => hΩ h) And.left) (z := w) hw (hGi w) univ_mem]
      with x hx hx' hσ
    obtain ⟨w', -, rfl⟩ := hx' hσ
    refine ⟨F.plane_eq_range hT hσ₀ ▸ ⟨w', rfl⟩, fun t ht => h1 (mem_thickening_iff.2
      ⟨t + ((F.backMap (2 + I * σ₀, w)).1 - (F.backMap (2 + I * σ₀, w')).1), ⟨?_, ?_⟩, ?_⟩)⟩
    · linarith [ht.1]
    · linarith [ht.2]
    · rwa [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_sub_comm]
  -- the part near the short orbit
  have hJ₁ : IsOpen (J ∩ Ioi S₀) := hJ.inter isOpen_Ioi
  have hpl {z : ℂ} (hz : z.re ∈ J ∩ Ioi S₀) : (z.re, F.short (z.im, α z)) ∈ F.plane σ₀ :=
    (hαF (z.re, _) hz.2).2 ⟨z.im, rfl⟩
  obtain ⟨h1, h2⟩ := hgraph (T := F.short.congr he') (a := α) hS rfl rfl rfl rfl hJ₁ hJ₁
    (hJc.inter ordConnected_Ioi) Subset.rfl hα.contDiffOn hαp (fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hJσ _ (hpl hz) hz.1
      obtain ⟨-, h4, h5⟩ := hα1 z hz.2
      refine ⟨h4.trans_le (min_le_right _ _), h5.le.trans (min_le_left _ _), hΩ h1, h2, ?_⟩
      filter_upwards [h3, continuous_snd.continuousAt.preimage_mem_nhds
        ((F.short.isOpen_image F.isFrame le_rfl).mem_nhds
          ⟨(z.im, α z), h4.trans_le (min_le_right _ _), rfl⟩)] with x hx hx'
      obtain ⟨p, hp, hpx⟩ := hx'
      rw [hx.1, ← hpx, F.field_short p hp]) hZ' hΩ fun z hz => (hJσ _ (hpl hz) hz.1).1
  set E₁ := {p : ℝ × M | Icc (p.1 - L₁) (p.1 + L₁) ⊆ J ∩ Ioi S₀ ∧
    ∃ s, F.short.congr he' (s, α ⟨p.1, s⟩) = p.2}
  set E₂ := (fun w => F.backMap (2 + I * σ₀, w)) '' ball 0 R₀
  have hE (p : ℝ × M) (hp : p ∈ E) : p ∈ E₁ ∨ p ∈ E₂ := by
    obtain ⟨hp, hpJ⟩ := hp
    rcases le_or_gt p.1 (S₀ + L₁) with h | h
    · obtain ⟨w, rfl⟩ := F.plane_eq_range hT hσ₀ ▸ hp
      exact .inr ⟨w, mem_ball_zero_iff.2 (hR₀ w h), rfl⟩
    · refine .inl ⟨fun t ht => ⟨hpJ (Icc_subset_Icc ?_ ?_ ht), ?_⟩, (hαF p (by linarith)).1 hp⟩
      · linarith [le_max_left L₁ (2 * C)]
      · linarith [le_max_left L₁ (2 * C)]
      · show S₀ < t
        linarith [ht.1]
  have h3 : IsSolvablePart he u v σ P B d foot E₁ Z' |K₁| (δ / 2) :=
    ⟨h1.eventually_mem, fun Z e1 e2 e3 => by
      simpa only [VortexSurface.IsSolvable, sq_abs] using h1.isSolvable Z e1 e2 e3⟩
  have h4 {q : Fin 2 → ℝ → M → ℍ[ℝ]} (hq : ∀ i, Continuous fun p : ℝ × M => q i p.1 p.2) :
      IsDualSolvablePart he u v σ P B d foot q E₁ Z' |K₁| (δ / 2) :=
    ⟨h1.eventually_mem, fun Z e1 e2 e3 => by
      simpa only [IsDualSolvable, sq_abs] using (h2 hq).isDualSolvable Z e1 e2 e3⟩
  have hδ2 := half_pos hδ
  by_cases hE₂ : ∃ p ∈ E₂, p ∈ E
  · -- the times of the ball are in `J`
    obtain ⟨-, ⟨w₀, hw₀, rfl⟩, -, hw₀J⟩ := hE₂
    have hr {w : ℂ} {r' : ℝ} (hw : w ∈ ball 0 r') (hr' : r' ≤ max R₀ r) :=
      abs_le.1 (hC w (ball_subset_closedBall (ball_subset_ball hr' hw)))
    obtain ⟨h5, h6⟩ := hball hS hZ' hΩ fun w hw => hJσ _ (F.plane_eq_range hT hσ₀ ▸ ⟨w, rfl⟩)
      (hw₀J (by
        obtain ⟨h5, h6⟩ := hr hw₀ (le_max_left _ _)
        obtain ⟨h7, h8⟩ := hr hw (le_max_right _ _)
        simp only [Function.comp_apply] at h5 h6 h7 h8
        constructor <;> linarith [le_max_right L₁ (2 * C)]))
    have hE' {Z : Set (ℝ × M)} (hZE : ∀ p ∈ Z, σ p.1 p.2 = 0 → p ∈ E) (p : ℝ × M) (hp : p ∈ Z)
        (h0 : σ p.1 p.2 = 0) : p ∈ ⋃ i, cond i E₁ E₂ :=
      (hE p (hZE p hp h0)).elim (fun h => mem_iUnion.2 ⟨true, h⟩) fun h => mem_iUnion.2 ⟨false, h⟩
    have hK (i : Bool) : 0 ≤ cond i |K₁| K₂ ∧ 0 ≤ δ / 2 := by
      cases i
      exacts [⟨hK₂, hδ2.le⟩, ⟨abs_nonneg _, hδ2.le⟩]
    refine ⟨⟨hEo, fun Z e1 e2 e3 => ?_⟩, fun q hq => ⟨hEo, fun Z e1 e2 e3 => ?_⟩⟩
    · have h7 := (IsSolvablePart.iUnion (E := fun i => cond i E₁ E₂) hS hZ' hΩ hK
        (Bool.rec h5 h3)).isSolvable Z e1 e2 (hE' e3)
      simpa only [Fintype.sum_bool, cond_true, cond_false, add_halves] using h7
    · have hqc (i : Fin 2) : Continuous fun p : ℝ × M => q i p.1 p.2 := (hq i).1.1.continuous
      have h7 := (IsDualSolvablePart.iUnion (E := fun i => cond i E₁ E₂) hS hZ' hΩ hqc hK
        (Bool.rec (h6 q hq) (h4 hqc))).isDualSolvable Z e1 e2 (hE' e3)
      simpa only [Fintype.sum_bool, cond_true, cond_false, add_halves] using h7
  · have hE' (p : ℝ × M) (hp : p ∈ E) : p ∈ E₁ := (hE p hp).resolve_right fun h => hE₂ ⟨p, h, hp⟩
    exact ⟨IsSolvablePart.mono hS hΩ ⟨hEo, fun Z e1 e2 e3 => h3.isSolvable Z e1 e2
        fun p hp h0 => hE' p (e3 p hp h0)⟩ (abs_nonneg _) (le_add_of_nonneg_right hK₂) hδ2.le
          (half_le_self hδ.le),
      fun q hq => IsDualSolvablePart.mono hS hZ' hΩ ⟨hEo, fun Z e1 e2 e3 =>
        (h4 fun i => (hq i).1.1.continuous).isDualSolvable Z e1 e2 fun p hp h0 =>
          hE' p (e3 p hp h0)⟩ (abs_nonneg _) (le_add_of_nonneg_right hK₂) hδ2.le
            (half_le_self hδ.le)⟩

end SeibergWitten.HeegaardPlug
