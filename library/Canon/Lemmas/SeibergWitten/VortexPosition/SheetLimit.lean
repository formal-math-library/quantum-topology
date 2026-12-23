/-
The zeros of vortex sections in coordinates along surfaces.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ThickSolutions
import Canon.Lemmas.SeibergWitten.VortexPosition.EmbeddedChart
import Canon.Lemmas.SeibergWitten.VortexPosition.NearZero
import Canon.Lemmas.SeibergWitten.VortexPosition.Sheet
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetChart

/-!
# Zeros of sections along surfaces

In coordinates along surfaces consider sections of a line bundle that nearly obey the vortex
equations. If their zeros are one sheet near the surfaces, then for a subsequence the displacements
of the zeros, divided by the distances, converge to a solution of the linearised equation.

## Main definition

* `SeibergWitten.VortexPosition.IsSheetSection`: these sections.

## Main results

* `SeibergWitten.VortexPosition.exists_eventually_norm_snd_le_of_lt`: small points are near the
  surfaces if the zeros are.
* `SeibergWitten.VortexPosition.exists_subseq_of_near`: the limit of the displacements.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set
open StableMappingClass.Moduli (wirtinger_const_mul)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- In the coordinates `Φ` with the almost complex structure `J` the function `f` is the length of
the vortex section `w`. The constant `K` bounds the mass of the zeros. -/
structure IsSheetSection {Y : Type*} (f : ℝ × Y → ℝ) (Φ : ℂ × ℂ → ℝ × Y)
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (K r : ℝ) (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ)
    (L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) : Prop where
  norm_eq (p : ℂ × ℂ) (hp : p ∈ ball 0 2) : ‖w p‖ = f (Φ p)
  apply_smul (ζ : ℂ) (x : ℂ × ℂ) (hζ : ‖ζ‖ < 2) : L (ζ, 0) (I • x) = I • L (ζ, 0) x
  isVortexSection : IsVortexSection J K r (ball 0 2) w A
  hasSmallTorsion : HasSmallTorsion J K r (ball 0 2) w A
  hasVortexTrace : HasVortexTrace L K r (ball 0 2) w A
  integral_le : ∫ p in ball 0 2, ‖windingForm w A p‖ ≤ K

/-- A vortex section on a smaller ball, with a larger constant. -/
private theorem isVortexSection_ball_one {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K K' r : ℝ}
    {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (h : IsVortexSection J K r (ball 0 2) w A)
    (hm : ∫ p in ball 0 2, ‖windingForm w A p‖ ≤ K) (hr : 0 < r) (hK : 2 * |K| ≤ K') :
    IsVortexSection J K' r (ball 0 1) w A ∧ ∫ p in ball 0 1, ‖windingForm w A p‖ ≤ K' := by
  have h1 := h.of_le hr hK
  have h2 : ball (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  refine ⟨⟨h1.contDiffOn.mono h2, h1.contDiffOn_form.mono h2, fun p hp => h1.norm_le p (h2 hp),
    fun p hp => h1.norm_covariantDeriv_le p (h2 hp), fun p hp => h1.norm_sub_le p (h2 hp),
    fun p hp => h1.abs_curvature_le p (h2 hp), fun p hp => h1.curvature_le p (h2 hp),
    fun p hp => h1.abs_curvature_sub_le p (h2 hp), fun p hp => h1.le_neg_curvature p (h2 hp),
    fun p hp => h1.exists_norm_sq_lt p (hp.trans h2)⟩, ?_⟩
  have h3 : IntegrableOn (fun p => ‖windingForm w A p‖) (ball 0 2) :=
    IntegrableOn.of_bound measure_ball_lt_top ((contDiffOn_windingForm isOpen_ball h.contDiffOn
      h.contDiffOn_form).continuousOn.norm.aestronglyMeasurable measurableSet_ball) _
        ((ae_restrict_mem measurableSet_ball).mono fun p hp => by
          rw [norm_norm]
          exact h.norm_windingForm_le isOpen_ball hr hp)
  refine (setIntegral_mono_set h3 (.of_forall fun _ => norm_nonneg _) h2.eventuallyLE).trans ?_
  linarith [le_abs_self K, abs_nonneg K]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {v : ℕ → ℝ → Y → Fin 3 → ℝ} {v' : ℝ → Y → Fin 3 → ℝ} {E K K' C : ℝ} {r δ : ℕ → ℝ}
  {f : ℕ → ℝ × Y → ℝ} {Z : ℕ → Set (ℝ × Y)} {Z' : Set (ℝ × Y)} {Ψ : ℕ → ℂ × ℂ → ℝ × Y}
  {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {Ψ' : ℂ × ℂ → ℝ × Y} {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  (h' : MovingPath.IsAxisChart he v' K Z' Ψ' J')
  (h : ∀ᶠ n in atTop, MovingPath.IsAxisChart he (v n) K (Z n) (Ψ n) (J n))
  (hlim : ∀ p ∈ ball (0 : ℂ × ℂ) 2, Tendsto (fun n => Ψ n p) atTop (𝓝 (Ψ' p)))

include h' h hlim

/-- The coefficients of the linearised equations converge. -/
private theorem exists_tendstoUniformlyOn (hv : ∀ p ∈ Ψ' '' ball 0 2,
      Tendsto (fun x : ℕ × (ℝ × Y) => v x.1 x.2.1 x.2.2) (atTop ×ˢ 𝓝 p) (𝓝 (v' p.1 p.2))) :
    ∃ N : ℂ → ℂ →L[ℝ] ℂ, ContDiffOn ℝ ∞ N (ball 0 1) ∧
      (∀ ζ x, N ζ x = I / 2 * (fderiv ℝ J' (ζ, 0) (0, x) (1, 0)).2) ∧
      ∀ s < 1, TendstoUniformlyOn
        (fun n (x : ℂ × ℂ) => I / 2 * (fderiv ℝ (J n) (x.1, 0) (0, x.2) (1, 0)).2)
        (fun x => N x.1 x.2) atTop (closedBall 0 s ×ˢ closedBall 0 1) := by
  let N (ζ : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (I / 2) ∘L .snd ℝ ℂ ℂ ∘L
    ContinuousLinearMap.apply ℝ (ℂ × ℂ) (1, 0) ∘L fderiv ℝ J' (ζ, 0) ∘L .inr ℝ ℂ ℂ
  have hb {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : (ζ, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 2 := by
    simpa using (mem_ball_zero_iff.1 hζ).trans one_lt_two
  have hN : ContDiffOn ℝ ∞ N (ball 0 1) := by
    have h1 : ContDiffOn ℝ ∞ (fun ζ : ℂ => fderiv ℝ J' (ζ, 0)) (ball 0 1) :=
      (h'.isAlongAxis.contDiffOn.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun ζ => hb
    exact contDiffOn_const.clm_comp (contDiffOn_const.clm_comp (contDiffOn_const.clm_comp
      (h1.clm_comp contDiffOn_const)))
  refine ⟨N, hN, fun ζ x => rfl, fun s hs => ?_⟩
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    ((isCompact_closedBall 0 s).prod (isCompact_closedBall 0 1))]
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx => ?_
  have hx1 : x.1 ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hs hx.1
  have h1 : Tendsto (fun y : ℕ × (ℂ × ℂ) => y.2) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have h2 : Tendsto (fun y : ℕ × (ℂ × ℂ) => fderiv ℝ (J y.1) (y.2.1, 0)) (atTop ×ˢ 𝓝 x)
      (𝓝 (fderiv ℝ J' (x.1, 0))) :=
    (tendsto_axisStructure h' h hlim hv (hb hx1)).2.comp
      (tendsto_fst.prodMk (h1.fst_nhds.prodMk_nhds tendsto_const_nhds))
  have h0 {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
      [NormedSpace ℝ W] {f : ℕ × (ℂ × ℂ) → V →L[ℝ] W} {g : ℕ × (ℂ × ℂ) → V} {F : V →L[ℝ] W} {G : V}
      (hf : Tendsto f (atTop ×ˢ 𝓝 x) (𝓝 F)) (hg : Tendsto g (atTop ×ˢ 𝓝 x) (𝓝 G)) :
      Tendsto (fun y => f y (g y)) (atTop ×ˢ 𝓝 x) (𝓝 (F G)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (F, G)).comp (hf.prodMk_nhds hg)
  have h3 := ((h0 (h0 h2 ((tendsto_const_nhds (x := (0 : ℂ))).prodMk_nhds h1.snd_nhds))
    (tendsto_const_nhds (x := ((1, 0) : ℂ × ℂ)))).snd_nhds).const_mul (I / 2)
  have h4 := h0 ((hN.continuousOn.continuousAt (isOpen_ball.mem_nhds hx1)).tendsto.comp
    h1.fst_nhds) h1.snd_nhds
  exact ((h4.prodMk_nhds h3).mono_right (nhds_le_uniformity _)).mono_left
    (prod_mono le_rfl nhdsWithin_le_nhds)

/-- **Small points are near the axis** in coordinates along the surfaces, if the zeros are. -/
theorem exists_eventually_norm_snd_le_of_lt {N : ℕ} {ι : Y → EuclideanSpace ℝ (Fin N)}
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι ∧ Function.Injective ι ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι y))
    {Ω : Set (ℝ × Y)} (hr : Tendsto r atTop atTop) (hΩ : IsOpen Ω) (hδ : Tendsto δ atTop (𝓝 0))
    (hδr : ∀ n, 1 ≤ E * δ n * √(r n))
    (h1 : ∀ Q, IsCompact Q → Q ⊆ Ω → ∀ᶠ n in atTop, ∀ p ∈ Q, f n p = 0 →
      ∃ q ∈ Z n, dist (p.1, ι p.2) (q.1, ι q.2) ≤ δ n) (hΨΩ : MapsTo Ψ' (ball 0 2) Ω)
    (hw : ∀ᶠ n in atTop, ∃ w A L, IsSheetSection (f n) (Ψ n) (J n) K' (r n) w A L) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ p ∈ ball (0 : ℂ × ℂ) (1 / 2),
      f n (Ψ n p) ^ 2 < 3 / 4 → ‖p.2‖ ≤ C * δ n := by
  set K₁ := 2 * |K'| + |K|
  obtain ⟨C₁, hC₁⟩ := exists_eq_zero_of_norm_sq_lt K₁
  obtain ⟨C₂, hC₂⟩ := exists_eventually_norm_snd_le hι h' h hlim hδ
  have hb : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  obtain ⟨Q, hQ, h2, h3⟩ := exists_compact_between ((isCompact_closedBall (0 : ℂ × ℂ)
    1).image_of_continuousOn (h'.isBox.contMDiffOn.continuousOn.mono hb)) hΩ
      ((hΨΩ.mono_left hb).image_subset)
  have h4 : ∀ᶠ x : ℕ × (ℂ × ℂ) in atTop ×ˢ 𝓝ˢ (closedBall 0 1), Ψ x.1 x.2 ∈ Q :=
    (isCompact_closedBall (0 : ℂ × ℂ) 1).mem_prod_nhdsSet_of_forall fun p hp =>
      (tendsto_axisChart h hlim (hb hp)).eventually_mem
        (mem_interior_iff_mem_nhds.1 (h2 (mem_image_of_mem Ψ' hp)))
  have h5 := eventually_prod_principal_iff.1 (h4.filter_mono (prod_mono le_rfl
    principal_le_nhdsSet))
  have h6 : Tendsto (fun n => C₁ / √(r n)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hr).const_div_atTop C₁
  refine ⟨|C₂| + |C₁| * |E|, by positivity, ?_⟩
  filter_upwards [hw, h, h5, h1 Q hQ h3, hC₂ 1 one_lt_two, hr.eventually_ge_atTop C₁,
    hr.eventually_gt_atTop 0, h6.eventually_le_const one_half_pos]
    with n ⟨w, A, L, a1⟩ a2 a3 a4 a5 a6 a7 a8 p hp hwp
  have hp1 := hp
  rw [mem_ball_zero_iff] at hp1
  rw [← a1.norm_eq p (mem_ball_zero_iff.2 (by linarith))] at hwp
  obtain ⟨b1, b2⟩ := isVortexSection_ball_one a1.isVortexSection a1.integral_le a7 (K' := K₁)
    (le_add_of_nonneg_right (abs_nonneg K))
  have b3 : IsNearlyStandard (J n) K₁ (ball 0 1) :=
    (a2.isAlongAxis.isNearlyStandard.mono (ball_subset_ball one_le_two)).of_le
      ((le_abs_self K).trans (le_add_of_nonneg_left (by positivity)))
  obtain ⟨x, hx, hx0⟩ := hC₁ _ _ _ _ a6 b3 b1 b2 p hp hwp
  rw [mem_closedBall, dist_eq_norm] at hx
  have hx1 : x ∈ closedBall (0 : ℂ × ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_add_norm_sub' x p]
  obtain ⟨q, hq, hqx⟩ := a4 _ (a3 x hx1) (by rw [← a1.norm_eq x (hb hx1), hx0, norm_zero])
  have b5 : 0 ≤ δ n := dist_nonneg.trans hqx
  have b6 := a5 x hx1 q hq hqx
  have b7 : 1 / √(r n) ≤ |E| * δ n := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 a7)]
    refine (hδr n).trans ?_
    gcongr
    exact le_abs_self E
  have b8 : C₁ / √(r n) ≤ |C₁| * (|E| * δ n) := by
    rw [← mul_one_div]
    exact mul_le_mul (le_abs_self C₁) b7 (by positivity) (abs_nonneg C₁)
  have b9 := norm_le_norm_add_norm_sub x.2 p.2
  have b10 : ‖x.2 - p.2‖ ≤ ‖x - p‖ := norm_snd_le (x - p)
  have b11 := mul_le_mul_of_nonneg_right (le_abs_self C₂) b5
  linarith

/-- **The limit of the displacement**: sections whose zeros are one sheet near the surfaces. -/
theorem exists_subseq_of_near (hv : ∀ p ∈ Ψ' '' ball 0 2,
      Tendsto (fun x : ℕ × (ℝ × Y) => v x.1 x.2.1 x.2.2) (atTop ×ˢ 𝓝 p) (𝓝 (v' p.1 p.2)))
    (hr : Tendsto r atTop atTop) (hδ : Tendsto δ atTop (𝓝[>] 0)) (hδr : ∀ n, 1 ≤ E * δ n * √(r n))
    (hJ : ∀ᶠ n in atTop, IsAlongAxis (J n) K') (hK' : 1 ≤ K') (hC : 0 ≤ C)
    (hf : ∀ᶠ n in atTop, ∀ p ∈ ball (0 : ℂ × ℂ) 2, f n (Ψ n p) ^ 2 < 3 / 4 → ‖p.2‖ ≤ C * δ n)
    (hw : ∀ᶠ n in atTop, ∃ w A L, IsSheetSection (f n) (Ψ n) (J n) K' (r n) w A L ∧
      ∫ z in ball 0 1, windingForm w A (0, z) ![(0, 1), (0, I)] = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g, IsSheetChart he (v ∘ φ) v' (Z ∘ φ)
      ((fun n => {p | f n p = 0}) ∘ φ) Z' (δ ∘ φ) K (Ψ ∘ φ) (J ∘ φ) Ψ' J' g := by
  obtain ⟨hδ0, hδ1⟩ := tendsto_nhdsWithin_iff.1 hδ
  set D := C + |E| + 1
  have hD : 0 < D := by positivity
  have h1 : ∀ᶠ n in atTop, ∃ w A L, 2 * (1 / 2) * √(r n) ^ 2 = r n ∧ 0 < δ n ∧
      IsSheetSection (f n) (Ψ n) (J n) K' (r n) w A L ∧ IsAlongAxis (J n) K' ∧
        IsNearAxis (J n) K' (r n) (D * δ n) w A := by
    filter_upwards [hr.eventually_gt_atTop 0, hδ1, hw, hJ, hf]
      with n a1 (a2 : 0 < δ n) ⟨w, A, L, a3, a5⟩ a4 a6
    refine ⟨w, A, L, by rw [Real.sq_sqrt a1.le]; ring, a2, a3, a4, a3.isVortexSection,
      a3.hasSmallTorsion, a3.integral_le, a5, fun p hp hwp =>
        (a6 p hp (by rwa [← a3.norm_eq p hp])).trans ?_⟩
    gcongr
    linarith [abs_nonneg E]
  obtain ⟨k, hk⟩ := eventually_atTop.1 h1
  choose w A L h2 h3 h4 h5 h6 using fun n => hk (n + k) le_add_self
  have hk' : Tendsto (fun n => n + k) atTop atTop := tendsto_add_atTop_nat k
  obtain ⟨N, hN, hN', hJN⟩ := exists_tendstoUniformlyOn h' h hlim hv
  obtain ⟨φ, g, hφ, hg, hgN, hgz⟩ := exists_subseq_tendsto_zeros (κ := 1 / 2)
    (ρ := fun n => √(r (n + k))) (J := fun n => J (n + k)) (δ := fun n => D * δ (n + k)) (L := L)
    one_half_pos (Real.tendsto_sqrt_atTop.comp (hr.comp hk')) h5
    (fun n ζ x hζ => (h4 n).apply_smul ζ x hζ) (fun n => by rw [h2]; exact h6 n)
    (fun n => by rw [h2]; exact (h4 n).hasVortexTrace) (by simpa using (hδ0.comp hk').const_mul D)
    (fun n => (hδr (n + k)).trans <| by
      have a1 := h3 n
      have a2 : E ≤ K' * D := by nlinarith [le_abs_self E]
      rw [← mul_assoc K']
      gcongr) hN fun s hs U hU => hk'.eventually (hJN s hs U hU)
  have hφk : Tendsto (fun n => φ n + k) atTop atTop := hk'.comp hφ.tendsto_atTop
  refine ⟨fun n => φ n + k, fun i j hij => Nat.add_lt_add_right (hφ hij) k, fun ζ => D * g ζ, h',
    hφk.eventually h, fun p hp => (hlim p hp).comp hφk, contDiffOn_const.mul hg, fun ζ hζ => ?_,
      fun s η hs hη => ?_⟩
  · have a1 := (hg.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by simp)
    rw [(wirtinger_const_mul D a1).2, (hgN ζ hζ).2, ← hN', ← real_smul, ← real_smul, map_smul]
  · filter_upwards [hgz s hs (η / D) (by positivity)] with n hn ζ hζ
    have a1 {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) :
        w (φ n) (ζ, x) = 0 ↔ f (φ n + k) (Ψ (φ n + k) (ζ, x)) = 0 := by
      rw [← norm_eq_zero, (h4 (φ n)).norm_eq (ζ, x)]
      rw [mem_ball_zero_iff] at hx ⊢
      exact max_lt (((mem_closedBall_zero_iff.1 hζ).trans_lt hs).trans one_lt_two)
        (hx.trans one_lt_two)
    obtain ⟨⟨x, hx, hx0⟩, a3⟩ := hn ζ hζ
    refine ⟨⟨x, hx, (a1 hx).1 hx0⟩, fun y hy hyS => ?_⟩
    have a4 := a3 y hy ((a1 hy).2 hyS)
    rw [ofReal_mul, mul_comm (D : ℂ), mul_assoc, ← mul_assoc (η / D),
      div_mul_cancel₀ _ hD.ne'] at a4
    exact a4

end SeibergWitten.VortexPosition
