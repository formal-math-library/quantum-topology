/-
The displacement of sets from surfaces that are holomorphic for a moving field.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface
import Canon.Lemmas.SeibergWitten.VortexPosition.EmbeddedChart
import Canon.Lemmas.SeibergWitten.VortexPosition.NormalFunction

/-!
# The displacement in coordinates

Sets that are displaced from a surface by nearly `δ n • V` are within multiples of `δ n` of it, over
compact sets. In any coordinates along the surface the displacement gives the vector field `V`, up
to tangent vectors.

## Main results

* `SeibergWitten.MovingPath.HasDisplacement.exists_eventually_norm_snd_le`: these bounds.
* `SeibergWitten.MovingPath.HasDisplacement.exists_eq`: the vector field in coordinates.
-/

open Complex EmbeddedContact Filter Function Manifold Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {N : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {d : ℝ → Y → Fin 3 → ℝ} {K : ℝ} {S : Set (ℝ × Y)} {Ψ : ℂ × ℂ → ℝ × Y}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsAxisChart he d K S Ψ J)

omit [CompactSpace Y] [T2Space Y] in
include h in
/-- Two coordinates along a surface have the same tangent vectors. -/
theorem IsAxisChart.exists_boxQuaternion_eq {K' : ℝ} {Ψ' : ℂ × ℂ → ℝ × Y}
    {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h' : IsAxisChart he d K' S Ψ' J') {x x' : ℂ}
    (hx : (x, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 2) (hx' : (x', (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 2)
    (heq : Ψ (x, 0) = Ψ' (x', 0)) (a : ℂ) :
    ∃ b, boxQuaternion he Ψ (x, 0) (a, 0) = boxQuaternion he Ψ' (x', 0) (b, 0) := by
  obtain ⟨Θ, hΘ0, hΘ⟩ := h.toIsFieldChart.isBox.exists_change isOpen_ball h'.toIsFieldChart.isBox
    isOpen_ball hx hx' heq
  obtain ⟨h1, -, -, h2, -⟩ := hΘ.self_of_nhds
  have h3 : ContinuousAt (fun y : ℂ => (y, (0 : ℂ))) x := by fun_prop
  have h4 : ∀ᶠ y in 𝓝 x, (Θ (y, 0)).2 = 0 := by
    filter_upwards [h3.eventually hΘ, h3.eventually_mem (isOpen_ball.mem_nhds hx)] with y a1 a2
    exact (h'.mem_iff _ a1.2.1).1 (by rw [a1.2.2.1]; exact (h.mem_iff _ a2).2 rfl)
  have h5 : HasFDerivAt (fun y : ℂ => Θ (y, 0)) (fderiv ℝ Θ (x, 0) ∘L .inl ℝ ℂ ℂ) x :=
    (h1.differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x 0)
  have h6 := congrArg (fun L => L a)
    (h5.snd.unique ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq h4))
  refine ⟨(fderiv ℝ Θ (x, 0) (a, 0)).1, boxQuaternion_eq_of_boxDeriv_eq heq ?_⟩
  rw [h2, hΘ0]
  exact congrArg (boxDeriv Ψ' (x', 0)) (Prod.ext rfl h6 : fderiv ℝ Θ (x, 0) (a, 0) = (_, 0))

include hκ h

/-- **Points near the surface** are near the axis in coordinates. -/
theorem IsAxisChart.exists_norm_snd_le {s : ℝ} (hs : s < 2) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x ∈ closedBall (0 : ℂ × ℂ) s, ∀ q ∈ S,
      dist ((Ψ x).1, κ (Ψ x).2) (q.1, κ q.2) ≤ ε →
        ‖x.2‖ ≤ C * dist ((Ψ x).1, κ (Ψ x).2) (q.1, κ q.2) := by
  by_contra! hn
  choose x hx q hq hd hC using fun n : ℕ => hn n (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨C, h1⟩ := exists_eventually_norm_snd_le hκ h (.of_forall fun _ => h)
    (fun p _ => tendsto_const_nhds)
    (squeeze_zero (fun n => dist_nonneg) hd tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n, a1, a2⟩ := ((h1 s hs).and (eventually_ge_atTop ⌈C⌉₊)).exists
  have a3 := a1 (x n) (hx n) (q n) (hq n) le_rfl
  exact (hC n).not_ge (a3.trans (mul_le_mul_of_nonneg_right (Nat.ceil_le.1 a2) dist_nonneg))

variable {O : Set Y} {X : ℕ → Set (ℝ × Y)} {δ : ℕ → ℝ} {V : ℝ × Y → ℍ[ℝ]}
  (hV : HasDisplacement he (fun _ => d) d (fun _ => S) X S O δ V)
  (hδ : Tendsto δ atTop (𝓝[>] 0))

include hV hδ

/-- **Displaced sets** are near the axis in coordinates. -/
theorem HasDisplacement.exists_eventually_norm_snd_le
    (h0 : ∀ A, IsCompact A → A ⊆ O → ∀ η > 0, ∀ᶠ n in atTop, IsNearOver κ A η (X n) S)
    (hΨ : ∀ p ∈ ball (0 : ℂ × ℂ) 2, (Ψ p).2 ∈ O) {s : ℝ} (hs : s < 2) :
    ∃ C, ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : ℂ × ℂ) s, Ψ x ∈ X n → ‖x.2‖ ≤ C * δ n := by
  obtain ⟨hδ0, hδ1⟩ := tendsto_nhdsWithin_iff.1 hδ
  have hb := closedBall_subset_ball (x := (0 : ℂ × ℂ)) hs
  obtain ⟨C₀, ε, hε, h1⟩ := h.exists_norm_snd_le hκ hs
  let f (p : ℝ × Y) : ℝ × EuclideanSpace ℝ (Fin N) := (p.1, κ p.2)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ f :=
    ContMDiff.prodMk_space (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3)) (hκ.1.comp contMDiff_snd)
  -- the sets tend to the axis
  have h2 {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : ℂ × ℂ) s, Ψ x ∈ X n →
      ‖x.2‖ ≤ η := by
    have a1 : 0 < η / (|C₀| + 1) := by positivity
    filter_upwards [h0 ((fun x => (Ψ x).2) '' closedBall 0 s)
      ((isCompact_closedBall _ _).image_of_continuousOn
        (continuous_snd.comp_continuousOn (h.contMDiffOn.continuousOn.mono hb)))
      (image_subset_iff.2 fun x hx => hΨ x (hb hx)) (min ε (η / (|C₀| + 1))) (lt_min hε a1)]
      with n hn x hx hxX
    obtain ⟨q, hq, hxq⟩ := hn _ hxX (mem_image_of_mem _ hx)
    refine (h1 x hx q hq (hxq.trans (min_le_left _ _))).trans ?_
    have a2 := (le_div_iff₀ (by positivity)).1 (hxq.trans (min_le_right _ _))
    have a3 := dist_nonneg (x := ((Ψ x).1, κ (Ψ x).2)) (y := (q.1, κ q.2))
    nlinarith [le_abs_self C₀]
  have key : ∃ C, ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : ℂ × ℂ) s, Ψ x ∈ X n →
      ∃ q ∈ S, dist (f (Ψ x)) (f q) ≤ C * δ n := by
    refine (isCompact_closedBall (0 : ℂ × ℂ) s).induction_on
      (p := fun T => ∃ C, ∀ᶠ n in atTop, ∀ x ∈ T, Ψ x ∈ X n →
        ∃ q ∈ S, dist (f (Ψ x)) (f q) ≤ C * δ n) ⟨0, by simp⟩
      (fun A B hAB ⟨C, hC⟩ => ⟨C, hC.mono fun n hn x hx => hn x (hAB hx)⟩)
      (fun A B ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, ?_⟩) fun x₀ hx₀ => ?_
    · filter_upwards [hC, hD, hδ1] with n a1 a2 (a3 : 0 < δ n) x hx hxX
      rcases hx with hx | hx
      · obtain ⟨q, hq, hxq⟩ := a1 x hx hxX
        exact ⟨q, hq, hxq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) a3.le)⟩
      · obtain ⟨q, hq, hxq⟩ := a2 x hx hxX
        exact ⟨q, hq, hxq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) a3.le)⟩
    · by_cases hx0 : x₀.2 = 0
      · obtain ⟨K', Φ, J₁, Φ', J', g, hp, -, hS⟩ :=
          hV (Ψ x₀) ((h.mem_iff x₀ (hb hx₀)).2 hx0) (hΨ x₀ (hb hx₀))
        have hb0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
        obtain ⟨b1, b2⟩ := tendsto_invFunOn_axisChart hS.isAxisChart hS.eventually_isAxisChart
          hS.tendsto hb0
        rw [hp] at b1 b2
        have b3 : Tendsto (fun w : ℕ × (ℂ × ℂ) => (w.1, Ψ w.2)) (atTop ×ˢ 𝓝 x₀)
            (atTop ×ˢ 𝓝 (Ψ x₀)) :=
          tendsto_id.prodMap (h.contMDiffOn.continuousOn.continuousAt
            (isOpen_ball.mem_nhds (hb hx₀))).tendsto
        let y (w : ℕ × (ℂ × ℂ)) := invFunOn (Φ w.1) (ball 0 2) (Ψ w.2)
        have b4 : Tendsto y (atTop ×ˢ 𝓝 x₀) (𝓝 0) := b2.comp b3
        have b5 : Tendsto (fun w => (w.1, y w, ((y w).1, (0 : ℂ)))) (atTop ×ˢ 𝓝 x₀)
            (atTop ×ˢ 𝓝 ((0 : ℂ × ℂ), (0 : ℂ × ℂ))) :=
          tendsto_fst.prodMk (b4.prodMk_nhds (b4.fst_nhds.prodMk_nhds tendsto_const_nhds))
        obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
          (hS.contDiffOn.continuousOn.mono (closedBall_subset_ball (by norm_num)))
        set D := fderiv ℝ (fun q => f (Φ' q)) 0
        have b6 : ∀ᶠ w in atTop ×ˢ 𝓝 x₀, Ψ w.2 ∈ X w.1 →
            ∃ q ∈ S, dist (f (Ψ w.2)) (f q) ≤ (‖D‖ + 1) * (G + 1) * δ w.1 := by
          filter_upwards [b3.eventually b1, b5.eventually (eventually_norm_axisChart_sub_le
            hS.isAxisChart hS.eventually_isAxisChart hS.tendsto hf hb0 one_pos),
            b4.eventually_mem (ball_mem_nhds 0 one_half_pos),
            tendsto_fst.eventually (hS.eventually_norm_sub_le (1 / 2) 1 (by norm_num) one_pos),
            tendsto_fst.eventually hδ1, tendsto_fst.eventually hS.eventually_isAxisChart]
            with w a1 a2 a3 a4 (a5 : 0 < δ w.1) a6 hX
          have a7 : Φ w.1 (y w) = Ψ w.2 := invFunOn_eq a1
          rw [mem_ball_zero_iff] at a3
          have a8 := (norm_fst_le (y w)).trans a3.le
          have a9 := (a4 (y w).1 (mem_closedBall_zero_iff.2 a8)).2 (y w).2 (mem_ball_zero_iff.2
            (((norm_snd_le (y w)).trans_lt a3).trans one_half_lt_one)) (by rwa [a7])
          have a10 := norm_le_norm_add_norm_sub' (y w).2 (δ w.1 * g (y w).1)
          rw [norm_mul, norm_real, Real.norm_of_nonneg a5.le] at a10
          have a11 := mul_le_mul_of_nonneg_left (hG (y w).1 (mem_closedBall_zero_iff.2 a8)) a5.le
          refine ⟨Φ w.1 ((y w).1, 0), (a6.mem_iff _ ?_).2 rfl, ?_⟩
          · exact mem_ball_zero_iff.2 (max_lt (a8.trans_lt (by norm_num)) (by simp))
          · have a12 : y w - ((y w).1, 0) = (0, (y w).2) := by simp [Prod.ext_iff]
            rw [a7, a12, one_mul] at a2
            have a13 : ‖((0, (y w).2) : ℂ × ℂ)‖ = ‖(y w).2‖ := by simp [Prod.norm_def]
            have a14 := norm_le_norm_add_norm_sub' (f (Ψ w.2) - f (Φ w.1 ((y w).1, 0)))
              (D (0, (y w).2))
            have a15 := D.le_opNorm (0, (y w).2)
            rw [a13] at a2 a15
            rw [dist_eq_norm]
            calc _ ≤ (‖D‖ + 1) * ‖(y w).2‖ := by linarith
              _ ≤ (‖D‖ + 1) * ((G + 1) * δ w.1) := by gcongr; linarith
              _ = _ := by ring
        obtain ⟨P, hP, Q, hQ, b7⟩ := eventually_prod_iff.1 b6
        exact ⟨{x | Q x}, mem_nhdsWithin_of_mem_nhds hQ, _, hP.mono fun n hn x hx => b7 hn hx⟩
      · have a1 : 0 < ‖x₀.2‖ := norm_pos_iff.2 hx0
        refine ⟨{x | ‖x₀.2‖ / 2 < ‖x.2‖} ∩ closedBall 0 s, inter_mem (mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds (half_lt_self a1)))
            self_mem_nhdsWithin, 0, ?_⟩
        filter_upwards [h2 (half_pos a1)] with n hn x hx hxX
        exact ((hn x hx.2 hxX).not_gt hx.1).elim
  obtain ⟨C, hC⟩ := key
  refine ⟨|C₀| * C, ?_⟩
  have h3 : Tendsto (fun n => C * δ n) atTop (𝓝 0) := by simpa using hδ0.const_mul C
  filter_upwards [hC, h3.eventually_le_const hε] with n a1 a2 x hx hxX
  obtain ⟨q, hq, hxq⟩ := a1 x hx hxX
  refine (h1 x hx q hq (hxq.trans a2)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self C₀) hxq dist_nonneg (abs_nonneg C₀)

/-- **The displacement in coordinates** is the vector field, up to tangent vectors. -/
theorem HasDisplacement.exists_eq {ζ : ℂ} (hζ : (ζ, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 2)
    (hζO : (Ψ (ζ, 0)).2 ∈ O) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {x : ℕ → ℂ} {c : ℂ}
    (hx : ∀ᶠ n in l, Ψ (ζ, x n) ∈ X n) (hc : Tendsto (fun n => (δ n)⁻¹ • x n) l (𝓝 c)) :
    ∃ a, boxQuaternion he Ψ (ζ, 0) (a, c) = V (Ψ (ζ, 0)) := by
  obtain ⟨hδ0, hδ1⟩ := tendsto_nhdsWithin_iff.1 hδ
  have hS0 := (h.mem_iff _ hζ).2 rfl
  obtain ⟨K', Φ, J₁, Φ', J', g, hp, hg, hS⟩ := hV _ hS0 hζO
  have hb0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  let f (p : ℝ × Y) : ℝ × EuclideanSpace ℝ (Fin N) := (p.1, κ p.2)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ f :=
    ContMDiff.prodMk_space (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3)) (hκ.1.comp contMDiff_snd)
  obtain ⟨A, M, -, hM, hA⟩ := exists_fderiv_comp_box_eq (he := he) hκ
  have hinj (y : Y) : Injective (A y) := (injective_iff_map_eq_zero _).2 fun x hx => by
    simpa [hx] using hM y x
  have hsm {y : ℂ × ℂ} {Ψ : ℂ × ℂ → ℝ × Y} {K J} (h : IsAxisChart he d K S Ψ J)
      (hy : y ∈ ball (0 : ℂ × ℂ) 2) := h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hy)
  have hx0 : Tendsto x l (𝓝 0) := by
    have h1 := (hδ0.mono_left hl).smul hc
    rw [zero_smul] at h1
    refine h1.congr' ?_
    filter_upwards [hl hδ1] with n (hn : 0 < δ n) using smul_inv_smul₀ hn.ne' _
  have hx1 : Tendsto (fun n => ((0 : ℂ), x n)) l (𝓝 0) := tendsto_const_nhds.prodMk_nhds hx0
  have hD := ((hf.contMDiffAt.comp (ζ, 0) (hsm h hζ)).contDiffAt.differentiableAt
    (by simp)).hasFDerivAt
  have hW := (hasFDerivWithinAt_univ.2 hD).lim hx1 (.of_forall fun _ => mem_univ _)
    (c := fun n => (δ n)⁻¹) (v := (0, c)) (by
      simpa only [Prod.smul_mk, smul_zero] using tendsto_const_nhds.prodMk_nhds hc)
  have hP : Tendsto (fun n => Ψ (ζ, x n)) l (𝓝 (Φ' (0, 0))) := by
    rw [Prod.mk_zero_zero, hp]
    exact (hsm h hζ).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hx0)
  have hΦ := hA Φ' 0 ((hsm hS.isAxisChart hb0).mdifferentiableAt (by simp))
  obtain ⟨a, ha⟩ := hS.exists_fderiv_eq hδ hf (mem_ball_self one_pos) (by
      rw [Prod.mk_zero_zero, hΦ]
      exact (hinj _).comp (boxQuaternion_injective
        (hS.isAxisChart.toIsFieldChart.isBox.injective_boxDeriv _ hb0))) hl hP hx
    (Q := fun _ => Ψ (ζ, 0)) (by rw [Prod.mk_zero_zero, hp]; exact tendsto_const_nhds)
    (.of_forall fun _ => hS0) (by
      refine hW.congr fun n => ?_
      rw [Prod.mk_add_mk, add_zero, zero_add]
      rfl)
  obtain ⟨a', ha'⟩ := hg.exists_eq 0 (mem_ball_self one_pos)
  obtain ⟨b, hb⟩ := hS.isAxisChart.exists_boxQuaternion_eq h hb0 hζ hp (a' - a)
  have h1 : boxQuaternion he Φ' 0 (a, g 0) = boxQuaternion he Ψ (ζ, 0) (0, c) := by
    refine hinj (Φ' 0).2 ?_
    have h2 := hA Ψ (ζ, 0) ((hsm h hζ).mdifferentiableAt (by simp))
    rw [Prod.mk_zero_zero, hΦ] at ha
    refine ha.trans ((DFunLike.congr_fun h2 _).trans ?_)
    rw [hp]
    rfl
  refine ⟨b, ?_⟩
  rw [Prod.mk_zero_zero] at ha' hb
  have h2 : ((b, c) : ℂ × ℂ) = (0, c) + (b, 0) := by simp
  rw [h2, map_add, ← h1, ← hb, ← map_add, ← hp, ← ha', Prod.mk_add_mk, add_zero, add_sub_cancel]

end SeibergWitten.MovingPath
