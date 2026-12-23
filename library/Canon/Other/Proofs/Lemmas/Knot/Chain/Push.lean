import Canon.Other.Proofs.Lemmas.Knot.Chain.Linking
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pushing a graph off itself

Finitely many curves meet only in a fixed pattern and are pushed by a deformation of space whose
velocity at time zero leaves every pair of tangent rays. For all small times the pushed curves then
miss the curves, uniformly along a family, so the pairing of the pushed cycle with the cycle does
not depend on the time or on the parameter of the family.

## Main statements

* `Canon.ChainLinking.PushFamily.exists_pos_ne`: small pushes give disjoint curves.
* `Canon.ChainLinking.PushFamily.exists_pairing_eq`: their pairing with the curves is constant.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon.ChainLinking

/-- A continuous function that vanishes on no other vector of a closed cone than zero is bounded
below by a multiple of the norm there, if it is homogeneous. -/
lemma exists_pos_le_norm_of_cone {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) {C : Set E}
    (hC : IsClosed C) (hsmul : ∀ r : ℝ, 0 < r → ∀ x ∈ C, r • x ∈ C)
    (h : ∀ x ∈ C, L x = 0 → x = 0) : ∃ κ > 0, ∀ x ∈ C, κ * ‖x‖ ≤ ‖L x‖ := by
  have hK : IsCompact (Metric.sphere (0 : E) 1 ∩ C) := (isCompact_sphere 0 1).inter_right hC
  obtain ⟨κ, hκ, hle⟩ := hK.exists_forall_le' (a := 0)
    (f := fun x => ‖L x‖) L.continuous_of_finiteDimensional.norm.continuousOn fun x hx => by
      have hx1 : ‖x‖ = 1 := by simpa using hx.1
      exact norm_pos_iff.2 fun e => by simp [h x hx.2 e] at hx1
  refine ⟨κ, hκ, fun x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hn := norm_pos_iff.2 hx0
  have := hle (‖x‖⁻¹ • x) ⟨by simp [norm_smul, hn.ne'], hsmul _ (inv_pos.2 hn) x hx⟩
  rw [map_smul, norm_smul, norm_inv, norm_norm] at this
  calc κ * ‖x‖ ≤ (‖x‖⁻¹ * ‖L x‖) * ‖x‖ := by gcongr
    _ = ‖L x‖ := by field_simp

/-- A family over the unit interval of finitely many curves, and a deformation of space for each
parameter whose velocity at time zero leaves the tangent rays of the curves. -/
structure PushFamily (ι : Type*) where
  /-- The curves, by parameter of the family and time on the curve. -/
  curve : ι → ℝ → ℝ → V
  /-- Their velocities. -/
  velocity : ι → ℝ → ℝ → V
  /-- The deformation, by parameter of the family and time. -/
  push : ℝ → ℝ → V → V
  continuousOn_curve : ∀ i, ContinuousOn (uncurry (curve i)) (Icc 0 1 ×ˢ Icc 0 1)
  continuousOn_velocity : ∀ i, ContinuousOn (uncurry (velocity i)) (Icc 0 1 ×ˢ Icc 0 1)
  hasDerivWithinAt_curve : ∀ i, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (curve i σ) (velocity i σ s) (Icc 0 1) s
  contDiff_push : ContDiff ℝ 1 fun q : ℝ × ℝ × V => push q.1 q.2.1 q.2.2
  push_zero : ∀ σ x, push σ 0 x = x
  transverse : ∀ i, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ε : ℝ,
    a • velocity i σ s + ε • deriv (fun η => push σ η (curve i σ s)) 0 = 0 → a = 0 ∧ ε = 0
  pattern : ∀ i j, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    curve i σ s = curve j σ t → (i = j ∧ s = t) ∨
      ((∀ᶠ σ' in 𝓝[Icc 0 1] σ, curve i σ' s = curve j σ' t) ∧
        ∀ a b ε : ℝ, 0 ≤ ε → (s = 0 → 0 ≤ a) → (s = 1 → a ≤ 0) → (t = 0 → 0 ≤ b) →
          (t = 1 → b ≤ 0) →
          a • velocity i σ s + ε • deriv (fun η => push σ η (curve i σ s)) 0 -
            b • velocity j σ t = 0 → a = 0 ∧ b = 0 ∧ ε = 0)

namespace PushFamily

variable {ι : Type*} (P : PushFamily ι)

/-- The velocity of the deformation at time `η`. -/
def pushVelocity (q : ℝ × ℝ × V) : V :=
  fderiv ℝ (fun q : ℝ × ℝ × V => P.push q.1 q.2.1 q.2.2) q (0, 1, 0)

lemma continuous_pushVelocity : Continuous P.pushVelocity :=
  (P.contDiff_push.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma hasDerivAt_push (σ η : ℝ) (x : V) :
    HasDerivAt (fun η => P.push σ η x) (P.pushVelocity (σ, η, x)) η :=
  ((P.contDiff_push.differentiable one_ne_zero (σ, η, x)).hasFDerivAt).comp_hasDerivAt
    (f := fun u => (σ, u, x)) η
    ((hasDerivAt_const η σ).prodMk ((hasDerivAt_id η).prodMk (hasDerivAt_const η x)))

/-- Near a parameter the curve is its tangent line, uniformly along the family. -/
lemma eventually_tangent (i : ι) {σ₀ s₀ η : ℝ} (hσ₀ : σ₀ ∈ Icc (0 : ℝ) 1)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hη : 0 < η) :
    ∃ δ > 0, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |σ - σ₀| < δ →
      |s - s₀| < δ → |s' - s₀| < δ →
      ‖P.curve i σ s - P.curve i σ s' - (s - s') • P.velocity i σ₀ s₀‖ ≤ η * |s - s'| := by
  obtain ⟨δ, hδ, hv⟩ := Metric.continuousWithinAt_iff.1
    (P.continuousOn_velocity i (σ₀, s₀) ⟨hσ₀, hs₀⟩) η hη
  refine ⟨δ, hδ, fun σ hσ s hs s' hs' h1 h2 h3 => ?_⟩
  have hconv : Convex ℝ (Icc (0 : ℝ) 1 ∩ Metric.ball s₀ δ) :=
    (convex_Icc _ _).inter (convex_ball _ _)
  have key := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := η)
    (f := fun u => P.curve i σ u - u • P.velocity i σ₀ s₀)
    (f' := fun u => P.velocity i σ u - P.velocity i σ₀ s₀)
    (fun u hu => (((P.hasDerivWithinAt_curve i σ hσ u hu.1).mono inter_subset_left).sub
      (((hasDerivAt_id u).smul_const _).congr_deriv (one_smul ℝ _)).hasDerivWithinAt))
    (fun u hu => le_of_lt <| by
      rw [← dist_eq_norm]
      exact hv (x := (σ, u)) ⟨hσ, hu.1⟩ (max_lt (by rwa [Real.dist_eq])
        (by rw [Real.dist_eq, ← Real.dist_eq]; exact hu.2)))
    ⟨hs', by rwa [Metric.mem_ball, Real.dist_eq]⟩ ⟨hs, by rwa [Metric.mem_ball, Real.dist_eq]⟩
  rw [Real.norm_eq_abs] at key
  rwa [show P.curve i σ s - s • P.velocity i σ₀ s₀ - (P.curve i σ s' - s' • P.velocity i σ₀ s₀) =
    P.curve i σ s - P.curve i σ s' - (s - s') • P.velocity i σ₀ s₀ by module] at key

/-- Near a point the deformation is the translation by its velocity there. -/
lemma eventually_translation {σ₀ η : ℝ} (x₀ : V) (hη : 0 < η) :
    ∃ δ > 0, ∀ σ x e, |σ - σ₀| < δ → ‖x - x₀‖ < δ → |e| < δ →
      ‖P.push σ e x - x - e • P.pushVelocity (σ₀, 0, x₀)‖ ≤ η * |e| := by
  obtain ⟨δ, hδ, hv⟩ := Metric.continuous_iff.1 P.continuous_pushVelocity (σ₀, 0, x₀) η hη
  refine ⟨δ, hδ, fun σ x e h1 h2 h3 => ?_⟩
  have key := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := η)
    (f := fun u => P.push σ u x - u • P.pushVelocity (σ₀, 0, x₀))
    (f' := fun u => P.pushVelocity (σ, u, x) - P.pushVelocity (σ₀, 0, x₀))
    (fun u _ => ((P.hasDerivAt_push σ u x).sub
      (((hasDerivAt_id u).smul_const _).congr_deriv (one_smul ℝ _))).hasDerivWithinAt)
    (fun u hu => le_of_lt <| by
      rw [← dist_eq_norm]
      exact hv _ (max_lt (by rwa [Real.dist_eq]) (max_lt hu (by rwa [dist_eq_norm]))))
    (x := 0) (y := e) (Metric.mem_ball_self hδ) (by simpa [Real.dist_eq] using h3)
  simp only [zero_smul, sub_zero, P.push_zero, Real.norm_eq_abs] at key
  rwa [show P.push σ e x - e • P.pushVelocity (σ₀, 0, x₀) - x =
    P.push σ e x - x - e • P.pushVelocity (σ₀, 0, x₀) by abel] at key

variable [Finite ι]

/-- For all small times the pushed curves miss the curves. -/
theorem exists_pos_ne :
    ∃ ε₀ > 0, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Ioc 0 ε₀, ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, P.push σ ε (P.curve i σ s) ≠ P.curve j σ t := by
  set K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hev : ∀ i j, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ K, z ∈ K → 0 < ε →
      P.push z.1 ε (P.curve i z.1 z.2.1) ≠ P.curve j z.1 z.2.2 := by
    intro i j
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
      fun z hz => ?_
    obtain ⟨σ₀, s₀, t₀⟩ := z
    obtain ⟨hσ₀, hs₀, ht₀⟩ := hz
    dsimp only at hσ₀ hs₀ ht₀
    set S := (univ : Set ℝ) ×ˢ K
    suffices h : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝[S] (0, σ₀, s₀, t₀),
        0 < z.1 → P.push z.2.1 z.1 (P.curve i z.2.1 z.2.2.1) ≠ P.curve j z.2.1 z.2.2.2 from
      (eventually_nhdsWithin_iff.1 h).mono fun w hw hm => hw ⟨trivial, hm⟩
    by_cases he : P.curve i σ₀ s₀ = P.curve j σ₀ t₀
    swap
    · have hmap : ∀ (l : ι) (g : ℝ × ℝ × ℝ × ℝ → ℝ), Continuous g → (∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1) →
          Tendsto (fun z => P.curve l z.2.1 (g z)) (𝓝[S] (0, σ₀, s₀, t₀))
            (𝓝 (P.curve l σ₀ (g (0, σ₀, s₀, t₀)))) := fun l g hg hgI => by
        refine ((P.continuousOn_curve l (σ₀, g (0, σ₀, s₀, t₀))
          ⟨hσ₀, hgI (0, σ₀, s₀, t₀) ⟨trivial, hσ₀, hs₀, ht₀⟩⟩).tendsto.comp
          (f := fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, g z)) ?_)
        refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw using ⟨hw.2.1, hgI w hw⟩
      have h1 := hmap i (fun z => z.2.2.1) (by fun_prop) fun w hw => hw.2.2.1
      have h2 := hmap j (fun z => z.2.2.2) (by fun_prop) fun w hw => hw.2.2.2
      have hfst : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, z.1))
          (𝓝[S] (0, σ₀, s₀, t₀)) (𝓝 (σ₀, 0)) :=
        (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds
      have hp : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => P.push z.2.1 z.1 (P.curve i z.2.1 z.2.2.1))
          (𝓝[S] (0, σ₀, s₀, t₀)) (𝓝 (P.push σ₀ 0 (P.curve i σ₀ s₀))) :=
        (P.contDiff_push.continuous.tendsto (σ₀, 0, P.curve i σ₀ s₀)).comp
          ((hfst.fst_nhds).prodMk_nhds ((hfst.snd_nhds).prodMk_nhds h1))
      rw [P.push_zero] at hp
      filter_upwards [(hp.prodMk_nhds h2).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)] with w hw _ using hw
    set x₀ := P.curve i σ₀ s₀ with hx₀
    set N := P.pushVelocity (σ₀, 0, x₀)
    have hN' : deriv (fun η => P.push σ₀ η x₀) 0 = N := (P.hasDerivAt_push σ₀ 0 _).deriv
    let L : ℝ × ℝ × ℝ →ₗ[ℝ] V :=
      { toFun := fun x => x.1 • P.velocity i σ₀ s₀ + x.2.2 • N - x.2.1 • P.velocity j σ₀ t₀
        map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add]; module
        map_smul' := fun r x => by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; module }
    -- the closed cone of possible steps and the tangent estimate on it
    obtain ⟨C, base, hC, hCs, hC0, hCmem⟩ : ∃ (C : Set (ℝ × ℝ × ℝ)) (base : Bool), IsClosed C ∧
        (∀ r : ℝ, 0 < r → ∀ x ∈ C, r • x ∈ C) ∧ (∀ x ∈ C, L x = 0 → x = 0) ∧
        ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝[S] (0, σ₀, s₀, t₀), 0 < z.1 → bif base then
          (i = j ∧ s₀ = t₀ ∧ (z.2.2.1 - z.2.2.2, (0 : ℝ), z.1) ∈ C)
          else (P.curve i z.2.1 s₀ = P.curve j z.2.1 t₀ ∧
            (z.2.2.1 - s₀, z.2.2.2 - t₀, z.1) ∈ C) := by
      rcases P.pattern i j σ₀ hσ₀ s₀ hs₀ t₀ ht₀ he with ⟨rfl, rfl⟩ | ⟨hpers, hcone⟩
      · refine ⟨{x | x.2.1 = 0}, true, isClosed_eq (by fun_prop) continuous_const,
          fun r _ x hx => by simp_all, ?_, ?_⟩
        · rintro ⟨a, b, e⟩ (rfl : b = 0) hL
          obtain ⟨rfl, rfl⟩ := P.transverse i σ₀ hσ₀ s₀ hs₀ a e (by simpa [L, ← hx₀, hN'] using hL)
          rfl
        · exact Eventually.of_forall fun z _ => ⟨rfl, rfl, rfl⟩
      · refine ⟨{x | 0 ≤ x.2.2} ∩ {x | s₀ = 0 → 0 ≤ x.1} ∩ {x | s₀ = 1 → x.1 ≤ 0} ∩
          {x | t₀ = 0 → 0 ≤ x.2.1} ∩ {x | t₀ = 1 → x.2.1 ≤ 0}, false, ?_, ?_, ?_, ?_⟩
        · simp only [ofPred_forall]
          refine ((((isClosed_le continuous_const (by fun_prop)).inter
            (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))).inter
            (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)).inter
            (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))).inter
            (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)
        · rintro r hr ⟨a, b, e⟩ ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
          exact ⟨⟨⟨⟨mul_nonneg hr.le h1, fun h => mul_nonneg hr.le (h2 h)⟩,
            fun h => mul_nonpos_of_nonneg_of_nonpos hr.le (h3 h)⟩,
            fun h => mul_nonneg hr.le (h4 h)⟩,
            fun h => mul_nonpos_of_nonneg_of_nonpos hr.le (h5 h)⟩
        · rintro ⟨a, b, e⟩ ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ hL
          obtain ⟨rfl, rfl, rfl⟩ := hcone a b e h1 h2 h3 h4 h5
            (by simpa [L, ← hx₀, hN'] using hL)
          rfl
        · have hσ : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => z.2.1) (𝓝[S] (0, σ₀, s₀, t₀))
              (𝓝[Icc 0 1] σ₀) := tendsto_nhdsWithin_iff.2
            ⟨(Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds,
              by filter_upwards [self_mem_nhdsWithin] with w hw using hw.2.1⟩
          filter_upwards [hσ.eventually hpers, self_mem_nhdsWithin] with w hw hwS hpos
          obtain ⟨-, -, ⟨s1, s2⟩, t1, t2⟩ := hwS
          exact ⟨hw, ⟨⟨⟨⟨hpos.le, fun h => by simp [h, s1]⟩, fun h => by simp [h, s2]⟩,
            fun h => by simp [h, t1]⟩, fun h => by simp [h, t2]⟩⟩
    obtain ⟨κ, hκ, hκle⟩ := exists_pos_le_norm_of_cone L hC hCs hC0
    obtain ⟨δ₁, hδ₁, hi⟩ := P.eventually_tangent i hσ₀ hs₀ (η := κ / 4) (by linarith)
    obtain ⟨δ₂, hδ₂, hj⟩ := P.eventually_tangent j hσ₀ ht₀ (η := κ / 4) (by linarith)
    obtain ⟨δ₃, hδ₃, hp⟩ := P.eventually_translation (σ₀ := σ₀) x₀ (η := κ / 4) (by linarith)
    set δ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    have hx : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => P.curve i z.2.1 z.2.2.1)
        (𝓝[S] (0, σ₀, s₀, t₀)) (𝓝 x₀) := by
      refine (P.continuousOn_curve i (σ₀, s₀) ⟨hσ₀, hs₀⟩).tendsto.comp
        (f := fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, z.2.2.1)) ?_
      refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw using ⟨hw.2.1, hw.2.2.1⟩
    filter_upwards [hCmem, hx.eventually (Metric.ball_mem_nhds x₀ hδ), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)] with w hw hwx hwS hwb hpos heq
    obtain ⟨e, σ, s, t⟩ := w
    obtain ⟨-, hσ, hs, ht⟩ := hwS
    dsimp only at hw hwx hσ hs ht hpos heq
    rw [dist_eq_norm] at hwx
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hwb
    obtain ⟨he', hσ', hs', ht'⟩ := hwb
    have l1 : δ ≤ δ₁ := min_le_left _ _
    have l2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    have l3 : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hz : (0 : ℝ) < δ₁ := hδ₁
    have hN := hp σ (P.curve i σ s) e (by linarith) (hwx.trans_le l3) (by linarith)
    rw [heq] at hN
    cases base with
    | true =>
      obtain ⟨rfl, rfl, hm⟩ := hw hpos
      have hT := hi σ hσ s hs t ht (by linarith) (by linarith) (by linarith)
      have hLe := hκle _ hm
      set x : ℝ × ℝ × ℝ := (s - t, 0, e)
      have hn1 : |s - t| ≤ ‖x‖ := norm_fst_le x
      have hn2 : |e| ≤ ‖x‖ := (norm_snd_le x.2).trans (norm_snd_le x)
      have hLx : L x = -((P.curve i σ t - P.curve i σ s - e • N) +
          (P.curve i σ s - P.curve i σ t - (s - t) • P.velocity i σ₀ s₀)) := by
        simp [L, x]; abel
      rw [hLx, norm_neg] at hLe
      have := norm_add_le (P.curve i σ t - P.curve i σ s - e • N)
        (P.curve i σ s - P.curve i σ t - (s - t) • P.velocity i σ₀ s₀)
      nlinarith [abs_pos.2 hpos.ne']
    | false =>
      obtain ⟨hjoin, hm⟩ := hw hpos
      have hT := hi σ hσ s hs s₀ hs₀ (by linarith) (by linarith) (by simpa using hδ₁)
      have hU := hj σ hσ t ht t₀ ht₀ (by linarith) (by linarith) (by simpa using hδ₂)
      have hLe := hκle _ hm
      set x : ℝ × ℝ × ℝ := (s - s₀, t - t₀, e)
      have hn1 : |s - s₀| ≤ ‖x‖ := norm_fst_le x
      have hn2 : |t - t₀| ≤ ‖x‖ := (norm_fst_le x.2).trans (norm_snd_le x)
      have hn3 : |e| ≤ ‖x‖ := (norm_snd_le x.2).trans (norm_snd_le x)
      have hLx : L x = -((P.curve j σ t - P.curve i σ s - e • N) +
          (P.curve i σ s - P.curve i σ s₀ - (s - s₀) • P.velocity i σ₀ s₀)) +
          (P.curve j σ t - P.curve j σ t₀ - (t - t₀) • P.velocity j σ₀ t₀) := by
        simp [L, x, hjoin]; abel
      rw [hLx] at hLe
      have h1 := norm_add_le (-((P.curve j σ t - P.curve i σ s - e • N) +
          (P.curve i σ s - P.curve i σ s₀ - (s - s₀) • P.velocity i σ₀ s₀)))
        (P.curve j σ t - P.curve j σ t₀ - (t - t₀) • P.velocity j σ₀ t₀)
      rw [norm_neg] at h1
      have h2 := norm_add_le (P.curve j σ t - P.curve i σ s - e • N)
        (P.curve i σ s - P.curve i σ s₀ - (s - s₀) • P.velocity i σ₀ s₀)
      nlinarith [abs_pos.2 hpos.ne']
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i =>
    eventually_all.2 fun j => hev i j)
  refine ⟨ρ / 2, half_pos hρ, fun σ hσ ε hε i j s hs t ht => ?_⟩
  refine hball ?_ i j (σ, s, t) ⟨hσ, hs, ht⟩ ⟨hσ, hs, ht⟩ hε.1
  rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
  linarith [hε.2]

omit [Finite ι]

/-- The curve at a parameter, resting at its ends. -/
def restingCurve (σ : ℝ) (i : ι) : ℝ → V := fun s => P.curve i σ (flat s)

lemma hasDerivAt_restingCurve {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (i : ι) (s : ℝ) :
    HasDerivAt (P.restingCurve σ i) (deriv flat s • P.velocity i σ (flat s)) s := by
  have h := (P.hasDerivWithinAt_curve i σ hσ _ (flat_mem_Icc s)).scomp
    (g₁ := P.curve i σ) s
    (contDiff_flat.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt
    (mapsTo_univ_iff.2 flat_mem_Icc)
  exact hasDerivWithinAt_univ.1 h

/-- The pairing of the pushed cycle with the cycle is the same for all small times and all
parameters. -/
theorem exists_pairing_eq [Fintype ι] (m : ι → ℤ)
    (hm : ∀ σ ∈ Icc (0 : ℝ) 1, boundary (family m (P.restingCurve σ)) = 0) :
    ∃ ε₀ > 0, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ σ' ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Ioc 0 ε₀, ∀ ε' ∈ Ioc 0 ε₀,
      pairing (family m fun i => P.push σ ε ∘ P.restingCurve σ i) (family m (P.restingCurve σ)) =
        pairing (family m fun i => P.push σ' ε' ∘ P.restingCurve σ' i)
          (family m (P.restingCurve σ')) := by
  obtain ⟨ε₀, hε₀, hne⟩ := P.exists_pos_ne
  refine ⟨ε₀, hε₀, fun σ hσ σ' hσ' ε hε ε' hε' => ?_⟩
  set X := Icc (0 : ℝ) 1 ×ˢ Ioc 0 ε₀
  have : PreconnectedSpace X :=
    Subtype.preconnectedSpace (isPreconnected_Icc.prod isPreconnected_Ioc)
  let Δ : X → ι → ℝ → V := fun x => P.restingCurve x.1.1
  let Γ : X → ι → ℝ → V := fun x i => P.push x.1.1 x.1.2 ∘ P.restingCurve x.1.1 i
  have hflat := contDiff_flat.continuous
  have hflat' := contDiff_flat.continuous_deriv le_rfl
  have hσc : Continuous fun p : X × ℝ => p.1.1.1 := by fun_prop
  have hΔ : ∀ i, Continuous fun p : X × ℝ => Δ p.1 i p.2 := fun i =>
    (P.continuousOn_curve i).comp_continuous (f := fun p : X × ℝ => (p.1.1.1, flat p.2))
      (hσc.prodMk (hflat.comp continuous_snd)) fun p => ⟨p.1.2.1, flat_mem_Icc _⟩
  have hΔd : ∀ i, Continuous fun p : X × ℝ => deriv (Δ p.1 i) p.2 := fun i => by
    simp only [Δ, fun p : X × ℝ => (P.hasDerivAt_restingCurve p.1.2.1 i p.2).deriv]
    exact (hflat'.comp continuous_snd).smul
      ((P.continuousOn_velocity i).comp_continuous (f := fun p : X × ℝ => (p.1.1.1, flat p.2))
        (hσc.prodMk (hflat.comp continuous_snd)) fun p => ⟨p.1.2.1, flat_mem_Icc _⟩)
  have hΔs : ∀ (x : X) i, ContDiff ℝ 1 (Δ x i) := fun x i => contDiff_one_iff_deriv.2
    ⟨fun s => (P.hasDerivAt_restingCurve x.2.1 i s).differentiableAt,
      (hΔd i).comp (Continuous.prodMk_right x)⟩
  let F := fun q : ℝ × ℝ × V => P.push q.1 q.2.1 q.2.2
  have hF : ContDiff ℝ 1 F := P.contDiff_push
  have hΓs : ∀ (x : X) i, ContDiff ℝ 1 (Γ x i) := fun x i =>
    hF.comp (contDiff_const.prodMk (contDiff_const.prodMk (hΔs x i)))
  have hΓd : ∀ i, Continuous fun p : X × ℝ => deriv (Γ p.1 i) p.2 := fun i => by
    have e : ∀ p : X × ℝ, deriv (Γ p.1 i) p.2 =
        fderiv ℝ F (p.1.1.1, p.1.1.2, Δ p.1 i p.2) (0, 0, deriv (Δ p.1 i) p.2) := fun p =>
      (((hF.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt
        (f := fun u => (p.1.1.1, p.1.1.2, Δ p.1 i u)) p.2
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
          ((hΔs p.1 i).differentiable one_ne_zero p.2).hasDerivAt))).deriv
    simp only [e]
    exact ((hF.continuous_fderiv one_ne_zero).comp
      (hσc.prodMk ((by fun_prop : Continuous fun p : X × ℝ => p.1.1.2).prodMk (hΔ i)))).clm_apply
      (continuous_const.prodMk (continuous_const.prodMk (hΔd i)))
  refine pairing_eq_of_homotopy (X := X) (m := m) (n := m) (Γ := Γ) (Δ := Δ)
    (fun i => hF.continuous.comp
      (hσc.prodMk ((by fun_prop : Continuous fun p : X × ℝ => p.1.1.2).prodMk (hΔ i))))
    hΓd hΔ hΔd hΓs hΔs (fun x => ?_) (fun x => hm _ x.2.1)
    (fun x i j s t => hne _ x.2.1 _ x.2.2 i j _ (flat_mem_Icc s) _ (flat_mem_Icc t))
    ⟨(σ, ε), hσ, hε⟩ ⟨(σ', ε'), hσ', hε'⟩
  have h := hm _ x.2.1
  rw [boundary_family] at h ⊢
  have h' := congrArg (Finsupp.mapDomain (P.push x.1.1 x.1.2)) h
  simpa [Γ, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul, Finsupp.mapDomain_sub,
    Finsupp.mapDomain_single] using h'

end PushFamily

end Canon.ChainLinking
