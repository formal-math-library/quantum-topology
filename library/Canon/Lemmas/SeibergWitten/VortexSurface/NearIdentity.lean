/-
Maps of a closed three-manifold near the identity.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldError
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallMotion
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Maps near the identity

A closed framed three-manifold is a retract of an open set of a Euclidean space. Small displacements
in that space give small motions of the manifold, and these are bijective.

## Main results

* `SeibergWitten.VortexSurface.Ambient.exists_forall_bijective`: small motions are bijective.
* `SeibergWitten.VortexSurface.Ambient.exists_isSmallMotion`: small displacements are small motions.
-/

open Manifold Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Values of continuous functions at points near each other. -/
theorem eventually_norm_sub_lt {X E : Type*} [TopologicalSpace X] [SeminormedAddCommGroup E]
    {f : X → E} {x : X} (hf : ContinuousAt f x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : X × X in 𝓝 (x, x), ‖f p.2 - f p.1‖ < η := by
  have h := ((hf.tendsto.comp (continuous_snd.tendsto (x, x))).sub
    (hf.tendsto.comp (continuous_fst.tendsto (x, x)))).norm
  rw [sub_self, norm_zero] at h
  exact h.eventually_lt_const hη

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {δ : ℝ} {φ : ℝ → Y → Y}
  (A : Ambient e V)

/-- The derivative of a small motion in the ambient space. -/
theorem IsSmallMotion.exists_pathDeriv_eq (hφ : IsSmallMotion e δ φ) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    ∃ h' : ℍ[ℝ], ‖h' - h‖ ≤ δ * ‖h‖ ∧
      pathDeriv e (fun s y => (s, A.emb (φ s y))) t y h = A.frame (φ t y) h' := by
  obtain ⟨h', hh', h1⟩ := hφ.exists_mfderiv_apply t y h
  refine ⟨h', hh', ?_⟩
  have h2 := (A.contMDiff_prod_emb.mdifferentiableAt (by simp) (x := (t, φ t y))).hasMFDerivAt
  have h3 := ((contMDiff_fst.prodMk hφ.contMDiff).mdifferentiableAt (by simp)
    (x := (t, y))).hasMFDerivAt
  have h4 := pathDeriv_eq_mfderiv (e := e) (f := fun s y => (s, A.emb (φ s y)))
    (h2.comp (t, y) h3) h
  have h5 := pathDeriv_eq_mfderiv (e := e) (f := fun s y => (s, A.emb y)) h2 h'
  rw [← A.pathDeriv_emb t]
  refine h4.trans (Eq.trans ?_ h5.symm)
  rw [← h1]
  rfl

/-- Small motions are small for larger bounds. -/
theorem IsSmallMotion.mono (hφ : IsSmallMotion e δ φ) {δ' : ℝ} (h : δ ≤ δ') :
    IsSmallMotion e δ' φ where
  contMDiff := hφ.contMDiff
  isSteady := hφ.isSteady
  exists_mfderiv_apply t y a := (hφ.exists_mfderiv_apply t y a).imp fun _ ha =>
    ⟨ha.1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg a)), ha.2⟩

namespace Ambient

variable [CompactSpace Y]

/-- Properties of the points of the ambient space near the three-manifold. -/
theorem eventually_forall {P : Y → V → Prop}
    (h : ∀ y, ∀ᶠ q : Y × V in 𝓝 (y, A.emb y), P q.1 q.2) :
    ∀ᶠ d in 𝓝 (0 : V), ∀ y, P y (A.emb y + d) := by
  have h0 := A.contMDiff_emb.continuous
  refine ((isCompact_univ (X := Y)).eventually_forall_of_forall_eventually (x₀ := (0 : V))
    (P := fun d y => P y (A.emb y + d)) fun y _ => ?_).mono fun d hd y => hd y trivial
  have h1 : Continuous fun z : V × Y => (z.2, A.emb z.2 + z.1) := by fun_prop
  have h2 := h1.tendsto (0, y)
  rw [add_zero] at h2
  exact h2.eventually (h y)

/-- The differential of the retraction near the three-manifold. -/
theorem exists_norm_coframe_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ δ > 0, ∀ᶠ d in 𝓝 (0 : V), ∀ y,
    A.emb y + d ∈ A.dom ∧ ‖A.coframe (A.emb y + d)‖ ≤ B ∧
      ‖A.coframe (A.emb y + d) - A.coframe (A.emb y)‖ ≤ δ := by
  have h0 := A.contMDiff_emb.continuous
  have hc : ContinuousOn A.coframe A.dom := A.contDiffOn_coframe.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_range h0).exists_bound_of_continuousOn
    (E := ℝ × V →L[ℝ] ℍ[ℝ]) (hc.mono (range_subset_iff.2 A.emb_mem))
  refine ⟨|B| + 1, by positivity, fun δ hδ => ?_⟩
  have h1 := A.eventually_forall (P := fun y x => x ∈ A.dom ∧
    ‖A.coframe x - A.coframe (A.emb y)‖ < min 1 δ) fun y => by
      have h1 : Continuous fun q : Y × V => (A.emb q.1, q.2) := by fun_prop
      have h2 := A.isOpen_dom.mem_nhds (A.emb_mem y)
      exact ((continuous_snd.tendsto (y, A.emb y)).eventually h2).and
        ((h1.tendsto (y, A.emb y)).eventually (eventually_norm_sub_lt (E := ℝ × V →L[ℝ] ℍ[ℝ])
          (hc.continuousAt h2) (lt_min one_pos hδ)))
  filter_upwards [h1] with d hd y
  refine ⟨(hd y).1, ?_, (hd y).2.le.trans (min_le_right _ _)⟩
  have h1 := norm_sub_norm_le (A.coframe (A.emb y + d)) (A.coframe (A.emb y))
  linarith [hB _ ⟨y, rfl⟩, le_abs_self B, (hd y).2.trans_le (min_le_left _ _)]

/-- **Smooth functions are Lipschitz** for the distance in the ambient space. -/
theorem exists_norm_apply_sub_le : ∃ C, 0 ≤ C ∧ ∀ (f : Y → W) (η : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ f →
    (∀ y, ‖f y‖ ≤ η ∧ ∀ i, ‖frameDeriv e i f y‖ ≤ η) →
      ∀ y y', ‖f y - f y'‖ ≤ C * η * ‖A.emb y - A.emb y'‖ := by
  obtain ⟨B, hB, h1⟩ := A.exists_norm_coframe_le
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h1 1 one_pos)
  refine ⟨4 * B + 2 / ρ, by positivity, fun f η hf hη y y' => ?_⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη y).1
  rcases lt_or_ge ‖A.emb y - A.emb y'‖ ρ with h2 | h2
  · have hf' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.2 :=
      hf.comp contMDiff_snd
    have h3 (q : ℝ × V) (hq : q ∈ Metric.ball ((0 : ℝ), A.emb y') ρ) : q.2 ∈ A.dom ∧
        ‖A.coframe q.2‖ ≤ B := by
      have h4 := h1 (q.2 - A.emb y') (by
        rw [← ball_prod_same] at hq
        simpa [dist_eq_norm] using hq.2) y'
      rw [add_sub_cancel] at h4
      exact ⟨h4.1, h4.2.1⟩
    have h4 := (convex_ball ((0 : ℝ), A.emb y') ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun q : ℝ × V => f (A.retract q.2)) (C := 4 * η * B) (x := (0, A.emb y'))
      (y := (0, A.emb y)) (fun q hq => ((A.contDiffOn_comp (f := fun _ => f) hf').contDiffAt
        ((isOpen_univ.prod A.isOpen_dom).mem_nhds ⟨trivial, (h3 q hq).1⟩)).differentiableAt
          (by simp)) (fun q hq => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_)
      (Metric.mem_ball_self hρ) (by
        rw [← ball_prod_same]
        exact ⟨Metric.mem_ball_self hρ, by simpa [dist_eq_norm] using h2⟩)
    · simp only [A.retract_emb, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
        max_eq_right (norm_nonneg _)] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have : 0 ≤ 2 / ρ * η := by positivity
      linarith
    · rw [A.fderiv_comp (f := fun _ => f) hf' q.1 (h3 q hq).1, mul_assoc (4 * η)]
      refine (norm_pathDeriv_le (C := η) (fun k => Fin.cases ?_ (fun i => ?_) k) _).trans
        (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ a).trans
          (mul_le_mul_of_nonneg_right (h3 q hq).2 (norm_nonneg _))) (by positivity))
      · simpa [pathDeriv_unit_zero] using hη0
      · simpa only [pathDeriv_unit_succ] using (hη _).2 i
  · refine (norm_sub_le _ _).trans ((add_le_add (hη y).1 (hη y').1).trans ?_)
    have h3 : 2 / ρ * η * ρ ≤ (4 * B + 2 / ρ) * η * ‖A.emb y - A.emb y'‖ := by
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    refine le_trans (le_of_eq ?_) h3
    field_simp
    ring

variable [IsManifold (𝓡 3) ∞ Y]

include A in
/-- **Maps near the identity are bijective.** -/
theorem exists_forall_bijective [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ δ > 0, ∃ O ∈ 𝓝ˢ (diagonal Y), ∀ φ : ℝ → Y → Y, IsSmallMotion e δ φ →
      (∀ t y, (y, φ t y) ∈ O) → ∀ t, Function.Bijective (φ t) := by
  obtain ⟨C, hC, h1⟩ := A.exists_norm_apply_sub_le (W := ℝ × V)
  have hF : Continuous A.frame := (A.contMDiff_frame he).continuous
  have h0 := A.contMDiff_emb.continuous
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (E := ℍ[ℝ] →L[ℝ] ℝ × V) hF.continuousOn
  have hη : 0 < 1 / (2 * (C + 1)) := by positivity
  set η := 1 / (2 * (C + 1)) with hηC
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  refine ⟨η / (2 * (|B| + 1)), by positivity, {p | ‖A.emb p.2 - A.emb p.1‖ < η ∧
    ‖A.frame p.2 - A.frame p.1‖ < η / 2 ∧ p.2 ∈ connectedComponent p.1}, ?_, fun φ hφ hO t => ?_⟩
  · refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨y, z⟩ (rfl : y = z)
    filter_upwards [eventually_norm_sub_lt h0.continuousAt hη,
      eventually_norm_sub_lt (E := ℍ[ℝ] →L[ℝ] ℝ × V) hF.continuousAt (half_pos hη),
      prod_mem_nhds (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y)))
        (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y)))] with p h4 h5 h6
    exact ⟨h4, h5, connectedComponent_eq h6.1 ▸ h6.2⟩
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × V) ∞
      fun p : ℝ × Y => (p.1, A.emb (φ p.1 p.2)) :=
    A.contMDiff_prod_emb.comp (contMDiff_fst.prodMk hφ.contMDiff)
  have h2 (y : Y) (h : ℍ[ℝ]) : ‖pathDeriv e (fun s y => (s, A.emb (φ s y)) - (s, A.emb y)) t y h‖ ≤
      η * ‖h‖ := by
    obtain ⟨h', hh', h7⟩ := hφ.exists_pathDeriv_eq A t y h
    have h8 := pathDeriv_sub (e := e) (t := t) (y := y) (f := fun s y => (s, A.emb (φ s y)))
      (h := fun s y => (s, A.emb y)) (hs.mdifferentiableAt (by simp))
        (A.contMDiff_prod_emb.mdifferentiableAt (by simp)) h
    rw [h8, h7, A.pathDeriv_emb, show A.frame (φ t y) h' - A.frame y h =
      (A.frame (φ t y) - A.frame y) h + A.frame (φ t y) (h' - h) by
        rw [map_sub, sub_apply]; abel]
    have h9 : ‖A.frame (φ t y) (h' - h)‖ ≤ |B| * (η / (2 * (|B| + 1)) * ‖h‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hB _ trivial).trans (le_abs_self B))
        hh' (norm_nonneg _) (abs_nonneg B))
    have h10 : |B| * (η / (2 * (|B| + 1)) * ‖h‖) ≤ η / 2 * ‖h‖ := by
      have : |B| * (η / (2 * (|B| + 1))) ≤ η / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      nlinarith [norm_nonneg h]
    have h11 : ‖(A.frame (φ t y) - A.frame y) h‖ ≤ η / 2 * ‖h‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact (hO t y).2.1.le)
    linarith [norm_add_le ((A.frame (φ t y) - A.frame y) h) (A.frame (φ t y) (h' - h))]
  have h3 : Function.Injective (φ t) := fun y z hyz => by
    have h4 := h1 (fun y => (t, A.emb (φ t y)) - (t, A.emb y)) η ?_ (fun y => ⟨?_, fun i => ?_⟩) y z
    · rw [hyz, sub_sub_sub_cancel_left, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
        max_eq_right (norm_nonneg _), norm_sub_rev] at h4
      have h5 : C * η ≤ 1 / 2 := by
        rw [hηC, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
        linarith
      have h6 : A.emb y = A.emb z := by
        refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
        nlinarith [norm_nonneg (A.emb y - A.emb z)]
      rw [← A.retract_emb y, h6, A.retract_emb]
    · exact (hs.sub A.contMDiff_prod_emb).comp (contMDiff_const.prodMk contMDiff_id)
    · simpa [Prod.norm_mk] using (hO t y).1.le
    · simpa [pathDeriv_unit_succ, norm_unit] using h2 y (unit i.succ)
  refine ⟨h3, fun y => ?_⟩
  have h4 : Continuous (φ t) := hφ.contMDiff.continuous.comp (.prodMk_right t)
  have h5 (x : Y) : ∃ ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)), x ∈ ψ.source :=
    ⟨_, mem_chart_source _ x⟩
  have h6 : IsClopen (range (φ t)) := ⟨(isCompact_range h4).isClosed,
    (TopManifold.isOpenMap_of_injective_of_euclidean_charts h5 h5 h4 h3).isOpen_range⟩
  exact h6.connectedComponent_subset ⟨y, rfl⟩ (connectedComponent_eq (hO t y).2.2 ▸
    mem_connectedComponent)

/-- **Small displacements in the ambient space** give small motions. -/
theorem exists_isSmallMotion [T2Space Y] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (A : Ambient e V) {O : Set (Y × Y)} (hO : O ∈ 𝓝ˢ (diagonal Y)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ D : ℝ → Y → V, IsSteady e D →
      (∀ t y, ‖D t y‖ ≤ η ∧ ∀ k, ‖pathDeriv e D t y (unit k)‖ ≤ η) →
        IsSmallMotion e δ (fun t y => A.retract (A.emb y + D t y)) ∧
          ∀ t y, (y, A.retract (A.emb y + D t y)) ∈ O := by
  have hF : Continuous A.frame := (A.contMDiff_frame he).continuous
  obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn
    (E := ℍ[ℝ] →L[ℝ] ℝ × V) hF.continuousOn
  obtain ⟨B, hB, h1⟩ := A.exists_norm_coframe_le
  have h2 := A.eventually_forall (P := fun y x => (y, A.retract x) ∈ O) fun y => by
    have h3 : ContinuousAt (fun q : Y × V => (q.1, A.retract q.2)) (y, A.emb y) :=
      continuousAt_fst.prodMk ((A.contMDiffOn_retract.continuousOn.continuousAt
        (A.isOpen_dom.mem_nhds (A.emb_mem y))).comp (x := (y, A.emb y)) continuousAt_snd)
    have h4 : O ∈ 𝓝 (y, A.retract (A.emb y)) :=
      mem_nhdsSet_iff_forall.1 hO _ (A.retract_emb y).symm
    exact h3.eventually h4
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1
    ((h1 (δ / (2 * (|B'| + 1))) (by positivity)).and h2)
  have hη : 0 < min (ε / 2) (δ / (8 * (B + 1))) := lt_min (half_pos hε) (by positivity)
  refine ⟨_, hη, fun D hD hDε => ?_⟩
  have h3 (t : ℝ) (y : Y) := h1 (D t y) (mem_ball_zero_iff.2 ((hDε t y).1.trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hε))))
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => A.emb p.2 + D p.1 p.2 :=
    (A.contMDiff_emb.comp contMDiff_snd).add hD.contMDiff
  refine ⟨⟨?_, fun f hf => ?_, fun t y h => ?_⟩, fun t y => (h3 t y).2 y⟩
  · exact fun p => (A.contMDiffOn_retract.contMDiffAt (A.isOpen_dom.mem_nhds
      ((h3 p.1 p.2).1 p.2).1)).comp p (hG p)
  · have := FiniteDimensional.proper_real V
    refine ((IsSteady.const he A.contMDiff_emb).add he hD).comp he A.isOpen_dom
      (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn A.contMDiffOn_retract))
      ((isCompact_univ.prod (isCompact_closedBall (0 : V) _)).image (f := fun p : Y × V =>
        A.emb p.1 + p.2) ((A.contMDiff_emb.continuous.comp continuous_fst).add continuous_snd)) ?_
      fun t y => ⟨(y, D t y), ⟨trivial, mem_closedBall_zero_iff.2 (hDε t y).1⟩, rfl⟩
    rintro _ ⟨⟨y, d⟩, ⟨-, hd⟩, rfl⟩
    exact ((h1 d (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hd).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))))).1 y).1
  · have h4 := ((h3 t y).1 y).1
    have h5 := ((contMDiff_fst.prodMk_space hG).mdifferentiableAt (by simp)
      (x := (t, y))).hasMFDerivAt
    have h6 : pathDeriv e (fun t y => (t, A.emb y + D t y)) t y h =
        A.frame y h + (0, pathDeriv e D t y h) := by
      have h7 := pathDeriv_comp (e := e) (hD.contMDiff.mdifferentiableAt (by simp) (x := (t, y)))
        (ContinuousLinearMap.inr ℝ ℝ V).differentiableAt h
      have h8 := pathDeriv_add (e := e) (t := t) (y := y) (f := fun t y => (t, A.emb y))
        (g := fun t y => (0, D t y)) (A.contMDiff_prod_emb.mdifferentiableAt (by simp))
        ((contMDiff_const.prodMk_space hD.contMDiff).mdifferentiableAt (by simp)) h
      simp only [Prod.mk_add_mk, add_zero, A.pathDeriv_emb] at h8
      rw [h8]
      refine congrArg _ (h7.trans ?_)
      simp
    refine ⟨A.coframe (A.emb y + D t y) (A.frame y h + (0, pathDeriv e D t y h)), ?_, ?_⟩
    · have h7 : A.coframe (A.emb y + D t y) (A.frame y h + (0, pathDeriv e D t y h)) - h =
          (A.coframe (A.emb y + D t y) - A.coframe (A.emb y)) (A.frame y h) +
            A.coframe (A.emb y + D t y) (0, pathDeriv e D t y h) := by
        rw [sub_apply, A.coframe_frame he, map_add]
        abel
      have h8 := (ContinuousLinearMap.le_opNorm (A.coframe (A.emb y + D t y) -
        A.coframe (A.emb y)) (A.frame y h)).trans (mul_le_mul ((h3 t y).1 y).2.2
          (((A.frame y).le_opNorm h).trans (mul_le_mul_of_nonneg_right ((hB' y trivial).trans
            (le_abs_self B')) (norm_nonneg h))) (norm_nonneg _) (by positivity))
      have h9 : ‖((0 : ℝ), pathDeriv e D t y h)‖ ≤ 4 * (δ / (8 * (B + 1))) * ‖h‖ := by
        rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
        exact norm_pathDeriv_le (fun k => ((hDε t y).2 k).trans (min_le_right _ _)) h
      have h10 := ((A.coframe (A.emb y + D t y)).le_opNorm (0, pathDeriv e D t y h)).trans
        (mul_le_mul ((h3 t y).1 y).2.1 h9 (norm_nonneg _) hB)
      have h11 : δ / (2 * (|B'| + 1)) * |B'| ≤ δ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      have h12 : B * (4 * (δ / (8 * (B + 1)))) ≤ δ / 2 := by
        rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      rw [h7]
      refine (norm_add_le _ _).trans ((add_le_add h8 h10).trans ?_)
      nlinarith [norm_nonneg h]
    · have h7 := ((A.hasMFDerivAt_prod t h4).comp (t, y) h5).mfderiv
      have h8 := pathDeriv_eq_mfderiv_apply (e := e) (f := fun t y => (t, A.emb y + D t y))
        h5.mdifferentiableAt h
      rw [← A.mfderiv_retract t h4, ← h6, h8]
      exact congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
        L (tangentVector e (t, y) h)) h7

end Ambient

end SeibergWitten.VortexSurface
