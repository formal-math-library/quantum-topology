/-
Static fields on the pieces of a set where the perturbation does not move.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.VortexEnd.JoinedField
import Canon.Lemmas.SeibergWitten.VortexEnd.StillPieces
import Canon.Lemmas.SeibergWitten.VortexSurface.FarVacuum
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticVacuum
import Canon.Lemmas.SeibergWitten.ZeroLine.NearbySlices

/-!
# Fields where nothing moves

On the core of a set where the perturbation does not move we have the vacuum, and near the zeros we
have given solutions. They are close to each other and to the explicit field along a surface.

## Main results

* `SeibergWitten.VortexEnd.StillSet.exists_isNearSlices_of_norm_sub_le`: small changes near the
  zeros.
* `SeibergWitten.VortexEnd.StillSet.exists_coreField`: the vacuum on the core.
* `SeibergWitten.VortexEnd.StillSet.exists_pieceFields`: the fields on all pieces.
-/

open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open SeibergWitten.ZeroLine Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} {N : StillSet he u J}

omit [T2Space Y] [CompactSpace Y] in
/-- The connection of a spinor without zeros only depends on it near the point. -/
theorem _root_.SeibergWitten.VortexSurface.harmonicForm_congr {ψ χ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
    (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), ψ p.1 p.2 = χ p.1 p.2) :
    harmonicForm he u ψ t y = harmonicForm he u χ t y := by
  rw [harmonicForm, harmonicForm, pathDirac_congr rfl h, h.self_of_nhds]

omit [T2Space Y] [CompactSpace Y] in
/-- The connection of a static spinor without zeros is static. -/
theorem _root_.SeibergWitten.VortexSurface.harmonicForm_const (ψ : Y → ℍ[ℝ]) (t : ℝ) :
    harmonicForm he u (fun _ => ψ) t = harmonicForm he u (fun _ => ψ) 0 := by
  funext y
  simp only [harmonicForm, pathDirac, deriv_const, Pi.zero_apply]

omit [T2Space Y] [CompactSpace Y] in
/-- The error changes with the perturbation. -/
theorem norm_pathError_le_add (w w' : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    ‖pathError he u w' A φ t y‖ ≤ ‖pathError he u w A φ t y‖ + ‖w' t y - w t y‖ := by
  have h1 : pathError he u w' A φ t y - pathError he u w A φ t y =
      WithLp.toLp 2 ((1 / 2 : ℝ) • imQ (w' t y - w t y), 0) := by
    have h2 : imQ (w' t y - w t y) = imQ (w' t y) - imQ (w t y) := map_sub imQCLM _ _
    rw [pathError, pathError, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, ← smul_sub, h2,
      add_sub_add_left_eq_sub]
  have h2 := norm_imQ_le_of_abs_le fun k => norm_le_pi_norm (w' t y - w t y) k
  have h3 := norm_add_le (pathError he u w A φ t y) (pathError he u w' A φ t y -
    pathError he u w A φ t y)
  rw [add_sub_cancel, h1, WithLp.norm_toLp_fst, norm_smul] at h3
  norm_num at h3
  linarith

omit [T2Space Y] [CompactSpace Y] in
/-- A larger constant, and a small change of the perturbation. -/
theorem IsPatchField.of_le {w w' : ℝ → Y → Fin 3 → ℝ} {C C' δ ρ T : ℝ} {D : Set (ℝ × Y)}
    {A φ : ℝ → Y → ℍ[ℝ]} (h : IsPatchField he u w C ρ T D A φ) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (hw : ∀ p ∈ D, ‖w' p.1 p.2 - w p.1 p.2‖ ≤ δ / ρ) (hC : C + δ ≤ C') :
    IsPatchField he u w' C' ρ T D A φ where
  contMDiffAt := h.contMDiffAt
  norm_le p hp := by
    have h1 : C * ρ ≤ C' * ρ := by
      gcongr
      linarith
    exact (h.norm_le p hp).imp h1.trans' h1.trans'
  norm_pathError_le p hp := by
    refine (norm_pathError_le_add w w' A φ p.1 p.2).trans
      ((add_le_add (h.norm_pathError_le p hp) (hw p hp)).trans ?_)
    rw [← add_div]
    gcongr
  eq_end := h.eq_end

omit [T2Space Y] [CompactSpace Y] in
/-- The solutions near a zero as static fields. -/
theorem StillSet.IsZeroField.isPatchField {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {j : J}
    {κ ρ ε C : ℝ} {f : ℂ → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {A φ : Y → ℍ[ℝ]}
    (h : N.IsZeroField j v μ κ ρ ε C f σ P B A φ) (hρ : 0 < ρ) (T : ℝ) :
    IsPatchField he u (fun _ y => (2 * κ * ρ ^ 2) • N.field y) C ρ T
      (univ ×ˢ N.piece (some j)) (fun _ => A) fun _ => φ where
  contMDiffAt := by
    rintro ⟨t, _⟩ ⟨-, q, hq, rfl⟩
    exact (h.contMDiffAt q hq).imp (fun h => h.comp (t, _) contMDiffAt_snd)
      fun h => h.comp (t, _) contMDiffAt_snd
  norm_le := by
    rintro ⟨t, _⟩ ⟨-, q, hq, rfl⟩
    exact h.norm_le q hq
  norm_pathError_le := by
    rintro ⟨t, _⟩ ⟨-, q, hq, rfl⟩
    have h1 := h.pathError_eq_zero q hq
    have h2 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.norm_le q hq).1) hρ
    simp only [pathError, pathDirac, pathCurvature, deriv_const] at h1 ⊢
    rw [h1, norm_zero]
    positivity
  eq_end _ _ _ _ _ := ⟨rfl, rfl⟩

omit [T2Space Y] [CompactSpace Y] in
/-- **Small changes near the zeros** of the field. -/
theorem StillSet.exists_isNearSlices_of_norm_sub_le [Finite J] (N : StillSet he u J)
    {κ ε ε' : ℝ} (hκ : 0 < κ)
    (hε : ε < ε') (C : ℝ) : ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ (j : J) {g : ℝ → ℂ → ℝ}
      {A φ A' φ' : ℝ → Y → ℍ[ℝ]},
      (∀ t, ∀ y ∈ N.piece (some j), ‖A' t y - A t y‖ ≤ C / ρ ∧ ‖φ' t y - φ t y‖ ≤ C / ρ) →
      IsNearSlices he u (N.chart j).line (N.chart j).side (N.chart j).spin (N.chart j).turn
        (N.chart j).region (N.chart j).toFun κ ε (ρ ^ 2 * (N.chart j).rate)
        (fun t => ρ ^ 2 * (N.chart j).length t) g A φ →
      IsNearSlices he u (N.chart j).line (N.chart j).side (N.chart j).spin (N.chart j).turn
        (N.chart j).region (N.chart j).toFun κ ε' (ρ ^ 2 * (N.chart j).rate)
        (fun t => ρ ^ 2 * (N.chart j).length t) g A' φ' := by
  choose δ hδ hβ using fun j => exists_le_norm_betaSection hκ
    (N.chart j).isFlatLine.rate_ne_zero (N.chart j).isFlatLine.contDiff.continuous
    (N.chart j).isCompact_closure
  obtain ⟨d, hd⟩ := Finite.exists_ge fun j => (⟨δ j, hδ j⟩ : {x : ℝ // 0 < x})
  have hd0 := d.2
  refine ⟨max 1 (2 * C / ((ε' - ε) * d)), fun ρ hρ j g A φ A' φ' h h' =>
    h'.of_norm_sub_le hε.le fun t p hp => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hε0 : 0 < ε' - ε := sub_pos.2 hε
  obtain ⟨h1, h2⟩ := h t _ ⟨p, subset_closure hp, rfl⟩
  have h3 := hβ j ρ hρ1 g h'.isPotential p (subset_closure hp)
  have h4 : (d : ℝ) ≤ δ j := hd j
  calc _ ≤ C / ρ + C / ρ := add_le_add h1 h2
    _ = 2 * C / ρ := by ring
    _ ≤ (ε' - ε) * d := by
      rwa [div_le_iff₀ hρ0, ← div_le_iff₀' (by positivity)]
    _ ≤ _ := by gcongr; exact h4.trans h3

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {κ : ℝ} (hκ : 0 < κ)

include hn hn1 hκ

/-- **The vacuum on the core** as a static field. -/
theorem StillSet.exists_coreField : ∃ C : ℝ, ∀ ρ : ℝ, 1 ≤ ρ → ∃ A φ : Y → ℍ[ℝ],
    (∀ T, IsPatchField he u (fun _ y => (2 * κ * ρ ^ 2) • N.field y) C ρ T (univ ×ˢ N.core)
      (fun _ => A) fun _ => φ) ∧
    ∀ y ∈ N.core, A y = harmonicForm he u (fun _ => N.vacuum) 0 y ∧
      ‖φ y - (ρ * √(2 * κ)) • N.vacuum y‖ ≤ C / ρ := by
  obtain ⟨U, hU, hNU, h⟩ := eventually_nhdsSet_iff_exists.1 N.eventually_vacuum
  have h1 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ N.vacuum U := fun y hy => (h y hy).2.1.contMDiffWithinAt
  obtain ⟨h2, C₁, χ, hχ, h3⟩ := exists_norm_pathError_harmonicForm_le (he := he) hn hn1 hκ hU
    N.isCompact_core hNU (F := N.field) (b₀ := fun _ => 0) contMDiffOn_const h1
    (fun y hy => (h y hy).2.2.1) fun y hy => (h y hy).2.2.2
  obtain ⟨C₂, hC₂⟩ := N.isCompact_core.exists_bound_of_continuousOn (h1.continuousOn.mono hNU)
  refine ⟨√(2 * κ) * |C₂| + |C₁|, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hC : C₁ ≤ √(2 * κ) * |C₂| + |C₁| :=
    (le_abs_self C₁).trans (le_add_of_nonneg_left (by positivity))
  have hP : harmonicForm he u (fun _ => N.vacuum) =
      fun _ => harmonicForm he u (fun _ => N.vacuum) 0 := funext fun t => harmonicForm_const _ t
  refine ⟨harmonicForm he u (fun _ => N.vacuum) 0,
    fun y => (ρ * √(2 * κ)) • N.vacuum y + ρ⁻¹ • χ y, fun T => ⟨fun p hp => ?_, fun p hp => ?_,
      fun p hp => ?_, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩, fun y hy => ⟨rfl, ?_⟩⟩
  · have h4 := hU.mem_nhds (hNU hp.2)
    have h5 (a : ℝ) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun _ : Y => a) p.2 := contMDiffAt_const
    have h5 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun y => (ρ * √(2 * κ)) • N.vacuum y + ρ⁻¹ • χ y) p.2 :=
      ((h5 _).smul (h1.contMDiffAt h4)).add ((h5 _).smul (hχ.contMDiffAt h4))
    exact ⟨(h2.contMDiffAt h4).comp p contMDiffAt_snd, h5.comp p contMDiffAt_snd⟩
  · obtain ⟨h4, h5, -⟩ := h3 ρ hρ 0 p.2 hp.2
    have h6 := (hC₂ p.2 hp.2).trans (le_abs_self C₂)
    have h7 := h5.trans (le_abs_self C₁)
    refine ⟨(h4.trans hC).trans (le_mul_of_one_le_right (by positivity) hρ), ?_⟩
    have h8 : ρ⁻¹ * ‖χ p.2‖ ≤ ρ * |C₁| :=
      mul_le_mul ((inv_le_one_of_one_le₀ hρ).trans hρ) h7 (norm_nonneg _) hρ0.le
    have h9 : ρ * √(2 * κ) * ‖N.vacuum p.2‖ ≤ ρ * √(2 * κ) * |C₂| := by gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ρ * √(2 * κ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ ρ⁻¹)]
    linarith
  · obtain ⟨-, -, h4⟩ := h3 ρ hρ p.1 p.2 hp.2
    rw [hP] at h4
    simp only [sub_zero] at h4
    exact h4.trans (by gcongr)
  · obtain ⟨-, h4, -⟩ := h3 ρ hρ 0 y hy
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
    gcongr
    exact h4.trans hC

/-- **Static fields on the pieces**: the vacuum on the core, and given solutions near the zeros. -/
theorem StillSet.exists_pieceFields {v : ℝ → Y → Fin 3 → ℝ} (hv : IsSteady e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {μ : ℝ → Y → ℝ} (hμ : IsSteady e μ) {m : ℝ} (hm : 0 < m)
    (hμm : ∀ t y, m ≤ μ t y) {f : ℂ → ℝ} (hf : IsProfile κ f) {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u v Ω σ P B)
    (hN : N.IsJoined (interior N.carrier) v μ σ P B) {ε : ℝ}
    (hZ : ∃ C ρ₀ : ℝ, ∀ j ρ, ρ₀ ≤ ρ → ∃ A φ : Y → ℍ[ℝ],
      N.IsZeroField j v μ κ ρ ε C f σ P B A φ) :
    ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ A φ : Option J → Y → ℍ[ℝ],
      (∀ i T, IsPatchField he u (fun _ y => (2 * κ * ρ ^ 2) • N.field y) C ρ T (univ ×ˢ N.piece i)
        (fun _ => A i) fun _ => φ i) ∧
      (∀ i, ∀ y ∈ N.piece i, y ∉ interior N.carrier → ∀ t,
        ‖A i y - (vortexForm he u v f ρ P σ t y + strengthForm e v μ t y)‖ ≤ C / ρ ∧
          ‖φ i y - √(μ t y) • vortexSpinor κ f ρ σ B t y‖ ≤ C / ρ) ∧
      (∀ i j, ∀ y ∈ N.piece i ∩ N.piece j, ‖A i y - A j y‖ ≤ C / ρ ∧ ‖φ i y - φ j y‖ ≤ C / ρ) ∧
      (∀ y ∈ N.core, A none y = harmonicForm he u (fun _ => N.vacuum) 0 y ∧
        ‖φ none y - (ρ * √(2 * κ)) • N.vacuum y‖ ≤ C / ρ) ∧
      ∀ j, ∃ g, IsNearSlices he u (N.chart j).line (N.chart j).side (N.chart j).spin
        (N.chart j).turn (N.chart j).region (N.chart j).toFun κ ε (ρ ^ 2 * (N.chart j).rate)
        (fun t => ρ ^ 2 * (N.chart j).length t) g (fun _ => A (some j)) fun _ => φ (some j) := by
  obtain ⟨C₁, h1⟩ := StillSet.exists_coreField (N := N) hn hn1 hκ
  obtain ⟨C₂, ρ₂, h2⟩ := hZ
  obtain ⟨c, hc, h3⟩ := hN.exists_vacuum_eq
  obtain ⟨C₃, ρ₃, h4⟩ := hσ.exists_norm_sub_harmonicForm_le hn hn1 hκ hv hv1 hμ hm hμm hf hc
  refine ⟨|C₁| + |C₂| + |C₃|, max 1 (max ρ₂ ρ₃), fun ρ hρ => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₂, hρ₃⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hC {x : ℝ} (hx : x ≤ |C₁| + |C₂| + |C₃|) : x / ρ ≤ (|C₁| + |C₂| + |C₃|) / ρ := by gcongr
  have hC₁ : C₁ ≤ |C₁| + |C₂| + |C₃| := by linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg C₃]
  have hC₂ : C₂ ≤ |C₁| + |C₂| + |C₃| := by linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg C₃]
  have hC₃ : C₃ ≤ |C₁| + |C₂| + |C₃| := by linarith [le_abs_self C₃, abs_nonneg C₁, abs_nonneg C₂]
  have hC₁₂ : C₁ + C₂ ≤ |C₁| + |C₂| + |C₃| := by
    linarith [le_abs_self C₁, le_abs_self C₂, abs_nonneg C₃]
  have hC₁₃ : C₁ + C₃ ≤ |C₁| + |C₂| + |C₃| := by
    linarith [le_abs_self C₁, le_abs_self C₃, abs_nonneg C₂]
  obtain ⟨A₀, φ₀, h5, h6⟩ := h1 ρ hρ1
  choose A φ hA using fun j => h2 j ρ hρ₂
  refine ⟨fun i => i.elim A₀ A, fun i => i.elim φ₀ φ, ?_, ?_, ?_, ?_, fun j =>
    (hA j).exists_isNearSlices⟩
  · rintro (_ | j) T
    · exact (h5 T).of_le hρ0 le_rfl (fun p _ => by simp) (by linarith)
    · exact ((hA j).isPatchField hρ0 T).of_le hρ0 le_rfl (fun p _ => by simp) (by linarith)
  · rintro (_ | j) y hy hyN t
    · have h7 := eventually_nhdsSet_iff_forall.1 h3 y ⟨hy, hyN⟩
      obtain ⟨h8, h9⟩ := h7.self_of_nhds t
      obtain ⟨h10, h11⟩ := h4 ρ hρ₃ t y h8
      have h12 : harmonicForm he u (fun s z => (√(μ s z) / ‖σ s z‖) • σ s z) t y = A₀ y := by
        rw [(h6 y hy).1]
        exact (harmonicForm_congr ((continuousAt_snd.eventually h7).mono fun p hp =>
          (hp p.1).2.symm)).trans (congrFun (harmonicForm_const _ t) y)
      rw [h12, norm_sub_rev] at h10
      refine ⟨h10.trans (hC hC₃), ?_⟩
      dsimp only at h11
      rw [← h9, norm_sub_rev] at h11
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (h6 y hy).2 h11).trans ?_)
      rw [← add_div]
      exact hC hC₁₃
    · obtain ⟨q, hq, rfl⟩ := hy
      obtain ⟨h7, h8⟩ := (hA j).norm_sub_le q hq hyN t
      exact ⟨h7.trans (hC hC₂), h8.trans (hC hC₂)⟩
  · have h7 (j : J) (y : Y) (hy : y ∈ N.core) (hy' : y ∈ N.piece (some j)) :
        ‖A₀ y - A j y‖ ≤ (|C₁| + |C₂| + |C₃|) / ρ ∧ ‖φ₀ y - φ j y‖ ≤ (|C₁| + |C₂| + |C₃|) / ρ := by
      obtain ⟨q, hq, rfl⟩ := hy'
      obtain ⟨h7, h8⟩ := (hA j).norm_sub_vacuum_le q hq hy
      rw [norm_sub_rev] at h7 h8
      rw [(h6 _ hy).1]
      refine ⟨h7.trans (hC hC₂), (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add (h6 _ hy).2 h8).trans ?_)⟩
      rw [← add_div]
      exact hC hC₁₂
    rintro (_ | i) (_ | j) y ⟨hy, hy'⟩
    · simp only [sub_self, norm_zero, and_self]
      positivity
    · exact h7 j y hy hy'
    · exact (h7 i y hy' hy).imp (le_of_eq_of_le (norm_sub_rev _ _))
        (le_of_eq_of_le (norm_sub_rev _ _))
    · rcases eq_or_ne i j with rfl | hij
      · simp only [sub_self, norm_zero, and_self]
        positivity
      · exact (disjoint_left.1 (N.disjoint hij) (image_mono (N.chart i).closure_subset hy)
          (image_mono (N.chart j).closure_subset hy')).elim
  · exact fun y hy => ⟨(h6 y hy).1, (h6 y hy).2.trans (hC hC₁)⟩

end SeibergWitten.VortexEnd
