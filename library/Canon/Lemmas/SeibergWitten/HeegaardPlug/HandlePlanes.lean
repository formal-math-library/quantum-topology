/-
Currents vanish on the planes of the handles, off the surface of a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneTrajectory
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceForm
import Canon.Lemmas.SeibergWitten.MovingPath.LocalVanishing

/-!
# Nothing on the planes of the handles

A positive current for a field that follows a holomorphic disc may lie on the surface of the disc
and on the invariant planes of the handles. There the field does not move, and the current is
carried along its trajectories. These leave the planes where the handles end, and the surface does
so on the axes only. So the current vanishes on the planes, off the surface.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.vanishesOn_of_planes`: the current vanishes, also for
  fields that are equal to those of the handles on the planes only.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.field_eq_of_plane`: the field does not move.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eventually_exists_eq_axis`: near the planes the
  surface is on the axes.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.vanishesOn_of_planes`: the current of a guided
  field vanishes.
-/

open Complex Filter Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A curve that leaves a closed set does so at some time, after which it is outside the set
arbitrarily soon. -/
private theorem exists_last_time {X : Type*} [TopologicalSpace X] {E : Set X} (hE : IsClosed E)
    {γ : ℝ → X} (hγ : Continuous γ) (h0 : γ 0 ∈ E) {t : ℝ} (ht : 0 ≤ t) (h1 : γ t ∉ E) :
    ∃ t₁ ≥ 0, (∀ r ∈ Icc 0 t₁, γ r ∈ E) ∧ ∃ᶠ r in 𝓝[>] t₁, γ r ∉ E := by
  let s : Set ℝ := {r | 0 ≤ r ∧ γ r ∉ E}
  have hs : BddBelow s := ⟨0, fun r hr => hr.1⟩
  have hst : s.Nonempty := ⟨t, ht, h1⟩
  have hs0 : 0 ≤ sInf s := le_csInf hst fun r hr => hr.1
  have h2 : ∀ r ∈ Ico 0 (sInf s), γ r ∈ E := fun r hr =>
    by_contra fun h => hr.2.not_ge (csInf_le hs ⟨hr.1, h⟩)
  have h3 : γ (sInf s) ∈ E := by
    obtain h3 | h3 := hs0.eq_or_lt
    · rwa [← h3]
    · refine closure_minimal h2 (hE.preimage hγ) ?_
      rw [closure_Ico h3.ne]
      exact right_mem_Icc.2 hs0
  refine ⟨sInf s, hs0, fun r hr => hr.2.eq_or_lt.elim (fun h => h ▸ h3) fun h => h2 r ⟨hr.1, h⟩,
    (nhdsGT_basis (sInf s)).frequently_iff.2 fun u hu => ?_⟩
  obtain ⟨r, hr, hru⟩ := exists_lt_of_csInf_lt hst hu
  exact ⟨r, ⟨(csInf_le hs hr).lt_of_ne fun h => hr.2 (h ▸ h3), hru⟩, hr.2⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {G : ℝ → ExactField o}

/-- A trajectory of one field is one of another field, as long as the two are equal there. -/
private theorem ExactField.IsTrajectory.eq_of_vector_eq [T2Space M] [CompactSpace M]
    {G N : ExactField o} {γ γ' : ℝ → M} (hγ : G.IsTrajectory γ) (hγ' : N.IsTrajectory γ')
    (h0 : γ 0 = γ' 0) {t : ℝ}
    (h : ∀ r ∈ uIcc 0 t, G.vector (G.field (γ r)) (γ r) = N.vector (N.field (γ r)) (γ r)) :
    γ t = γ' t := by
  obtain rfl | ht := eq_or_ne t 0
  · exact h0
  have : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by norm_num)
  obtain ⟨β, hβ, hβt⟩ := N.exists_isTrajectory (γ (t / 2))
  have h1 : EqOn γ (fun r => β (r + -(t / 2))) (uIoo 0 t) := by
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 3) (t₀ := t / 2) ?_
      (N.contMDiff_vector.of_le (by norm_num)) (fun r hr => ?_)
      ((hβ.comp_add (-(t / 2))).isMIntegralCurveOn _) (by simp [hβt])
    · obtain ht | ht := ht.lt_or_gt
      · exact mem_uIoo_of_gt (by linarith) (by linarith)
      · exact mem_uIoo_of_lt (by linarith) (by linarith)
    · exact (hγ r).hasMFDerivWithinAt.congr_mfderiv
        (congrArg (ContinuousLinearMap.smulRight 1) (h r (uIoo_subset_uIcc_self hr)))
  have h2 : EqOn γ (fun r => β (r + -(t / 2))) (uIcc 0 t) := closure_uIoo ht.symm ▸
    h1.closure hγ.continuous (hβ.continuous.comp (continuous_add_const _))
  have h3 := hβ.eq_of_eq hγ' (s := -(t / 2)) (s' := 0) (by
    simpa using (h2 left_mem_uIcc).symm.trans h0) t
  simpa using (h2 right_mem_uIcc).trans h3

namespace AlignedField

/-- In the neck the points of the plane of a handle are on the lines of the curve. -/
theorem exists_line_eq_plane (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    {t : ℝ} (ht : 0 < t) (hB : H.radius t < B) {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0)
    (hpt : ‖p‖ = H.radius t) : ∃ x : ℝ, N.line j (x, N.delay j - μ * t) = N.handle j p := by
  let z : ℂ := ⟨p 0, p 1⟩
  have h1 : spacePoint (z, 0) = p := by
    ext k
    fin_cases k <;> simp [spacePoint, z, hp]
  have h2 : ‖z‖ = H.radius t := by
    rw [← hpt, ← h1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_spacePoint_sq]
    simp
  obtain ⟨x, hx⟩ : ∃ x : ℝ, neckPoint w H.radius (x, t) = p := by
    refine ⟨w * arg z / (2 * π), ?_⟩
    have h3 : (2 * π * (w * arg z / (2 * π)) / w : ℂ) = arg z := by
      have h4 := ofReal_ne_zero.2 H.period_ne_zero
      have h5 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [neckPoint, ← h1]
    simp only [ofReal_re, ofReal_im, mul_zero, zero_div]
    push_cast
    rw [h3, ← h2, norm_mul_exp_arg_mul_I]
  have h3 := N.line_eq_handle j x t ht (by simpa using pow_pos (H.stretch_pos t) 2)
    (by rwa [hx, mem_ball_zero_iff, hpt])
  rw [hx] at h3
  exact ⟨x, by simpa using h3⟩

/-- The lines behind the pages meet the plane of a handle, up to the radius that the neck has at the
time one, shortly before they end. -/
theorem exists_radius_eq (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hd : 0 ≤ d)
    (hB : H.radius 1 < B) {i j : Fin g ⊕ Fin g} {q : ℂ × ℝ}
    (hq : q ∈ lineDomain δ μ (-δ) (N.delay i)) {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0)
    (hp1 : ‖p‖ ≤ H.radius 1) (h : N.line i q = N.handle j p) :
    i = j ∧ ∃ t ∈ Ioc 0 1, q.2 = N.delay i - μ * t ∧ ‖p‖ = H.radius t := by
  obtain rfl | hij := eq_or_ne i j
  · have h1 : H.radius 0 < ‖p‖ := by
      by_contra h1
      exact N.line_notMem i q hq ⟨p, mem_closedBall_zero_iff.2 (not_lt.1 h1), h.symm⟩
    obtain ⟨t, ht, hpt⟩ := intermediate_value_Ioc zero_le_one
      H.contDiff_radius.continuous.continuousOn ⟨h1, hp1⟩
    obtain ⟨x, hx⟩ := N.exists_line_eq_plane i ht.1
      ((H.strictMono_radius.monotone ht.2).trans_lt hB) hp hpt.symm
    have hδ : 0 < δ := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 ((abs_nonneg _).trans_lt hq.2)
    have h2 : μ * (d + 2) < N.delay i := N.lt_delay i
    have h3 : μ * t ∈ Ioc 0 μ := ⟨mul_pos hμ ht.1, mul_le_of_le_one_right hμ.le ht.2⟩
    have h4 : ((x : ℂ), N.delay i - μ * t) ∈ lineDomain δ μ (-δ) (N.delay i) :=
      ⟨⟨by nlinarith [h3.2], by linarith [h3.1]⟩, by simpa using mul_pos hδ (Real.exp_pos _)⟩
    exact ⟨rfl, t, ht, (N.eq_of_line_eq hq h4 (h.trans hx.symm)).2, hpt.symm⟩
  · refine absurd (.inr ⟨q, hq, h⟩) (disjoint_left.1 (N.disjoint hij.symm) (.inl ?_))
    refine (N.handle j).map_source ((N.isScaled j).source_eq ▸ ?_)
    exact mem_ball_zero_iff.2 (hp1.trans_lt hB)

section

variable [T2Space M] [CompactSpace M] {Λ : PathForm M →ₗ[ℝ] ℝ} {G : ExactField o}
  {v : ℝ → M → Fin 3 → ℝ} {W : Set M} {X : Set (ℝ × M)} (N : AlignedField F A H P ν ε δ μ B)
  (hΛ : IsPositiveCurrent G.frame v Λ) (hv : IsSmoothFunctionFamily v) (hμ : 0 < μ) {R : ℝ}
  (hR : 0 < R) (hB : R < B)
  (hG : ∀ j, ∀ p ∈ closedBall 0 R, p 2 = 0 →
    (∀ s, v s (N.handle j p) = N.field (N.handle j p)) ∧
    G.field (N.handle j p) = N.field (N.handle j p) ∧
    (∀ k, G.frame k (N.handle j p) = N.frame k (N.handle j p)) ∧
    ∀ᶠ x in 𝓝 (N.handle j p), ∀ s, N.field x ⬝ᵥ N.field x ≤ 2 * (v s x ⬝ᵥ v s x))
  (hW : IsOpen W) (hHW : ∀ j, ∀ p ∈ closedBall 0 R, p 2 = 0 → N.handle j p ∈ W)
  (hX : ∀ j, ∀ p ∈ closedBall 0 R, p 2 = 0 → p ≠ spacePoint (R, 0) →
    ∀ᶠ x in 𝓝 (N.handle j p), ∀ s, (s, x) ∈ X →
      ∃ r ∈ Icc 0 R, N.handle j (spacePoint (r, 0)) = x)
include hΛ hv hμ hR hB hG hW hHW hX

/-- Off the axes, the current vanishes near the planes of the handles. -/
private theorem exists_vanishesOn_of_plane
    (hT : VanishesOn v Λ (univ ×ˢ W \ (X ∪ N.planes R))) (j : Fin g ⊕ Fin g)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0) (hp1 : ‖p‖ ≤ R)
    (hp0 : ∀ r ∈ Icc 0 R, spacePoint (r, 0) ≠ p) :
    ∃ V ∈ 𝓝 (N.handle j p), VanishesOn v Λ (univ ×ˢ V) := by
  let φ := N.handle j
  have hs {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ R) : p ∈ φ.source :=
    (N.isScaled j).source_eq ▸ mem_ball_zero_iff.2 (hp.trans_lt hB)
  let E : Set M := φ '' {p | p 2 = 0 ∧ ‖p‖ ≤ R}
  have hE : IsClosed E := N.isClosed_plane hB j
  have hGE (x : M) (hx : x ∈ E) : G.vector (G.field x) x = N.vector (N.field x) x := by
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨-, h1, h2, -⟩ := hG j p (mem_closedBall_zero_iff.2 hp.2) hp.1
    simp only [ExactField.vector, φ, h1, h2]
  have hσ {t r : ℝ} (ht : 0 ≤ t) (hr : r ∈ uIcc 0 (zeroSign j * t)) :
      ∃ r' ∈ Icc 0 t, zeroSign j * r' = r := by
    rwa [← mul_zero (zeroSign j), ← image_const_mul_uIcc, uIcc_of_le ht] at hr
  -- the trajectories of both fields are equal on the plane
  obtain ⟨β, hβ, hβ0⟩ := N.exists_isTrajectory (φ p)
  obtain ⟨γ, hγ, h0⟩ := G.exists_isTrajectory (φ p)
  have hγβ {t : ℝ} (ht : 0 ≤ t) (h : ∀ r ∈ Icc 0 t, γ (zeroSign j * r) ∈ E) :
      γ (zeroSign j * t) = β (zeroSign j * t) :=
    hγ.eq_of_vector_eq hβ (h0.trans hβ0.symm) fun r hr => by
      obtain ⟨r', hr', rfl⟩ := hσ ht hr
      exact hGE _ (h r' hr')
  obtain ⟨t, ht, h1⟩ : ∃ t ≥ 0, γ (zeroSign j * t) ∉ E := by
    by_contra! h1
    obtain ⟨t, ht, h2⟩ := N.exists_notMem_plane hμ j hB hp (fun h1 => by
      refine hp0 0 ⟨le_rfl, hR.le⟩ (h1 ▸ ?_)
      ext k
      fin_cases k <;> simp [spacePoint]) hp1 hβ hβ0
    exact h2 (hγβ ht (fun r hr => h1 r hr.1) ▸ h1 t ht)
  have hγ' : Continuous fun r => γ (zeroSign j * r) :=
    hγ.continuous.comp (continuous_const_mul _)
  obtain ⟨t₁, ht₁, h2, h3⟩ := exists_last_time hE hγ' (by
    rw [mul_zero, h0]
    exact ⟨p, ⟨hp, hp1⟩, rfl⟩) ht h1
  have h2' {r : ℝ} (hr : r ∈ Icc 0 t₁) : γ (zeroSign j * r) = β (zeroSign j * r) :=
    hγβ hr.1 fun u hu => h2 u ⟨hu.1, hu.2.trans hr.2⟩
  have h4 {r : ℝ} (hr : r ∈ Icc 0 t₁) : γ (zeroSign j * r) ∉
      (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc 0 R := by
    rw [h2' hr]
    refine N.notMem_axis hμ j hB hβ (σ := zeroSign j) ?_ (fun r hr => ?_) hr
    · rintro ⟨r, hr, hrp⟩
      refine hp0 r hr (φ.injOn (N.axis_mem_source j ?_) (hs hp1) (hrp.trans hβ0))
      rw [abs_of_nonneg hr.1]
      exact hr.2.trans_lt hB
    · exact image_mono (fun p hp => mem_closedBall_zero_iff.2 hp.2) (h2' hr ▸ h2 r hr)
  obtain ⟨k₀, hk₀, h5⟩ := isCompact_Icc.exists_forall_le' (s := Icc 0 t₁) (a := 0)
    (f := fun r => N.field (γ (zeroSign j * r)) ⬝ᵥ N.field (γ (zeroSign j * r)))
    ((N.contMDiff.continuous.comp hγ').dotProduct (N.contMDiff.continuous.comp hγ')).continuousOn
    fun r hr => by
      refine (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne' fun h5 => h4 hr ?_
      obtain ⟨p', hp', hpr⟩ := h2 r hr
      have h6 := dotProduct_self_eq_zero.1 h5
      rw [← hpr, (N.isScaled j).field_apply _ ((N.isScaled j).source_eq ▸ hs hp'.2)] at h6
      have h7 := H.eq_zero ((smul_eq_zero.1 h6).resolve_left fun h7 => by
        obtain h8 | h8 := zeroSign_eq j <;> simp [h8] at h7)
      refine ⟨0, ⟨le_rfl, hR.le⟩, (congrArg φ ?_).trans hpr⟩
      rw [h7]
      ext k
      fin_cases k <;> simp [spacePoint]
  let U : Set M := W ∩ φ.target ∩ {x | k₀ / 2 < N.field x ⬝ᵥ N.field x} ∩ interior {x | ∀ s,
    ((s, x) ∈ X → x ∈ E) ∧ N.field x ⬝ᵥ N.field x ≤ 2 * (v s x ⬝ᵥ v s x)}
  have hU : IsOpen U := ((hW.inter φ.open_target).inter (isOpen_lt continuous_const
    (N.contMDiff.continuous.dotProduct N.contMDiff.continuous))).inter isOpen_interior
  have h6 {r : ℝ} (hr : r ∈ Icc 0 t₁) : γ (zeroSign j * r) ∈ U := by
    obtain ⟨p', hp', hpr⟩ := h2 r hr
    have hp1' := mem_closedBall_zero_iff.2 hp'.2
    refine ⟨⟨⟨hpr ▸ hHW j p' hp1' hp'.1, hpr ▸ φ.map_source (hs hp'.2)⟩,
      (half_lt_self hk₀).trans_le (h5 r hr)⟩, mem_interior_iff_mem_nhds.2 ?_⟩
    rw [← hpr]
    filter_upwards [hX j p' hp1' hp'.1 fun h7 => h4 hr ⟨_, ⟨hR.le, le_rfl⟩,
      (congrArg φ h7.symm).trans hpr⟩, (hG j p' hp1' hp'.1).2.2.2] with x hx hx' s
    refine ⟨fun hxs => ?_, hx' s⟩
    obtain ⟨r, hr, rfl⟩ := hx s hxs
    refine ⟨_, ⟨by simp [spacePoint], ?_⟩, rfl⟩
    have h8 : ‖spacePoint ((r : ℂ), 0)‖ ^ 2 = r ^ 2 := by simp [norm_spacePoint_sq]
    exact (le_of_sq_le_sq h8.le hr.1).trans hr.2
  obtain ⟨t₂, ht₂, h7, h8⟩ : ∃ t₂ ≥ 0, γ (zeroSign j * t₂) ∉ E ∧
      ∀ r ∈ Icc 0 t₂, γ (zeroSign j * r) ∈ U := by
    obtain ⟨r', hr', h7⟩ := Metric.mem_nhds_iff.1 ((hU.preimage hγ').mem_nhds (h6 ⟨ht₁, le_rfl⟩))
    obtain ⟨t₂, h8, h9⟩ := (h3.and_eventually
      (Ioo_mem_nhdsGT (lt_add_of_pos_right t₁ hr'))).exists
    refine ⟨t₂, ht₁.trans h9.1.le, h8, fun r hr => ?_⟩
    obtain h10 | h10 := le_or_gt r t₁
    · exact h6 ⟨hr.1, h10⟩
    · refine h7 ?_
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 h10)]
      linarith [hr.2, h9.2]
  have hTU : VanishesOn v Λ (univ ×ˢ (U \ E)) := by
    refine hT.mono fun x hx => ⟨⟨trivial, hx.2.1.1.1.1⟩, ?_⟩
    rintro (h9 | ⟨i, p', hp', hp1', h9⟩)
    · exact hx.2.2 ((interior_subset hx.2.1.2 x.1).1 h9)
    · obtain rfl : i = j := by
        by_contra hij
        refine disjoint_left.1 (N.disjoint hij) (.inl (h9 ▸ (N.handle i).map_source ?_))
          (.inl hx.2.1.1.1.2)
        exact (N.isScaled i).source_eq ▸ mem_ball_zero_iff.2 (hp1'.trans_lt hB)
      exact hx.2.2 ⟨p', ⟨hp', hp1'⟩, h9⟩
  rw [← h0]
  refine vanishesOn_of_isTrajectory hΛ hv hU ⟨k₀ / 4, by positivity, fun s x hx => ?_⟩ hE
    (k := fun x => φ.symm x 2) ?_ (fun x hx => ?_) hTU hγ (t := zeroSign j * t₂) (fun r hr => ?_)
    ⟨_, (hU.sdiff hE).mem_nhds ⟨h8 t₂ ⟨ht₂, le_rfl⟩, h7⟩, hTU⟩
  · have h9 : k₀ / 2 < N.field x ⬝ᵥ N.field x := hx.1.2
    linarith [(interior_subset hx.2 s).2]
  · have h9 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 := by fun_prop
    exact h9.contMDiff.comp_contMDiffOn
      ((N.isScaled j).isSmoothChart.contMDiffOn_symm.mono fun x hx => hx.1.1.2)
  · rw [hGE x hx.1]
    obtain ⟨⟨p', hp', rfl⟩, hxU⟩ := hx
    obtain ⟨-, h9, h10⟩ := (N.isScaled j).mfderiv_comp_symm hμ.ne' (hs hp'.2)
      (f := fun p => p 2) (by fun_prop)
    have h11 : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => p 2) p' = EuclideanSpace.proj 2 :=
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p')).fderiv
    rw [h11] at h9 h10
    obtain ⟨h12, h13, -⟩ := hG j p' (mem_closedBall_zero_iff.2 hp'.2) hp'.1
    refine ⟨(congrArg (· 2) (φ.left_inv (hs hp'.2))).trans hp'.1, fun h14 => ?_, h10.trans
      (mul_eq_zero_of_right _ (H.vector_apply_two p' hp'.1)), fun s => (h12 s).trans h13.symm⟩
    have h15 := h9 (EuclideanSpace.single 2 1)
    rw [h14] at h15
    have h16 : (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (EuclideanSpace.single 2 1) = 0 := h15.symm
    simp at h16
  · obtain ⟨r', hr', rfl⟩ := hσ ht₂ hr
    exact h8 r' hr'

/-- **Nothing on the planes of the handles**, off a set that contains the axes: also for fields that
are equal to those of the handles on these planes only. -/
theorem vanishesOn_of_planes
    (hX' : ∀ j s, ∀ r ∈ Icc 0 R, (s, N.handle j (spacePoint (r, 0))) ∈ X)
    (hT : VanishesOn v Λ (univ ×ˢ W \ (X ∪ N.planes R))) :
    VanishesOn v Λ (univ ×ˢ W \ X) := by
  refine vanishesOn_of_forall fun x hx => ?_
  by_cases hxp : x ∈ N.planes R
  · obtain ⟨j, p, hp, hp1, hpx⟩ := hxp
    obtain ⟨V, hV, hVT⟩ := N.exists_vanishesOn_of_plane hΛ hv hμ hR hB hG hW hHW hX hT j hp hp1
      fun r hr hrp => hx.2 (by
        have h1 := hX' j x.1 r hr
        rwa [hrp, hpx] at h1)
    exact ⟨univ ×ˢ V, prod_mem_nhds univ_mem (hpx ▸ hV), hVT.mono inter_subset_right⟩
  · have h1 : IsClosed (N.planes R) := by
      convert isClosed_iUnion_of_finite fun j => (N.isClosed_plane hB j).preimage
        (continuous_snd (X := ℝ)) using 1
      ext x
      simp [planes, and_assoc]
    exact ⟨_, h1.isOpen_compl.mem_nhds hxp, hT.mono fun y hy =>
      ⟨hy.1.1, fun h2 => h2.elim hy.1.2 hy.2⟩⟩

end

namespace IsGuided

variable {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V) [T2Space M]

include h

/-- On the planes of the handles a guided field does not move. -/
theorem field_eq_of_plane (hμ : 0 < μ) (hd : 0 ≤ d) (hB : H.radius 1 < B) (j : Fin g ⊕ Fin g)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0) (hp1 : ‖p‖ ≤ H.radius 1) (s : ℝ) :
    (G s).field (N.handle j p) = N.field (N.handle j p) := by
  have hps : p ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ mem_ball_zero_iff.2 (hp1.trans_lt hB)
  have h1 (r : ℝ) (hr : r ∈ Ioo 0 1) :
      (G s).field (N.handle j (r • p)) = N.field (N.handle j (r • p)) := by
    have h2 : ‖r • p‖ < H.radius 1 := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le]
      nlinarith [hr.1, hr.2, H.radius_pos zero_le_one]
    refine (h.eventually_field_eq hμ fun i q hq ht hqp => ?_).self_of_nhds s
    obtain ⟨rfl, t, ht', h3, h4⟩ := N.exists_radius_eq hμ hd hB hq (by simp [hp]) h2.le hqp
    have h5 : t < 1 := H.strictMono_radius.lt_iff_lt.1 (h4 ▸ h2)
    linarith [ht.2, mul_lt_of_lt_one_right hμ h5]
  have h2 : Tendsto (fun r : ℝ => N.handle j (r • p)) (𝓝[<] 1) (𝓝 (N.handle j p)) := by
    refine ((N.handle j).continuousAt hps).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    exact (continuous_id.smul continuous_const).tendsto' _ _ (one_smul ℝ p)
  refine tendsto_nhds_unique_of_eventuallyEq (((G s).contMDiff.continuous.tendsto _).comp h2)
    ((N.contMDiff.continuous.tendsto _).comp h2) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using h1 r hr

/-- Near the plane of a handle the surface of a disc is on the axis, at all times. -/
theorem eventually_exists_eq_axis (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hB : H.radius 1 < B)
    (hε : 0 < ε) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0) (hp1 : ‖p‖ ≤ H.radius 1)
    (hp' : p ≠ spacePoint (H.radius 1, 0)) : ∀ᶠ x in 𝓝 (N.handle j p), ∀ s,
      (s, x) ∈ N.surface q ξ → ∃ r ∈ Icc 0 (H.radius 1), N.handle j (spacePoint (r, 0)) = x := by
  have hR := H.radius_pos zero_le_one
  have hps : p ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ mem_ball_zero_iff.2 (hp1.trans_lt hB)
  have hj : μ * (d + 2) < N.delay j := N.lt_delay j
  have hj' : μ < N.delay j := by nlinarith
  have h0 (t : ℝ) : 0 < N.height j t := mul_pos (pow_pos hμ 2) (pow_pos (H.stretch_pos _) 2)
  have hend : N.delay j - μ ∈ Ico (N.delay j - μ) (N.delay j) := ⟨le_rfl, by linarith⟩
  -- near the ends of the necks the curves are near the axis
  obtain ⟨O₁, O₂, hO₁, hO₂, e1, e2, hO⟩ := t2_separation
    (show N.handle j p ≠ N.line j (0, N.delay j - μ) by
      rw [N.line_eq_axis j hμ hB hend, sub_sub_cancel, div_self hμ.ne']
      exact fun h1 => hp' ((N.handle j).injOn hps
        (N.axis_mem_source j (by rwa [abs_of_pos hR])) h1))
  have hD := (h.curve_mem j hμ 0 (t := N.delay j - μ) ⟨by linarith, hend.2⟩).2
  rw [(h.isGuide j).curve_eq_zero 0 _ hend] at hD
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (((N.isLineStrip j).contMDiffAt _
    hD).continuousAt.preimage_mem_nhds (hO₂.mem_nhds e2))
  set C := |K| + |K / μ|
  have hξ (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (N.delay j - μ)) :
      ‖ξ j (s, t)‖ ≤ C * (N.delay j - μ - t) := by
    have h1 := (convex_Icc 0 (N.delay j - μ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
      (f := fun t => ξ j (s, t)) (fun t ht => (((h.contDiffAt_curve j s (t := t)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).self_of_nhds.differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk
            (hasDerivAt_id t))).hasDerivWithinAt) (fun t ht => ?_)
      (right_mem_Icc.2 (by linarith)) ht
    · rwa [(h.isGuide j).curve_eq_zero s _ hend, sub_zero, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 ht.2)] at h1
    · have h2 := ((h.isGuide j).norm_curve_le s t ⟨ht.1, by linarith [ht.2]⟩).2.2
      have h3 := (le_add_of_nonneg_right (norm_nonneg _)).trans h2
      refine h3.trans ?_
      split_ifs
      · linarith [le_abs_self K, abs_nonneg (K / μ)]
      · linarith [le_abs_self (K / μ), abs_nonneg K]
  obtain ⟨ρ, ⟨hρD, hρC, hρr⟩, hρ⟩ : ∃ ρ, (ρ < N.delay j - μ ∧ C * ρ < r ∧ ρ < r) ∧ 0 < ρ := by
    have h1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ρ < N.delay j - μ ∧ C * ρ < r ∧ ρ < r :=
      (gt_mem_nhds (by linarith)).and (((continuous_const_mul C).tendsto' 0 0
        (mul_zero C)).eventually (gt_mem_nhds hr) |>.and (gt_mem_nhds hr))
    exact ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  -- the other points of the curves are on lines of a compact set
  have hKD : {q : ℂ × ℝ | q.2 ∈ Icc 0 (N.delay j - μ - ρ) ∧ |q.1.im| ≤ K * μ * N.height j q.2} ⊆
      lineDomain δ μ (-δ) (N.delay j) := fun q hq => by
    have h1 : |q.1.im| < η * N.height j q.2 := by
      linarith [hq.2, abs_nonneg q.1.im, mul_lt_mul_of_pos_right h.mul_lt (h0 q.2)]
    obtain h2 | h2 := hq.1.1.eq_or_lt
    · rw [← h2] at h1
      have h3 := h1.trans_le (h.mul_height_le j hμ
        ((mul_pos_iff_of_pos_right (h0 0)).1 ((abs_nonneg _).trans_lt h1)) (by linarith))
      exact ⟨⟨by linarith [abs_nonneg q.1.im], by linarith [hq.1.2]⟩, by simpa [← h2] using h3⟩
    · exact h.mem_lineDomain j q ⟨h2, by linarith [hq.1.2]⟩ h1.le
  have hK := (N.isLineStrip j).isCompact_image H.period_ne_zero
    (continuous_const.mul (contDiff_neckHeight H.contDiff_stretch).continuous) hKD
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun ⟨q, hq, hqp⟩ => by
      obtain ⟨-, t, ht, h1, -⟩ := N.exists_radius_eq hμ hd hB (hKD hq) hp hp1 hqp
      linarith [hq.1.2, mul_le_of_le_one_right hμ.le ht.2],
    hO₁.mem_nhds e1, (N.handle j).open_target.mem_nhds ((N.handle j).map_source hps)]
      with x f1 f2 f3 s hs
  have hline (i : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ico 0 (N.delay i))
      (hx : N.line i (ξ i (s, t), t) = x) :
      ∃ r ∈ Icc 0 (H.radius 1), N.handle j (spacePoint (r, 0)) = x := by
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (N.disjoint hij) (.inr ⟨_, (h.curve_mem i hμ s ht).2, hx⟩) (.inl f3)
    rcases le_or_gt t (N.delay i - μ - ρ) with h1 | h1
    · have h2 := ((h.isGuide i).norm_curve_le s t ht).1
      refine absurd ⟨_, ⟨⟨ht.1, h1⟩, (le_add_of_nonneg_right (abs_nonneg _)).trans h2⟩, hx⟩ f1
    rcases le_or_gt (N.delay i - μ) t with h2 | h2
    · refine ⟨H.radius ((N.delay i - t) / μ), ⟨(H.radius_pos ?_).le, H.strictMono_radius.monotone
        ?_⟩, ?_⟩
      · exact div_nonneg (by linarith [ht.2]) hμ.le
      · rw [div_le_one hμ]
        linarith
      · rw [← hx, (h.isGuide i).curve_eq_zero s t ⟨h2, ht.2⟩, N.line_eq_axis i hμ hB ⟨h2, ht.2⟩]
    · refine absurd f2 (disjoint_right.1 hO (hx ▸ hrO ?_))
      rw [mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [dist_zero_right]
        refine (hξ s ⟨ht.1, h2.le⟩).trans_lt (lt_of_le_of_lt ?_ hρC)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 h2)]
        linarith
  obtain (⟨ζ, hζ, p', hp', hpc, h2⟩ | ⟨i, t, ht, h2⟩) | ⟨i, r, hr, h2⟩ := hs
  · by_cases h3 : ζ.re = ε ∨ ζ.re = 1 - ε
    · obtain ⟨i, hi⟩ := h.exists_line_eq_edge hμ hℓ hd hp' h3
      rw [hi] at h2
      obtain rfl : ζ.im = s := congrArg Prod.fst h2
      exact hline i ⟨le_rfl, N.delay_pos hμ hd i⟩ (congrArg Prod.snd h2)
    · have h4 : F.page (p', 2 - ζ.re) = x := congrArg Prod.snd h2
      push Not at h3
      have h5 := lt_of_le_of_ne hζ.1 h3.1.symm
      have h6 := lt_of_le_of_ne hζ.2 h3.2
      refine absurd (N.handle_subset j f3) (h4 ▸ hF _
        (PlugField.mem_page_source_of_mem_Ioo hpc ⟨?_, ?_⟩) ⟨?_, ?_⟩) <;> dsimp only <;> linarith
  · exact hline i ht h2
  · have h2 : N.handle i (spacePoint (r, 0)) = x := h2
    obtain rfl : i = j := by
      by_contra hij
      have h3 := hr.2.trans_lt ((H.strictMono_radius zero_lt_one).trans hB)
      exact disjoint_left.1 (N.disjoint hij) (.inl (h2 ▸ (N.handle i).map_source
        (N.axis_mem_source i (by rwa [abs_of_nonneg hr.1])))) (.inl f3)
    exact ⟨r, ⟨hr.1, hr.2.trans (H.strictMono_radius zero_lt_one).le⟩, h2⟩

omit [T2Space M] in
/-- The surface of a disc contains the axes of the handles, up to the radius that the necks have at
the time one. -/
theorem axis_mem_surface (hμ : 0 < μ) (hd : 0 ≤ d) (hB : H.radius 1 < B) (j : Fin g ⊕ Fin g)
    (s : ℝ) {r : ℝ} (hr : r ∈ Icc 0 (H.radius 1)) :
    (s, N.handle j (spacePoint (r, 0))) ∈ N.surface q ξ := by
  obtain h1 | h1 := le_or_gt r (H.radius 0)
  · exact .inr ⟨j, r, ⟨hr.1, h1⟩, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioc zero_le_one
      H.contDiff_radius.continuous.continuousOn ⟨h1, hr.2⟩
    have h2 : μ * (d + 2) < N.delay j := N.lt_delay j
    have h3 : μ * t ∈ Ioc 0 μ := ⟨mul_pos hμ ht.1, mul_le_of_le_one_right hμ.le ht.2⟩
    have h4 : N.delay j - μ * t ∈ Ico (N.delay j - μ) (N.delay j) :=
      ⟨by linarith [h3.2], by linarith [h3.1]⟩
    refine .inl (.inr ⟨j, N.delay j - μ * t, ⟨by nlinarith [h3.2], h4.2⟩, ?_⟩)
    rw [(h.isGuide j).curve_eq_zero _ _ h4, N.line_eq_axis j hμ hB h4, sub_sub_cancel,
      mul_div_cancel_left₀ _ hμ.ne']

variable [CompactSpace M] {Λ : PathForm M →ₗ[ℝ] ℝ}

/-- **The current vanishes on the planes of the handles**, off the surface of the disc. -/
theorem vanishesOn_of_planes (hΛ : IsPositiveCurrent N.frame (fun s => (G s).field) Λ) (hμ : 0 < μ)
    (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hB : H.radius 1 < B) (hε : 0 < ε)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hG : IsSmoothFunctionFamily fun s => (G s).field) {W : Set M} (hW : IsOpen W)
    (hHW : ∀ j p, p 2 = 0 → ‖p‖ ≤ H.radius 1 → N.handle j p ∈ W)
    (hT : VanishesOn (fun s => (G s).field) Λ
      (univ ×ˢ W \ (N.surface q ξ ∪ N.planes (H.radius 1)))) :
    VanishesOn (fun s => (G s).field) Λ (univ ×ˢ W \ N.surface q ξ) := by
  refine N.vanishesOn_of_planes hΛ hG hμ (H.radius_pos zero_le_one) hB (fun j p hp1 hp => ⟨
    h.field_eq_of_plane hμ hd hB j hp (mem_closedBall_zero_iff.1 hp1), rfl, fun _ => rfl,
      .of_forall fun x s => h.dotProduct_self_le s x⟩) hW
        (fun j p hp1 hp => hHW j p hp (mem_closedBall_zero_iff.1 hp1)) (fun j p hp1 hp hp' => ?_)
          (fun j s r hr => h.axis_mem_surface hμ hd hB j s hr) hT
  exact h.eventually_exists_eq_axis hμ hℓ hd hB hε hF j hp (mem_closedBall_zero_iff.1 hp1) hp'

end IsGuided

end AlignedField

end SeibergWitten.HeegaardPlug
