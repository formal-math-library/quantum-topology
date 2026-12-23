/-
Sections of the spinor line bundle near the lines of a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedAxis
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RaySection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticArcs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticLocal
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionAlongArc

/-!
# Sections near the lines of a generator

The surface of a generator of a Heegaard diagram is the product of the line and some arcs, which
lead from zero to zero. Near these arcs the spinor line bundle has a section with simple zeros on
them. Near the zeros of the field it is the part `α` of a constant spinor.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.isFlatRay`: flat coordinates near the axes.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isSectionAt_start`: the section.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Ray

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- In the coordinates of a handle the field is flat near the ray. -/
theorem ExactField.IsScaled.isFlatRay {N : ExactField o} {w d : ℝ} {H : Handle w d} {σ μ B : ℝ}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (h : N.IsScaled H.toExactField σ μ B φ) {l δ : ℝ} (hl : l ≤ H.tubeLength) (hδ : δ ≤ H.tubeWidth)
    (hB : ∀ p ∈ rayDomain l δ, spacePoint p ∈ ball 0 B) :
    N.IsFlatRay σ μ l δ H.speed H.rate fun p => φ (spacePoint p) := by
  have h1 : rayDomain l δ ⊆ rayDomain H.tubeLength H.tubeWidth := union_subset_union_right _
    fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_le hl⟩, hp.2.1.trans_le hδ, hp.2.2.trans_le hδ⟩
  have h2 {p} (hp : p ∈ rayDomain l δ) : MDifferentiableAt (𝓡 3) (𝓡 3) φ (spacePoint p) :=
    (h.isSmoothChart.contMDiffOn.contMDiffAt
      (φ.open_source.mem_nhds (h.source_eq ▸ hB p hp))).mdifferentiableAt (by simp)
  refine ⟨h.isSmoothChart.contMDiffOn.comp (H.isFlatRay.contMDiffOn.mono h1)
    fun p hp => h.source_eq ▸ hB p hp, fun p hp v => ?_, fun p hp => ?_⟩
  · have h3 := (H.isFlatRay.contMDiffOn.contMDiffAt
      (isOpen_rayDomain.mem_nhds (h1 hp))).mdifferentiableAt (by simp)
    have h4 : mfderiv (𝓡 3) (𝓡 3) φ (spacePoint p)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) spacePoint p v) =
          N.vector ![μ * v.1.re, μ * v.1.im, μ * v.2] (φ (spacePoint p)) := by
      rw [H.isFlatRay.mfderiv_apply p (h1 hp)]
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [map_smul, h.mfderiv_frame _ (hB p hp), smul_smul]
      fin_cases k <;> simp [mul_comm]
    exact (congrArg (fun L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
      ((h2 hp).hasMFDerivAt.comp p h3.hasMFDerivAt).mfderiv).trans h4
  · rw [h.field_apply _ (hB p hp), H.isFlatRay.field_apply p (h1 hp), one_smul]

end Ray

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

namespace AlignedField

/-- The field of an aligned field is flat near the axes of the handles. -/
theorem exists_isFlatRay (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g) {l : ℝ}
    (hl0 : 0 < l) (hl : l ≤ H.tubeLength) (hB : H.radius 0 < B) : ∃ δ' > 0,
      N.IsFlatRay (zeroSign j) μ l δ' H.speed H.rate fun p => N.handle j (spacePoint p) := by
  have hlB : l < B := (hl.trans (H.tubeLength_le_core.trans (H.le_radius 0 le_rfl))).trans_lt hB
  have h1 : 1 < B := H.one_lt_tubeLength.trans_le
    (H.tubeLength_le_core.trans ((H.le_radius 0 le_rfl).trans hB.le))
  refine ⟨min H.tubeWidth ((B - l) / 2), lt_min H.tubeWidth_pos (by linarith),
    (N.isScaled j).isFlatRay hl (min_le_left _ _) fun p hp => ?_⟩
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by linarith), norm_spacePoint_sq]
  rcases hp with hp | ⟨hp1, hp2, hp3⟩
  · exact (show _ < (1 : ℝ) from hp).trans (by nlinarith)
  · have h2 := sq_lt_sq' (abs_lt.1 (hp2.trans_le (min_le_right _ _))).1
      (abs_lt.1 (hp2.trans_le (min_le_right _ _))).2
    have h3 := sq_lt_sq' (abs_lt.1 (hp3.trans_le (min_le_right _ _))).1
      (abs_lt.1 (hp3.trans_le (min_le_right _ _))).2
    rw [← normSq_eq_norm_sq, normSq_apply]
    nlinarith [hp1.1, hp1.2]

namespace IsGuided

variable {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
  (hG : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) (hB : H.radius 0 < B) {j : Fin g ⊕ Fin g}

include hG hμ hB

/-- A guided field does not move in the handles. -/
theorem eventually_field_eq_handle [T2Space M] {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ closedBall 0 (H.radius 0)) :
    ∀ᶠ y in 𝓝 (N.handle j p), ∀ s, (G s).field y = N.field y := by
  refine hG.eventually_field_eq hμ fun i p' hp' _ h1 => ?_
  obtain rfl | hij := eq_or_ne i j
  · exact N.line_notMem i p' hp' ⟨p, hp, h1.symm⟩
  · exact disjoint_left.1 (N.disjoint hij) (.inr ⟨p', hp', rfl⟩) (h1 ▸ .inl
      ((N.handle j).map_source ((N.isScaled j).source_eq ▸ closedBall_subset_ball hB hp)))

end IsGuided

namespace IsGuided

variable {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g} {G : ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K κ ℓ η q (fun _ => G) ξ V)
  (hμ : 0 < μ) {j : Fin g ⊕ Fin g} {n₀ : Fin 3 → ℝ} {w' : ℍ[ℝ]} (hw : w' ≠ 0)
  (hwn : imQ ![zeroSign j, 0, 0] * w' = -(w' * imQ n₀))

include hG hμ hw hwn

/-- At the zeros of the explicit section in a handle the field has the direction of the axis. -/
theorem field_apply_of_alphaPart_eq_zero [T2Space M] (hB : H.radius 0 < B)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedBall 0 (H.radius 0)) :
    let v := G.field (N.handle j p)
    alphaPart ((√(v ⬝ᵥ v))⁻¹ • v) n₀ w' = 0 →
      0 < H.field p 0 ∧ H.field p 1 = 0 ∧ H.field p 2 = 0 := by
  intro v h
  have hσ0 : zeroSign j ≠ 0 := by rcases zeroSign_eq j with h | h <;> norm_num [h]
  have h1 := (alphaPart_eq_zero_iff (by rcases zeroSign_eq j with h | h <;> simp [h]) hw hwn).1 h
  have h2 : v = zeroSign j • H.field p := ((hG.eventually_field_eq_handle hμ hB hp).self_of_nhds
    0).trans ((N.isScaled j).field_apply p (closedBall_subset_ball hB hp))
  have hc : 0 ≤ (√(v ⬝ᵥ v))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  generalize (√(v ⬝ᵥ v))⁻¹ = c at h1 hc
  have h3 : c * H.field p 0 = 1 := by
    refine mul_left_cancel₀ hσ0 ?_
    have h3 := congrFun h1 0
    simp only [h2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h3
    linarith
  have h4 (k : Fin 3) (hk : (![zeroSign j, 0, 0] : Fin 3 → ℝ) k = 0) : H.field p k = 0 := by
    have h4 := (congrFun h1 k).trans hk
    simpa [h2, left_ne_zero_of_mul_eq_one h3, hσ0] using h4
  exact ⟨pos_of_mul_pos_right (h3.symm ▸ one_pos) hc, h4 1 rfl, h4 2 rfl⟩

/-- **The zeros of the explicit section** in a handle are on the axis. -/
theorem eventually_eq_axis_of_alphaPart_eq_zero [T2Space M] (hB : H.radius 0 < B) {l : ℝ}
    (hl1 : 1 ≤ l) (hm : ∀ r < l, 0 < H.rate r) {δ₁ : ℝ}
    (hray : H.toExactField.IsFlatRay 1 1 l δ₁ H.speed H.rate spacePoint) {p : ℂ × ℝ}
    (hp : p ∈ rayDomain l δ₁) (hp' : spacePoint p ∈ ball 0 (H.radius 0)) :
    ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)),
      alphaPart ((√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y) n₀ w' = 0 →
        ∃ r ∈ Icc 0 (H.radius 0), N.handle j (spacePoint (r, 0)) = y := by
  have hσ := zeroSign_eq j
  have hpB := ball_subset_ball hB.le hp'
  have hps : spacePoint p ∈ (N.handle j).source := (N.isScaled j).source_eq ▸ hpB
  -- the coordinates of a point near the axis
  let f (z : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ := (⟨z 0, z 1⟩, z 2)
  have hf (z) : spacePoint (f z) = z := by
    ext i
    fin_cases i <;> simp [spacePoint, f]
  have hfp : f (spacePoint p) = p := by
    simp [spacePoint, f]
  have hfc : Continuous f := by
    refine .prodMk ?_ (by fun_prop)
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  have h1 := (N.handle j).continuousAt_symm ((N.handle j).map_source hps)
  rw [ContinuousAt, (N.handle j).left_inv hps] at h1
  filter_upwards [hG.eventually_field_eq_handle hμ hB (ball_subset_closedBall hp'),
    h1.eventually (isOpen_ball.mem_nhds hp'), (N.handle j).open_target.mem_nhds
      ((N.handle j).map_source hps), (hfc.continuousAt.tendsto.comp h1).eventually
        (isOpen_rayDomain.mem_nhds (hfp.symm ▸ hp))] with y h2 h3 h4 h5 h6
  set z := (N.handle j).symm y
  have hzy : N.handle j z = y := (N.handle j).right_inv h4
  have h7 : G.field y = zeroSign j • H.field (spacePoint (f z)) := by
    rw [h2 0, hf, ← (N.isScaled j).field_apply z (ball_subset_ball hB.le h3), hzy]
  have h8 : imQ ![1, 0, 0] * w' = -(w' * imQ (zeroSign j • n₀)) := by
    have h8 : (![zeroSign j, 0, 0] : Fin 3 → ℝ) = zeroSign j • ![1, 0, 0] := by simp
    have h9 (a : Fin 3 → ℝ) : imQ (zeroSign j • a) = zeroSign j • imQ a := map_smul imQCLM _ _
    rw [h8, h9, smul_mul_assoc] at hwn
    rw [h9, mul_smul_comm, ← smul_neg, ← hwn, smul_smul]
    rcases hσ with hσ | hσ <;> simp [hσ]
  have h9 : alphaPart ((√(H.field (spacePoint (f z)) ⬝ᵥ H.field (spacePoint (f z))))⁻¹ •
      H.field (spacePoint (f z))) (zeroSign j • n₀) w' = 0 := by
    rw [← h6, h7]
    rcases hσ with hσ | hσ
    · simp [hσ]
    · have h9 (a : Fin 3 → ℝ) : imQ (-a) = -imQ a := map_neg imQCLM _
      simp [hσ, alphaPart, h9]
  replace h5 : f z ∈ rayDomain l δ₁ := h5
  have h10 : (f z).1.re < l := by
    rcases h5 with h5 | h5
    · refine lt_of_lt_of_le ?_ hl1
      have h5 : ‖(f z).1‖ ^ 2 + (f z).2 ^ 2 < 1 := h5
      have h6 := (f z).1.re_le_norm
      nlinarith [norm_nonneg (f z).1, sq_nonneg (f z).2]
    · exact h5.1.2
  have hz : 0 ≤ (f z).1.re ∧ z = spacePoint (((f z).1.re : ℝ), 0) := by
    by_cases h0 : f z = 0
    · exact ⟨by simp [h0], (hf z).symm.trans (by simp [h0, Prod.zero_eq_mk])⟩
    · obtain ⟨h11, h12, h13⟩ := hray.mem_ray_of_alphaPart_eq_zero (.inl rfl) hw h8 h5 h0
        (hm _ h10) (H.isRayProfile.deriv_mem_Icc _).2
        (fun t ht => by
          have h11 := H.isRayProfile.pos (-t) (by linarith)
          rw [H.isRayProfile.odd] at h11
          linarith) h9
      refine ⟨h11.le, (hf z).symm.trans (congrArg spacePoint (Prod.ext (Complex.ext rfl ?_) h13))⟩
      simpa using h12
  refine ⟨(f z).1.re, ⟨hz.1, ?_⟩, by rw [← hz.2, hzy]⟩
  have h11 : ‖z‖ < H.radius 0 := mem_ball_zero_iff.1 h3
  exact ((le_abs_self _).trans (PiLp.norm_apply_le z 0)).trans h11.le

/-- **The explicit section** on the axis of a handle, where the field has length one. -/
theorem isSectionAt_axis [T2Space M] (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hB : H.radius 1 < B)
    (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) {r : ℝ}
    (hr : r ∈ Ioo 0 H.tubeLength) (hkm : ∀ᶠ t in 𝓝 r, H.speed t = 1 ∧ 0 < H.rate t)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hn : ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), direction N.isFrame u y = n₀) {J : Type*}
    {T' : J → LinearTube N.frame} :
    IsSectionAt N.isFrame u (fun y => (√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y) T' 0
      (univ ×ˢ {y | (0, y) ∈ N.surface q ξ})
      (fun _ y => alphaPart ((√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y)
        (direction N.isFrame u y) w')
      (0, N.handle j (spacePoint (r, 0))) := by
  have hB0 : H.radius 0 < B := (H.strictMono_radius zero_lt_one).trans hB
  have hR := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
  obtain ⟨δ', hδ', hf⟩ := N.exists_isFlatRay j (hr.1.trans hr.2) le_rfl hB0
  have h1 : ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), G.field y = N.field y :=
    (hG.eventually_field_eq_axis hμ hB0 j ⟨hr.1.le, hr.2.le.trans hR⟩).mono fun y hy => hy 0
  have h2 := hf.isSectionAt (zeroSign_eq j) hw hwn hr hδ' hμ H.isRayProfile.contDiff_rate hkm hn
    (Γ := {y | (0, y) ∈ N.surface q ξ}) (T := T') ?_
  · refine (h2.congr_field ?_).congr ?_
    · filter_upwards [(continuous_snd.tendsto ((0 : ℝ), _)).eventually h1] with q hq
      exact ⟨by rw [hq], Iff.rfl⟩
    · filter_upwards [(continuous_snd.tendsto ((0 : ℝ), _)).eventually h1] with q hq
      rw [hq]
  · have h3 := hG.eventually_mem_surface_iff_axis hμ hℓ hd hB hε hF j 0 ⟨hr.1, hr.2.le.trans hR⟩
      (ρ := min (min r (H.tubeLength - r)) (H.radius 1 - H.radius 0))
      (lt_min (lt_min hr.1 (sub_pos.2 hr.2)) (sub_pos.2 (H.strictMono_radius zero_lt_one)))
      ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _)
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually h3] with y hy
    refine ⟨fun h4 => ?_, fun ⟨t, ht, h4⟩ => .inr ⟨j, t, ⟨ht.1.le, ht.2.le.trans hR⟩, h4.symm⟩⟩
    obtain ⟨t, ht, h5⟩ := hy.1 h4
    have h6 := abs_lt.1 (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have h7 := abs_lt.1 (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    exact ⟨t, ⟨by linarith, by linarith⟩, h5.symm⟩

end IsGuided

/-- The lines of a generator are a closed set. -/
theorem IsGuided.isClosed_slice [T2Space M] (hD : IsPlugDiagram a b c T)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hμ : 0 < μ)
    (hε : ε ∈ Ioo 0 (1 / 4)) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B)
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {K κ ℓ η : ℝ}
    (hℓ : 0 < ℓ) {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K κ ℓ η (fun _ => x) G ξ V) :
    IsClosed {y | (0, y) ∈ N.surface (fun _ => x) ξ} := by
  have hR := H.radius_pos le_rfl
  have hR0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  obtain ⟨m, γ, hγ, -, hZ, -⟩ := hG.exists_arcs hD hF hμ hε hd hx hℓ hB
    ⟨half_pos hR, half_lt_self hR⟩
  rw [hZ]
  refine (isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image_of_continuousOn (hγ i).continuousOn).isClosed).union
      (isClosed_iUnion_of_finite fun j => (isCompact_Icc.image_of_continuousOn fun r hr =>
        (N.continuousAt_axis j (abs_lt.2 ⟨?_, ?_⟩)).continuousWithinAt).isClosed) <;>
  linarith [hr.1, hr.2]

/-- **A section near the lines of a generator** with simple zeros on them, which is explicit near
the axes of the handles, and a constant spinor that belongs to the spinor line bundle nowhere on the
lines. -/
theorem IsGuided.exists_isSectionAt_start [T2Space M] [CompactSpace M] (hD : IsPlugDiagram a b c T)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hμ : 0 < μ)
    (hε : ε ∈ Ioo 0 (1 / 4)) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B)
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {K κ ℓ η : ℝ}
    (hℓ : 0 < ℓ) {G : ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (hG : N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G) ξ V)
    (hξ : ∀ j s, ∀ t ∈ Ico 0 (N.delay j), ξ j (s, t) = ξ j (0, t))
    (hS : IsMovingCurve (fun _ => G) N.offAxes (N.surface (fun _ => x) ξ)) {r₀ r₁ r₂ : ℝ}
    (hr₀ : 0 < r₀) (hr₂ : r₂ ∈ Ioo r₀ r₁) (hr₁ : r₁ ≤ H.tubeLength)
    (hk : ∀ r > r₀, H.speed r = 1) (hm : ∀ r < r₁, 0 < H.rate r)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hn1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    {n₀ : Fin g ⊕ Fin g → Fin 3 → ℝ} (hn₀ : ∀ j, ∀ r ∈ Icc 0 r₂,
      ∀ᶠ y in 𝓝 (N.handle j (spacePoint ((r : ℝ), 0))), direction N.isFrame u y = n₀ j)
    {J : Type*} [Finite J] {T' : J → LinearTube N.frame} :
    let v (y : M) : Fin 3 → ℝ := (√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y
    let Z : Set M := {y | (0, y) ∈ N.surface (fun _ => x) ξ}
    ∃ (s : M → ℍ[ℝ]) (p : ℍ[ℝ]) (w' : Fin g ⊕ Fin g → ℍ[ℝ]),
      (∀ j, w' j ≠ 0 ∧ imQ ![zeroSign j, 0, 0] * w' j = -(w' j * imQ (n₀ j)) ∧ 0 < ⟪p, w' j⟫) ∧
      (∀ y ∈ Z, G.field y ≠ 0 →
        s y = 0 ∧ imQ (v y) * p ≠ p * imQ (direction N.isFrame u y)) ∧
      (∀ j, ∀ r ∈ Icc 0 r₂, ∀ᶠ y in 𝓝 (N.handle j (spacePoint ((r : ℝ), 0))),
        s y = alphaPart (v y) (n₀ j) (w' j)) ∧
      ∀ y ∈ Z, (∀ j, ∀ r ∈ Icc 0 r₀, N.handle j (spacePoint ((r : ℝ), 0)) ≠ y) →
        IsSectionAt N.isFrame u v T' 0 (univ ×ˢ Z) (fun _ => s) (0, y) := by
  intro v Z
  have hR := H.strictMono_radius
  have hR1 : H.radius 1 < B := by
    linarith [hR.monotone (show (1 : ℝ) ≤ d + 1 by linarith)]
  have hR0 : H.radius 0 < B := (hR zero_lt_one).trans hR1
  have hlR := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
  have hr₂0 : 0 < r₂ := hr₀.trans hr₂.1
  have hr₂R : r₂ < H.radius 0 := (hr₂.2.trans_le hr₁).trans_le hlR
  have hε' : ε ∈ Ioo 0 (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  obtain ⟨m, γ, hγ, hγi, hZ, hγr, hγγ⟩ :=
    hG.exists_arcs hD hF hμ hε hd hx hℓ hB ⟨hr₂0, hr₂R⟩
  let ray (j : Fin g ⊕ Fin g) (r : ℝ) : M := N.handle j (spacePoint (r, 0))
  have hr00 : spacePoint (((0 : ℝ) : ℂ), 0) = 0 := by
    ext k
    fin_cases k <;> simp [spacePoint]
  have hrB {r : ℝ} (hr : r ∈ Icc 0 r₂) : |r| < B :=
    abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hσ (j : Fin g ⊕ Fin g) :
      (![zeroSign j, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![zeroSign j, 0, 0] = 1 := by
    rcases zeroSign_eq j with h | h <;> simp [h]
  -- the direction of the field
  have hv (y : M) (hy : G.field y ≠ 0) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v y ∧ v y ⬝ᵥ v y = 1 := (G.contMDiffAt_unit hy).2
  have hGr (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r ∈ Icc 0 r₂) :
      G.field (ray j r) = H.speed r • ![zeroSign j, 0, 0] := by
    have h1 : ((r : ℂ), (0 : ℝ)) ∈ rayDomain H.tubeLength H.tubeWidth := by
      rcases hr.1.eq_or_lt with h | h
      · exact .inl (by simp [← h])
      · exact .inr (by simpa [H.tubeWidth_pos] using ⟨h, (hr.2.trans_lt hr₂.2).trans_le hr₁⟩)
    rw [(hG.eventually_field_eq_axis hμ hR0 j ⟨hr.1, hr.2.trans hr₂R.le⟩).self_of_nhds 0,
      (N.isScaled j).field_apply _ ((N.isScaled j).source_eq ▸ N.axis_mem_source j (hrB hr)),
      H.isFlatRay.field_apply _ h1]
    simp [mul_comm]
  have hvr (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r ∈ Ioc 0 r₂) : v (ray j r) = ![zeroSign j, 0, 0] := by
    have h1 := H.isRayProfile.pos r hr.1
    simp only [v]
    rw [hGr j ⟨hr.1.le, hr.2⟩, smul_dotProduct, dotProduct_smul, hσ, smul_eq_mul, smul_eq_mul,
      mul_one, Real.sqrt_mul_self h1.le, inv_smul_smul₀ h1.ne']
  have hγ0 (i : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin g ⊕ Fin g) :
      N.handle j 0 ≠ γ i t := fun h =>
    hr₂0.ne (hγr i t ht j 0 ⟨le_rfl, hr₂0.le⟩ (h.symm.trans (congrArg _ hr00.symm))).1
  have hG0 (i : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : G.field (γ i t) ≠ 0 := fun h =>
    let ⟨j, hj⟩ := hG.exists_handle_eq ((H.le_radius 0 le_rfl).trans_lt hR0) 0 h
    hγ0 i ht j hj
  have hn₀1 (j : Fin g ⊕ Fin g) : n₀ j ⬝ᵥ n₀ j = 1 := by
    rw [← (hn₀ j 0 ⟨le_rfl, hr₂0.le⟩).self_of_nhds]
    exact hn1 _
  -- the constant spinor
  obtain ⟨p, hp⟩ := exists_forall_imQ_mul_ne (J := Fin m ⊕ (Fin g ⊕ Fin g))
    (a := Sum.elim (fun i t => v (γ i t)) fun j _ => ![zeroSign j, 0, 0])
    (b := Sum.elim (fun i t => direction N.isFrame u (γ i t)) fun j _ => n₀ j)
    (by
      rintro (i | j)
      · intro t ht
        exact (((hv _ (hG0 i ht)).1.of_le (by simp)).comp_contMDiffWithinAt t
          (hγ i t ht)).contDiffWithinAt
      · exact contDiffOn_const)
    (by
      rintro (i | j)
      · intro t ht
        exact ((hn.contMDiffAt.of_le (by simp)).comp_contMDiffWithinAt t
          (hγ i t ht)).contDiffWithinAt
      · exact contDiffOn_const)
    (by
      rintro (i | j) t ht
      exacts [(hv _ (hG0 i ht)).2, hσ j])
    (by
      rintro (i | j) t ht
      exacts [hn1 _, hn₀1 j])
  let w' (j : Fin g ⊕ Fin g) : ℍ[ℝ] := betaPart ![zeroSign j, 0, 0] (n₀ j) p
  have hw' (j : Fin g ⊕ Fin g) : w' j ≠ 0 := fun h => by
    have h1 := alphaPart_add_betaPart ![zeroSign j, 0, 0] (n₀ j) p
    rw [show betaPart ![zeroSign j, 0, 0] (n₀ j) p = 0 from h, add_zero] at h1
    refine hp (.inr j) 0 (by simp) ?_
    have h2 := imQ_mul_alphaPart (φ := p) (hσ j) (hn₀1 j)
    rwa [h1] at h2
  have hwn (j : Fin g ⊕ Fin g) : imQ ![zeroSign j, 0, 0] * w' j = -(w' j * imQ (n₀ j)) :=
    imQ_mul_betaPart (hσ j) (hn₀1 j)
  -- the explicit sections
  have hs (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r ∈ Ioc r₀ r₂) :
      IsSectionAt N.isFrame u v T' 0 (univ ×ˢ Z) (fun _ y => alphaPart (v y) (n₀ j) (w' j))
        (0, ray j r) := by
    have h1 := hn₀ j r ⟨(hr₀.trans hr.1).le, hr.2⟩
    refine (hG.isSectionAt_axis hμ (hw' j) (hwn j) hℓ hd hR1 hε' (fun y hy hy' => (hF y hy hy').1)
      ⟨hr₀.trans hr.1, (hr.2.trans_lt hr₂.2).trans_le hr₁⟩ ?_ h1).congr ?_
    · filter_upwards [isOpen_Ioo.mem_nhds ⟨hr.1, hr.2.trans_lt hr₂.2⟩] with t ht using
        ⟨hk t ht.1, hm t ht.2⟩
    · filter_upwards [(continuous_snd.tendsto ((0 : ℝ), _)).eventually h1] with q hq
      rw [hq]
  obtain ⟨s, hsγ, hsr⟩ := exists_isSectionAt_of_arcs hn hn1 (fun i => (hγ i).continuousOn) hγi hγγ
    (fun i t ht => (G.contMDiff.continuous.continuousAt.eventually_ne (hG0 i ht)).mono hv)
    (fun i t ht => hG.exists_isSectionAt hξ hμ hℓ hd hR1 hε' (fun y hy hy' => (hF y hy hy').1) hS hn
      hn1 (T' := T') (hZ.ge (.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))) (hγ0 i ht))
    (K := fun j => ray j '' Icc 0 r₂) (fun j => isCompact_Icc.image_of_continuousOn fun r hr =>
      (N.continuousAt_axis j (hrB hr)).continuousWithinAt) (fun i j hij => (N.disjoint hij).mono
        (by
          rintro _ ⟨r, hr, rfl⟩
          exact .inl ((N.handle i).map_source (N.axis_mem_source i (hrB hr))))
        (by
          rintro _ ⟨r, hr, rfl⟩
          exact .inl ((N.handle j).map_source (N.axis_mem_source j (hrB hr)))))
    (σ := fun j y => alphaPart (v y) (n₀ j) (w' j)) (by
      rintro i t ht j ⟨r, hr, h⟩
      obtain ⟨rfl, h1⟩ := hγr i t ht j r hr h.symm
      exact ⟨h1, h ▸ hs j ⟨hr₂.1, le_rfl⟩⟩)
  refine ⟨s, p, w', fun j => ⟨hw' j, hwn j, ?_⟩, fun y hy hy0 => ?_, fun j r hr =>
    hsr j _ ⟨r, hr, rfl⟩, fun y hy hyr => ?_⟩
  · have h1 : ⟪p, w' j⟫ = ‖w' j‖ ^ 2 := by
      conv_lhs => rw [← alphaPart_add_betaPart ![zeroSign j, 0, 0] (n₀ j) p]
      rw [inner_add_left, inner_alphaPart_betaPart (hσ j) (hn₀1 j), zero_add,
        real_inner_self_eq_norm_sq]
    rw [h1]
    exact pow_pos (norm_pos_iff.2 (hw' j)) 2
  · obtain h1 | h1 := hZ.le hy
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h1
      exact ⟨(hsγ i t ht).eventually_eq_zero_iff.self_of_nhds.2 (.inl ⟨trivial, hy⟩),
        hp (.inl i) t ht⟩
    · obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 h1
      have hr0 : 0 < r := lt_of_le_of_ne hr.1 fun h => hy0 <| by
        have h2 := H.isRayProfile.odd 0
        rw [neg_zero] at h2
        refine (hGr j hr).trans ?_
        rw [← h, show H.speed 0 = 0 by linarith, zero_smul]
      have h2 : imQ ![zeroSign j, 0, 0] * p ≠ p * imQ (n₀ j) := hp (.inr j) 0 (by simp)
      have h3 := hvr j ⟨hr0, hr.2⟩
      refine ⟨(hsr j _ ⟨r, hr, rfl⟩).self_of_nhds.trans ?_, ?_⟩
      · change alphaPart (v (ray j r)) (n₀ j) (w' j) = 0
        rw [h3, alphaPart, hwn j, neg_mul, mul_assoc, imQ_mul_self_of_dotProduct_self (hn₀1 j),
          mul_neg_one, neg_neg, sub_self, smul_zero]
      · rw [← h3, ← (hn₀ j r hr).self_of_nhds] at h2
        exact h2
  · obtain h1 | h1 := hZ.le hy
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h1
      exact hsγ i t ht
    · obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 h1
      have hr0 : r₀ < r := not_le.1 fun h => hyr j r ⟨hr.1, h⟩ rfl
      exact (hs j ⟨hr0, hr.2⟩).congr
        ((continuous_snd.tendsto ((0 : ℝ), ray j r)).eventually (hsr j _ ⟨r, hr, rfl⟩))

end AlignedField

end SeibergWitten.HeegaardPlug
