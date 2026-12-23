/-
Flow lines near rigid currents.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.Nearby.GraphCurveEnds
import Canon.Lemmas.EmbeddedContact.Nearby.NearCurve
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.SeibergWitten.LargeField.WindingFormExists
import Canon.Lemmas.SeibergWitten.VortexEnd.LateSection
import Canon.Lemmas.SeibergWitten.VortexSurface.LineDrop
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.GeneratorLines
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.LineLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexEnd.LateSection.EventuallyLe

/-!
# Flow lines near rigid currents

Near approximate trajectories whose spinors are small only along a rigid current there are flow
lines, for large perturbations. Their zeros converge to the current, and their flow is one.

## Main results

* `SeibergWitten.VortexSurface.IsFlatPath.isBrokenLimit_of_near`: flow lines whose zeros are near a
  current converge to it.
* `SeibergWitten.VortexSurface.IsFlatPath.exists_isCurrentLine_of_isApproximateLine`: the flow
  lines.
-/

open EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}
  (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
  (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁)
  (hc : IsZeroEnergy P α' v c) (hx : IsVortexFamily P α' v c T g x k)

include hα hn hP hL hc hx

variable {p m : GeneratorBelow α Γ L} {d : FarFloer.Taubes.OrientationData α J}
  {E : TangentBundle (𝓡 3) Y → Y} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ}
  (C : RigidCurrent d α' (leftMul (P.isLocalFrameOn 0) v) E T B η l p.1.1 m.1.1) (hpm : p ≠ m)
  {ν : ι → ℝ} {a : (i : ι) → Fin (m.1.1 (T i).orbit) → ℂ → ℂ}
  {a' : (i : ι) → Fin (p.1.1 (T i).orbit) → ℂ → ℂ} {s s' : Y → ℍ[ℝ]} {σ : ℝ → Y → ℍ[ℝ]}
  (hσ : VortexEnd.IsCurrentSection (P.isLocalFrameOn 0) (P.datum 0).field v T
    (fun i => C.rest (T i).orbit) (fun i => m.1.1 (T i).orbit) (fun i => p.1.1 (T i).orbit) ν
    C.graphCurve.image a a' s s' σ)

include hpm hσ

/-- **Flow lines near a current** converge to it. -/
theorem IsFlatPath.isBrokenLimit_of_near {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {y : ℕ → ℝ → MonopoleFloer.Field Y} {f : ℕ → ℤ} {c : ℕ → (ℂ → ℝ × Y) → ℤ}
    {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hf : ∀ n, 0 ≤ f n) (hy : ∀ n, IsLineBetween P (r n) (x (r n) m) (x (r n) p) (f n) (y n)) :
    let z (n : ℕ) (t : ℝ) : MonopoleFloer.Field Y := ((y n t).1, (√(r n))⁻¹ • (y n t).2)
    let Z (n : ℕ) : Set (ℝ × Y) := smallSet (P.isLocalFrameOn 0) (P.datum 0).field v (z n)
    (∀ n, IsWindingForm (P.isLocalFrameOn 0) (P.datum 0).field v (z n) (τ n) ∧
      IsDiscCount (Z n) (c n) ∧ IsCountingForm (Z n) (c n) (τ n)) →
    (∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ q ∈ Z n, ‖σ q.1 q.2‖ < η) →
    IsBrokenLimit α' (leftMul (P.isLocalFrameOn 0) v) Z c (k := 1) (fun _ _ => 0)
      (fun _ => C.toCurrent) ![m.1.1, p.1.1] := by
  intro z Z hτ hZ
  have hR := hP.isReebFrame
  have hα' := hR.isContactForm
  have hX := isTamedStructure_leftMul hR
  obtain ⟨P', N', hPN, hp, hm⟩ := C.exists_hasEnds_graphCurve hα' hX
  have hlt : EmbeddedContact.action α' N' < EmbeddedContact.action α' P' := by
    have h1 := C.isTamedCurve.action_le_of_hasEnds hα' hX hPN
    refine h1.1.lt_of_ne fun h2 => hpm ?_
    obtain ⟨O, hO, h3⟩ := h1.2 h2
    obtain ⟨rfl, rfl⟩ := hPN.unique (C.isTamedCurve.hasEnds_of_image_eq hα' hX hO h3)
    exact Subtype.ext (Subtype.ext (hp.trans hm.symm))
  have hq : Manifold3.IsOrbitSet α' C.rest := fun S hS =>
    C.hasTamedIndex.isTamedCurrent.isOrbitSet.2 S <| by
      rw [Finsupp.mem_support_iff] at hS ⊢
      rw [hm, Finsupp.add_apply]
      omega
  obtain ⟨D, hD⟩ := hP.exists_functional_le hα hn hx
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hr.eventually hD)
  have h1 := isBrokenLimit_of_forall_near hα' hX (P.isLocalFrameOn 0) C.isTamedCurve hPN hlt hq
    (fun n => (hτ n).2.1) (fun φ hφ => ?_) (fun q hq₁ hq₂ => ?_) fun q hq₁ => ?_
  · rwa [← hm, ← hp] at h1
  · have hφ' : StrictMono fun n => φ (n + N₀) := fun _ _ h => hφ (by omega)
    obtain ⟨ψ, K, a, 𝒞, q, hψ, hq₀, hq₁, h1⟩ := hP.exists_isBrokenLimit hα hL hc hx
      (hr.comp hφ'.tendsto_atTop) (fun n => ⟨_, hy (φ (n + N₀))⟩)
      (fun n => hN₀ _ ((Nat.le_add_left _ _).trans (hφ.id_le _)) p m _ (hf _) _ (hy _)) fun n =>
        hτ (φ (n + N₀))
    exact ⟨fun n => ψ n + N₀, K, a, 𝒞, q, fun _ _ h => by simpa using hψ h, hq₀.trans hm,
      hq₁.trans hp, h1⟩
  · have h2 := hσ.isSectionAt q
    have h3 : σ q.1 q.2 ≠ 0 := fun h => by
      rcases h2.eventually_eq_zero_iff.self_of_nhds.1 h with h | ⟨i, t, hi, h⟩
      · exact hq₁ h
      · exact hq₂ _ (Finsupp.mem_support_iff.2 hi) ⟨(t, 0), rfl, h.symm⟩
    have h4 := h2.eventually_contMDiffAt.self_of_nhds.continuousAt.norm
    refine ⟨_, h4.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 h3))), ?_⟩
    filter_upwards [hZ _ (half_pos (norm_pos_iff.2 h3))] with n h5 y hy hyZ
    exact (h5 y hyZ).not_gt hy
  · obtain ⟨W, hW, S, δ, hδ, h2⟩ := hσ.exists_le_norm (y₀ := q) fun i t hi h => by
      refine hq₁ (T i).orbit (Finsupp.mem_support_iff.2 ?_) ⟨(t, 0), rfl, h.symm⟩
      have h2 := DFunLike.congr_fun hp (T i).orbit
      have h3 := DFunLike.congr_fun hm (T i).orbit
      rw [Finsupp.add_apply] at h2 h3
      rw [Finsupp.add_apply, Finsupp.add_apply]
      omega
    refine ⟨W, hW, S, ?_⟩
    filter_upwards [hZ δ hδ] with n h3 y hy t ht h4
    exact (h3 _ h4).not_ge (h2 y hy t ht)

/-- **Flow lines near approximate trajectories** that vanish only near the current converge to it,
and their flow is one. -/
theorem IsFlatPath.exists_isCurrentLine_of_isApproximateLine (hJ : IsCompatibleStructure α J)
    [MeasurableSpace Y] [BorelSpace Y] :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ (τ : ℝ) (A φ : ℝ → ℝ → Y → ℍ[ℝ]) (n : ℝ → ℝ → Y → Fin 3 → ℝ), 0 < τ →
      N * τ ≤ 1 / 4 →
      let he := P.isLocalFrameOn 0
      let u := (P.datum 0).field
      (∀ᶠ ρ in atTop, IsApproximateLine he u (fun _ => v) (n ρ) τ ρ (fun _ y => ρ ^ 2 • v y) (A ρ)
        (φ ρ)) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ ρ in atTop, (∀ q ∈ ({(-1, fun i => m.1.1 (T i).orbit),
          (1, fun i => p.1.1 (T i).orbit)} : Set (ℝ × (ι → ℕ))), HasVortices T g q.2 δ ρ fun y =>
            ρ⁻¹ • alphaPart (v y) (direction he u y) (φ ρ (q.1 * ρ ^ τ) y)) ∧
        ∀ t y, δ ≤ ‖σ t y‖ → 1 - δ ≤ ‖ρ⁻¹ • alphaPart (v y) (direction he u y) (φ ρ t y)‖) →
      ∃ z : ℝ → ℝ → MonopoleFloer.Field Y, IsCurrentLine P α' v x p m C.toCurrent z ∧
        ∀ᶠ ρ in atTop, ∃ V, IsNearbyLine he u (fun _ => v) (n ρ) (N * τ) ρ (fun _ _ => 1)
          (fun _ y => ρ ^ 2 • v y) (A ρ) (φ ρ) V (z (ρ ^ 2)) := by
  obtain ⟨N, hN, h1⟩ := hx.exists_isLineBetween hα hn hP hL hc
  refine ⟨N, hN, fun τ A φ n hτ hNτ => ?_⟩
  intro he u hA hv
  have hR := hP.isReebFrame
  have hu0 : ∀ y, u y ≠ 0 := (P.datum 0).field_ne_zero
  have hdir := contMDiff_direction he u (P.datum 0).contMDiff_field hu0
  obtain ⟨z, hz⟩ := (h1 τ p m A φ n hpm hτ (hNτ.trans (by norm_num)) hA fun δ hδ =>
    (hv δ hδ).mono fun ρ h => h.1).choice
  have hz' : ∀ᶠ r in atTop, ∃ (V : ℝ → Y → SpinorPair) (f : ℤ),
      IsNearbyLine he u (fun _ => v) (n √r) (N * τ) √r (fun _ _ => 1) (fun _ y => r • v y)
        (A √r) (φ √r) V (z √r) ∧ 0 < f ∧ IsLineBetween P r (x r m) (x r p) f (z √r) ∧
      IsRegularWithin (P.datum r).isLocalFrameOn (P.datum r).field (P.datum r).perturbation univ
        fun t => blowUp (P.datum r).frame (z √r t) := by
    filter_upwards [Real.tendsto_sqrt_atTop.eventually hz, eventually_ge_atTop 0] with r h2 h3
    rwa [Real.sq_sqrt h3] at h2
  -- small points are near the current
  have hnear (η : ℝ) (hη : 0 < η) : ∀ᶠ r in atTop, ∀ q ∈ smallSet he u v fun t =>
      ((z √r t).1, (√r)⁻¹ • (z √r t).2), ‖σ q.1 q.2‖ < η := by
    have h2 : √(3 / 4 : ℝ) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      norm_num
    obtain ⟨δ, hδ, hδη, hδ1⟩ : ∃ δ > 0, δ ≤ η ∧ √(3 / 4 : ℝ) + δ < 1 - δ :=
      ⟨min η ((1 - √(3 / 4)) / 3), lt_min hη (div_pos (sub_pos.2 h2) zero_lt_three), min_le_left _
          _, by
        linarith [min_le_right η ((1 - √(3 / 4)) / 3)]⟩
    have h3 : Tendsto (fun ρ : ℝ => ρ ^ (N * τ - 1 / 2)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (y := 1 / 2 - N * τ) (sub_pos.2 (hNτ.trans_lt (by norm_num)))
      rwa [neg_sub] at this
    filter_upwards [hz', Real.tendsto_sqrt_atTop.eventually (((hv δ hδ).and
      (h3.eventually (gt_mem_nhds hδ))).and (eventually_gt_atTop 0))] with r
      ⟨V, f, h4, _⟩ ⟨⟨h5, h6⟩, h7⟩ q hq
    by_contra! h8
    linarith [h4.norm_le_of_mem_smallSet hu0 hR.dotProduct_self h7 hq,
      h5.2 q.1 q.2 (hδη.trans h8)]
  -- the two-forms of the zeros
  have hform {r : ℝ} {f : ℤ} {y : ℝ → MonopoleFloer.Field Y}
      (hy : IsLineBetween P r (x r m) (x r p) f y) :
      let y' (t : ℝ) : MonopoleFloer.Field Y := ((y t).1, (√r)⁻¹ • (y t).2)
      ∃ (c : (ℂ → ℝ × Y) → ℤ) (τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ),
        IsWindingForm he u v y' τ ∧ IsDiscCount (smallSet he u v y') c ∧
          IsCountingForm (smallSet he u v y') c τ := by
    intro y'
    obtain ⟨g, hg, h2, -⟩ := hy
    have h3 : MonopoleFloer.IsSmoothFamily y' :=
      ⟨h2.smooth.1, (contDiff_const_smul (√r)⁻¹).contMDiff.comp h2.smooth.2⟩
    obtain ⟨τ, h4⟩ := exists_isWindingForm hdir (fun y => dotProduct_direction_self he u (hu0 y))
      hR.contMDiff h3
    obtain ⟨c, h5, h6, -⟩ := h4.exists_isDiscCount hdir
      (fun y => dotProduct_direction_self he u (hu0 y)) hR.contMDiff hR.dotProduct_self h3
    exact ⟨c, τ, h4, h5, h6⟩
  -- the flow is one
  have hone : ∀ᶠ r in atTop, IsLineBetween P r (x r m) (x r p) 1 (z √r) := by
    obtain ⟨D, hD⟩ := hP.exists_functional_le hα hn hx
    by_contra h2
    obtain ⟨r, hr, h2⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 h2).and_eventually (hz'.and hD))
    choose h2 h3 using h2
    choose h3 h4 using h3
    choose V f h3 h5 h6 _ using h3
    choose c τ' h7 using fun n => hform (h6 n)
    have h8 := hP.isBrokenLimit_of_near hα hn hL hc hx C hpm hσ hr (fun n => (h5 n).le) h6 h7
      fun η hη => hr.eventually (hnear η hη)
    obtain ⟨n, h9⟩ := (hP.eventually_flow_eq_sum hα hJ hL hc hx (I := fun _ => 1) hr h6
      (fun n => ⟨(h7 n).1, (h7 n).2.2⟩) h8 rfl rfl fun i => by
        fin_cases i
        exact C.hasTamedIndex).exists
    exact h2 n (by simpa [h9] using h6 n)
  refine ⟨fun r => z √r, ⟨(hone.and hz').mono fun r ⟨h2, V, f, h3⟩ => ⟨h2, h3.2.2.2⟩,
    fun r hr h2 => ?_⟩, ?_⟩
  · choose c τ' h3 using fun n => hform (h2 n)
    exact ⟨c, τ', fun _ => 0, h3, hP.isBrokenLimit_of_near hα hn hL hc hx C hpm hσ hr
      (fun _ => zero_le_one) h2 h3 fun η hη => hr.eventually (hnear η hη)⟩
  · filter_upwards [hz, eventually_ge_atTop 0] with ρ ⟨V, f, h2, _⟩ h3
    exact ⟨V, by rwa [Real.sqrt_sq h3]⟩

end SeibergWitten.VortexSurface
