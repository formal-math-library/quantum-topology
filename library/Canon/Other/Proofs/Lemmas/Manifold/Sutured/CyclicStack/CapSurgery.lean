import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.DiscBand

/-!
# Surgery of a level along a piece of another

Let `D` be a piece of the level `G = 0` on which `H` is not negative, bounded by curves on
`H = 0`. In a band about `D` the function `H` is made constant along the orbits and then lowered
in the middle to a negative value. The new zero set misses `G = 0` there: the old collar about
the curves is replaced by two copies of `D`.

## Main definitions

* `Canon.Sutured.CapSurgery`: the new function, with the old collar and the two caps.

## Main results

* `Canon.Sutured.nonempty_capSurgery`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A smooth function on an open set that vanishes off a closed part of it extends by zero. -/
theorem contMDiff_indicator_of_subset {B S : Set N} {f : N → ℝ} (hB : IsOpen B) (hS : IsClosed S)
    (hSB : S ⊆ B) (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f B) (h0 : ∀ x ∈ B, x ∉ S → f x = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (B.indicator f) := fun x => by
  by_cases hx : x ∈ B
  · exact (hf.contMDiffAt (hB.mem_nhds hx)).congr_of_eventuallyEq
      (eventually_of_mem (hB.mem_nhds hx) fun y hy => indicator_of_mem hy f)
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (eventually_of_mem (hS.isOpen_compl.mem_nhds fun h => hx (hSB h)) fun y hy => ?_)
    by_cases hyB : y ∈ B
    · exact (indicator_of_mem hyB f).trans (h0 y hyB hy)
    · exact indicator_of_notMem hyB f

/-- The data of the surgery of `H = 0` along the piece `D` of `G = 0` in `U`: a function equal to
`H` off a compact part of `U`, and a zone in which the collar about the curves has been replaced
by the two caps. -/
structure CapSurgery (U : Set N) (G H : N → ℝ) (D : Set N) (c : ℝ) where
  /-- The new function. -/
  newFun : N → ℝ
  /-- A compact set off which nothing changes. -/
  support : Set N
  /-- An open set in which the collar and the caps lie. -/
  zone : Set N
  /-- The half height of the collar. -/
  width : ℝ
  width_pos : 0 < width
  isOpen_zone : IsOpen zone
  zone_subset : zone ⊆ U
  isCompact_support : IsCompact support
  support_subset : support ⊆ U
  eqOn : EqOn newFun H supportᶜ
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ newFun
  mapsTo : ∀ J : Set ℝ, Convex ℝ J → -c ∈ J → MapsTo H U J → MapsTo newFun U J
  regular : ∀ x ∈ U, newFun x = 0 → (H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0) →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) newFun x ≠ 0
  ne_zero : ∀ x ∈ U, G x = 0 → newFun x ≠ 0
  eq_zero_iff : ∀ x, ¬ (x ∈ zone ∧ |G x| < width) → (newFun x = 0 ↔ H x = 0)
  transverse : ∀ x ∈ zone, |G x| = width → (H x = 0 ∨ newFun x = 0) →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y ^ 2 - width ^ 2, H y)) x) ∧
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y ^ 2 - width ^ 2, newFun y)) x)
  isCompact_collar : IsCompact {x | x ∈ zone ∧ H x = 0 ∧ |G x| ≤ width}
  isCompact_caps : IsCompact {x | x ∈ zone ∧ newFun x = 0 ∧ |G x| ≤ width}
  hasEulerChar_collar : ∀ a a' : ℝ, -width ≤ a → a ≤ a' → a' ≤ width →
    HasEulerChar ↥{x | x ∈ zone ∧ H x = 0 ∧ G x ∈ Icc a a'} 0
  isPreconnected_collar : IsPreconnected (D ∩ {x | H x = 0}) →
    IsPreconnected {x | x ∈ zone ∧ H x = 0 ∧ |G x| ≤ width ∧ 0 ≤ G x}
  capPlus : Nonempty (↥{x | x ∈ zone ∧ newFun x = 0 ∧ |G x| ≤ width ∧ 0 < G x} ≃ₜ D)
  capMinus : Nonempty (↥{x | x ∈ zone ∧ newFun x = 0 ∧ |G x| ≤ width ∧ G x < 0} ≃ₜ D)

namespace DiscBand

variable {U : Set N} {G H : N → ℝ} {D : Set N} (b : DiscBand U G H D)

/-- The foot of a point of the band. -/
def foot (z : N) : N := levelFoot b.flow G z

theorem contMDiff_foot (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ b.foot :=
  b.isFlowOf.contMDiff.comp ((contDiff_neg.contMDiff.comp hG).prodMk contMDiff_id)

theorem flow_foot (z : N) : b.flow (G z) (b.foot z) = z := by
  show b.flow (G z) (b.flow (-G z) z) = z
  rw [← b.isFlowOf.map_add, add_neg_cancel, b.isFlowOf.map_zero]

theorem foot_flow {p : N} {t : ℝ} (ht : G (b.flow t p) = t) : b.foot (b.flow t p) = p := by
  show b.flow (-G (b.flow t p)) (b.flow t p) = p
  rw [ht, ← b.isFlowOf.map_add, neg_add_cancel, b.isFlowOf.map_zero]

theorem eventually_foot_flow {z : N} (hz : z ∈ b.band) :
    ∀ᶠ s in 𝓝 (0 : ℝ), b.foot (b.flow s z) = b.foot z ∧ G (b.flow s z) = G z + s := by
  filter_upwards [b.eventually_linear z hz] with s hs
  refine ⟨?_, hs⟩
  show b.flow (-G (b.flow s z)) (b.flow s z) = b.flow (-G z) z
  rw [hs, ← b.isFlowOf.map_add, neg_add, neg_add_cancel_right]

/-- A function whose values near a point of the band are given by the time along the orbit has
the derivative of that expression along the field. -/
theorem mfderiv_field {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {z : N} {ψ : ℝ → ℝ}
    {ψ' : ℝ} (hψ : HasDerivAt ψ ψ' 0) (he : ∀ᶠ s in 𝓝 (0 : ℝ), f (b.flow s z) = ψ s) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f z (b.field z) = ψ' := by
  have h1 := ((hf (b.flow 0 z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
    (b.isFlowOf.isIntegralCurve z 0)
  let L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (b.flow 0 z)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (b.field (b.flow 0 z)))
  have h4 : HasFDerivAt (fun s => f (b.flow s z)) L 0 := h1.hasFDerivAt
  have h5 := (h4.hasDerivAt.congr_of_eventuallyEq (he.mono fun s hs => hs.symm)).unique hψ
  have h6 : L 1 = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f z (b.field z) :=
    (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (b.flow 0 z))
      (one_smul ℝ (b.field (b.flow 0 z)))).trans
      (congrArg (fun y => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (b.field y)) (b.isFlowOf.map_zero z))
  exact h6.symm.trans h5

variable [T2Space N]

include b in
/-- The surgery in a band. -/
theorem nonempty_capSurgery [SigmaCompactSpace N] (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D = {x | x ∈ U ∧ G x = 0 ∧ 0 ≤ H x}) {c : ℝ} (hc : 0 < c) :
    Nonempty (CapSurgery U G H D c) := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨L₁, hL₁, hDL₁, hL₁L⟩ := exists_compact_between hD isOpen_interior b.subset_interior_core
  obtain ⟨L₂, hL₂, hL₁L₂, hL₂L⟩ := exists_compact_between hL₁ isOpen_interior hL₁L
  obtain ⟨ρ₀, hρ₀1, hρ₀0, hρ₀I⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤) hD.isClosed hDL₁
  obtain ⟨ρ₁, hρ₁1, hρ₁0, hρ₁I⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤) hL₁.isClosed hL₁L₂
  set ε := b.radius
  have hε : 0 < ε := b.radius_pos
  set w := ε / 4
  have hw : 0 < w := by positivity
  have hwε : w = ε / 4 := rfl
  set r := b.foot with hrdef
  set P := Real.smoothTransition
  -- the two profiles of the time
  set κ : ℝ → ℝ := fun t => P (((3 * ε / 4) ^ 2 - t ^ 2) / ((3 * ε / 4) ^ 2 - (ε / 2) ^ 2))
  set ζ : ℝ → ℝ := fun t => P (1 - (t / w) ^ 2)
  have hden : 0 < (3 * ε / 4) ^ 2 - (ε / 2) ^ 2 := by nlinarith
  have hκ1 : ∀ t, |t| ≤ ε / 2 → κ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le <| by
    rw [one_le_div hden]
    nlinarith [sq_le_sq.2 (ht.trans (le_abs_self _))]
  have hκ0 : ∀ t, 3 * ε / 4 ≤ |t| → κ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos <| div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [mul_self_le_mul_self (by positivity) ht, sq_abs t]) hden.le
  have hζ0 : ∀ t, ζ t = 0 ↔ w ≤ |t| := fun t => by
    rw [Real.smoothTransition.zero_iff_nonpos, sub_nonpos, one_le_sq_iff_one_le_abs, abs_div,
      abs_of_pos hw, one_le_div hw]
  have hζI : ∀ t, ζ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hζc : ContDiff ℝ ∞ ζ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hζd : ∀ t, 0 < |t| → |t| < w → ∃ d, d ≠ 0 ∧ HasDerivAt ζ d t := by
    intro t ht0 htw
    have hx0 : 0 < 1 - (t / w) ^ 2 := by
      rw [sub_pos, sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hw, div_lt_one hw]
      exact htw
    have hne : t ≠ 0 := abs_pos.1 ht0
    have hx1 : 1 - (t / w) ^ 2 < 1 := sub_lt_self _ (by positivity)
    refine ⟨deriv P (1 - (t / w) ^ 2) * -(2 * (t / w) * (1 / w)), mul_ne_zero
      (deriv_smoothTransition_pos hx0 hx1).ne' (by simp [hne, hw.ne']), ?_⟩
    have hin : HasDerivAt (fun s => 1 - (s / w) ^ 2) (-(2 * (t / w) * (1 / w))) t := by
      simpa using (((hasDerivAt_id' t).div_const w).pow 2).const_sub 1
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp
      t hin
  have hr : ContMDiff (𝓡 3) (𝓡 3) ∞ r := b.contMDiff_foot hG
  -- the first change: constant along the orbits
  set S : Set N := (fun q : ℝ × N => b.flow q.1 q.2) ''
    (Icc (-(3 * ε / 4)) (3 * ε / 4) ×ˢ (L₂ ∩ {p | G p = 0}))
  have hS : IsCompact S := ((isCompact_Icc.prod (hL₂.inter_right
    (isClosed_eq hG.continuous continuous_const))).image b.isFlowOf.contMDiff.continuous)
  have hLcore : L₂ ⊆ b.core := hL₂L.trans interior_subset
  have hSB : S ⊆ b.band := by
    rintro _ ⟨⟨t, p⟩, ⟨ht, hp, hp0⟩, rfl⟩
    exact (b.mem_band p (hLcore hp) hp0 t ((abs_le.2 ht).trans_lt (by linarith))).1
  have hmemS : ∀ z ∈ b.band, r z ∈ L₂ → |G z| ≤ 3 * ε / 4 → z ∈ S := fun z hz hr ht =>
    ⟨(G z, r z), ⟨abs_le.1 ht, hr, (b.foot_mem z hz).2⟩, b.flow_foot z⟩
  set lam : N → ℝ := b.band.indicator fun z => ρ₁ (r z) * κ (G z)
  have hlam : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ lam :=
    contMDiff_indicator_of_subset b.isOpen_band hS.isClosed hSB
      (((ρ₁.contMDiff.comp hr).mul ((Real.smoothTransition.contDiff.comp
        (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => ((3 * ε / 4) ^ 2 - t ^ 2) /
          ((3 * ε / 4) ^ 2 - (ε / 2) ^ 2))).contMDiff.comp hG)).contMDiffOn)
      fun z hz hzS => by
        by_contra h0
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
        exact hzS (hmemS z hz (by_contra fun h => h1 (hρ₁0 _ h))
          (le_of_not_gt fun h => h2 (hκ0 _ h.le)))
  have hlam1 : ∀ z ∈ b.band, ρ₀ (r z) ≠ 0 → |G z| ≤ ε / 2 → lam z = 1 := fun z hz h0 ht => by
    rw [show lam z = ρ₁ (r z) * κ (G z) from indicator_of_mem hz _,
      hρ₁1.self_of_nhdsSet _ (by_contra fun h => h0 (hρ₀0 _ h)), hκ1 _ ht, one_mul]
  have hlamI : ∀ z, lam z ∈ Icc (0 : ℝ) 1 := fun z => by
    by_cases hz : z ∈ b.band
    · rw [show lam z = ρ₁ (r z) * κ (G z) from indicator_of_mem hz _]
      exact ⟨mul_nonneg (hρ₁I _).1 (Real.smoothTransition.nonneg _),
        mul_le_one₀ (hρ₁I _).2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
    · simp [show lam z = 0 from indicator_of_notMem hz _]
  set H₁ : N → ℝ := fun z => H z + lam z * (H (r z) - H z)
  have hH₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H₁ := hH.add (hlam.mul ((hH.comp hr).sub hH))
  have hH₁0 : ∀ z, H₁ z = 0 ↔ H z = 0 := fun z => by
    by_cases hz : z ∈ b.band
    swap
    · simp [H₁, show lam z = 0 from indicator_of_notMem hz _]
    rcases lt_or_ge |H (r z)| b.margin with h | h
    · simp [H₁, show H z = H (r z) from b.eq_of_small z hz h]
    · have hp : 0 < H z * H (r z) := b.same_sign z hz h
      obtain ⟨l0, l1⟩ := hlamI z
      refine iff_of_false (fun h0 => ?_) (left_ne_zero_of_mul hp.ne')
      have : (1 - lam z) * (H z * H z) + lam z * (H z * H (r z)) = 0 := by
        linear_combination H z * h0
      rcases l0.eq_or_lt with e | e
      · rw [← e] at this
        simp [left_ne_zero_of_mul hp.ne'] at this
      · nlinarith [mul_pos e hp, mul_nonneg (sub_nonneg.2 l1) (mul_self_nonneg (H z))]
  have hH₁eq : ∀ z, H z = 0 → H₁ =ᶠ[𝓝 z] H := fun z h0 => by
    by_cases hz : z ∈ b.band
    · have hsmall : |H (r z)| < b.margin := by
        by_contra h
        exact (b.same_sign z hz (not_lt.1 h)).ne' (by rw [h0, zero_mul])
      filter_upwards [b.isOpen_band.mem_nhds hz, (hH.continuous.comp hr.continuous).abs.continuousAt
        (x := z) |>.preimage_mem_nhds (Iio_mem_nhds hsmall)] with y hy hy'
      simp [H₁, show H y = H (r y) from b.eq_of_small y hy hy']
    · filter_upwards [hS.isClosed.isOpen_compl.mem_nhds fun h => hz (hSB h)] with y hy
      have : lam y = 0 := by
        by_cases hyb : y ∈ b.band
        · by_contra h0
          obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1
            (fun e => h0 ((indicator_of_mem hyb _).trans e) : ρ₁ (r y) * κ (G y) ≠ 0)
          exact hy (hmemS y hyb (by_contra fun h => h1 (hρ₁0 _ h))
            (le_of_not_gt fun h => h2 (hκ0 _ h.le)))
        · exact indicator_of_notMem hyb _
      simp [H₁, this]
  -- the second change: lowered in the middle
  set wt : N → ℝ := b.band.indicator fun z => ρ₀ (r z) * ζ (G z)
  have hL₁L₂' : L₁ ⊆ L₂ := hL₁L₂.trans interior_subset
  have hwtS : ∀ z ∈ b.band, z ∉ S → ρ₀ (r z) * ζ (G z) = 0 := fun z hz hzS => by
    by_contra h0
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
    exact hzS (hmemS z hz (hL₁L₂' (by_contra fun h => h1 (hρ₀0 _ h)))
      (le_of_not_gt fun h => h2 ((hζ0 _).2 (by linarith))))
  have hwt : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ wt :=
    contMDiff_indicator_of_subset b.isOpen_band hS.isClosed hSB
      (((ρ₀.contMDiff.comp hr).mul (hζc.contMDiff.comp hG)).contMDiffOn) hwtS
  have hwtI : ∀ z, wt z ∈ Icc (0 : ℝ) 1 := fun z => by
    by_cases hz : z ∈ b.band
    · rw [show wt z = ρ₀ (r z) * ζ (G z) from indicator_of_mem hz _]
      exact ⟨mul_nonneg (hρ₀I _).1 (hζI _).1, mul_le_one₀ (hρ₀I _).2 (hζI _).1 (hζI _).2⟩
    · simp [show wt z = 0 from indicator_of_notMem hz _]
  set new : N → ℝ := fun z => H₁ z - wt z * (H₁ z + c)
  have hnew : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ new := hH₁.sub (hwt.mul (hH₁.add contMDiff_const))
  -- at a zero with positive weight the foot is on the piece
  have hpos : ∀ z, new z = 0 → wt z ≠ 0 → z ∈ b.band ∧ r z ∈ D ∧ 0 < H (r z) ∧
      ρ₀ (r z) = 1 ∧ 0 < |G z| ∧ |G z| < w ∧ H₁ z = H (r z) := by
    intro z h0 hne
    have hz : z ∈ b.band := by_contra fun h => hne (indicator_of_notMem h _)
    have hwz : wt z = ρ₀ (r z) * ζ (G z) := indicator_of_mem hz _
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (hwz ▸ hne)
    have htw : |G z| < w := not_le.1 fun h => h2 ((hζ0 _).2 h)
    have he : H₁ z = H (r z) := by
      show H z + lam z * (H (r z) - H z) = _
      rw [hlam1 z hz h1 (by linarith)]
      ring
    obtain ⟨l0, l1⟩ := hwtI z
    have hl : 0 < wt z := lt_of_le_of_ne l0 (Ne.symm hne)
    have h0' : H₁ z - wt z * (H₁ z + c) = 0 := h0
    have hl1 : wt z < 1 := lt_of_le_of_ne l1 fun e => by
      rw [e] at h0'
      linarith
    have hHp : 0 < H (r z) := by
      rw [← he]
      nlinarith [mul_pos hl hc]
    have hpD : r z ∈ D := hDU.symm.subset ⟨(b.foot_mem z hz).1, (b.foot_mem z hz).2, hHp.le⟩
    refine ⟨hz, hpD, hHp, hρ₀1.self_of_nhdsSet _ hpD, abs_pos.2 fun hG0 => hl1.ne ?_, htw, he⟩
    rw [hwz, hρ₀1.self_of_nhdsSet _ hpD, one_mul, hG0]
    simp [ζ, P]
  have hdH₁ : ∀ z, wt z = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) new z = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H₁ z := fun z h0 => by
    have hdw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) wt z = 0 := IsLocalMin.mfderiv_eq_zero
      (Eventually.of_forall fun y => h0 ▸ (hwtI y).1)
    have hd1 := ((hH₁ z).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have hdw' := ((hwt z).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    rw [hdw] at hdw'
    refine ((hd1.sub (hdw'.mul (hd1.add (hasMFDerivAt_const c z)))).congr_mfderiv ?_).mfderiv
    refine ContinuousLinearMap.ext fun (v : EuclideanSpace ℝ (Fin 3)) => ?_
    change (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H₁ z v) -
      (wt z * ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H₁ z v) + 0) + (H₁ z + c) * 0) = _
    rw [h0, zero_mul, mul_zero, add_zero]
    exact sub_zero _
  set zone : Set N := b.band ∩ {z | |G z| < ε / 2} ∩ {z | 0 < ρ₀ (r z)}
  have hzone : IsOpen zone := (b.isOpen_band.inter
    (isOpen_lt hG.continuous.abs continuous_const)).inter
    (isOpen_lt continuous_const (ρ₀.contMDiff.continuous.comp hr.continuous))
  have hzH₁ : ∀ z ∈ zone, H₁ z = H (r z) ∧ wt z = ρ₀ (r z) * ζ (G z) := fun z hz => by
    refine ⟨?_, indicator_of_mem hz.1.1 _⟩
    show H z + lam z * (H (r z) - H z) = _
    rw [hlam1 z hz.1.1 hz.2.ne' hz.1.2.le]
    ring
  have hwzero : ∀ z, ¬ (z ∈ zone ∧ |G z| < w) → wt z = 0 := fun z hz => by
    by_contra hne
    have hzb : z ∈ b.band := by_contra fun h => hne (indicator_of_notMem h _)
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 ((indicator_of_mem hzb
      (fun y => ρ₀ (r y) * ζ (G y))).symm.trans_ne hne)
    have htw : |G z| < w := not_le.1 fun h => h2 ((hζ0 _).2 h)
    exact hz ⟨⟨⟨hzb, show |G z| < ε / 2 by linarith⟩, (hρ₀I _).1.lt_of_ne (Ne.symm h1)⟩, htw⟩
  have hmk : ∀ p ∈ D, ∀ t, |t| ≤ w →
      b.flow t p ∈ zone ∧ G (b.flow t p) = t ∧ r (b.flow t p) = p := fun p hp t ht => by
    obtain ⟨hb', hGt⟩ := b.mem_band p (interior_subset (b.subset_interior_core hp))
      (hDU.subset hp).2.1 t (by linarith)
    have hrp := b.foot_flow hGt
    exact ⟨⟨⟨hb', show |G _| < ε / 2 by rw [hGt]; linarith⟩,
      show 0 < ρ₀ (b.foot _) by rw [hrp, hρ₀1.self_of_nhdsSet _ hp]; exact one_pos⟩, hGt, hrp⟩
  set C : Set N := D ∩ {x | H x = 0}
  have hC : IsCompact C := hD.inter_right (isClosed_eq hH.continuous continuous_const)
  have hflow := b.isFlowOf.contMDiff.continuous
  -- the collar
  have hcollar : ∀ J : Set ℝ, J ⊆ Icc (-w) w →
      {x | x ∈ zone ∧ H x = 0 ∧ G x ∈ J} = (fun q : ℝ × N => b.flow q.1 q.2) '' (J ×ˢ C) := by
    intro J hJ
    refine Subset.antisymm (fun z hz => ?_) ?_
    · have h0 : H (r z) = 0 := (hzH₁ z hz.1).1.symm.trans ((hH₁0 z).2 hz.2.1)
      exact ⟨(G z, r z), ⟨hz.2.2, hDU.symm.subset ⟨(b.foot_mem z hz.1.1.1).1,
        (b.foot_mem z hz.1.1.1).2, h0.ge⟩, h0⟩, b.flow_foot z⟩
    · rintro _ ⟨⟨t, p⟩, ⟨ht, hp, hp0⟩, rfl⟩
      obtain ⟨hz, hGt, hrp⟩ := hmk p hp t (abs_le.2 (hJ ht))
      exact ⟨hz, (hH₁0 _).1 ((hzH₁ _ hz).1.trans (by rw [hrp]; exact hp0)), hGt.symm ▸ ht⟩
  -- the zeros in the zone
  have hzero : ∀ z ∈ zone, new z = 0 ↔
      r z ∈ D ∧ H (r z) = ζ (G z) * (H (r z) + c) := fun z hz => by
    obtain ⟨he, hwz⟩ := hzH₁ z hz
    by_cases hne : wt z = 0
    · have : new z = H (r z) := by simp [new, hne, he]
      rw [this]
      refine ⟨fun h0 => ?_, fun ⟨hpD, h⟩ => ?_⟩
      · have hpD : r z ∈ D :=
          hDU.symm.subset ⟨(b.foot_mem z hz.1.1).1, (b.foot_mem z hz.1.1).2, h0.ge⟩
        rw [hwz, hρ₀1.self_of_nhdsSet _ hpD, one_mul] at hne
        exact ⟨hpD, by rw [h0, hne, zero_mul]⟩
      · rw [hwz, hρ₀1.self_of_nhdsSet _ hpD, one_mul] at hne
        rwa [hne, zero_mul] at h
    · refine ⟨fun h0 => ?_, fun ⟨hpD, h⟩ => ?_⟩
      · obtain ⟨-, hpD, -, hρ, -, -, -⟩ := hpos z h0 hne
        refine ⟨hpD, ?_⟩
        have h0' : H₁ z - wt z * (H₁ z + c) = 0 := h0
        rw [he, hwz, hρ, one_mul] at h0'
        linarith
      · show H₁ z - wt z * (H₁ z + c) = 0
        rw [he, hwz, hρ₀1.self_of_nhdsSet _ hpD, one_mul]
        linarith
  set caps : Set N := {x | x ∈ zone ∧ new x = 0 ∧ |G x| ≤ w}
  have hcaps : IsCompact caps := by
    have hI : IsCompact ((fun q : ℝ × N => b.flow q.1 q.2) '' (Icc (-w) w ×ˢ D)) :=
      (isCompact_Icc.prod hD).image hflow
    convert hI.inter_right (isClosed_eq hnew.continuous (continuous_const (y := (0 : ℝ)))) using 1
    ext z
    refine ⟨fun hz => ⟨⟨(G z, r z), ⟨abs_le.1 hz.2.2, ((hzero z hz.1).1 hz.2.1).1⟩,
      b.flow_foot z⟩, hz.2.1⟩, ?_⟩
    rintro ⟨⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩, h0⟩
    obtain ⟨hz, hGt, -⟩ := hmk p hp t (abs_le.2 ht)
    exact ⟨hz, h0, by rw [hGt]; exact abs_le.2 ht⟩
  -- each of the two caps is a copy of the piece
  have hcap : ∀ σ : ℝ, |σ| = 1 →
      Nonempty (↥{x | x ∈ zone ∧ new x = 0 ∧ |G x| ≤ w ∧ 0 < σ * G x} ≃ₜ D) := by
    intro σ hσ
    have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, one_mul]
    have habs : ∀ t : ℝ, 0 < σ * t → |t| = σ * t := fun t ht => by
      rw [← abs_of_pos ht, abs_mul, hσ, one_mul]
    have hζanti : StrictAntiOn ζ (Icc 0 w) := fun x hx y hy hxy => by
      refine smoothTransition_strictMonoOn ⟨?_, ?_⟩ ⟨?_, ?_⟩
        (sub_lt_sub_left (pow_lt_pow_left₀ (div_lt_div_of_pos_right hxy hw)
          (div_nonneg hx.1 hw.le) two_ne_zero) 1)
      · rw [sub_nonneg, sq_le_one_iff₀ (div_nonneg hy.1 hw.le), div_le_one hw]; exact hy.2
      · linarith [sq_nonneg (y / w)]
      · rw [sub_nonneg, sq_le_one_iff₀ (div_nonneg hx.1 hw.le), div_le_one hw]; exact hx.2
      · linarith [sq_nonneg (x / w)]
    have hζσ : ∀ t, 0 < σ * t → ζ t = ζ (σ * t) := fun t ht => by
      rw [← habs t ht]
      simp only [ζ, div_pow, sq_abs]
    set E := {x | x ∈ zone ∧ new x = 0 ∧ |G x| ≤ w ∧ 0 < σ * G x}
    have hEc : IsCompact E := by
      have hne0 : ∀ x ∈ caps, G x ≠ 0 := fun x hx hG0 => by
        obtain ⟨hpD, h⟩ := (hzero x hx.1).1 hx.2.1
        rw [hG0, show ζ 0 = 1 by simp [ζ, P]] at h
        linarith
      convert hcaps.inter_right (isClosed_le (continuous_const (y := (0 : ℝ)))
        ((continuous_const (y := σ)).mul hG.continuous)) using 1
      ext x
      refine ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2.le⟩,
        fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, lt_of_le_of_ne h.2 fun e => ?_⟩⟩
      exact hne0 x h.1 ((mul_eq_zero.1 e.symm).resolve_left fun h => by simp [h] at hσ)
    have := isCompact_iff_compactSpace.1 hEc
    let f : E → D := fun x => ⟨r x, ((hzero x x.2.1).1 x.2.2.1).1⟩
    have hf : Continuous f := (hr.continuous.comp continuous_subtype_val).subtype_mk _
    refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fun x y hxy => ?_,
      fun ⟨p, hp⟩ => ?_⟩)⟩
    · have hrxy : r x = r y := congrArg Subtype.val hxy
      have hx := ((hzero x x.2.1).1 x.2.2.1).2
      have hy := ((hzero y y.2.1).1 y.2.2.1).2
      have hh : 0 < H (r x) + c := by
        have := (hDU.subset ((hzero x x.2.1).1 x.2.2.1).1).2.2
        linarith
      rw [hrxy] at hx hh
      have hz : ζ (σ * G x) = ζ (σ * G y) := by
        rw [← hζσ _ x.2.2.2.2, ← hζσ _ y.2.2.2.2]
        exact mul_right_cancel₀ hh.ne' (hx.symm.trans hy)
      have ht := hζanti.injOn ⟨x.2.2.2.2.le, (habs _ x.2.2.2.2).symm.trans_le x.2.2.2.1⟩
        ⟨y.2.2.2.2.le, (habs _ y.2.2.2.2).symm.trans_le y.2.2.2.1⟩ hz
      refine Subtype.ext ?_
      rw [← b.flow_foot x.1, ← b.flow_foot y.1,
        show b.foot x.1 = b.foot y.1 from hrxy]
      exact congrArg (b.flow · _) (mul_left_cancel₀ (fun h => by simp [h] at hσ) ht)
    · have hh := (hDU.subset hp).2.2
      obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' hw.le hζc.continuous.continuousOn
        (show H p / (H p + c) ∈ Icc (ζ w) (ζ 0) by
          rw [(hζ0 w).2 (le_abs_self w), show ζ 0 = 1 by simp [ζ, P]]
          exact ⟨div_nonneg hh (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩)
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun e => by
        rw [← e, show ζ 0 = 1 by simp [ζ, P], eq_div_iff (by linarith : H p + c ≠ 0)] at hte
        linarith
      have hσt : σ * (σ * t) = t := by rw [← mul_assoc, hσ2, one_mul]
      have hσtw : |σ * t| ≤ w := by rw [abs_mul, hσ, one_mul, abs_of_pos ht0]; exact ht.2
      obtain ⟨hz, hGt, hrp⟩ := hmk p hp (σ * t) hσtw
      refine ⟨⟨b.flow (σ * t) p, hz, (hzero _ hz).2 ⟨by rw [hrp]; exact hp, ?_⟩,
        by rwa [hGt], by rw [hGt, hσt]; exact ht0⟩, Subtype.ext hrp⟩
      rw [hrp, hGt, hζσ _ (by rw [hσt]; exact ht0), hσt, hte, div_mul_cancel₀ _ (by linarith)]
  refine ⟨⟨new, S, zone, w, hw, hzone, fun z hz => b.band_subset hz.1.1, hS,
    hSB.trans b.band_subset, fun z hz => ?_, hnew,
    fun J hJ hcJ hHJ z hz => ?_, fun z hz h0 hreg => ?_,
    fun z hz hG0 h0 => ?_, fun z hz => ?_, fun z hz ht hor => ?_, ?_, hcaps, ?_, fun hpre => ?_,
    ?_, ?_⟩⟩
  · have h1 : lam z = 0 := by
      by_cases hzb : z ∈ b.band
      · by_contra h0
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1
          (fun e => h0 ((indicator_of_mem hzb _).trans e) : ρ₁ (r z) * κ (G z) ≠ 0)
        exact hz (hmemS z hzb (by_contra fun h => h1 (hρ₁0 _ h))
          (le_of_not_gt fun h => h2 (hκ0 _ h.le)))
      · exact indicator_of_notMem hzb _
    have h2 : wt z = 0 := by
      by_cases hzb : z ∈ b.band
      · exact (indicator_of_mem hzb _).trans (hwtS z hzb hz)
      · exact indicator_of_notMem hzb _
    simp [new, H₁, h1, h2]
  · have h1 : H₁ z ∈ J := by
      by_cases hzb : z ∈ b.band
      · exact hJ.add_smul_sub_mem (hHJ hz) (hHJ (b.foot_mem z hzb).1) (hlamI z)
      · simpa [H₁, show lam z = 0 from indicator_of_notMem hzb _] using hHJ hz
    have h2 := hJ.add_smul_sub_mem h1 hcJ (hwtI z)
    convert h2 using 1
    simp [new]
    ring
  · by_cases hne : wt z = 0
    · have hH0 : H z = 0 := (hH₁0 z).1 (by simpa [new, hne] using h0)
      rw [hdH₁ z hne, (hH₁eq z hH0).mfderiv_eq]
      exact hreg hH0
    · obtain ⟨hzb, hpD, hHp, hρ, ht0, htw, he⟩ := hpos z h0 hne
      obtain ⟨d, hd, hζ'⟩ := hζd (G z) ht0 htw
      intro hzero'
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), new (b.flow s z) =
          H (r z) - ζ (G z + s) * (H (r z) + c) := by
        have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), b.flow s z ∈ b.band ∧ |G (b.flow s z)| < ε / 2 := by
          have hc1 : Continuous fun s : ℝ => b.flow s z :=
            hflow.comp (continuous_id.prodMk continuous_const)
          have hc0 : Tendsto (fun s => b.flow s z) (𝓝 0) (𝓝 z) := by
            simpa [b.isFlowOf.map_zero] using hc1.tendsto 0
          exact hc0.eventually (inter_mem (b.isOpen_band.mem_nhds hzb)
            ((isOpen_lt hG.continuous.abs continuous_const).mem_nhds
              (show |G z| < ε / 2 by linarith)))
        filter_upwards [b.eventually_foot_flow hzb, hmem] with s ⟨hs1, hs2⟩ ⟨hs3, hs4⟩
        have hs1' : r (b.flow s z) = r z := hs1
        have hl : lam (b.flow s z) = 1 := hlam1 _ hs3 (by rw [hs1', hρ]; norm_num) hs4.le
        have hwz : wt (b.flow s z) = ζ (G z + s) := by
          rw [show wt (b.flow s z) = _ from indicator_of_mem hs3 _, hs1', hρ, one_mul, hs2]
        show H (b.flow s z) + lam (b.flow s z) * (H (r (b.flow s z)) - H (b.flow s z)) -
          wt (b.flow s z) * (H (b.flow s z) + lam (b.flow s z) *
            (H (r (b.flow s z)) - H (b.flow s z)) + c) = _
        rw [hl, hs1', hwz]
        ring
      have hψ : HasDerivAt (fun s => H (r z) - ζ (G z + s) * (H (r z) + c))
          (-(d * (H (r z) + c))) 0 := by
        simpa using ((HasDerivAt.comp (0 : ℝ) (by rwa [add_zero] : HasDerivAt ζ d (G z + 0))
          ((hasDerivAt_id' (0 : ℝ)).const_add (G z))).mul_const (H (r z) + c)).const_sub (H (r z))
      have := b.mfderiv_field hnew hψ hev
      rw [hzero'] at this
      exact neg_ne_zero.2 (mul_ne_zero hd (by linarith)) this.symm
  · by_cases hne : wt z = 0
    · have hH0 : H z = 0 := (hH₁0 z).1 (by simpa [new, hne] using h0)
      have hzD : z ∈ D := hDU.symm.subset ⟨hz, hG0, hH0.ge⟩
      obtain ⟨hzb, -⟩ := b.mem_band z (interior_subset (b.subset_interior_core hzD)) hG0 0
        (by simpa using hε)
      rw [b.isFlowOf.map_zero] at hzb
      have hrz : r z = z := by
        show b.flow (-G z) z = z
        rw [hG0, neg_zero, b.isFlowOf.map_zero]
      rw [show wt z = _ from indicator_of_mem hzb _, hrz, hρ₀1.self_of_nhdsSet _ hzD, hG0] at hne
      simp [ζ, P] at hne
    · exact (hpos z h0 hne).2.2.2.2.1.ne' (by rw [hG0, abs_zero])
  · simp only [new, hwzero z hz, zero_mul, sub_zero]
    exact hH₁0 z
  · have hw0 : wt z = 0 := hwzero z fun h => h.2.ne ht
    have hH0 : H z = 0 := hor.elim id fun h => (hH₁0 z).1 (by simpa [new, hw0] using h)
    obtain ⟨hp, hz'⟩ : r z ∈ C ∧ True := ⟨by
      have h0 : H (r z) = 0 := (hzH₁ z hz).1.symm.trans ((hH₁0 z).2 hH0)
      exact ⟨hDU.symm.subset ⟨(b.foot_mem z hz.1.1).1, (b.foot_mem z hz.1.1).2, h0.ge⟩, h0⟩,
      trivial⟩
    have htr := b.transverse (r z) hp.1 hp.2 (G z) (by rw [ht]; linarith)
    rw [show b.flow (G z) (r z) = z from b.flow_foot z] at htr
    have hdiff : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f z := fun hf => (hf z).mdifferentiableAt (by simp)
    obtain ⟨v, hv⟩ := htr ((1 : ℝ), (0 : ℝ))
    obtain ⟨u, hu⟩ := htr ((0 : ℝ), (1 : ℝ))
    have hv' := (mfderiv_pair_apply (hdiff hG) (hdiff hH) v).symm.trans hv
    have hu' := (mfderiv_pair_apply (hdiff hG) (hdiff hH) u).symm.trans hu
    set s : N → ℝ := fun y => G y ^ 2 - w ^ 2
    have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s :=
      ((contDiff_id.pow 2).sub contDiff_const).contMDiff.comp hG
    have hds : ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s z v =
        (2 * G z * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G z v) : ℝ) := fun v => by
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - w ^ 2) (2 * G z) (G z) := by
        simpa using ((hasDerivAt_id' (G z)).pow 2).sub_const (w ^ 2)
      rw [show s = (fun t : ℝ => t ^ 2 - w ^ 2) ∘ G from rfl,
        (h2.hasFDerivAt.hasMFDerivAt.comp z (hdiff hG).hasMFDerivAt).mfderiv]
      exact (mul_comm (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G z v) (2 * G z) :)
    have hGz : (2 : ℝ) * G z ≠ 0 := mul_ne_zero two_ne_zero fun h => by
      rw [h, abs_zero] at ht
      exact hw.ne ht
    have hne : ∀ {f : N → ℝ}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f z = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H z →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (s y, f y)) z) := by
      intro f hf hfc
      refine surjective_mfderiv_swap_pair (hdiff hs) (hdiff hfc)
        (surjective_mfderiv_pair (hdiff hfc) (hdiff hs) ?_ (v := v) ?_ ?_)
      · rw [hf]
        intro h0
        rw [h0] at hu'
        exact zero_ne_one (α := ℝ) (congrArg Prod.snd hu')
      · rw [hf]
        exact congrArg Prod.snd hv'
      · rw [hds, show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G z v) = 1 from congrArg Prod.fst hv',
          mul_one]
        exact hGz
    exact ⟨hne rfl hH, hne ((hdH₁ z hw0).trans (hH₁eq z hH0).mfderiv_eq) hnew⟩
  · convert (isCompact_Icc (a := -w) (b := w)).prod hC |>.image hflow using 1
    rw [← hcollar _ subset_rfl]
    ext z
    simp [abs_le]
  · intro a a' ha haa' ha'
    have hsub : Icc a a' ⊆ Icc (-w) w := Icc_subset_Icc ha ha'
    rw [hcollar _ hsub]
    have hcC : HasEulerChar C 0 := by
      rcases C.eq_empty_or_nonempty with he | -
      · have : IsEmpty C := isEmpty_coe_sort.2 he
        exact hasEulerChar_of_isEmpty
      refine hasEulerChar_level_pair (hG.prodMk_space hH) hC hU
        (Set.ext fun x => ⟨fun hx => ⟨(hDU.subset hx.1).1, Prod.ext (hDU.subset hx.1).2.1 hx.2⟩,
          fun ⟨hxU, hx⟩ => ⟨hDU.symm.subset ⟨hxU, congrArg Prod.fst hx,
            (congrArg Prod.snd hx).ge⟩, congrArg Prod.snd hx⟩⟩) fun x hx => ?_
      have := b.transverse x hx.1 hx.2 0 (by rw [abs_zero]; exact hε)
      rwa [b.isFlowOf.map_zero] at this
    have : ContractibleSpace (Icc a a') :=
      (convex_Icc _ _).contractibleSpace (nonempty_Icc.2 haa')
    have := isCompact_iff_compactSpace.1 hC
    let f : C × Icc a a' → (fun q : ℝ × N => b.flow q.1 q.2) '' (Icc a a' ×ˢ C) :=
      fun q => ⟨b.flow q.2 q.1, (q.2.1, q.1.1), ⟨q.2.2, q.1.2⟩, rfl⟩
    have hf : Continuous f := (hflow.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))).subtype_mk _
    refine (hcC.prod_contractible).of_homeomorph
      (hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fun q q' h => ?_, ?_⟩))
    · have h' : b.flow q.2 q.1 = b.flow q'.2 q'.1 := congrArg Subtype.val h
      obtain ⟨-, h1, h2⟩ := hmk q.1 q.1.2.1 q.2 (abs_le.2 (hsub q.2.2))
      obtain ⟨-, h1', h2'⟩ := hmk q'.1 q'.1.2.1 q'.2 (abs_le.2 (hsub q'.2.2))
      exact Prod.ext (Subtype.ext (h2.symm.trans ((congrArg r h').trans h2')))
        (Subtype.ext (h1.symm.trans ((congrArg G h').trans h1')))
    · rintro ⟨_, ⟨t, p⟩, ⟨ht, hp⟩, rfl⟩
      exact ⟨(⟨p, hp⟩, ⟨t, ht⟩), rfl⟩
  · convert (isPreconnected_Icc (a := (0 : ℝ)) (b := w)).prod hpre |>.image _
      hflow.continuousOn using 1
    rw [← hcollar _ (Icc_subset_Icc_left (by linarith))]
    ext z
    refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.2, (le_abs_self _).trans h.2.2.1⟩,
      fun h => ⟨h.1, h.2.1, abs_le.2 ⟨by linarith [h.2.2.1], h.2.2.2⟩, h.2.2.1⟩⟩
  · obtain ⟨e⟩ := hcap 1 abs_one
    exact ⟨(Homeomorph.setCongr (Set.ext fun x => by simp)).trans e⟩
  · obtain ⟨e⟩ := hcap (-1) (by simp)
    exact ⟨(Homeomorph.setCongr (Set.ext fun x => by simp)).trans e⟩

end DiscBand

/-- The surgery along a piece of a transversal level. -/
theorem nonempty_capSurgery [T2Space N] [SigmaCompactSpace N] {U : Set N} {G H : N → ℝ}
    {D : Set N} (hU : IsOpen U) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hD : IsCompact D)
    (hDU : D = {x | x ∈ U ∧ G x = 0 ∧ 0 ≤ H x})
    (hreg : ∀ x ∈ D, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0)
    (htr : ∀ x ∈ D, H x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, H y)) x))
    {c : ℝ} (hc : 0 < c) : Nonempty (CapSurgery U G H D c) :=
  (nonempty_discBand hU hG hH hD hDU hreg htr).elim fun b =>
    b.nonempty_capSurgery hG hH hD hU hDU hc

end Canon.Sutured

end
