/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.HeightChange
import Canon.Lemmas.Skein.Wall.Steps
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallGap

/-!
# Near an exchange of heights on the wall

Let `(C u, A u)` be a smooth family of germs of tangles which has, at the time `u₀`, an exchange
of heights on the wall `W` (`Skein.KRel.IsWallHeightExchange`): two wall points of the cores,
followed in time, lie over one component of `W` at the same height at the time `u₀`, and are
the only such pair.  Let `b` be a smooth function on the surface which is `1` near the base
point of the first of them and `0` near the base point of the second.  Then for the times `u`
near `u₀` and the small shifts `t`, the germ at the time `u` moved by the change of heights
`(x, z) ↦ (x, z + t b x)` has distinct heights on the wall, unless `t` is the difference of the
heights of the two followed wall points: the shift moves the first point past the second.

## Main results

* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_sameParam_of_mem_wall`,
  `Skein.KRel.IsTangleGermFamily.eventually_core_eq_of_mem_wall`: at the times near `u₀` the
  wall points of the cores near a transverse wall point are one point, the one followed in time.
* `Skein.KRel.IsWallHeightExchange.eventually_forall_sameParam`: distinct heights after the
  shift, for two components and parameters in `[0, 1]`.
* `Skein.KRel.IsWallHeightExchange.exists_bump`: the bump function and the distinct heights.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

omit [TopologicalSpace S] in
/-- If two parameters are the same point of the tangle, then so are their translates by one
number. -/
theorem SameParam.exists_sameParam_sub_eq {k k' : Fin n ⊕ Fin m} {s s' : ℝ}
    (h : SameParam k k' s s') (s₁ : ℝ) : ∃ r, SameParam k k' s₁ r ∧ r - s' = s₁ - s := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · exact ⟨s₁, SameParam.rfl, Eq.refl _⟩
  · exact ⟨s₁ + z, ⟨Eq.refl _, Or.inr ⟨hk, z, Eq.refl _⟩⟩, by ring⟩

/-- **Wall points near a transverse wall point are one point.**  Let the cores of a family of
germs of tangles be transverse to the wall at the time `u₀`, and let the parameter `s` of the
component `k` be a wall point at that time.  Then at the times near `u₀` any two wall points of
the cores whose parameters are, as points of the tangle, parameters of `k` near `s`, are the
same point of the tangle. -/
theorem IsTangleGermFamily.exists_pos_forall_sameParam_of_mem_wall (hW : IsWallCurve I W)
    (hE : Module.finrank ℝ E = 2) (hG : IsTangleGermFamily I X C A) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (htr : IsCoreTransverse o W (C u₀) (A u₀)) {k : Fin n ⊕ Fin m}
    {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k) (hsW : (core (C u₀) (A u₀) k s).1 ∈ W) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| < ε → ∀ (k₁ k₂ : Fin n ⊕ Fin m) (s₁ s₂ r₁ r₂ : ℝ),
      SameParam k₁ k s₁ r₁ → |r₁ - s| < ε → SameParam k₂ k s₂ r₂ → |r₂ - s| < ε →
      (core (C u) (A u) k₁ s₁).1 ∈ W → (core (C u) (A u) k₂ s₂).1 ∈ W →
      SameParam k₁ k₂ s₁ s₂ := by
  obtain ⟨e, ψ, hψ, hsrc⟩ := hW.exists_isWallChart hE o _ hsW
  have h0 : e (core (C u₀) (A u₀) k s).1 0 = 0 := (hψ.mem_wall_iff _ hsrc).1 hsW
  have hd := htr e ψ hψ k s hs hsrc h0
  obtain ⟨ε, hε, huniq⟩ := hψ.exists_pos_forall_eq_of_mem_wall hG k
    (hψ.mem_interior_coreDom (hG.2.2 u₀ hu₀) hs hsrc) hsrc hd
  refine ⟨ε, hε, fun u hu huε k₁ k₂ s₁ s₂ r₁ r₂ h₁ hr₁ h₂ hr₂ hW₁ hW₂ => ?_⟩
  have hg := hG.2.2 u hu
  rw [h₁.core_eq hg] at hW₁
  rw [h₂.core_eq hg] at hW₂
  have heq := huniq u r₁ r₂ huε hr₁ hr₂ hW₁ hW₂
  subst heq
  exact h₁.trans h₂.symm

/-- **A followed wall point is the only wall point near it.**  Let the cores of a family of
germs of tangles be transverse to the wall at the time `u₀`, and let `σ` follow a wall point of
the component `κ` in time, continuously at `u₀`.  If the parameter `s` of the component `k` is
the point `σ u₀` of the tangle, then at the times `u` near `u₀` every wall point of `k` with
parameter near `s` is the followed point. -/
theorem IsTangleGermFamily.eventually_core_eq_of_mem_wall (hW : IsWallCurve I W)
    (hE : Module.finrank ℝ E = 2) (hG : IsTangleGermFamily I X C A) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (htr : IsCoreTransverse o W (C u₀) (A u₀)) {κ : Fin n ⊕ Fin m}
    {σ : ℝ → ℝ} (hσ : ContinuousAt σ u₀)
    (hwall : ∀ u ∈ Icc (0 : ℝ) 1, σ u ∈ coreDom (n := n) (m := m) κ ∧
      (core (C u) (A u) κ (σ u)).1 ∈ W)
    {k : Fin n ⊕ Fin m} {s : ℝ} (h : SameParam k κ s (σ u₀)) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, s), q.1 ∈ Icc (0 : ℝ) 1 → (core (C q.1) (A q.1) k q.2).1 ∈ W →
      core (C q.1) (A q.1) k q.2 = core (C q.1) (A q.1) κ (σ q.1) := by
  obtain ⟨ε, hε, hL⟩ := hG.exists_pos_forall_sameParam_of_mem_wall (o := o) hW hE hu₀ htr
    (hwall u₀ hu₀).1 (hwall u₀ hu₀).2
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, s), |q.1 - u₀| < ε := by
    have hc : ContinuousAt (fun q : ℝ × ℝ => |q.1 - u₀|) (u₀, s) := by fun_prop
    exact hc.eventually_lt continuousAt_const (by simpa using hε)
  have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, s), |q.2 - s| < ε := by
    have hc : ContinuousAt (fun q : ℝ × ℝ => |q.2 - s|) (u₀, s) := by fun_prop
    exact hc.eventually_lt continuousAt_const (by simpa using hε)
  have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, s), |σ q.1 - σ u₀| < ε := by
    have hc : ContinuousAt (fun q : ℝ × ℝ => |σ q.1 - σ u₀|) (u₀, s) := by
      have hσ' : ContinuousAt (fun q : ℝ × ℝ => σ q.1) (u₀, s) :=
        ContinuousAt.comp (f := Prod.fst) (g := σ) hσ continuousAt_fst
      exact (hσ'.sub continuousAt_const).abs
    exact hc.eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [h1, h2, h3] with q hq1 hq2 hq3 hu hWq
  obtain ⟨r, hr, hrs⟩ := h.exists_sameParam_sub_eq q.2
  have hr' : |r - σ u₀| < ε := by rw [hrs]; exact hq2
  exact (hL q.1 hu hq1 k κ q.2 (σ q.1) r (σ q.1) hr hr' SameParam.rfl hq3 hWq
    (hwall q.1 hu).2).core_eq (hG.2.2 q.1 hu)

/-- **Distinct heights after the shift, for two components.**  Let a family of germs of tangles
have an exchange of heights on the wall at the time `u₀`, and let `b` be a continuous function
on the surface which is `1` near the base point of the first followed wall point and `0` near
the base point of the second.  Then for the times `u` near `u₀` and the small shifts `t` other
than the difference of the heights of the two followed points, two wall points of the components
`k` and `k'` with parameters in `[0, 1]`, over one component of the wall, whose heights `z` and
`z'` over the base points `x` and `x'` satisfy `z + t b x = z' + t b x'`, are the same point. -/
theorem IsWallHeightExchange.eventually_forall_sameParam (hE : Module.finrank ℝ E = 2)
    (hW : IsWallCurve I W) (hG : IsTangleGermFamily I X C A) {u₀ : ℝ}
    {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ} (hev : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂)
    {b : S → ℝ} (hb : Continuous b)
    (hb₁ : ∀ᶠ x in 𝓝 (core (C u₀) (A u₀) k₁ (σ₁ u₀)).1, b x = 1)
    (hb₂ : ∀ᶠ x in 𝓝 (core (C u₀) (A u₀) k₂ (σ₂ u₀)).1, b x = 0) (k k' : Fin n ⊕ Fin m) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, 0), p.1 ∈ Icc (0 : ℝ) 1 →
      p.2 ≠ (core (C p.1) (A p.1) k₂ (σ₂ p.1)).2 - (core (C p.1) (A p.1) k₁ (σ₁ p.1)).2 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, (core (C p.1) (A p.1) k s).1 ∈ W →
      (core (C p.1) (A p.1) k' s').1 ∈ W →
      connectedComponentIn W (core (C p.1) (A p.1) k s).1 =
        connectedComponentIn W (core (C p.1) (A p.1) k' s').1 →
      (core (C p.1) (A p.1) k s).2 + p.2 * b (core (C p.1) (A p.1) k s).1 =
        (core (C p.1) (A p.1) k' s').2 + p.2 * b (core (C p.1) (A p.1) k' s').1 →
      SameParam k k' s s' := by
  have hu₀ : u₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hev.mem
  have hwall₁ : ∀ u ∈ Icc (0 : ℝ) 1, σ₁ u ∈ coreDom (n := n) (m := m) k₁ ∧
      (core (C u) (A u) k₁ (σ₁ u)).1 ∈ W := fun u hu => ⟨(hev.wall u hu).1, (hev.wall u hu).2.2.1⟩
  have hwall₂ : ∀ u ∈ Icc (0 : ℝ) 1, σ₂ u ∈ coreDom (n := n) (m := m) k₂ ∧
      (core (C u) (A u) k₂ (σ₂ u)).1 ∈ W := fun u hu => ⟨(hev.wall u hu).2.1, (hev.wall u hu).2.2.2⟩
  -- the base points of the followed wall points are continuous in the time
  have hfollow : ∀ (κ : Fin n ⊕ Fin m) (σ : ℝ → ℝ), Continuous σ →
      (∀ u ∈ Icc (0 : ℝ) 1, σ u ∈ coreDom (n := n) (m := m) κ) →
      ContinuousAt (fun u => (core (C u) (A u) κ (σ u)).1) u₀ := by
    intro κ σ hσ hdom
    have h1 : ContinuousOn (fun u => core (C u) (A u) κ (σ u)) (Icc (0 : ℝ) 1) :=
      (hG.continuousOn_core κ).comp (by fun_prop : Continuous fun u : ℝ => (u, σ u)).continuousOn
        fun u hu => ⟨mem_univ _, hdom u hu⟩
    exact (continuous_fst.comp_continuousOn h1).continuousAt (Icc_mem_nhds hev.mem.1 hev.mem.2)
  have hone : ∀ᶠ u in 𝓝 u₀, b (core (C u) (A u) k₁ (σ₁ u)).1 = 1 :=
    (hfollow k₁ σ₁ hev.contDiff.1.continuous fun u hu => (hwall₁ u hu).1).eventually hb₁
  have hzero : ∀ᶠ u in 𝓝 u₀, b (core (C u) (A u) k₂ (σ₂ u)).1 = 0 :=
    (hfollow k₂ σ₂ hev.contDiff.2.continuous fun u hu => (hwall₂ u hu).1).eventually hb₂
  have key := (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    (x₀ := (u₀, (0 : ℝ))) (K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (P := fun p q => p.1 ∈ Icc (0 : ℝ) 1 → q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Icc (0 : ℝ) 1 →
      p.2 ≠ (core (C p.1) (A p.1) k₂ (σ₂ p.1)).2 - (core (C p.1) (A p.1) k₁ (σ₁ p.1)).2 →
      (core (C p.1) (A p.1) k q.1).1 ∈ W → (core (C p.1) (A p.1) k' q.2).1 ∈ W →
      connectedComponentIn W (core (C p.1) (A p.1) k q.1).1 =
        connectedComponentIn W (core (C p.1) (A p.1) k' q.2).1 →
      (core (C p.1) (A p.1) k q.1).2 + p.2 * b (core (C p.1) (A p.1) k q.1).1 =
        (core (C p.1) (A p.1) k' q.2).2 + p.2 * b (core (C p.1) (A p.1) k' q.2).1 →
      SameParam k k' q.1 q.2) ?_
  · filter_upwards [key] with p hp hu ht s hs s' hs' h1 h2 h3 h4
    exact hp (s, s') ⟨hs, hs'⟩ hu hs hs' ht h1 h2 h3 h4
  rintro ⟨s, s'⟩ ⟨hs, hs'⟩
  have hs : s ∈ Icc (0 : ℝ) 1 := hs
  have hs' : s' ∈ Icc (0 : ℝ) 1 := hs'
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  set z₀ : (ℝ × ℝ) × ℝ × ℝ := ((u₀, 0), (s, s')) with hz₀
  set D : Set ((ℝ × ℝ) × ℝ × ℝ) :=
    {z | z.1.1 ∈ Icc (0 : ℝ) 1 ∧ z.2.1 ∈ Icc (0 : ℝ) 1 ∧ z.2.2 ∈ Icc (0 : ℝ) 1} with hD
  have hz₀D : z₀ ∈ D := ⟨hu₀, hs, hs'⟩
  -- the failures, as a frequent event
  have hfreq : ∃ᶠ z : (ℝ × ℝ) × ℝ × ℝ in 𝓝 z₀, (z.1.1 ∈ Icc (0 : ℝ) 1 ∧
      z.1.2 ≠ (core (C z.1.1) (A z.1.1) k₂ (σ₂ z.1.1)).2 -
        (core (C z.1.1) (A z.1.1) k₁ (σ₁ z.1.1)).2 ∧
      (core (C z.1.1) (A z.1.1) k z.2.1).1 ∈ W ∧ (core (C z.1.1) (A z.1.1) k' z.2.2).1 ∈ W ∧
      connectedComponentIn W (core (C z.1.1) (A z.1.1) k z.2.1).1 =
        connectedComponentIn W (core (C z.1.1) (A z.1.1) k' z.2.2).1 ∧
      (core (C z.1.1) (A z.1.1) k z.2.1).2 + z.1.2 * b (core (C z.1.1) (A z.1.1) k z.2.1).1 =
        (core (C z.1.1) (A z.1.1) k' z.2.2).2 +
          z.1.2 * b (core (C z.1.1) (A z.1.1) k' z.2.2).1 ∧
      ¬SameParam k k' z.2.1 z.2.2) ∧ z ∈ D := by
    refine hcon.mono fun z hz => ?_
    by_contra hz'
    exact hz fun h1 h2 h3 h4 h5 h6 h7 h8 => by_contra fun h9 =>
      hz' ⟨⟨h1, h4, h5, h6, h7, h8, h9⟩, h1, h2, h3⟩
  have hfreqD := frequently_nhdsWithin_iff.2 hfreq
  -- the two cores are continuous on the cube
  have hc1 : ContinuousOn (fun z : (ℝ × ℝ) × ℝ × ℝ => core (C z.1.1) (A z.1.1) k z.2.1) D :=
    (hG.continuousOn_core k).comp (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ =>
      (z.1.1, z.2.1)).continuousOn fun z hz => ⟨mem_univ _, Icc_subset_coreDom k hz.2.1⟩
  have hc2 : ContinuousOn (fun z : (ℝ × ℝ) × ℝ × ℝ => core (C z.1.1) (A z.1.1) k' z.2.2) D :=
    (hG.continuousOn_core k').comp (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ =>
      (z.1.1, z.2.2)).continuousOn fun z hz => ⟨mem_univ _, Icc_subset_coreDom k' hz.2.2⟩
  have ht1 := (hc1 z₀ hz₀D).tendsto
  have ht2 := (hc2 z₀ hz₀D).tendsto
  -- in the limit: two wall points over one component
  obtain ⟨hW₁, hW₂, hcomp⟩ := hW.connectedComponentIn_eq_of_tendsto hE
    ((continuous_fst.tendsto _).comp ht1) ((continuous_fst.tendsto _).comp ht2)
    (hfreqD.mono fun z hz => ⟨hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1⟩)
  -- ... with the same height
  have hheight : (core (C u₀) (A u₀) k s).2 = (core (C u₀) (A u₀) k' s').2 := by
    have hF : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ =>
        (core (C z.1.1) (A z.1.1) k z.2.1).2 + z.1.2 * b (core (C z.1.1) (A z.1.1) k z.2.1).1 -
          ((core (C z.1.1) (A z.1.1) k' z.2.2).2 +
            z.1.2 * b (core (C z.1.1) (A z.1.1) k' z.2.2).1)) (𝓝[D] z₀)
        (𝓝 ((core (C u₀) (A u₀) k s).2 + 0 * b (core (C u₀) (A u₀) k s).1 -
          ((core (C u₀) (A u₀) k' s').2 + 0 * b (core (C u₀) (A u₀) k' s').1))) := by
      have hp : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.2) (𝓝[D] z₀) (𝓝 0) :=
        ((continuous_snd.comp continuous_fst).tendsto z₀).mono_left nhdsWithin_le_nhds
      exact (((continuous_snd.tendsto _).comp ht1).add
        (hp.mul ((hb.tendsto _).comp ((continuous_fst.tendsto _).comp ht1)))).sub
        (((continuous_snd.tendsto _).comp ht2).add
          (hp.mul ((hb.tendsto _).comp ((continuous_fst.tendsto _).comp ht2))))
    have h0 := isClosed_singleton.mem_of_frequently_of_tendsto
      (hfreqD.mono fun z hz => sub_eq_zero.2 hz.2.2.2.2.2.1) hF
    rw [mem_singleton_iff, zero_mul, zero_mul, add_zero, add_zero, sub_eq_zero] at h0
    exact h0
  -- eventually near the limit
  have hπ1 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2.1)) (𝓝 z₀) (𝓝 (u₀, s)) :=
    (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2.1)).tendsto z₀
  have hπ2 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2.2)) (𝓝 z₀) (𝓝 (u₀, s')) :=
    (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2.2)).tendsto z₀
  have hπ0 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.1) (𝓝 z₀) (𝓝 u₀) :=
    (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.1).tendsto z₀
  have hσ₁ : ContinuousAt σ₁ u₀ := hev.contDiff.1.continuous.continuousAt
  have hσ₂ : ContinuousAt σ₂ u₀ := hev.contDiff.2.continuous.continuousAt
  rcases hev.unique k k' s (Icc_subset_coreDom k hs) s' (Icc_subset_coreDom k' hs') hW₁ hW₂
    hcomp hheight with hA | ⟨hA₁, hA₂⟩ | ⟨hA₁, hA₂⟩
  · -- the two wall points converge to one wall point
    obtain ⟨ε, hε, hL⟩ := hG.exists_pos_forall_sameParam_of_mem_wall (o := o) hW hE hu₀
      hev.transverse (Icc_subset_coreDom k hs) hW₁
    have h1 : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in 𝓝 z₀, |z.1.1 - u₀| < ε := by
      have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ × ℝ => |z.1.1 - u₀|) z₀ := by fun_prop
      exact hc.eventually_lt continuousAt_const (by simpa [hz₀] using hε)
    have h2 : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in 𝓝 z₀, |z.2.1 - s| < ε := by
      have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ × ℝ => |z.2.1 - s|) z₀ := by fun_prop
      exact hc.eventually_lt continuousAt_const (by simpa [hz₀] using hε)
    have h3 : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in 𝓝 z₀, |z.2.2 - s'| < ε := by
      have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ × ℝ => |z.2.2 - s'|) z₀ := by fun_prop
      exact hc.eventually_lt continuousAt_const (by simpa [hz₀] using hε)
    obtain ⟨z, ⟨⟨hu, -, hWz₁, hWz₂, -, -, hnot⟩, -⟩, hz1, hz2, hz3⟩ :=
      (hfreq.and_eventually (h1.and (h2.and h3))).exists
    obtain ⟨r, hr, hrs⟩ := hA.symm.exists_sameParam_sub_eq z.2.2
    have hr' : |r - s| < ε := by rw [hrs]; exact hz3
    exact hnot (hL z.1.1 hu hz1 k k' z.2.1 z.2.2 z.2.1 r SameParam.rfl hz2 hr hr' hWz₁ hWz₂)
  · -- the first converges to the first followed point, the second to the second
    have e1 := hπ1.eventually (hG.eventually_core_eq_of_mem_wall (o := o) hW hE hu₀
      hev.transverse hσ₁ hwall₁ hA₁)
    have e2 := hπ2.eventually (hG.eventually_core_eq_of_mem_wall (o := o) hW hE hu₀
      hev.transverse hσ₂ hwall₂ hA₂)
    obtain ⟨z, ⟨⟨hu, ht, hWz₁, hWz₂, -, hh, -⟩, -⟩, hz1, hz2, hz3, hz4⟩ :=
      (hfreq.and_eventually (e1.and (e2.and ((hπ0.eventually hone).and
        (hπ0.eventually hzero))))).exists
    rw [hz1 hu hWz₁, hz2 hu hWz₂, hz3, hz4, mul_one, mul_zero, add_zero] at hh
    exact ht (by linarith)
  · -- the first converges to the second followed point, the second to the first
    have e1 := hπ1.eventually (hG.eventually_core_eq_of_mem_wall (o := o) hW hE hu₀
      hev.transverse hσ₂ hwall₂ hA₁)
    have e2 := hπ2.eventually (hG.eventually_core_eq_of_mem_wall (o := o) hW hE hu₀
      hev.transverse hσ₁ hwall₁ hA₂)
    obtain ⟨z, ⟨⟨hu, ht, hWz₁, hWz₂, -, hh, -⟩, -⟩, hz1, hz2, hz3, hz4⟩ :=
      (hfreq.and_eventually (e1.and (e2.and ((hπ0.eventually hone).and
        (hπ0.eventually hzero))))).exists
    rw [hz1 hu hWz₁, hz2 hu hWz₂, hz3, hz4, mul_one, mul_zero, add_zero] at hh
    exact ht (by linarith)

/-- Near a transversal coincidence of heights on the wall: there are a bump function
`b` on the surface, equal to `1` at the base point of the first followed wall point and to `0`
at the base point of the second, and `η, τ > 0`, such that for the times `u` within `η` of `u₀`
and the shifts `|t| ≤ τ` the image of the germ at the time `u` under the change of heights
`(x, z) ↦ (x, z + t b x)` has distinct heights on the wall, unless `t` is the difference of the
heights of the two followed wall points. -/
theorem IsWallHeightExchange.exists_bump [T2Space S] (hE : Module.finrank ℝ E = 2)
    {o : Manifold.Orientation I S} {W : Set S} (hW : IsWallCurve I W)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ}
    (hev : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂) :
    ∃ (b : S → ℝ) (η τ : ℝ), 0 < η ∧ 0 < τ ∧ ContMDiff I 𝓘(ℝ) ∞ b ∧
      (∀ x ∈ I.boundary S, b x = 0) ∧
      b (core (C u₀) (A u₀) k₁ (σ₁ u₀)).1 = 1 ∧ b (core (C u₀) (A u₀) k₂ (σ₂ u₀)).1 = 0 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ η → ∀ t : ℝ, |t| ≤ τ →
        t ≠ (core (C u) (A u) k₂ (σ₂ u)).2 - (core (C u) (A u) k₁ (σ₁ u)).2 →
        HasDistinctWallHeights W (fun i q => heightMap (fun x z => z + t * b x) (C u i q))
          (fun j q => heightMap (fun x z => z + t * b x) (A u j q)) := by
  have hu₀ : u₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hev.mem
  have hg₀ := hG.2.2 u₀ hu₀
  obtain ⟨hd₁, hd₂, hx₁W, hx₂W⟩ := hev.wall u₀ hu₀
  -- the two base points are different
  have hne : (core (C u₀) (A u₀) k₁ (σ₁ u₀)).1 ≠ (core (C u₀) (A u₀) k₂ (σ₂ u₀)).1 := fun h =>
    hev.ne (hg₀.sameParam_of_core_eq hd₁ hd₂ (Prod.ext h hev.height_eq))
  -- a bump function in a wall chart at the first point, off the second point
  obtain ⟨e, ψ, hψ, hsrc⟩ := hW.exists_isWallChart hE o _ hx₁W
  have hU : e.source ∩ {(core (C u₀) (A u₀) k₂ (σ₂ u₀)).1}ᶜ ∈
      𝓝 (core (C u₀) (A u₀) k₁ (σ₁ u₀)).1 :=
    inter_mem (e.open_source.mem_nhds hsrc) (isClosed_singleton.isOpen_compl.mem_nhds hne)
  obtain ⟨f, hf⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hU).ex_mem
  have hzero : ∀ x, x ∉ tsupport f → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hx₂ : (core (C u₀) (A u₀) k₂ (σ₂ u₀)).1 ∉ tsupport f := fun h => (hf h).2 rfl
  have hb₂ : ∀ᶠ x in 𝓝 (core (C u₀) (A u₀) k₂ (σ₂ u₀)).1, f x = 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx₂] with x hx
    exact hzero x hx
  have hb₁ : ∀ᶠ x in 𝓝 (core (C u₀) (A u₀) k₁ (σ₁ u₀)).1, f x = 1 := f.eventuallyEq_one
  -- the times and the shifts, for all pairs of components at once
  have hall : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, 0), ∀ kk : (Fin n ⊕ Fin m) × (Fin n ⊕ Fin m),
      p.1 ∈ Icc (0 : ℝ) 1 →
      p.2 ≠ (core (C p.1) (A p.1) k₂ (σ₂ p.1)).2 - (core (C p.1) (A p.1) k₁ (σ₁ p.1)).2 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, (core (C p.1) (A p.1) kk.1 s).1 ∈ W →
      (core (C p.1) (A p.1) kk.2 s').1 ∈ W →
      connectedComponentIn W (core (C p.1) (A p.1) kk.1 s).1 =
        connectedComponentIn W (core (C p.1) (A p.1) kk.2 s').1 →
      (core (C p.1) (A p.1) kk.1 s).2 + p.2 * f (core (C p.1) (A p.1) kk.1 s).1 =
        (core (C p.1) (A p.1) kk.2 s').2 + p.2 * f (core (C p.1) (A p.1) kk.2 s').1 →
      SameParam kk.1 kk.2 s s' :=
    eventually_all.2 fun kk =>
      hev.eventually_forall_sameParam hE hW hG f.contMDiff.continuous hb₁ hb₂ kk.1 kk.2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  refine ⟨f, ε / 2, ε / 2, half_pos hε, half_pos hε, f.contMDiff, fun x hx => hzero x fun h => ?_,
    hb₁.self_of_nhds, hzero _ hx₂, fun u hu huη t ht hne' => ?_⟩
  · exact (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hψ.isInteriorPoint (hf h).1) hx
  · have hmem : ((u, t) : ℝ × ℝ) ∈ Metric.ball ((u₀, 0) : ℝ × ℝ) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (by linarith) (by linarith)
    have hp := hball (u, t) hmem
    have hg := hG.2.2 u hu
    intro k k' s hs s' hs' hWs hWs' hcomp hheight
    rw [core_heightMap] at hWs hcomp hheight
    rw [core_heightMap] at hWs' hcomp hheight
    simp only [heightMap_fst, heightMap_snd] at hWs hWs' hcomp hheight
    obtain ⟨r, hr, hsame⟩ := exists_mem_Icc_sameParam k hs
    obtain ⟨r', hr', hsame'⟩ := exists_mem_Icc_sameParam k' hs'
    have hc : core (C u) (A u) k s = core (C u) (A u) k r := hsame.core_eq hg
    have hc' : core (C u) (A u) k' s' = core (C u) (A u) k' r' := hsame'.core_eq hg
    rw [hc] at hWs
    rw [hc'] at hWs'
    rw [hc, hc'] at hcomp hheight
    exact (hsame.trans (hp (k, k') hu hne' r hr r' hr' hWs hWs' hcomp hheight)).trans hsame'.symm

end Skein.KRel
