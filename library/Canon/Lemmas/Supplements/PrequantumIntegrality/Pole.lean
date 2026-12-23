/-
The holonomy of a circle bundle around a point where its connection is not defined.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Horizontal
import Canon.Lemmas.Supplements.PrequantumIntegrality.Spiral
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.Sphere

/-!
# The holonomy around a pole

Let the closed curves `f (s, ·)` shrink to a point for `s → 0`, where the connection of a circle
bundle need not be defined.  If the bundle is a topological one at that point, and parallel
transport along one curve that spirals into it and along one that does not has a limit, then the
holonomy along the curves tends to the identity.

## Main results

* `Supplements.PrequantumIntegrality.exists_smul_of_isHorizontalAt`: horizontal curves from a
  curve over the same curve of the base.
* `Supplements.PrequantumIntegrality.eq_one_of_pole`: the holonomy.
-/

open Set Topology Filter Module QuantumRep.SUn FurtherTheory.Faithful
open FurtherNotions.PrequantumIntegrality
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.PrequantumIntegrality

/-- If the points `m j` and their rotations by the powers of `k` both converge, `k` is the identity:
the powers converge, as the circle is compact and acts freely. -/
theorem eq_one_of_tendsto_pow_smul {T : Type*} [TopologicalSpace T] [T2Space T] [MulAction Circle T]
    [ContinuousSMul Circle T] (hf : ∀ (c : Circle) (p : T), c • p = p → c = 1) {k : Circle}
    {m : ℕ → T} {p q : T} (hm : Tendsto m atTop (𝓝 q))
    (hk : Tendsto (fun j => k ^ j • m j) atTop (𝓝 p)) : k = 1 := by
  have h1 : ∀ z, MapClusterPt z atTop (fun j => k ^ j) → z • q = p := fun z hz => by
    obtain ⟨U, hU, hUz⟩ := mapClusterPt_iff_ultrafilter.1 hz
    exact tendsto_nhds_unique (hUz.smul (hm.mono_left hU)) (hk.mono_left hU)
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_mapClusterPt (u := fun j : ℕ => k ^ j)
    (f := atTop) (by simp)
  have h2 : Tendsto (fun j => k ^ j) atTop (𝓝 z) :=
    isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun z' _ hz' =>
      circle_eq_of_smul_eq hf ((h1 z' hz').trans (h1 z hz).symm)
  have h3 := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 h2)
    ((h2.mul_const k).congr fun j => (pow_succ k j).symm)
  exact left_eq_mul.1 h3

variable {E F P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]

/-- The curve `Γ(s)`, `0 < s < 1`, has a horizontal lift whose image under `ι` converges for
`s → 0`. -/
def HasConvergentLift [IsManifold 𝓘(ℝ, F) ∞ P] {X : Type*} [TopologicalSpace X] (π : P → M)
    (θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ) (ι : P → X) (Γ : ℝ → M) : Prop :=
  ∃ (q : ℝ → P) (p : X), (∀ s ∈ Ioo (0 : ℝ) 1, IsHorizontalAt 𝓘(ℝ, F) θ q s ∧ π (q s) = Γ s) ∧
    Tendsto (fun s => ι (q s)) (𝓝[>] 0) (𝓝 p)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ P]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MulAction Circle P] {π : P → M}
  {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
  (h : IsCircleConnection (E := E) (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ)
  (hd : finrank ℝ F = finrank ℝ E + 1)
include h hd

/-- **The horizontal curves over a curve of the base** come from any one curve over it by the
rotations that make up for its connection form. -/
theorem exists_smul_of_isHorizontalAt {U : Set ℝ} (hU : IsPreconnected U) (hUo : IsOpen U)
    {c q : ℝ → P} {A : ℝ → ℝ} (hc : ∀ t ∈ U, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, F) c t)
    (hA : ∀ t ∈ U, HasDerivAt A (-θ (c t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) c t (1 : ℝ))) t)
    (hq : ∀ t ∈ U, IsHorizontalAt 𝓘(ℝ, F) θ q t) (hcq : ∀ t ∈ U, π (c t) = π (q t)) :
    ∃ k : Circle, ∀ t ∈ U, q t = k • Circle.exp (A t) • c t := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨1, fun t ht => ht.elim⟩
  -- near every time the angle is that given up to a constant
  have h1 : ∀ t ∈ U, ∃ k : Circle, ∀ᶠ s in 𝓝 t, q s = k • Circle.exp (A s) • c s := by
    intro t ht
    have hUt := hUo.mem_nhds ht
    obtain ⟨a, ha⟩ := h.exists_angle_of_isHorizontalAt hd (eventually_of_mem hUt hc)
      (eventually_of_mem hUt hq) (eventually_of_mem hUt hcq)
    obtain ⟨V, hV, hVo, htV⟩ := _root_.eventually_nhds_iff.1 (ha.and hUt)
    have key := Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓘(ℝ)) (s := fun s => a s - A s) hVo
      (fun s hs => ((hV s hs).1.2.sub (hA s (hV s hs).2)).differentiableAt.mdifferentiableAt)
      (fun s hs => by
        have h2 := ((hV s hs).1.2.sub (hA s (hV s hs).2)).hasFDerivAt.hasMFDerivAt.mfderiv
        rw [sub_self] at h2
        exact h2.trans (ContinuousLinearMap.toSpanSingleton_zero ℝ)) htV
    refine ⟨Circle.exp (a t - A t), ?_⟩
    filter_upwards [ha, key] with s hs hs'
    rw [← hs', ← mul_smul, ← Circle.exp_add, sub_add_cancel, hs.1]
  obtain ⟨k, hk⟩ := h1 t₀ ht₀
  refine ⟨k, fun t ht => (FurtherTheory.Faithful.eq_of_isPreconnected hU
    (φ := fun t => q t = k • Circle.exp (A t) • c t) (fun s hs => ?_) ht ht₀).mpr hk.self_of_nhds⟩
  obtain ⟨l, hl⟩ := h1 s hs
  have h2 : ∀ w, q w = l • Circle.exp (A w) • c w → (q w = k • Circle.exp (A w) • c w ↔ l = k) :=
    fun w hw => ⟨fun h3 => circle_eq_of_smul_eq h.eq_one_of_smul_eq (hw.symm.trans h3),
      fun h3 => by rw [hw, h3]⟩
  exact ⟨_, mem_nhdsWithin_of_mem_nhds hl, fun w hw =>
    propext ((h2 w hw).trans (h2 s hl.self_of_nhds).symm)⟩

/-- **The holonomy around a pole is the identity.**  Let `T` be a lift of the closed curves
`f (s, ·)`, `0 < s < 1`, with the connection form `g(s) dt`, and let it rotate by `k` along each of
them.  If a spiral and a meridian have horizontal lifts that converge for `s → 0` in a space with a
free action of the circle, then `k` is the identity. -/
theorem eq_one_of_pole {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction Circle X]
    [ContinuousSMul Circle X] (hf : ∀ (c : Circle) (p : X), c • p = p → c = 1) {ι : P → X}
    (hι : ∀ (c : Circle) p, ι (c • p) = c • ι p) {f : ℝ × ℝ → M} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ s ≤ 0, g s = 0) {T : ℝ × ℝ → P} (hT : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t, IsFormLiftAt π θ f
      (fun y => g y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) T (s, t)) {k : Circle}
    (hk : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t, T (s, t + 1) = k • T (s, t))
    (h1 : HasConvergentLift π θ ι fun s => f (s, s⁻¹))
    (h2 : HasConvergentLift π θ ι fun s => f (s, 0)) : k = 1 := by
  obtain ⟨A, hA⟩ := exists_hasDerivAt_div_sq hg hg0
  obtain ⟨q₁, p₁, hq₁, hp₁⟩ := h1
  obtain ⟨q₂, p₂, hq₂, hp₂⟩ := h2
  -- the curves of the lift over the spiral and over the meridian
  have hl : ∀ {l : ℝ → ℝ} {l' s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → ContDiffAt ℝ ∞ l s → HasDerivAt l l' s →
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, F) (fun s => T (s, l s)) s ∧ π (T (s, l s)) = f (s, l s) ∧
        θ (T (s, l s)) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => T (s, l s)) s (1 : ℝ)) = g s * l' :=
    fun {l l' s} hs hl hl' => by
      have h1 := (hT s hs (l s)).comp_line (l := fun s => (s, l s)) (contDiffAt_id.prodMk hl)
        ((hasDerivAt_id s).prodMk hl')
      refine ⟨h1.contMDiffAt.mdifferentiableAt (by simp), h1.proj_eq, ?_⟩
      exact (DFunLike.congr_fun h1.form_eq (1 : ℝ)).trans (by simp)
  obtain ⟨k₁, hk₁⟩ := exists_smul_of_isHorizontalAt h hd isPreconnected_Ioo isOpen_Ioo
    (c := fun s => T (s, s⁻¹)) (q := q₁) (A := A)
    (fun s hs => (hl hs (contDiffAt_inv ℝ hs.1.ne') (hasDerivAt_inv hs.1.ne')).1)
    (fun s hs => by
      rw [(hl hs (contDiffAt_inv ℝ hs.1.ne') (hasDerivAt_inv hs.1.ne')).2.2]
      convert hA s using 1
      ring)
    (fun s hs => (hq₁ s hs).1) fun s hs =>
      (hl hs (contDiffAt_inv ℝ hs.1.ne') (hasDerivAt_inv hs.1.ne')).2.1.trans (hq₁ s hs).2.symm
  obtain ⟨k₂, hk₂⟩ := exists_smul_of_isHorizontalAt h hd isPreconnected_Ioo isOpen_Ioo
    (c := fun s => T (s, 0)) (q := q₂) (A := fun _ => 0)
    (fun s hs => (hl hs contDiffAt_const (hasDerivAt_const s (0 : ℝ))).1)
    (fun s hs => by
      rw [(hl hs contDiffAt_const (hasDerivAt_const s (0 : ℝ))).2.2, mul_zero, neg_zero]
      exact hasDerivAt_const s 0)
    (fun s hs => (hq₂ s hs).1) fun s hs =>
      (hl hs contDiffAt_const (hasDerivAt_const s (0 : ℝ))).2.1.trans (hq₂ s hs).2.symm
  -- the lift along the curves of a sequence
  let s : ℕ → ℝ := fun j => ((j + 2 : ℕ) : ℝ)⁻¹
  have hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1 := fun j =>
    ⟨by positivity, inv_lt_one_of_one_lt₀ (by norm_cast; omega)⟩
  have hs0 : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨(tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2),
      Eventually.of_forall fun j => (hs j).1⟩
  have hkj : ∀ j n : ℕ, T (s j, n) = k ^ n • T (s j, 0) := fun j n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hk _ (hs j), ih, pow_succ', mul_smul]
  refine eq_one_of_tendsto_pow_smul hf (m := fun j => k ^ 2 • ι (T (s j, 0)))
    (((hp₂.comp hs0).const_smul k₂⁻¹).const_smul (k ^ 2) |>.congr fun j => ?_)
    (((Circle.exp.continuous.continuousAt.tendsto.comp ((hA 0).continuousAt.tendsto.comp
      (hs0.mono_right nhdsWithin_le_nhds))).inv.smul ((hp₁.comp hs0).const_smul k₁⁻¹)).congr
        fun j => ?_)
  · simp only [Function.comp_apply]
    rw [hk₂ _ (hs j), Circle.exp_zero, one_smul, hι, inv_smul_smul]
  · have h1 : (s j)⁻¹ = (j + 2 : ℕ) := inv_inv _
    simp only [Function.comp_apply]
    rw [hk₁ _ (hs j), hι, inv_smul_smul, hι, inv_smul_smul, h1, hkj, hι, ← mul_smul, ← pow_add]

end Supplements.PrequantumIntegrality
